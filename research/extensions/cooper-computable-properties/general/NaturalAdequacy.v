(* A uniform compiler from standard natural-output counter programs on
   Gödel codes to programs taking and returning raw finite trees. Its glue
   and both conversion routines are programs of the seven-instruction ISA. *)
From Coq Require Import List Arith.
From General Require Import TreeMachine TreeSimulation TreeLink Wire.
Import ListNotations.

Definition supply_zero : program := [Pair 0 0 1 1; Stop 0].
Definition compile_tree_function (p:counter_program) :=
 then_program encoder
   (then_program supply_zero (then_program (compile p) decoder)).
Definition encoded_counter_function (p:counter_program) (domain:tree->Prop) (f:tree->tree) :=
 forall x,domain x -> counter_halts p (wire_number x) 0 (wire_number (f x)).
Definition compiled_native_statement := forall p x y,
 counter_halts p (wire_number x) 0 (wire_number y) ->
 halts (compile_tree_function p) x y.
Definition encoded_coverage_statement := forall domain f p,
 encoded_counter_function p domain f -> forall x,domain x -> forall y,
 (halts (compile_tree_function p) x y <-> y=f x).
Definition native_identity := compile_tree_function [OutReg 0].
Example run_compiled_identity : execute 200 native_identity (leaf 0)=Some (leaf 0).
Proof. vm_compute. reflexivity. Qed.

Theorem compiled_native : compiled_native_statement.
Proof.
 intros p x y H. unfold compile_tree_function.
 eapply link; [apply native_encoder|].
 eapply link with (y:=input2 (wire_number x) 0); [exists 2; reflexivity|].
 eapply link with (y:=leaf (wire_number y)); [exact (proj1 (natural_output_adequacy _ _ _ _) H)|apply native_decoder].
Qed.
Theorem encoded_coverage : encoded_coverage_statement.
Proof.
 intros d f p R x D y. pose proof (compiled_native p x (f x) (R x D)) as H.
 split; [intro E; eapply deterministic; [exact E|exact H]|intros ->; exact H].
Qed.
Theorem native_identity_all x : halts native_identity x x.
Proof. apply compiled_native. exists 1. reflexivity. Qed.
