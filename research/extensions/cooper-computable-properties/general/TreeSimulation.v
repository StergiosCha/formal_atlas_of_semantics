(* Natural-output counter programs, instruction-by-instruction inclusion, and
   compilation of the December 11 Boolean machine through this inclusion. *)
From Coq Require Import List Arith Bool Lia.
From Checkpoint Require MachineStatements.
From General Require Import TreeMachine.
Import ListNotations.
Module K := MachineStatements.
Module TM := TreeMachine.

Inductive counter_instruction :=
| OutReg (r:nat) | OutNat (n:nat) | CountUp (r j:nat) | CountDown (r z j:nat).
Definition counter_program := list counter_instruction.
Fixpoint counter_run fuel (p:counter_program) pc (s:K.registers) : option nat :=
  match fuel with
  | 0 => None
  | S f =>
    match nth_error p pc with
    | Some (OutReg r) => Some (s r) | Some (OutNat n) => Some n
    | Some (CountUp r j) => counter_run f p j (K.update s r (S (s r)))
    | Some (CountDown r z j) => match s r with
      | 0 => counter_run f p z s | S n => counter_run f p j (K.update s r n) end
    | None => None end
  end.
Definition compile_instruction i := match i with
 | OutReg r => Stop r | OutNat n => Return (leaf n)
 | CountUp r j => Inc r (S j) | CountDown r z j => Dec r (S z) (S j) end.
Definition compile (p:counter_program) := Split 0 0 1 0 1 :: map compile_instruction p.
Definition input2 i j := node (leaf i) (leaf j).
Definition counters i j : K.registers := fun k =>
  match k with 0 => i | 1 => j | _ => 0 end.
Definition bool_number (b:bool) := if b then 1 else 0.
Definition translate_old i := match i with
 | K.Halt b => OutNat (bool_number b)
 | K.Increment r j => CountUp r j | K.Decrement r z j => CountDown r z j end.
Definition compile_old p := compile (map translate_old p).
Definition old_input x := input2 (K.individual x)
 (match K.content x with None => 0 | Some n => S n end).

Definition counter_simulation_statement := forall fuel p i j,
 execute (S fuel) (compile p) (input2 i j) =
 option_map leaf (counter_run fuel p 0 (counters i j)).
Definition old_machine_statement := forall fuel p x,
 execute (S fuel) (compile_old p) (old_input x) =
 option_map (fun b => leaf (bool_number b)) (K.run fuel p 0 (K.initial x)).
Definition counter_halts p i j n := exists fuel, counter_run fuel p 0 (counters i j)=Some n.
Definition natural_output_adequacy_statement := forall p i j n,
 counter_halts p i j n <-> halts (compile p) (input2 i j) (leaf n).
Definition add_program := [CountDown 1 2 1; CountUp 0 0; OutReg 0].
Example arbitrary_natural_result : execute 9 (compile add_program) (input2 40 3) = Some (leaf 43).
Proof. reflexivity. Qed.
Example arbitrary_old_loop : execute 9 (compile_old K.diverge) (old_input (K.bare 3)) = None.
Proof. reflexivity. Qed.

Lemma updates_repr (s:K.registers) (t:TM.registers) r n :
 (forall k,t k=leaf (s k)) -> forall k, TM.update t r (leaf n) k = leaf (K.update s r n k).
Proof. intros H k. unfold TM.update,K.update. destruct (k =? r); auto. Qed.

Lemma simulate_steps : forall fuel p pc s t,
 (forall k, t k=leaf (s k)) ->
 TM.run fuel (compile p) (S pc) t = option_map leaf (counter_run fuel p pc s).
Proof.
 induction fuel as [|fuel IH]; intros p pc s t repr; [reflexivity|].
 cbn [TM.run counter_run]. unfold TM.step,compile at 1. cbn [nth_error].
 rewrite nth_error_map. destruct (nth_error p pc) as [i|]; [|reflexivity].
 destruct i as [r|n|r j|r z j]; cbn [option_map compile_instruction].
 - now rewrite repr.
 - reflexivity.
 - rewrite repr. apply IH. now apply updates_repr.
 - rewrite repr. destruct (s r); apply IH; auto using updates_repr.
Qed.
Theorem counter_simulation : counter_simulation_statement.
Proof.
 intros fuel p i j. cbn [execute TM.run TM.step compile nth_error initial input2].
 apply simulate_steps. intros [|[|k]]; reflexivity.
Qed.
Lemma old_steps : forall fuel p pc s, counter_run fuel (map translate_old p) pc s =
 option_map bool_number (K.run fuel p pc s).
Proof.
 induction fuel as [|fuel IH]; intros p pc s; [reflexivity|].
 cbn [counter_run K.run]. unfold K.step. rewrite nth_error_map.
 destruct (nth_error p pc) as [i|]; [|reflexivity].
 destruct i as [b|r j|r z j]; cbn [option_map translate_old]; auto.
 destruct (s r); apply IH.
Qed.
Theorem old_machine : old_machine_statement.
Proof.
 intros f p [i c]. unfold compile_old,old_input. rewrite counter_simulation.
 change (option_map leaf (counter_run f (map translate_old p) 0 (K.initial (K.Build_input i c))) = option_map (fun b => leaf (bool_number b)) (K.run f p 0 (K.initial (K.Build_input i c)))).
 rewrite old_steps. destruct (K.run f p 0 (K.initial (K.Build_input i c))); reflexivity.
Qed.
Theorem natural_output_adequacy : natural_output_adequacy_statement.
Proof.
 intros p i j n. split.
 - intros [f H]. exists (S f). rewrite counter_simulation,H. reflexivity.
 - intros [[|f] E]; [discriminate|]. rewrite counter_simulation in E.
   destruct (counter_run f p 0 (counters i j)) eqn:R; [|discriminate].
   injection E as <-. now exists f.
Qed.
