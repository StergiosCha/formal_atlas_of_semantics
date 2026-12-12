(* Cooper's alternative of using set-theoretic functions makes identity
   by graph important. Here we still restrict to the single machine arrow.
   Least program number is a classical presentation of each total computable
   graph. It is defined by a predicate, with no normalization algorithm. *)
From Coq Require Import List Arith.
From Checkpoint Require MachineStatements.
Module K := MachineStatements.

Definition same_graph p q := forall r b, K.halts p r b <-> K.halts q r b.
Definition canonical p := K.total p /\ forall q,
  same_graph p q -> K.program_number p <= K.program_number q.
Definition classical_cases := forall P:Prop, P \/ ~P.
Definition extensional_representation_statement : Prop := classical_cases ->
  forall G, (exists p, K.realizes p G) ->
  exists p, canonical p /\ K.realizes p G /\
    forall q, canonical q -> K.realizes q G -> q = p.
Definition extensional_storage_statement : Prop :=
  (forall p q, canonical p -> canonical q ->
    (same_graph p q <-> K.store p = K.store q)) /\
  (forall p, canonical p -> exists b, K.halts p (K.store p) b).

Definition diagonal_test r := exists p, r = K.store p /\ canonical p /\ K.halts p r false.
Definition diagonal r b :=
  (diagonal_test r /\ b=true) \/ (~diagonal_test r /\ b=false).
Definition extensional_diagonal_statement : Prop := classical_cases ->
  K.function_graph diagonal /\ ~ exists p, K.realizes p diagonal.

Example least_constant_code : K.program_number (K.constant false) = 1.
Proof. reflexivity. Qed.
Example alias_constant_output :
  let alias := (K.Halt false :: K.Halt true :: nil)%list in
  K.run 1 alias 0 (K.initial (K.bare 0)) = Some false /\ alias <> K.constant false.
Proof. split; [reflexivity|discriminate]. Qed.
