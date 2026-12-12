(* Computable choices between two record types. Reuse the exact machine
   and least-code equivalence from the December 11 checkpoint. Choosing a
   canonical code for every total graph is classical. Running a supplied
   certified code is constructive. It searches for finite halting fuel. *)
From Coq Require Import List Arith Bool Logic.ConstructiveEpsilon Logic.ClassicalFacts.
From Checkpoint Require MachineStatements MachineProofs ExtensionalStatements ExtensionalProofs.
Module K := MachineStatements.
Module X := ExtensionalStatements.
Definition classifier := {p:K.program | X.canonical p}.
Definition program_of (c:classifier) := proj1_sig c.
Definition number_of c := K.program_number (program_of c).
Definition trial c r k := K.run k (program_of c) 0 (K.initial r).
Definition halting_bound (c:classifier) r : {k:nat | trial c r k <> None}.
Proof.
  apply constructive_indefinite_ground_description_nat.
  - intro k; destruct (trial c r k); [left;discriminate|right;tauto].
  - destruct (proj1 (proj2_sig c) r) as [b [k H]].
    exists k. change (trial c r k = Some b) in H. rewrite H. discriminate.
Defined.
Definition answer (c:classifier) r := match trial c r (proj1_sig (halting_bound c r)) with
  | Some b => b | None => false end.
Theorem answer_correct c r : K.halts (program_of c) r (answer c r).
Proof.
  unfold answer. destruct (halting_bound c r) as [k Bound]. cbn [proj1_sig].
  destruct (trial c r k) as [b|] eqn:T; [exists k; exact T|contradiction].
Qed.
Theorem answer_spec c r b : answer c r = b <-> K.halts (program_of c) r b.
Proof.
  split; [intros <-; apply answer_correct|]. intro H.
  exact (MachineProofs.halts_unique _ _ _ _ (answer_correct c r) H).
Qed.
Theorem all_total_have_classifier : X.classical_cases -> forall p, K.total p ->
  exists c, forall r b, answer c r = b <-> K.halts p r b.
Proof.
  intros em p Tot. assert (R : K.realizes p (K.halts p)) by (split; [exact Tot|tauto]).
  destruct (ExtensionalProofs.extensional_representation em (K.halts p) (ex_intro _ p R))
    as [q [Can [[T G] U]]].
  exists (exist _ q Can). intros r b. rewrite answer_spec. exact (G r b).
Qed.
Theorem same_answers_same_code : X.classical_cases -> forall c d,
 (forall r, answer c r = answer d r) -> c=d.
Proof.
  intros em [p Cp] [q Cq] E.
  assert (Same : X.same_graph p q).
  { intros r b. rewrite <- (answer_spec (exist _ p Cp) r b),
      <- (answer_spec (exist _ q Cq) r b), E. reflexivity. }
  pose proof (ExtensionalProofs.canonical_unique _ _ Cp Cq Same) as H. subst q.
  assert (Cp=Cq) by apply (proof_irrelevance_cci em). now subst.
Qed.
