From Coq Require Import Arith Lia.
From Checkpoint Require Import ExtensionalStatements.
From Checkpoint Require MachineProofs.

Lemma least_member (em:classical_cases) (P:nat -> Prop) :
  forall n, P n -> exists m, P m /\ forall k, P k -> m <= k.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind. intro H.
  destruct (em (exists k, k<n /\ P k)) as [[k [L M]]|N].
  - exact (IH k L M).
  - exists n. split; [exact H|]. intros k Kp. destruct (le_lt_dec n k); [assumption|].
    exfalso. apply N. now exists k.
Qed.

Lemma same_realizers p q G : K.realizes p G -> K.realizes q G -> same_graph p q.
Proof. intros [_ P] [_ Q] r b; now rewrite P,Q. Qed.
Lemma canonical_unique p q : canonical p -> canonical q -> same_graph p q -> p=q.
Proof.
  intros [_ P] [_ Q] E. apply MachineProofs.numbering_injective, Nat.le_antisymm.
  - apply P,E.
  - apply Q. intros r b; symmetry; apply E.
Qed.

Theorem extensional_representation : extensional_representation_statement.
Proof.
  intros em G [t T]. set (Good := fun n => exists q, K.program_number q = n /\ K.realizes q G).
  assert (Seed : Good (K.program_number t)) by (exists t; auto).
  destruct (least_member em Good _ Seed) as [n [[p [N P]] Min]].
  assert (C : canonical p).
  { split; [exact (proj1 P)|]. intros q E. rewrite N. apply Min. exists q; split; [reflexivity|].
    split.
    - intro r. destruct (proj1 P r) as [b B]. exists b. now apply E.
    - intros r b; rewrite <-(E r b). apply (proj2 P). }
  exists p; split; [exact C|]. split; [exact P|].
  intros q Q R. apply canonical_unique; [exact Q|exact C|exact (same_realizers _ _ G R P)].
Qed.

Theorem extensional_storage : extensional_storage_statement.
Proof.
  split.
  - intros p q P Q. split.
    + intro E. now rewrite (canonical_unique p q P Q E).
    + intro H. apply MachineProofs.store_injective in H. subst. intros r b; tauto.
  - intros p [T _]. apply T.
Qed.

Theorem extensional_diagonal : extensional_diagonal_statement.
Proof.
  intro em. split.
  - intro r. destruct (em (diagonal_test r)) as [D|N].
    + exists true. split; [left; auto|]. intros b [[_ E]|[Abs _]]; tauto.
    + exists false. split; [right; auto|]. intros b [[Abs _]|[_ E]]; tauto.
  - intro Any. destruct (extensional_representation em diagonal Any)
      as [p [C [[T G] _]]]. set (r := K.store p).
    assert (At : diagonal_test r <-> K.halts p r false).
    { split.
      - intros [q [E [_ B]]]. unfold r in E. apply MachineProofs.store_injective in E. now subst.
      - intros B. exists p; auto. }
    destruct (T r) as [b B]. apply (G r b) in B. destruct B as [[Yes ->]|[No ->]].
    + pose proof (proj1 At Yes) as F. apply (G r false) in F.
      destruct F as [[_ E]|[N _]]; [discriminate|exact (N Yes)].
    + apply No, At, (G r false). right; auto.
Qed.
