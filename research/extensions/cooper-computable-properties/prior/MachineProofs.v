From Coq Require Import List Bool Arith Lia Arith.Cantor.
From Checkpoint Require Import MachineStatements.
Import ListNotations.

Lemma instruction_number_injective i j :
  instruction_number i = instruction_number j -> i = j.
Proof.
  destruct i as [[|]|a b|a b c], j as [[|]|x y|x y z];
    cbn [instruction_number]; intro E; try reflexivity; try lia.
  - assert (K : Cantor.to_nat (a,b) = Cantor.to_nat (x,y)) by lia.
    apply Cantor.to_nat_inj in K; congruence.
  - assert (K : Cantor.to_nat (a,Cantor.to_nat (b,c)) =
                Cantor.to_nat (x,Cantor.to_nat (y,z))) by lia.
    apply Cantor.to_nat_inj in K. injection K as A B.
    change (Cantor.to_nat (b,c) = Cantor.to_nat (y,z)) in B.
    apply Cantor.to_nat_inj in B. congruence.
Qed.

Theorem numbering_injective : numbering_injective_statement.
Proof.
  intros p. induction p as [|i p IH]; intros [|j q] E; try reflexivity; try discriminate.
  apply Nat.succ_inj in E. change (Cantor.to_nat (instruction_number i, program_number p) =
    Cantor.to_nat (instruction_number j, program_number q)) in E.
  apply Cantor.to_nat_inj in E. injection E as H T.
  apply instruction_number_injective in H. apply IH in T. congruence.
Qed.

Lemma store_injective p q : store p = store q -> p = q.
Proof. intro E. apply numbering_injective. congruence || now injection E. Qed.

Lemma run_persistent : forall a m p pc s b,
  a <= m -> run a p pc s = Some b -> run m p pc s = Some b.
Proof.
  induction a as [|a IH]; intros [|m] p pc s b Le E; try discriminate; try lia.
  cbn [run] in *. destruct (step p pc s); try discriminate; auto.
  eapply IH; [lia|exact E].
Qed.

Lemma halts_unique : forall p r b c, halts p r b -> halts p r c -> b=c.
Proof.
  intros p r b c [i B] [j C].
  pose proof (run_persistent i (Nat.max i j) _ _ _ _ (Nat.le_max_l _ _) B).
  pose proof (run_persistent j (Nat.max i j) _ _ _ _ (Nat.le_max_r _ _) C).
  congruence.
Qed.

Lemma const_halts b r : halts (constant b) r b.
Proof. exists 1; reflexivity. Qed.
Lemma const_total b : total (constant b).
Proof. intro r; exists b; apply const_halts. Qed.
Lemma diverges fuel s : run fuel diverge 0 s = None.
Proof. revert s; induction fuel as [|k IH]; intro s; [reflexivity|apply IH]. Qed.

Theorem computation_model : computation_model_statement.
Proof.
  unfold computation_model_statement. split.
  - intros p H. split.
    + split; [exact H|tauto].
    + intros r. destruct (H r) as [b Hb]. exists b. split; [exact Hb|].
      intros c C. exact (halts_unique p r c b C Hb).
  - split; [apply store_injective|]. split; [intros p H; apply H|].
    split; [apply const_total|].
    intros r [b [k E]]. now rewrite diverges in E.
Qed.

Theorem inspects_storage : inspects_storage_statement.
Proof. intros [x [n|]]; exists 2; reflexivity. Qed.

Theorem same_graph_different_objects : same_graph_different_objects_statement.
Proof.
  set (p := constant true). set (q := [Halt true; Halt false]).
  assert (P : forall r, halts p r true) by apply const_halts.
  assert (Q : forall r, halts q r true) by (intro r; exists 1; reflexivity).
  exists p,q. split; [discriminate|]. split; [intro E; apply store_injective in E; discriminate|].
  split; [apply const_total|]. split; [intro r; exists true; apply Q|].
  intros r b. split; intro E.
  - rewrite (halts_unique p r b true E (P r)); apply Q.
  - rewrite (halts_unique q r b true E (Q r)); apply P.
Qed.

Theorem diagonal_exclusion : diagonal_exclusion_statement.
Proof.
  split.
  - intros em r. destruct (em (diagonal_test r)) as [D|N].
    + exists true. split; [left; auto|]. intros b [[_ E]|[Abs _]]; tauto.
    + exists false. split; [right; auto|]. intros b [[Abs _]|[_ E]]; tauto.
  - intros [p [T R]]. set (r := store p).
    assert (D : diagonal_test r <-> halts p r false).
    { split.
      - intros [q [E [Tq Hq]]]. unfold r in E. apply store_injective in E. now subst q.
      - intro H. exists p; auto. }
    destruct (T r) as [b Hb]. apply (R r b) in Hb.
    destruct Hb as [[Yes ->]|[No ->]].
    + pose proof (proj1 D Yes) as F. apply (R r false) in F.
      destruct F as [[_ Bad]|[N _]]; [discriminate|exact (N Yes)].
    + apply No, D, (R r false). right; auto.
Qed.

Lemma small_test_store r : small_test r <-> r = store (constant false).
Proof.
  split; [intros [p [E [-> H]]]; exact E|].
  intros E. exists (constant false). split; [exact E|]. split; [reflexivity|apply const_halts].
Qed.
Lemma small_answer_test r : small_answer r = true <-> small_test r.
Proof.
  rewrite small_test_store. destruct r as [[|i] [[|[|c]]|]]; cbn;
    split; intro E; try reflexivity; discriminate.
Qed.
Lemma small_decider_halts r : halts small_decider r (small_answer r).
Proof.
  destruct r as [[|i] [[|[|c]]|]]; exists 5; reflexivity.
Qed.
Theorem restricted_diagonal : restricted_diagonal_statement.
Proof.
  assert (Spec : forall r b, small_diagonal r b <-> b = small_answer r).
  { intros r b. pose proof (small_answer_test r) as E.
    destruct (small_answer r); unfold small_diagonal; intuition congruence. }
  split.
  - split; [intro r; exists (small_answer r); apply small_decider_halts|].
    intros r b. rewrite Spec. split.
    + intro H. exact (halts_unique _ _ _ _ H (small_decider_halts r)).
    + intros ->. apply small_decider_halts.
  - intros [_ R]. specialize (R (store (constant false)) false).
    pose proof (proj1 R (const_halts false _)) as D. apply Spec in D; discriminate.
Qed.
