(* Scratch proof file for PottsSpec.v. *)
Require Import List QArith Lia Lqa probabilistic.RSA inquisitive.Questions_Partitions PottsSpec.
Import ListNotations QSum.
Open Scope Q_scope.

Section Board.
Context {A : Type}.
Lemma degree_positive (ns : list A) : ns <> [] -> 0 < degree ns.
Proof.
  intro H. change (inject_Z 0 < inject_Z (Z.of_nat (length ns))).
  rewrite <- Zlt_Qlt. destruct ns; [contradiction|simpl; lia].
Qed.

Lemma mapped_nonnegative (f : A -> Q) (xs : list A) :
  (forall a, 0 <= f a) -> forall q, In q (map f xs) -> 0 <= q.
Proof. intros H q Hq. apply in_map_iff in Hq. destruct Hq as [x [<- _]]. apply H. Qed.

Lemma positive_cell (f : A -> Q) (xs : list A) :
  0 < total xs f -> exists a, In a xs /\ 0 < f a.
Proof.
  induction xs as [|x xs IH].
  - intro H. exfalso. exact (Qlt_irrefl 0 H).
  - intro H. change (0 < f x + total xs f) in H.
    destruct (Qlt_le_dec 0 (f x)) as [Hx|Hx].
    + exists x. simpl. auto.
    + destruct (IH ltac:(lra)) as [a [Ha Hp]]. exists a. simpl. auto.
Qed.

Lemma round_bounds (next : A -> list A) (n : nat) (f : A -> Q) :
  (forall a, next a <> []) -> (forall a, 0 <= f a) ->
  (forall a, 0 <= rounds next n f a) /\
  (forall a, 0 < f a -> 0 < rounds next n f a).
Proof.
  intros N H. induction n as [|n [Hnn Hpos]].
  - simpl. auto.
  - assert (B : forall a, 0 <= total (next a) (rounds next n f)).
    { intro a. apply qsum_nonneg. apply mapped_nonnegative. exact Hnn. }
    split.
    + intro a. simpl rounds. unfold smooth. apply Qdiv_nonneg.
      * specialize (B a). specialize (Hnn a). lra.
      * apply Qlt_le_weak. apply degree_positive. apply N.
    + intros a Ha. simpl rounds. unfold smooth. apply Qdiv_pos.
      * specialize (B a). specialize (Hpos a Ha). lra.
      * apply degree_positive. apply N.
Qed.

Theorem distribution : @distribution_statement A.
Proof.
  intros cells next n f [_ [_ N]] [H T].
  destruct (round_bounds next n f N H) as [NN P].
  assert (M : 0 < total cells (rounds next n f)).
  { destruct (positive_cell f cells T) as [a [Ha Hp]].
    apply qsum_pos_of_mem with (y := rounds next n f a).
    - apply mapped_nonnegative. exact NN.
    - apply in_map. exact Ha.
    - apply P. exact Hp. }
  split. split; assumption. split. exact P. split.
  - intro a. apply normalize_nonneg; auto.
  - apply normalize_sum. exact M.
Qed.

Theorem rounds_linear (next : A -> list A) n (f : A -> Q) k :
  forall a, rounds next n (fun x => k * f x) a == k * rounds next n f a.
Proof.
  induction n as [|n IH]; intro a. reflexivity.
  simpl rounds. unfold smooth, total.
  rewrite (qsum_map_ext_in A _ (fun x => k * rounds next n f x)
             (next a) (fun x _ => IH x)).
  rewrite qsum_scale, (IH a). unfold Qdiv. ring.
Qed.

Theorem scale_invariant : @scale_statement A.
Proof.
  intros cells next n f k [U [All N]] H K a.
  apply normalize_scale with (k := k).
  - apply ne_of_lt. exact K.
  - intros x _. apply rounds_linear.
  - apply All.
Qed.

Theorem scaled_counts (cells : list A) f k :
  counts cells f -> 0 < k -> counts cells (fun x => k * f x).
Proof.
  intros [H T] K. split.
  - intro a. apply Qmult_le_0_compat. lra. apply H.
  - unfold total. rewrite qsum_scale. apply Qmult_lt_0_compat; assumption.
Qed.

Theorem decisions_preserved : @decision_statement A.
Proof.
  intros cells next n f k R goal V C K.
  pose proof (scale_invariant cells next n f k V C K) as Eq.
  split; intros H a b Ha Hb; apply H.
  - rewrite Eq. exact Ha.
  - rewrite Eq. exact Hb.
  - rewrite Eq in Ha. exact Ha.
  - rewrite Eq in Hb. exact Hb.
Qed.

Theorem meeting_implies_region {R : Type} (f : A -> Q) (goal : A -> R) :
  meeting f -> settles f goal.
Proof.
  apply offers_monotone. intros i j H. change (i = j) in H. subst. reflexivity.
Qed.
End Board.

(* Our constructive finite decision procedure. It produces either
   uniformity or a pair witnessing failure. No classical choice. *)
Section Decisions.
Context {A R : Type}.
Variable eqR : forall i j : R, {i = j} + {i <> j}.
Variable f : A -> Q.
Variable goal : A -> R.

Definition clash (a b : A) := 0 < f a /\ 0 < f b /\ goal a <> goal b.
Definition test_pair (a b : A) : {clash a b} + {~ clash a b}.
Proof.
  unfold clash. destruct (Qlt_le_dec 0 (f a)) as [Ha|Ha].
  - destruct (Qlt_le_dec 0 (f b)) as [Hb|Hb].
    + destruct (eqR (goal a) (goal b)) as [E|N].
      * right. intros [_ [_ H]]. contradiction.
      * left. auto.
    + right. intros [_ [H _]]. lra.
  - right. intros [H _]. lra.
Defined.

Fixpoint find_clash (pairs : list (A * A)) :
  {p : A * A | clash (fst p) (snd p)} +
  {forall a b, In (a,b) pairs -> ~ clash a b}.
Proof.
  destruct pairs as [|[a b] rest].
  - right. simpl. tauto.
  - destruct (test_pair a b) as [H|H].
    + left. exists (a,b). exact H.
    + destruct (find_clash rest) as [W|N].
      * left. exact W.
      * right. intros i j [E|Hin].
        -- inversion E; subst. exact H.
        -- exact (N _ _ Hin).
Defined.

Definition decide_goal (cells : list A) (all : forall a, In a cells) :
  {p : A * A | clash (fst p) (snd p)} + {settles f goal}.
Proof.
  destruct (find_clash (list_prod cells cells)) as [W|N].
  - left. exact W.
  - right. intros a b Ha Hb. destruct (eqR (goal a) (goal b)) as [E|E].
    + exact E.
    + exfalso. apply (N a b).
      * apply in_prod; apply all.
      * unfold clash. auto.
Defined.
End Decisions.

Theorem region_only {A R : Type} (cells : list A)
    (all : forall a, In a cells)
    (eqA : forall a b : A, {a = b} + {a <> b})
    (f : A -> Q) (goal : A -> R) :
  (settles f goal /\ ~ meeting f) <->
  ((forall a b, 0 < f a -> 0 < f b -> goal a = goal b) /\
   exists a b, 0 < f a /\ 0 < f b /\ a <> b).
Proof.
  split.
  - intros [S N]. split. exact S.
    destruct (decide_goal eqA f (fun a => a) cells all) as [[[a b] H]|M].
    + exists a, b. exact H.
    + contradiction.
  - intros [S [a [b [Ha [Hb N]]]]]. split. exact S.
    intro M. apply N. exact (M a b Ha Hb).
Qed.

(* The two-cell board meets every premise, and raw mass changes. *)
Example valid_pair : valid_board [true; false] adjacent /\
  counts [true; false] initial.
Proof.
  split.
  - split.
    + repeat constructor; simpl; intuition discriminate.
    + split. intros []; simpl; auto. intros []; discriminate.
  - split.
    + intros []; unfold initial; lra.
    + change (0 < 2 + (0 + 0)). lra.
Qed.
Example changed_mass :
  total [true; false] initial == 2 /\
  total [true; false] (smooth adjacent initial) == 6.
Proof. split; reflexivity. Qed.

Example pair_all_depths n :
  total [true; false] (meaning [true; false] adjacent n initial) == 1 /\
  forall a, meaning [true; false] adjacent n (fun x => 3 * initial x) a ==
            meaning [true; false] adjacent n initial a.
Proof.
  destruct valid_pair as [V C]. split.
  - exact (proj2 (proj2 (proj2 (distribution _ _ n _ V C)))).
  - apply scale_invariant; auto; lra.
Qed.

Theorem four_squares : contrast_statement.
Proof.
  assert (Same : settles across_top north).
  { intros [] []; unfold across_top, of_denotation; simpl;
      intros Ha Hb; try reflexivity; exfalso; lra. }
  assert (Many : ~ meeting across_top).
  { intro H. pose proof (H NW NE ltac:(unfold across_top; lra)
                                ltac:(unfold across_top; lra)) as E.
    discriminate. }
  assert (Split : ~ settles down_left north).
  { intro H. pose proof (H NW SW ltac:(unfold down_left; lra)
                                ltac:(unfold down_left; lra)) as E.
    discriminate. }
  assert (One : meeting at_corner).
  { intros [] []; unfold at_corner, of_denotation; simpl;
      intros Ha Hb; try reflexivity; exfalso; lra. }
  unfold contrast_statement. split; [auto|]. split.
  - split. exact Split. intro M. apply Split. apply meeting_implies_region. exact M.
  - split. apply meeting_implies_region. exact One. exact One.
Qed.

(* Unit mass guarantees a live choice, so the decisions on valid
   meanings never succeed solely because their support is empty. *)
Theorem live_meaning {A : Type} (cells : list A) next n f :
  valid_board cells next -> counts cells f ->
  exists a, In a cells /\ 0 < meaning cells next n f a.
Proof.
  intros V C. apply positive_cell.
  rewrite (proj2 (proj2 (proj2 (distribution cells next n f V C)))). lra.
Qed.

(* Our four open squares with orthogonal adjacency. The first smoothing
   step spreads the corner observation across the region boundary. *)
Definition board4 := [NW; NE; SW; SE].
Definition orthogonal (a : square) :=
  match a with NW | SE => [NE; SW] | NE | SW => [NW; SE] end.
Example valid_four : valid_board board4 orthogonal /\ counts board4 at_corner.
Proof.
  split.
  - split.
    + unfold board4. repeat constructor; simpl; intuition discriminate.
    + split. intros []; unfold board4; simpl; auto. intros []; discriminate.
  - split.
    + intros []; unfold at_corner; lra.
    + change (0 < 1 + (0 + (0 + (0 + 0)))). lra.
Qed.
Example depth_changes_search :
  settles (meaning board4 orthogonal 0 at_corner) north /\
  ~ settles (meaning board4 orthogonal 1 at_corner) north.
Proof.
  split.
  - intros a b Ha Hb.
    assert (E : forall i, meaning board4 orthogonal 0 at_corner i == at_corner i).
    { intros []; reflexivity. }
    rewrite E in Ha, Hb. apply (proj1 (proj2 (proj2 four_squares))); assumption.
  - intro H.
    assert (P : 0 < meaning board4 orthogonal 1 at_corner NW).
    { vm_compute. reflexivity. }
    assert (Q : 0 < meaning board4 orthogonal 1 at_corner SW).
    { vm_compute. reflexivity. }
    pose proof (H NW SW P Q) as E. discriminate.
Qed.
Check pair_raw. Print Assumptions pair_raw.
Check pair_normalized. Print Assumptions pair_normalized.
Check degree_positive. Print Assumptions degree_positive.
Check mapped_nonnegative. Print Assumptions mapped_nonnegative.
Check positive_cell. Print Assumptions positive_cell.
Check round_bounds. Print Assumptions round_bounds.
Check distribution. Print Assumptions distribution.
Check rounds_linear. Print Assumptions rounds_linear.
Check scale_invariant. Print Assumptions scale_invariant.
Check scaled_counts. Print Assumptions scaled_counts.
Check decisions_preserved. Print Assumptions decisions_preserved.
Check meeting_implies_region. Print Assumptions meeting_implies_region.
Check test_pair. Print Assumptions test_pair.
Check find_clash. Print Assumptions find_clash.
Check decide_goal. Print Assumptions decide_goal.
Check region_only. Print Assumptions region_only.
Check valid_pair. Print Assumptions valid_pair.
Check changed_mass. Print Assumptions changed_mass.
Check pair_all_depths. Print Assumptions pair_all_depths.
Check four_squares. Print Assumptions four_squares.
Check live_meaning. Print Assumptions live_meaning.
Check valid_four. Print Assumptions valid_four.
Check depth_changes_search. Print Assumptions depth_changes_search.
