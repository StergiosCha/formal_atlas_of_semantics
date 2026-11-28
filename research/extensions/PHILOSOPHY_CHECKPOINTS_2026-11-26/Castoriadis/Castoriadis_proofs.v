(* Scratch proofs for the interpretations specified in Castoriadis.v. *)
From Coq Require Import List Bool Arith Lia.
Require Import Castoriadis.
Import ListNotations.

Module StageProofs.
Import Stages.
(* Bound the column numbers of all pieces in a finite list. Other objects
   need no decidable equality, in particular no equality test on regions. *)
Definition bound o := match o with piece _ k => S k | _ => 0 end.
Fixpoint ceiling (seen : list Object) : nat :=
  match seen with [] => 0 | h :: t => Nat.max (bound h) (ceiling t) end.
Lemma piece_below_ceiling : forall seen i n, In (piece i n) seen -> n < ceiling seen.
Proof.
  induction seen as [|h t IH]; simpl; intros i n H; [contradiction |].
  destruct H as [E | H].
  - subst h. pose proof (Nat.le_max_l (S n) (ceiling t)). cbn [bound] in *. lia.
  - specialize (IH i n H). pose proof (Nat.le_max_r (bound h) (ceiling t)). lia.
Qed.

Theorem indefinitely_many : Conditions.M1 language.
Proof.
  intros [r | i n |] H seen known; try contradiction.
  exists (piece (stage r) (ceiling seen)). split; [exact I |].
  split; [reflexivity |]. intro hin.
  pose proof (piece_below_ceiling _ _ _ hin). lia.
Qed.

Theorem other_region : Conditions.M2 language.
Proof.
  intros [r | i n |] H; try contradiction.
  exists (open_region (advance r all_columns)).
  split; [exact I |]. split; [reflexivity |]. intro E. injection E as E.
  apply (f_equal stage) in E. simpl in E. lia.
Qed.

Theorem no_magma_partition : Conditions.M3 language.
Proof.
  intros m hm [blocks [[a [b [Ha [Hb different]]]] [valid [covers disjoint]]]].
  assert (anchor_in : forall o, blocks o -> has o anchor).
  { intros o Ho. destruct (valid o Ho) as [magmatic _].
    destruct o; try contradiction. exact I. }
  apply different. exact (disjoint a b anchor Ha Hb (anchor_in a Ha) (anchor_in b Hb)).
Qed.

Theorem residual_magma : Conditions.M4 language.
Proof. intros [r | i n |] H c permitted; [exact I | contradiction | contradiction]. Qed.

Theorem classification : Conditions.M5 language.
Proof.
  intros [r | i n |] nonmag.
  - exfalso. exact (nonmag I).
  - left. exact I.
  - right. reflexivity.
Qed.

Theorem five_at_once : stages_satisfy_five_statement.
Proof.
  exact (conj indefinitely_many (conj other_region
    (conj no_magma_partition (conj residual_magma classification)))).
Qed.

Theorem remainder_is_exact : residue_exact_statement.
Proof.
  intros r c [|i n]; simpl; [tauto |].
  destruct (Nat.ltb_spec i (S (stage r))) as [before | beyond].
  - reflexivity.
  - assert (B : (i <? stage r) = false) by (apply Nat.ltb_ge; lia).
    rewrite B. split.
    + intros _. split; [exact I | intros [E _]; lia].
    + intros _. exact I.
Qed.

(* A full row has infinitely many pairwise distinct singleton pieces.
   The points of the following row persist while their marking becomes new. *)
Theorem full_row_changes_what_can_be_marked : forall r n,
  ~ ext (advance r all_columns) (cell (stage r) n) /\
  ext r (cell (S (stage r)) n) /\
  mark (piece (S (stage r)) n) (open_region (advance r all_columns)) /\
  ~ mark (piece (S (stage r)) n) (open_region r).
Proof.
  intros r n. split.
  - intro H. apply (proj1 (remainder_is_exact r all_columns _)) in H.
    destruct H as [_ H]. apply H. split; [reflexivity | exact I].
  - simpl. destruct (Nat.ltb_spec (S (stage r)) (stage r)); [lia |].
    split; [exact I |]. split; [reflexivity | lia].
Qed.
End StageProofs.

Theorem all_marks_contradiction : forall (X Scope : Type)
    (mark : Scope -> (X -> Prop) -> Prop) whole local domain,
  Exhaustion.failed_total_union_statement mark whole local domain.
Proof.
  intros X Scope mark whole local domain [e [here [x ex]]] localized inherited.
  destruct (localized e here x ex) as [_ outside].
  apply outside. exists e. split; [apply inherited; exact here | exact ex].
Qed.

Theorem family_associations : Family.one_sector_statement.
Proof.
  intros X S step family sector reaches respects x.
  pose proof (reaches x) as H. clear reaches.
  induction H as [|y z before IH edge]; [reflexivity |].
  exact (eq_trans IH (respects _ _ edge)).
Qed.

Module TransferProofs.
Import Observations.
Theorem tests_factor : same_visible_all_tests_statement.
Proof. intros Y test t u E; rewrite E; reflexivity. Qed.
Theorem indexed_composition : indexed_closure_statement.
Proof. intros I A Y observe combine t u E. rewrite E. reflexivity. Qed.
Theorem missing_decoder : no_decoder_statement.
Proof.
  intros [f decoder]. pose proof (decoder ordinary) as A.
  pose proof (decoder ritual) as B.
  change (f (true,7) = false) in A. change (f (true,7) = true) in B. congruence.
Qed.
Theorem enriched_recovers : forall t, snd (enriched t) = discharges t.
Proof. reflexivity. Qed.
Theorem binary_terms_commute : term_preservation_statement.
Proof.
  intros X A B op viewop q hom env t. induction t as [x | l IHl r IHr].
  - reflexivity.
  - simpl. rewrite hom, IHl, IHr. reflexivity.
Qed.
Theorem leaking_has_no_visible_product :
  ~ exists op, forall x y, visible (leaking x y) = op (visible x) (visible y).
Proof.
  intros [op commutes].
  pose proof (commutes ordinary ordinary) as A.
  pose proof (commutes ritual ritual) as B.
  change ((true,14) = op (true,7) (true,7)) in A.
  change ((true,15) = op (true,7) (true,7)) in B. congruence.
Qed.
End TransferProofs.

Module StageAlgebraProofs.
Import Stages StageAlgebra Observations.
Theorem observation_is_a_mark : row_observation_statement.
Proof.
  intros r [|j m] n.
  - split; [discriminate | intros [i [_ E]]; discriminate].
  - simpl. destruct (Nat.eqb_spec j (stage r)) as [E | E].
    + subst j. split.
      * intros H. injection H as H. subst m. exists (stage r). split; reflexivity.
      * intros [i [A B]]. injection B as _ H. subst m. reflexivity.
    + split; [discriminate |]. intros [i [A B]]. injection B as B _. congruence.
Qed.
Theorem visible_product_commutes : row_product_statement.
Proof.
  intros d [|i a] [|j b]; simpl; try reflexivity.
  - destruct (i =? d); reflexivity.
  - destruct (Nat.eqb_spec i j) as [E | E].
    + subst j. simpl. destruct (i =? d); reflexivity.
    + simpl. destruct (Nat.eqb_spec i d), (Nat.eqb_spec j d); try reflexivity; congruence.
Qed.
Theorem marked_terms_invariant : stage_term_statement.
Proof.
  intros X d e f same t.
  rewrite (TransferProofs.binary_terms_commute X _ _ _ _ (read_row d)
            (visible_product_commutes d) e t).
  rewrite (TransferProofs.binary_terms_commute X _ _ _ _ (read_row d)
            (visible_product_commutes d) f t).
  induction t as [x | l IHl r IHr]; simpl.
  - apply same.
  - now rewrite IHl, IHr.
Qed.
Theorem following_stage_separates : one_stage_later_statement.
Proof.
  intros r n. split.
  - change (None = (if S (stage r) =? stage r then Some n else None)).
    destruct (Nat.eqb_spec (S (stage r)) (stage r)); [lia | reflexivity].
  - intros c. change (None <> (if S (stage r) =? S (stage r) then Some n else None)).
    rewrite Nat.eqb_refl. discriminate.
Qed.
Lemma trajectory_index : forall d, stage (trajectory d) = d.
Proof. induction d; simpl; congruence. Qed.
Theorem all_stages_jointly_faithful : all_rows_separate_statement.
Proof.
  intros p q E. unfold profile in E.
  assert (H : forall d, read_row d p = read_row d q).
  { intros d. specialize (E d). now rewrite trajectory_index in E. }
  destruct p as [|i a], q as [|j b]; try reflexivity.
  - specialize (H j). simpl in H. rewrite Nat.eqb_refl in H. discriminate.
  - specialize (H i). simpl in H. rewrite Nat.eqb_refl in H. discriminate.
  - specialize (H i). simpl in H. rewrite Nat.eqb_refl in H.
    destruct (Nat.eqb_spec j i); [subst j | discriminate].
    injection H as H. now subst b.
Qed.
Theorem all_stages_preserve_product : profile_product_statement.
Proof. intros p q d. apply visible_product_commutes. Qed.
End StageAlgebraProofs.
