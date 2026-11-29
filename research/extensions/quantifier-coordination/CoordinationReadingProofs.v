From Coq Require Import List Bool.
Require Import QuantifierCoordination QuantifierCoordinationProofs ParteeRooth CoordinationReading.

Section Derivations.
Context {U : Type}.
Variable E : list U.
Variable q : @G.quantifier U.
Hypothesis ext : G.ExtQ E q.

Lemma interpret_representative P X : represents E P X ->
  (interpret_np E q P <-> q X = true).
Proof.
  intros rep. split.
  - intros [Y [other accepted]]. assert (same : q Y = q X).
    { apply ext. intros x member. apply bool_observe.
      specialize (rep x member). specialize (other x member). tauto. }
    congruence.
  - intros accepted. exists X. auto.
Qed.

Lemma evaluate_low v w s :
  low_reading E q v w s <->
  q (G.inter (fun o => v o s) (fun o => w o s)) = true.
Proof.
  apply interpret_representative. intros x _. unfold G.inter.
  cbn. symmetry. apply andb_true_iff.
Qed.
Lemma evaluate_high v w s :
  high_reading E q v w s <->
  (q (fun o => v o s) && q (fun o => w o s)) = true.
Proof.
  change ((interpret_np E q (fun o => v o s = true) /\
           interpret_np E q (fun o => w o s = true)) <->
           (q (fun o => v o s) && q (fun o => w o s)) = true).
  rewrite andb_true_iff.
  pose proof (interpret_representative _ (fun o => v o s) (fun x _ => iff_refl _)) as left.
  pose proof (interpret_representative _ (fun o => w o s) (fun x _ => iff_refl _)) as right.
  tauto.
Qed.
End Derivations.

Theorem coordination_readings {U : Type} (E : list U) : readings_statement E.
Proof.
  intros q ext s. split.
  - intros dist v w. rewrite (evaluate_low E q ext), (evaluate_high E q ext), dist.
    reflexivity.
  - intros agree X Y. apply bool_observe.
    specialize (agree (fun o _ => X o) (fun o _ => Y o)).
    rewrite (evaluate_low E q ext), (evaluate_high E q ext) in agree. exact agree.
Qed.

Theorem classify_coordination_readings {U : Type} (E : list U)
  (dec : forall x y : U, {x = y} + {x <> y}) : semantic_classification_statement E.
Proof.
  intros q ext norm s. rewrite <- (coordination_readings E q ext s).
  exact (finite_classification E dec q ext norm).
Qed.

From Coq Require Import Arith Lia.

Lemma swap_below_cutoff a b n : a < n -> b < n -> swap Nat.eq_dec a b n = n.
Proof.
  intros ha hb. unfold swap. destruct (Nat.eq_dec n a), (Nat.eq_dec n b); lia.
Qed.

Lemma cofinite_omit a : cofinite (omit Nat.eq_dec a).
Proof.
  exists (S a). intros n ge. unfold omit. destruct (Nat.eq_dec n a); [lia|reflexivity].
Qed.

Theorem cofinite_separates : infinite_boundary_statement.
Proof.
  assert (empty_fails : ~ cofinite G.empty).
  { intros [k hk]. specialize (hk k (Nat.le_refl k)). discriminate. }
  split; [now exists 0 |]. split; [exact empty_fails |]. split.
  - intros X Y. split.
    + intros [k hk]. split; exists k; intros n ge; specialize (hk n ge);
        apply andb_true_iff in hk; tauto.
    + intros [[k hx] [j hy]]. exists (Nat.max k j). intros n ge.
      apply andb_true_iff. split; [apply hx|apply hy]; lia.
  - split.
    + intros a b X. split; intros [k hk]; exists (S (Nat.max k (Nat.max a b)));
        intros n ge; specialize (hk n ltac:(lia)).
      * rewrite swap_below_cutoff in hk by lia. exact hk.
      * rewrite swap_below_cutoff by lia. exact hk.
    + intros [B represents_all]. apply empty_fails, (proj2 (represents_all G.empty)).
      intros n bn. pose proof (proj1 (represents_all (omit Nat.eq_dec n))
                                      (cofinite_omit n) n bn) as contradiction.
      unfold omit in contradiction. destruct (Nat.eq_dec n n); congruence.
Qed.

(* Bounding the finitely many preimages below the original cutoff works
   for any bijection, even when infinitely many names move. *)
Fixpoint prefix_bound (f : nat -> nat) (k : nat) :=
  match k with 0 => 0 | S j => Nat.max (S (f j)) (prefix_bound f j) end.

Lemma below_prefix_bound f k : forall i, i < k -> f i < prefix_bound f k.
Proof.
  induction k as [|j ih]; intros i hi; [lia|].
  change (f i < Nat.max (S (f j)) (prefix_bound f j)).
  destruct (Nat.eq_dec i j) as [->|diff]; [lia|].
  specialize (ih i ltac:(lia)). lia.
Qed.

Lemma cofinite_pullback (f inv : nat -> nat) (left_inverse : forall n, inv (f n) = n) X :
  cofinite X -> cofinite (fun n => X (f n)).
Proof.
  intros [k after]. exists (prefix_bound inv k). intros n ge. apply after.
  destruct (lt_dec (f n) k) as [small|]; [|lia].
  pose proof (below_prefix_bound inv k (f n) small) as before.
  rewrite left_inverse in before. lia.
Qed.

Theorem all_bijections_preserve_cofinite : cofinite_renaming_statement.
Proof.
  intros f inv left right X. split.
  - intro pulled. destruct (cofinite_pullback inv f right _ pulled) as [k hk].
    exists k. intros n ge. specialize (hk n ge). now rewrite right in hk.
  - apply (cofinite_pullback f inv left X).
Qed.
