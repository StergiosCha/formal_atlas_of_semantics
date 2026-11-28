(* R3b, second part: Bayesian learning of boxes on a finite grid.
   Claude, 15 November 2026.  Not integrated.

   [BBCLM19] samples the bounds of each box from priors and conditions on
   the premises (abstract; sec. 2).  Here the prior is a finite list of
   candidate configurations with exact rational weights.  Observing the
   premises keeps the configurations where they hold; the probability of
   the conclusion is then a conditional expectation.  The paper's own
   priors (uniform centres, a beta distribution on inverse widths) are not
   represented.

   Unlike the other R3 files, the four G-statements here were not put
   through a separate statement checkpoint: the author said "go" on a
   description of them.  They are stated as definitions first and proved
   below, so the statements can still be reviewed on their own. *)

From Coq Require Import List Bool QArith Qminmax Arith Lqa.
Import ListNotations.
Require Import RSA.
Import QSum.
Require Import R3_Bayesian_spec R3_Bayesian_proofs.
Require Import R3b_Boxes_spec R3b_Boxes_proofs.
Import R3 R3b.
Open Scope Q_scope.

Module R3bGrid.

(* The expected value of f among the configurations satisfying H. *)
Definition cexp {W : Type} (prior : W -> Q) (ws : list W) (f : W -> Q)
  (H : W -> bool) : Q :=
  qsum (map (fun w => if H w then prior w * f w else 0) ws) / mass prior ws H.

(* Decidable forms of "every" and "most", so that they can be observed. *)
Definition everyb (P Q : box) : bool :=
  Nat.eqb (length P) (length Q) &&
  forallb (fun pq => Qle_bool (fst (snd pq)) (fst (fst pq)) &&
                     Qle_bool (snd (fst pq)) (snd (snd pq))) (combine P Q).
Definition mostb (theta : Q) (P Q : box) : bool :=
  Qle_bool (theta * vol P) (vol (meet P Q)).

(* The probability that an individual of P is in Q. *)
Definition pr (A B : box) : Q := vol (meet A B) / vol A.

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

(* G1.  If the quantity is 1 wherever the premises hold, its posterior
   expectation is 1. *)
Definition G1_certain : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (f : W -> Q) (H : W -> bool),
    nonneg prior ws -> 0 < mass prior ws H ->
    (forall w, In w ws -> H w = true -> f w == 1) ->
    cexp prior ws f H == 1.

(* G2.  A lower bound that holds wherever the premises hold is a lower
   bound on the posterior expectation. *)
Definition G2_lower_bound : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (f : W -> Q) (H : W -> bool)
         (lo : Q),
    nonneg prior ws -> 0 < mass prior ws H ->
    (forall w, In w ws -> H w = true -> lo <= f w) ->
    lo <= cexp prior ws f H.

(* G3.  Test suite T76, learned: under any prior over non-empty boxes,
   after observing "every V is M" and "every M is R", an individual of V is
   in R with probability exactly 1. *)
Definition G3_syllogism_learned : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (V M R : W -> box),
    nonneg prior ws -> (forall w, In w ws -> nonempty (V w)) ->
    let H := fun w => everyb (V w) (M w) && everyb (M w) (R w) in
    0 < mass prior ws H ->
    cexp prior ws (fun w => pr (V w) (R w)) H == 1.

(* G4.  After observing "most P are Q" with threshold theta, an individual
   of P is in Q with probability at least theta.  The box counterpart of
   B7 in R3. *)
Definition G4_most_learned : Prop :=
  forall (theta : Q) (W : Type) (prior : W -> Q) (ws : list W)
         (P Q : W -> box),
    nonneg prior ws -> (forall w, In w ws -> nonempty (P w)) ->
    let H := fun w => mostb theta (P w) (Q w) in
    0 < mass prior ws H ->
    theta <= cexp prior ws (fun w => pr (P w) (Q w)) H.

(* ------------------------------------------------------------------ *)
(* Proofs                                                              *)
(* ------------------------------------------------------------------ *)

Lemma everyb_spec (P Q : box) : everyb P Q = true <-> every P Q.
Proof.
  revert Q. induction P as [|p P IH]; intros [|q Q].
  - split; [constructor | reflexivity].
  - split; [discriminate | intros H; inversion H].
  - split; [discriminate | intros H; inversion H].
  - specialize (IH Q). unfold everyb in IH |- *.
    cbn [length combine forallb fst snd Nat.eqb].
    rewrite andb_true_iff in IH.
    rewrite !andb_true_iff, !Qle_bool_iff. split.
    + intros (E & (A & B) & Fa).
      constructor; [split; assumption | apply IH; split; assumption].
    + intros H. inversion H as [|? ? ? ? [A B] H']; subst.
      apply IH in H'. destruct H' as [E Fa]. repeat split; assumption.
Qed.

Lemma vol_pos (P : box) : nonempty P -> 0 < vol P.
Proof.
  induction 1 as [|b P Hb _ IH]; [reflexivity|].
  rewrite vol_cons. apply Qmult_lt_0_compat; [|exact IH].
  apply Q.max_lt_iff. right. lra.
Qed.

Theorem G1 : G1_certain.
Proof.
  intros W prior ws f H Hn Hpos Hf. unfold cexp.
  assert (E : qsum (map (fun w => if H w then prior w * f w else 0) ws) ==
              mass prior ws H).
  { unfold mass. apply qsum_map_ext_in. intros w Hw.
    destruct (H w) eqn:Hh; [|reflexivity]. rewrite (Hf w Hw Hh). ring. }
  rewrite E. unfold Qdiv. apply Qmult_inv_r. apply ne_of_lt. exact Hpos.
Qed.

Theorem G2 : G2_lower_bound.
Proof.
  intros W prior ws f H lo Hn Hpos Hf. unfold cexp.
  apply Qle_shift_div_l; [exact Hpos|].
  unfold mass. rewrite <- qsum_scale. apply qsum_le_in. intros w Hw.
  destruct (H w) eqn:Hh.
  - rewrite (Qmult_comm (prior w) (f w)).
    apply Qmult_le_compat_r; [apply Hf; assumption | apply Hn; exact Hw].
  - assert (Z : lo * 0 == 0) by ring. rewrite Z. apply Qle_refl.
Qed.

Theorem G3 : G3_syllogism_learned.
Proof.
  intros W prior ws V M R Hn Hne H Hpos. apply G1; [exact Hn | exact Hpos|].
  intros w Hw Hh. subst H. cbv beta in Hh.
  apply andb_true_iff in Hh. destruct Hh as [E1 E2].
  apply everyb_spec in E1. apply everyb_spec in E2.
  pose proof (X3 _ _ _ E1 E2) as E.
  unfold pr. rewrite (meet_every _ _ E). unfold Qdiv.
  apply Qmult_inv_r. apply ne_of_lt. apply vol_pos. apply Hne. exact Hw.
Qed.

Theorem G4 : G4_most_learned.
Proof.
  intros theta W prior ws P Q Hn Hne H Hpos.
  apply G2; [exact Hn | exact Hpos|].
  intros w Hw Hh. subst H. cbv beta in Hh. unfold mostb in Hh.
  apply Qle_bool_iff in Hh. unfold pr.
  apply Qle_shift_div_l; [apply vol_pos; apply Hne; exact Hw | exact Hh].
Qed.

(* ------------------------------------------------------------------ *)
(* Worked grid                                                         *)
(* ------------------------------------------------------------------ *)

(* One dimension.  The candidate boxes are the ten intervals with end
   points in {0, 1/4, 1/2, 3/4, 1}.  A configuration is a pair (P, Q) of
   them; the hundred configurations have equal prior weight. *)
Definition pts : list Q := [0; 1 # 4; 1 # 2; 3 # 4; 1].
Definition ivs : list (Q * Q) :=
  filter (fun b => negb (Qle_bool (snd b) (fst b))) (list_prod pts pts).
Definition boxes1 : list box := map (fun b => [b]) ivs.
Definition cfgs : list (box * box) := list_prod boxes1 boxes1.
Definition unif (_ : box * box) : Q := 1 # 100.
Definition always (_ : box * box) : bool := true.
Definition obs_every (w : box * box) : bool := everyb (fst w) (snd w).
Definition obs_most (w : box * box) : bool := mostb (7 # 10) (fst w) (snd w).

Example E_grid_size : length boxes1 = 10%nat /\ length cfgs = 100%nat.
Proof. split; reflexivity. Qed.

(* Before any observation: an arbitrary individual satisfies an arbitrary
   predicate with probability 1/2, and a P is a Q with probability 31/60. *)
Example E_prior :
  cexp unif cfgs (fun w => vol (fst w)) always == 1 # 2 /\
  cexp unif cfgs (fun w => pr (fst w) (snd w)) always == 31 # 60.
Proof. split; vm_compute; reflexivity. Qed.

(* The premises themselves: "every P is Q" has prior probability 7/20,
   "most P are Q" (threshold 7/10) has 37/100. *)
Example E_premise_mass :
  mass unif cfgs obs_every == 7 # 20 /\ mass unif cfgs obs_most == 37 # 100.
Proof. split; vm_compute; reflexivity. Qed.

(* After observing "most P are Q": 73/74.  After "every P is Q": 1. *)
Example E_posterior :
  cexp unif cfgs (fun w => pr (fst w) (snd w)) obs_most == 73 # 74 /\
  cexp unif cfgs (fun w => pr (fst w) (snd w)) obs_every == 1.
Proof. split; vm_compute; reflexivity. Qed.

(* [BBCLM19] sec. 3: a predicate contained in another has a lower chance
   of holding of an arbitrary individual than an arbitrary predicate has.
   Here: 2/5 against the prior 1/2; the containing predicate rises to
   7/10. *)
Example E_contained_is_less_likely :
  cexp unif cfgs (fun w => vol (fst w)) obs_every == 2 # 5 /\
  cexp unif cfgs (fun w => vol (snd w)) obs_every == 7 # 10.
Proof. split; vm_compute; reflexivity. Qed.

End R3bGrid.

Import R3bGrid.
Print Assumptions G1.  Print Assumptions G2.
Print Assumptions G3.  Print Assumptions G4.
Print Assumptions E_grid_size.  Print Assumptions E_prior.
Print Assumptions E_premise_mass.  Print Assumptions E_posterior.
Print Assumptions E_contained_is_less_likely.
