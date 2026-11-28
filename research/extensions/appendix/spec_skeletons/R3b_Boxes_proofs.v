(* R3b implementation round: proofs of X1-X8 of R3b_Boxes_spec.v.
   Claude, 15 November 2026.  Not integrated.  The statement file is
   unchanged; every theorem here is typed by a definition from it. *)

From Coq Require Import List QArith Qminmax Qabs Lqa.
Import ListNotations.
Require Import R3b_Boxes_spec.
Import R3b.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Supporting results                                                  *)
(* ------------------------------------------------------------------ *)

Lemma meet_cons (p q : Q * Q) (P Q : box) :
  meet (p :: P) (q :: Q) =
  (Qmax (fst p) (fst q), Qmin (snd p) (snd q)) :: meet P Q.
Proof. reflexivity. Qed.

Lemma vol_cons (p : Q * Q) (P : box) :
  vol (p :: P) = Qmax 0 (snd p - fst p) * vol P.
Proof. reflexivity. Qed.

Lemma vol_nonneg (P : box) : 0 <= vol P.
Proof.
  induction P as [|p P IH]; [discriminate|].
  rewrite vol_cons. apply Qmult_le_0_compat; [apply Q.le_max_l | exact IH].
Qed.

Lemma mul_le (a b c d : Q) :
  0 <= a -> a <= b -> 0 <= c -> c <= d -> a * c <= b * d.
Proof.
  intros Ha Hab Hc Hcd. apply Qle_trans with (b * c).
  - apply Qmult_le_compat_r; assumption.
  - rewrite (Qmult_comm b c), (Qmult_comm b d).
    apply Qmult_le_compat_r; [assumption | apply Qle_trans with a; assumption].
Qed.

Lemma half_between (a b : Q) : a < b -> a < (a + b) / 2 /\ (a + b) / 2 < b.
Proof.
  intros H. split.
  - apply Qlt_shift_div_l; [lra | lra].
  - apply Qlt_shift_div_r; [lra | lra].
Qed.

Lemma centre_in (P : box) : nonempty P -> inb (centre P) P.
Proof.
  induction 1 as [|b P Hb _ IH]; [constructor|].
  constructor; [exact (half_between _ _ Hb) | exact IH].
Qed.

Lemma every_sound (P Q : box) :
  every P Q -> forall x, inb x P -> inb x Q.
Proof.
  induction 1 as [|p q P Q [A B] _ IH]; intros x Hx.
  - exact Hx.
  - inversion Hx as [|xi ? x' ? [L U] Ht]; subst.
    constructor; [split; lra | apply IH; exact Ht].
Qed.

Lemma meet_every (P Q : box) : every P Q -> vol (meet P Q) == vol P.
Proof.
  induction 1 as [|p q P Q [A B] _ IH]; [reflexivity|].
  rewrite meet_cons, !vol_cons, IH. cbn [fst snd].
  rewrite (Q.max_l _ _ A), (Q.min_l _ _ B). reflexivity.
Qed.

(* The largest scaled distance from the centre. *)
Definition Mfun (P : box) (x : point) : Q :=
  fold_right Qmax 0
    (map (fun xb => Qabs (fst xb - (fst (snd xb) + snd (snd xb)) / 2) /
                    ((snd (snd xb) - fst (snd xb)) / 2))
         (combine x P)).

Lemma deg_eq (P : box) (x : point) : deg P x = 1 - Mfun P x.
Proof. reflexivity. Qed.

Lemma Mfun_cons (b : Q * Q) (P : box) (xi : Q) (x : point) :
  Mfun (b :: P) (xi :: x) =
  Qmax (Qabs (xi - (fst b + snd b) / 2) / ((snd b - fst b) / 2)) (Mfun P x).
Proof. reflexivity. Qed.

Lemma absdiv_lt (a d r : Q) : 0 < d -> (Qabs a / d < r <-> Qabs a < r * d).
Proof.
  intros Hd. split; intros H.
  - assert (E : Qabs a == Qabs a / d * d)
      by (field; intros Z; rewrite Z in Hd; exact (Qlt_irrefl 0 Hd)).
    rewrite E. apply Qmult_lt_compat_r; assumption.
  - apply Qlt_shift_div_r; assumption.
Qed.

Lemma half_width_pos (b : Q * Q) : fst b < snd b -> 0 < (snd b - fst b) / 2.
Proof. intros H. apply Qlt_shift_div_l; [lra | lra]. Qed.

(* The key fact for degrees: the scaled distance is below r exactly inside
   the box scaled by r. *)
Lemma M_lt (r : Q) : 0 < r -> forall (P : box) (x : point),
  nonempty P -> length x = length P ->
  (Mfun P x < r <-> inb x (scale P r)).
Proof.
  intros Hr P. induction P as [|b P IH]; intros x Hne Hlen.
  - destruct x; [|discriminate Hlen]. split; [constructor | intros _; exact Hr].
  - destruct x as [|xi x]; [discriminate Hlen|].
    inversion Hne as [|? ? Hb Hne']; subst.
    injection Hlen as Hlen.
    pose proof (half_width_pos b Hb) as Hd.
    rewrite Mfun_cons, Q.max_lub_lt_iff, (absdiv_lt _ _ r Hd),
      Qabs_Qlt_condition, (IH x Hne' Hlen).
    change (scale (b :: P) r)
      with (((fst b + snd b) / 2 - r * ((snd b - fst b) / 2),
             (fst b + snd b) / 2 + r * ((snd b - fst b) / 2)) :: scale P r).
    split.
    + intros [[L U] Ht]. constructor; [cbn [fst snd]; split; lra | exact Ht].
    + intros H. inversion H as [|? ? ? ? [L U] Ht]; subst.
      cbn [fst snd] in L, U. split; [split; lra | exact Ht].
Qed.

Lemma inb_scale_one (P : box) (x : point) : inb x (scale P 1) <-> inb x P.
Proof.
  revert x. induction P as [|b P IH]; intros x; [tauto|].
  change (scale (b :: P) 1)
    with (((fst b + snd b) / 2 - 1 * ((snd b - fst b) / 2),
           (fst b + snd b) / 2 + 1 * ((snd b - fst b) / 2)) :: scale P 1).
  assert (El : (fst b + snd b) / 2 - 1 * ((snd b - fst b) / 2) == fst b)
    by field.
  assert (Eu : (fst b + snd b) / 2 + 1 * ((snd b - fst b) / 2) == snd b)
    by field.
  split; intros H; inversion H as [|xi ? x' ? [L U] Ht]; subst;
    cbn [fst snd] in L, U; constructor.
  - cbn [fst snd]. split; lra.
  - apply IH. exact Ht.
  - cbn [fst snd]. split; lra.
  - apply IH. exact Ht.
Qed.

Lemma M_centre (P : box) : Mfun P (centre P) == 0.
Proof.
  induction P as [|b P IH]; [reflexivity|].
  change (centre (b :: P)) with ((fst b + snd b) / 2 :: centre P).
  rewrite Mfun_cons, IH.
  assert (E : (fst b + snd b) / 2 - (fst b + snd b) / 2 == 0) by ring.
  rewrite E. change (Qabs 0) with 0.
  assert (Z : 0 / ((snd b - fst b) / 2) == 0)
    by (unfold Qdiv; apply Qmult_0_l).
  rewrite Z. apply Q.max_id.
Qed.

(* ------------------------------------------------------------------ *)
(* The statements                                                      *)
(* ------------------------------------------------------------------ *)

Theorem X1 : X1_meet_is_intersection.
Proof.
  intros P. induction P as [|p P IH]; intros Q x Hlen.
  - destruct Q; [|discriminate Hlen]. simpl. tauto.
  - destruct Q as [|q Q]; [discriminate Hlen|]. injection Hlen as Hlen.
    rewrite meet_cons. split.
    + intros H. inversion H as [|xi ? x' ? [L U] Ht]; subst.
      cbn [fst snd] in L, U.
      apply Q.max_lub_lt_iff in L. apply Q.min_glb_lt_iff in U.
      apply (IH Q x' Hlen) in Ht. destruct Ht as [T1 T2].
      split; constructor; tauto.
    + intros [H1 H2].
      inversion H1 as [|xi ? x' ? [L1 U1] T1]; subst.
      inversion H2 as [|? ? ? ? [L2 U2] T2]; subst.
      constructor.
      * cbn [fst snd]. split;
          [apply Q.max_lub_lt_iff | apply Q.min_glb_lt_iff]; tauto.
      * apply (IH Q x' Hlen). tauto.
Qed.

Theorem X2 : X2_every_is_inclusion.
Proof.
  intros P. induction P as [|p P IH]; intros Q Hne; split.
  - intros H. assert (E : inb [] Q) by (apply H; constructor).
    inversion E. constructor.
  - apply every_sound.
  - intros H. inversion Hne as [|? ? Hp Hne']; subst.
    pose proof (half_between _ _ Hp) as [Ml Mu].
    assert (Ec : inb (centre (p :: P)) Q)
      by (apply H; apply centre_in; exact Hne).
    change (centre (p :: P)) with ((fst p + snd p) / 2 :: centre P) in Ec.
    inversion Ec as [|? q ? Q' [Cl Cu] _]; subst.
    constructor.
    + split.
      * apply Qnot_lt_le. intros Hlt.
        assert (Hin : inb ((fst p + fst q) / 2 :: centre P) (p :: P)).
        { constructor; [|apply centre_in; exact Hne'].
          pose proof (half_between _ _ Hlt) as [A B]. split; lra. }
        apply H in Hin. inversion Hin as [|? ? ? ? [A _] _]; subst.
        pose proof (half_between _ _ Hlt) as [_ B]. lra.
      * apply Qnot_lt_le. intros Hlt.
        assert (Hin : inb ((snd q + snd p) / 2 :: centre P) (p :: P)).
        { constructor; [|apply centre_in; exact Hne'].
          pose proof (half_between _ _ Hlt) as [A B]. split; lra. }
        apply H in Hin. inversion Hin as [|? ? ? ? [_ A] _]; subst.
        pose proof (half_between _ _ Hlt) as [B _]. lra.
    + apply (IH Q' Hne'). intros x' Hx'.
      assert (Hin : inb ((fst p + snd p) / 2 :: x') (p :: P))
        by (constructor; [split; assumption | exact Hx']).
      apply H in Hin. inversion Hin; subst. assumption.
  - apply every_sound.
Qed.

Theorem X3 : X3_every_transitive.
Proof.
  intros P Q R H. revert R.
  induction H as [|p q P Q [A B] _ IH]; intros R H2.
  - exact H2.
  - inversion H2 as [|? r ? R' [C D] H3]; subst.
    constructor; [split; lra | apply IH; exact H3].
Qed.

Theorem X4 : X4_inclusion_lowers_volume.
Proof.
  intros P Q H. induction H as [|p q P Q [A B] _ IH]; [apply Qle_refl|].
  rewrite !vol_cons. apply mul_le.
  - apply Q.le_max_l.
  - apply Q.max_le_compat_l. lra.
  - apply vol_nonneg.
  - exact IH.
Qed.

Theorem X5 : X5_every_implies_most.
Proof.
  intros theta P Q Ht H. unfold most. rewrite (meet_every P Q H).
  setoid_replace (vol P) with (1 * vol P) at 2 by ring.
  apply Qmult_le_compat_r; [exact Ht | apply vol_nonneg].
Qed.

Theorem X6 : X6_degree.
Proof.
  intros P Hne. split.
  - intros x Hlen. rewrite deg_eq, <- (inb_scale_one P x).
    rewrite <- (M_lt 1 (eq_refl : 0 < 1) P x Hne Hlen). split; lra.
  - rewrite deg_eq, M_centre. reflexivity.
Qed.

Theorem X7 : X7_comparative_is_box.
Proof.
  intros T k x Hne Hlen Hk.
  assert (Hr : 0 < 1 - deg T k) by lra.
  rewrite <- (M_lt (1 - deg T k) Hr T x Hne Hlen), (deg_eq T x).
  split; lra.
Qed.

Theorem X8 : X8_union_is_not_a_box.
Proof.
  exists [(0, 1)], [(2, 3)]. intros [B HB].
  assert (H1 : inb [1 # 2] B).
  { apply HB. left. constructor; [cbn [fst snd]; split; lra | constructor]. }
  assert (H2 : inb [5 # 2] B).
  { apply HB. right. constructor; [cbn [fst snd]; split; lra | constructor]. }
  inversion H1 as [|? b ? B' [L1 U1] T1]; subst. inversion T1; subst.
  inversion H2 as [|? ? ? ? [L2 U2] _]; subst.
  assert (H3 : inb [3 # 2] [b]) by (constructor; [split; lra | constructor]).
  apply HB in H3.
  destruct H3 as [H3|H3]; inversion H3 as [|? ? ? ? [A1 A2] _]; subst;
    cbn [fst snd] in A1, A2; lra.
Qed.

Print Assumptions X1.  Print Assumptions X2.  Print Assumptions X3.
Print Assumptions X4.  Print Assumptions X5.  Print Assumptions X6.
Print Assumptions X7.  Print Assumptions X8.
