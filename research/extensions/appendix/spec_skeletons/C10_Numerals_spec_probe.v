(* C10 probe: proofs of the easier statements of C10_Numerals_spec.v.
   Claude, 15 November 2026.  Not integrated.  The others (S9, S11, S12,
   S14 and the split model I3) are for the proof round. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
Require Import C10_Numerals_spec.
Import C10.

(* Supporting result: pairwise conditions transport along a map. *)
Lemma fop_map_mono {X Y : Type} (R : X -> X -> Prop) (R' : Y -> Y -> Prop) (f : X -> Y) :
  (forall x y, R x y -> R' (f x) (f y)) ->
  forall l, ForallOrdPairs R l -> ForallOrdPairs R' (map f l).
Proof.
  intros H l Hl; induction Hl as [|a t Ha Ht IH]; simpl; constructor; auto.
  apply Forall_map; eapply Forall_impl; [|exact Ha]; intros y Hy; exact (H _ _ Hy).
Qed.

Lemma fop_mono {X : Type} (R R' : X -> X -> Prop) :
  (forall x y, R x y -> R' x y) ->
  forall l, ForallOrdPairs R l -> ForallOrdPairs R' l.
Proof.
  intros H l Hl; rewrite <- (map_id l); apply (fop_map_mono R R' (fun x => x)); auto.
Qed.

Theorem S1 : S1_three_is_at_least_3.
Proof.
  intros A B c k P; split.
  - intros (x & y & z & Hxy & Hyz & Hxz & Px & Py & Pz).
    exists [x; y; z]; repeat split; [| repeat constructor; auto].
    repeat constructor; auto.
  - intros ([|x [|y [|z [|w l]]]] & Hn & Hd & Hp); simpl in Hn; try discriminate.
    unfold distinct in Hd.
    inversion Hd as [|? ? Hx Hd1]; subst.
    inversion Hd1 as [|? ? Hy _]; subst.
    inversion Hx as [|? ? Hxy Hx2]; subst; inversion Hx2 as [|? ? Hxz _]; subst.
    inversion Hy as [|? ? Hyz _]; subst.
    inversion Hp as [|? ? Px Hp1]; subst; inversion Hp1 as [|? ? Py Hp2]; subst;
      inversion Hp2 as [|? ? Pz _]; subst.
    exists x, y, z; tauto.
Qed.

Theorem S2 : S2_three_is_three0_on_restriction.
Proof. intros n A B c k P; split; intros H; exact H. Qed.

Theorem S3 : S3_sub_setoid_transfer.
Proof.
  intros n A B c kA kB P Hsub (l & Hn & Hd & Hp).
  exists (map c l); repeat split.
  - now rewrite length_map.
  - apply (fop_map_mono (fun x y => ~ kA x y) (fun x y => ~ kB x y) c); [|exact Hd].
    intros x y Hn' Hk; apply Hn'; apply Hsub; exact Hk.
  - apply Forall_map; exact Hp.
Qed.

Theorem S5 : S5_downward.
Proof.
  intros n A B c k P ([|x l] & Hn & Hd & Hp); simpl in Hn; [discriminate|].
  exists l; repeat split.
  - lia.
  - inversion Hd; assumption.
  - inversion Hp; assumption.
Qed.

Theorem S6 : S6_monotone.
Proof.
  intros n A' A B d c k P Q HPQ (l & Hn & Hd & Hp).
  exists (map d l); repeat split.
  - now rewrite length_map.
  - apply (fop_map_mono (fun x y => ~ k (c (d x)) (c (d y))) (fun x y => ~ k (c x) (c y)) d);
      [intros x y H; exact H | exact Hd].
  - apply Forall_map; eapply Forall_impl; [|exact Hp]; intros x Hx; exact (HPQ _ Hx).
Qed.

Theorem S7 : S7_dot_is_pre.
Proof.
  intros B1 B2 k1 k2 [r1 s1] [r2 s2]; split.
  - intros [a b]; left; apply r1.
  - intros [a b] [a' b'] [H|H]; [left; apply s1 | right; apply s2]; exact H.
Qed.

Theorem S8 : S8_dot_not_transitive.
Proof.
  exists bool, bool, (@eq bool), (@eq bool).
  assert (E : is_equiv (@eq bool)).
  { split; [split|]; [reflexivity | intros; symmetry; assumption |
                      intros; etransitivity; eassumption]. }
  split; [exact E|]; split; [exact E|].
  intros [_ T].
  destruct (T (true, true) (true, false) (false, false)) as [H|H];
    [left; reflexivity | right; reflexivity | discriminate H | discriminate H].
Qed.

Theorem S10 : S10_copredication_splits.
Proof.
  intros n A B1 B2 c k1 k2 P1 P2 (l & Hn & Hd & Hp); split; exists l; repeat split; auto.
  - apply (fop_mono (fun x y => ~ dot_kappa k1 k2 (c x) (c y))); [|exact Hd].
    intros x y H H1; apply H; left; exact H1.
  - eapply Forall_impl; [|exact Hp]; intros x [H _]; exact H.
  - apply (fop_mono (fun x y => ~ dot_kappa k1 k2 (c x) (c y))); [|exact Hd].
    intros x y H H1; apply H; right; exact H1.
  - eapply Forall_impl; [|exact Hp]; intros x [_ H]; exact H.
Qed.

Theorem S13 : S13_reflexivity_needed.
Proof.
  exists [tt; tt]; repeat split; repeat constructor; intros [].
Qed.

Lemma eq_is_equiv (X : Type) : is_equiv (@eq X).
Proof.
  split; [split|].
  - intros x; reflexivity.
  - intros x y H; symmetry; exact H.
  - intros x y z H1 H2; etransitivity; eassumption.
Qed.

Theorem S4 : S4_transfer_needs_inheritance.
Proof.
  exists bool, unit, (fun _ => tt), (@eq bool), (@eq unit), (fun _ => True).
  split; [apply eq_is_equiv|].
  split; [apply eq_is_equiv|].
  split; [intros x y _; reflexivity|].
  split.
  - exists [true; false]. split; [reflexivity|]. split.
    + constructor; [|constructor; [constructor|constructor]].
      constructor; [discriminate|constructor].
    + repeat constructor.
  - intros ([|x [|y l]] & Hn & Hd & _); simpl in Hn; try discriminate.
    inversion Hd as [|? ? Hx _]; subst; inversion Hx as [|? ? H _]; subst.
    apply H; destruct x, y; reflexivity.
Qed.

Theorem I1 : I1_two_copies_phy.
Proof.
  split.
  - exists [true; false]; repeat split; repeat constructor; discriminate.
  - intros ([|x [|y [|z l]]] & Hn & Hd & _); simpl in Hn; try discriminate.
    inversion Hd as [|? ? Hx Hd1]; subst; inversion Hd1 as [|? ? Hy _]; subst.
    inversion Hx as [|? ? Hxy Hx2]; subst; inversion Hx2 as [|? ? Hxz _]; subst.
    inversion Hy as [|? ? Hyz _]; subst.
    unfold phy_of in *; destruct x, y, z; tauto.
Qed.

Theorem I2 : I2_one_content_info.
Proof.
  split.
  - exists [true]; repeat split; repeat constructor.
  - intros ([|x [|y l]] & Hn & Hd & _); simpl in Hn; try discriminate.
    inversion Hd as [|? ? Hx _]; subst; inversion Hx as [|? ? H _]; subst.
    apply H; reflexivity.
Qed.

Print Assumptions S1.  Print Assumptions S2.  Print Assumptions S3.
Print Assumptions S4.  Print Assumptions S5.  Print Assumptions S6.
Print Assumptions S7.  Print Assumptions S8.  Print Assumptions S10.
Print Assumptions S13. Print Assumptions I1.  Print Assumptions I2.
