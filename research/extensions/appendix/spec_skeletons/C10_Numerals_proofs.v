(* C10 proof round: the five items that C10_Numerals_spec_probe.v left
   stated only (S9, S11, S12, S14 and instance I3).
   Claude, 15 November 2026.  Not integrated.  The statement file is
   unchanged; every theorem here is typed by a definition from it. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Require Import C10_Numerals_spec C10_Numerals_spec_probe.
Import C10.

(* ------------------------------------------------------------------ *)
(* Supporting results                                                  *)
(* ------------------------------------------------------------------ *)

Lemma fop_and {X : Type} (R R' : X -> X -> Prop) (l : list X) :
  ForallOrdPairs R l -> ForallOrdPairs R' l ->
  ForallOrdPairs (fun x y => R x y /\ R' x y) l.
Proof.
  intros H; induction H as [|a t Ha Ht IH]; intros H'; [constructor|].
  inversion H' as [|? ? Ha' Ht']; subst.
  constructor; [apply Forall_and; assumption | apply IH; exact Ht'].
Qed.

Lemma fop_map_inv {X Y : Type} (R' : Y -> Y -> Prop) (f : X -> Y) (l : list X) :
  ForallOrdPairs R' (map f l) -> ForallOrdPairs (fun x y => R' (f x) (f y)) l.
Proof.
  induction l as [|a t IH]; simpl; intros H; [constructor|].
  inversion H as [|? ? Ha Ht]; subst.
  constructor; [exact (proj1 (Forall_map f (R' (f a)) t) Ha) | apply IH; exact Ht].
Qed.

Lemma sig_lift {A : Type} (Q : A -> Prop) (l : list A) :
  Forall Q l -> exists l' : list {x : A | Q x}, map (@proj1_sig A Q) l' = l.
Proof.
  induction 1 as [|a t Ha Ht [l' E]].
  - exists []; reflexivity.
  - exists (exist _ a Ha :: l'); simpl; rewrite E; reflexivity.
Qed.

Lemma at_least_le (m n : nat) {A B : Type} (c : A -> B) (k : B -> B -> Prop)
  (P : B -> Prop) : m <= n -> at_least n c k P -> at_least m c k P.
Proof.
  induction 1 as [|n' Hle IH]; [auto|].
  intros H; apply IH; exact (S5 n' A B c k P H).
Qed.

(* Pigeonhole up to a symmetric transitive relation: pairwise unrelated
   objects, each related to a member of D, are at most as many as D. *)
Lemma pigeon {B : Type} (K : B -> B -> Prop) :
  (forall x y, K x y -> K y x) -> (forall x y z, K x y -> K y z -> K x z) ->
  forall l D : list B,
    ForallOrdPairs (fun x y => ~ K x y) l ->
    (forall x, In x l -> exists r, In r D /\ K x r) ->
    length l <= length D.
Proof.
  intros sym trans l; induction l as [|x t IH]; intros D Hd Hr; simpl; [lia|].
  inversion Hd as [|? ? Hx Ht]; subst.
  destruct (Hr x (or_introl eq_refl)) as (r & HrD & Hxr).
  destruct (in_split r D HrD) as (D1 & D2 & ->).
  assert (Hlen : length t <= length (D1 ++ D2)).
  { apply IH; [exact Ht|]. intros y Hy.
    destruct (Hr y (or_intror Hy)) as (r' & Hr' & Hyr').
    apply in_app_or in Hr'. destruct Hr' as [H|[H|H]].
    - exists r'; split; [apply in_or_app; left; exact H | exact Hyr'].
    - subst r'. exfalso. rewrite Forall_forall in Hx. apply (Hx y Hy).
      eapply trans; [exact Hxr | apply sym; exact Hyr'].
    - exists r'; split; [apply in_or_app; right; exact H | exact Hyr']. }
  rewrite length_app in *. simpl. lia.
Qed.

(* Three facts about dedup_by. *)
Lemma dedup_in {B : Type} (kb : B -> B -> bool) (l : list B) (x : B) :
  In x (dedup_by kb l) -> In x l.
Proof.
  induction l as [|a t IH]; simpl; [tauto|].
  destruct (existsb (kb a) t); simpl; intros H.
  - right; auto.
  - destruct H; [left; assumption | right; auto].
Qed.

Lemma dedup_distinct {B : Type} (kb : B -> B -> bool) (l : list B) :
  ForallOrdPairs (fun x y => kb x y <> true) (dedup_by kb l).
Proof.
  induction l as [|a t IH]; simpl; [constructor|].
  destruct (existsb (kb a) t) eqn:E; [exact IH|].
  constructor; [|exact IH].
  apply Forall_forall. intros y Hy Hk. apply dedup_in in Hy.
  assert (existsb (kb a) t = true)
    by (apply existsb_exists; exists y; split; assumption).
  congruence.
Qed.

Lemma dedup_rep {B : Type} (kb : B -> B -> bool) :
  (forall x, kb x x = true) ->
  (forall x y z, kb x y = true -> kb y z = true -> kb x z = true) ->
  forall (l : list B) (x : B),
    In x l -> exists r, In r (dedup_by kb l) /\ kb x r = true.
Proof.
  intros refl trans l; induction l as [|a t IH]; simpl; [tauto|].
  intros x [->|H].
  - destruct (existsb (kb x) t) eqn:E.
    + apply existsb_exists in E. destruct E as (y & Hy & Hxy).
      destruct (IH y Hy) as (r & Hr & Hyr).
      exists r; split; [exact Hr | eapply trans; eassumption].
    + exists x; split; [left; reflexivity | apply refl].
  - destruct (IH x H) as (r & Hr & Hxr).
    destruct (existsb (kb a) t).
    + exists r; split; assumption.
    + exists r; split; [right; exact Hr | exact Hxr].
Qed.

(* ------------------------------------------------------------------ *)
(* The statements                                                      *)
(* ------------------------------------------------------------------ *)

Theorem S9 : S9_dot_double_distinctness.
Proof.
  intros n A B1 B2 c k1 k2 P; split.
  - intros (l & Hn & Hd & Hp). exists l.
    split; [exact Hn|]. split; [|split; [|exact Hp]].
    + apply (fop_mono (fun x y => ~ dot_kappa k1 k2 (c x) (c y))); [|exact Hd].
      intros x y H H1; apply H; left; exact H1.
    + apply (fop_mono (fun x y => ~ dot_kappa k1 k2 (c x) (c y))); [|exact Hd].
      intros x y H H1; apply H; right; exact H1.
  - intros (l & Hn & H1 & H2 & Hp). exists l.
    split; [exact Hn|]. split; [|exact Hp].
    apply (fop_mono (fun x y => ~ k1 (fst (c x)) (fst (c y)) /\
                                ~ k2 (snd (c x)) (snd (c y)))).
    + intros x y [Ha Hb] [H|H]; [apply Ha | apply Hb]; exact H.
    + apply fop_and; [exact H1 | exact H2].
Qed.

Theorem S12 : S12_sigma_absorbs_adjective.
Proof.
  intros n A B Q c k P; split.
  - intros (l & Hn & Hd & Hp). exists (map (@proj1_sig A Q) l).
    split; [rewrite length_map; exact Hn|]. split.
    + apply (fop_map_mono
               (fun s t : {x : A | Q x} => ~ k (c (proj1_sig s)) (c (proj1_sig t)))
               (fun x y => ~ k (c x) (c y)) (@proj1_sig A Q));
        [intros x y H; exact H | exact Hd].
    + apply Forall_map. apply Forall_forall. intros s Hs.
      split; [exact (proj2_sig s)|].
      rewrite Forall_forall in Hp. exact (Hp s Hs).
  - intros (l & Hn & Hd & Hp).
    assert (HQ : Forall Q l)
      by (eapply Forall_impl; [|exact Hp]; intros x [H _]; exact H).
    destruct (sig_lift Q l HQ) as [l' E]. exists l'.
    split; [rewrite <- Hn, <- E, length_map; reflexivity|]. split.
    + apply (fop_map_inv (fun x y => ~ k (c x) (c y)) (@proj1_sig A Q)).
      rewrite E. exact Hd.
    + rewrite <- E in Hp.
      pose proof (proj1 (Forall_map (@proj1_sig A Q) (fun x => Q x /\ P (c x)) l') Hp) as Hp'.
      eapply Forall_impl; [|exact Hp']. intros s [_ H]; exact H.
Qed.

(* The split model: no three of the five books are distinct both as copies
   and as contents. *)
Lemma split_no_three (p q r : nat * nat) :
  In p split_books -> In q split_books -> In r split_books ->
  ~ (fst p = fst q \/ snd p = snd q) ->
  ~ (fst q = fst r \/ snd q = snd r) ->
  ~ (fst p = fst r \/ snd p = snd r) -> False.
Proof.
  unfold split_books; simpl; intros Hp Hq Hr H1 H2 H3.
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
    try contradiction; subst; simpl in *;
    solve [apply H1; auto | apply H2; auto | apply H3; auto].
Qed.

Lemma in_sb (p : nat * nat) (H : In p split_books) : SB.
Proof. exact (exist _ p H). Defined.

Theorem I3 : I3_split_model.
Proof.
  assert (h10 : In (1, 0) split_books) by (simpl; auto 10).
  assert (h20 : In (2, 0) split_books) by (simpl; auto 10).
  assert (h30 : In (3, 0) split_books) by (simpl; auto 10).
  assert (h11 : In (1, 1) split_books) by (simpl; auto 10).
  assert (h12 : In (1, 2) split_books) by (simpl; auto 10).
  split; [|split].
  - exists [in_sb _ h10; in_sb _ h20; in_sb _ h30].
    split; [reflexivity|]. split; [|repeat constructor].
    repeat constructor; simpl; discriminate.
  - exists [in_sb _ h10; in_sb _ h11; in_sb _ h12].
    split; [reflexivity|]. split; [|repeat constructor].
    repeat constructor; simpl; discriminate.
  - intros ([|x [|y [|z [|w l]]]] & Hn & Hd & _); simpl in Hn; try discriminate.
    inversion Hd as [|? ? Hx Hd1]; subst.
    inversion Hd1 as [|? ? Hy _]; subst.
    inversion Hx as [|? ? Hxy Hx2]; subst; inversion Hx2 as [|? ? Hxz _]; subst.
    inversion Hy as [|? ? Hyz _]; subst.
    exact (split_no_three (sb x) (sb y) (sb z)
             (proj2_sig x) (proj2_sig y) (proj2_sig z) Hxy Hyz Hxz).
Qed.

Theorem S11 : S11_split_does_not_join.
Proof.
  exists SB, nat, nat, sb, (@eq nat), (@eq nat), (fun _ => True), (fun _ => True).
  destruct I3 as (H1 & H2 & H3).
  split; [apply eq_is_equiv|]. split; [apply eq_is_equiv|].
  split; [exact H1|]. split; [exact H2 | exact H3].
Qed.

Theorem S14 : S14_counting_form.
Proof.
  intros n B all kb pb Hall [[refl sym] trans]. split.
  - intros (l & Hn & Hd & Hp). rewrite <- Hn.
    apply (pigeon (fun x y => kb x y = true) sym trans); [exact Hd|].
    intros x Hx. apply (dedup_rep kb refl trans).
    apply filter_In. split; [apply Hall|].
    rewrite Forall_forall in Hp. exact (Hp x Hx).
  - intros Hle.
    apply (at_least_le n (length (dedup_by kb (filter pb all)))); [exact Hle|].
    exists (dedup_by kb (filter pb all)). split; [reflexivity|]. split.
    + apply dedup_distinct.
    + apply Forall_forall. intros x Hx.
      apply dedup_in in Hx. apply filter_In in Hx. exact (proj2 Hx).
Qed.

(* A use of S14: the two-copies model, decided by counting. *)
Example copies_counted_phy :
  at_least 2 (fun x : bool => x) (fun x y => Bool.eqb x y = true) (fun _ => true = true).
Proof.
  apply (proj2 (S14 2 bool [true; false] Bool.eqb (fun _ => true)
                  (fun x => ltac:(destruct x; simpl; auto))
                  ltac:(split; [split|];
                        [intros []; reflexivity
                        |intros [] []; simpl; auto
                        |intros [] [] []; simpl; auto]))).
  simpl; lia.
Qed.

Print Assumptions S9.   Print Assumptions S11.  Print Assumptions S12.
Print Assumptions S14.  Print Assumptions I3.   Print Assumptions copies_counted_phy.
