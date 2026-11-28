(* ========================================================================== *)
(*  C1_Donkey_Sums_proofs.v                                                   *)
(*  PROOF ROUND for target C1, 14 November 2026, after the author approved    *)
(*  the statement checkpoint.  NOT part of the repository.  NOT yet reviewed. *)
(* ========================================================================== *)
(*
   CONTENT
     Proofs of the ten statements that revision 3 of
     C1_Donkey_Sums_spec.v left only stated, and their application to the
     three models of its Part 7.  The statement file is not changed.

     Part A  general counting lemmas (ours)
     Part B  boolean readings against their specifications
     Part C  owner-side bridges: D6, D7, and the truncated form
     Part D  pair-side results: D4, D5, I2
     Part E  D8, and Sundholm's alternative S3
     Part F  fidelity to the appendices: Most and cardinality
     Part G  the readings of every boolean model, and the three models

   STATUS (amendments A1 and A2 of COMMON_GUIDELINES.md)
     Every theorem below is PROVED IN SCRATCH.  Its premises are the
     explicit hypotheses of its statement.  [Print Assumptions] at the end
     reports any further dependency.  No Axiom, Parameter, Admitted or
     admit is used, and no section hypothesis.
*)

Require Import List Arith Lia Bool Eqdep_dec.
Import ListNotations.
Require Coq.Vectors.Fin.
Require mtt_ranta.Ranta mtt_ranta.Ranta_GQ.
Require Import C1_Donkey_Sums_spec C1_Donkey_Sums_spec_probe.

(* ========================================================================== *)
(*  Part A - General counting lemmas                                          *)
(* ========================================================================== *)

(* Two duplicate-free lists matched by an injective map have equal length. *)
Lemma image_length :
  forall (A B : Type) (f : A -> B) (lA : list A) (lB : list B),
    (forall a a', f a = f a' -> a = a') ->
    NoDup lA -> NoDup lB ->
    (forall b, In b lB <-> exists a, In a lA /\ f a = b) ->
    length lA = length lB.
Proof.
  intros A B f lA lB Hf HA HB Him.
  assert (E : length (map f lA) = length lA) by apply len_map.
  apply Nat.le_antisymm.
  - rewrite <- E. apply NoDup_incl_length.
    + apply NoDup_map_inj; assumption.
    + intros b Hb. apply in_map_iff in Hb. destruct Hb as [a [Hab Ha]].
      apply Him. exists a. split; assumption.
  - rewrite <- E. apply NoDup_incl_length; [exact HB|].
    intros b Hb. apply Him in Hb. destruct Hb as [a [Ha Hab]].
    apply in_map_iff. exists a. split; assumption.
Qed.

Lemma preimage_list :
  forall (A B : Type) (f : A -> B) (lA : list A) (w' : list B),
    (forall b, In b w' -> exists a, In a lA /\ f a = b) ->
    exists w : list A, map f w = w' /\ incl w lA.
Proof.
  intros A B f lA w'; induction w' as [|b w' IH]; intros H.
  - exists []. split; [reflexivity | intros x []].
  - destruct (H b (or_introl eq_refl)) as [a [Ha Hab]].
    destruct (IH (fun b' Hb' => H b' (or_intror Hb'))) as [w [Hw Hincl]].
    exists (a :: w). split.
    + cbn. rewrite Hab, Hw. reflexivity.
    + intros x [Hx|Hx]; [subst x; exact Ha | apply Hincl; exact Hx].
Qed.

(* "Most" is transported along such a matching. *)
Lemma most_p_map :
  forall (A B : Type) (f : A -> B) (lA : list A) (lB : list B)
         (P : A -> Prop) (R : B -> Prop),
    (forall a a', f a = f a' -> a = a') ->
    NoDup lA -> NoDup lB ->
    (forall b, In b lB <-> exists a, In a lA /\ f a = b) ->
    (forall a, In a lA -> (P a <-> R (f a))) ->
    (most_p lA P <-> most_p lB R).
Proof.
  intros A B f lA lB P R Hf HA HB Him HPR.
  assert (Hlen : length lA = length lB)
    by (apply (image_length A B f); assumption).
  split.
  - intros [w [Hnd [Hincl [Hsz Hall]]]].
    exists (map f w). split; [apply NoDup_map_inj; assumption|].
    split.
    + intros b Hb. apply in_map_iff in Hb. destruct Hb as [a [Hab Ha]].
      apply Him. exists a. split; [apply Hincl; exact Ha | exact Hab].
    + split.
      * rewrite (len_map A B f w). lia.
      * intros b Hb. apply in_map_iff in Hb. destruct Hb as [a [Hab Ha]].
        subst b. apply HPR; [apply Hincl; exact Ha | apply Hall; exact Ha].
  - intros [w' [Hnd [Hincl [Hsz Hall]]]].
    destruct (preimage_list A B f lA w') as [w [Hw Hwin]].
    { intros b Hb. apply Him. apply Hincl. exact Hb. }
    assert (Elen : length w = length w')
      by (rewrite <- Hw; symmetry; apply len_map).
    exists w. split.
    + apply (NoDup_map_inv f). rewrite Hw. exact Hnd.
    + split; [exact Hwin|]. split.
      * lia.
      * intros a Ha. apply HPR; [apply Hwin; exact Ha|].
        apply Hall. rewrite <- Hw. apply in_map. exact Ha.
Qed.

(* A pigeonhole for relations: no function is needed, only existence. *)
Lemma rel_inj_length :
  forall (C A : Type) (R : C -> A -> Prop) (l1 : list C) (l2 : list A),
    NoDup l1 ->
    (forall c, In c l1 -> exists a, In a l2 /\ R c a) ->
    (forall c c' a, R c a -> R c' a -> c = c') ->
    length l1 <= length l2.
Proof.
  intros C A R l1; induction l1 as [|c l1 IH]; intros l2 Hnd Htot Hinj.
  - cbn. lia.
  - apply NoDup_cons_iff in Hnd. destruct Hnd as [Hnin Hnd'].
    destruct (Htot c (or_introl eq_refl)) as [a [Ha Hca]].
    destruct (in_split a l2 Ha) as [l2a [l2b El2]]. subst l2.
    assert (IH' : length l1 <= length (l2a ++ l2b)).
    { apply IH; [exact Hnd' | | exact Hinj].
      intros c' Hc'. destruct (Htot c' (or_intror Hc')) as [a' [Ha' Hc'a']].
      exists a'. split; [|exact Hc'a'].
      apply in_app_or in Ha'. apply in_or_app.
      destruct Ha' as [Ha'|[Ha'|Ha']].
      - left; exact Ha'.
      - subst a'. exfalso. apply Hnin.
        rewrite (Hinj c c' a Hca Hc'a'). exact Hc'.
      - right; exact Ha'. }
    rewrite length_app in IH'. rewrite length_app. cbn. lia.
Qed.

Lemma rel_bij_length :
  forall (C A : Type) (R : C -> A -> Prop) (l1 : list C) (l2 : list A),
    NoDup l1 -> NoDup l2 ->
    (forall c, In c l1 -> exists a, In a l2 /\ R c a) ->
    (forall a, In a l2 -> exists c, In c l1 /\ R c a) ->
    (forall c c' a, R c a -> R c' a -> c = c') ->
    (forall c a a', R c a -> R c a' -> a = a') ->
    length l1 = length l2.
Proof.
  intros C A R l1 l2 H1 H2 Ht1 Ht2 Hi Hf. apply Nat.le_antisymm.
  - apply (rel_inj_length C A R); assumption.
  - apply (rel_inj_length A C (fun a c => R c a)); [exact H2 | exact Ht2 |].
    intros a a' c Ha Ha'. exact (Hf c a a' Ha Ha').
Qed.

Lemma NoDup_list_prod :
  forall (A B : Type) (l : list A) (l' : list B),
    NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  intros A B l l' Hl Hl'; induction Hl as [|a l Hnin Hnd IH]; cbn;
    [constructor|].
  apply NoDup_app.
  - apply NoDup_map_inj; [|exact Hl']. intros y y' E. injection E. auto.
  - exact IH.
  - intros [x y] Hin Hin'. apply in_map_iff in Hin.
    destruct Hin as [y0 [E _]]. injection E as E1 E2. subst.
    apply in_prod_iff in Hin'. destruct Hin' as [Hx _]. exact (Hnin Hx).
Qed.

(* ========================================================================== *)
(*  Part B - The boolean readings against their specifications                *)
(* ========================================================================== *)

Lemma implb_true :
  forall a b : bool, implb a b = true <-> (a = true -> b = true).
Proof.
  intros a b; destruct a, b; cbn; split; intro H.
  - intros _; reflexivity.
  - reflexivity.
  - discriminate H.
  - exact (H eq_refl).
  - intro K; discriminate K.
  - reflexivity.
  - intro K; exact K.
  - reflexivity.
Qed.

Lemma ownerb_spec :
  forall (F D : Type) (own : F -> D -> Prop) (ownb : F -> D -> bool),
    reflects own ownb -> forall lD : list D, listing lD ->
    forall x, ownerb_of ownb lD x = true <-> owner own x.
Proof.
  intros F D own ownb Hown lD HlD x; unfold ownerb_of, owner; split.
  - intros H; apply existsb_exists in H; destruct H as [y [_ Hy]].
    exists y; apply Hown; exact Hy.
  - intros [y Hy]; apply existsb_exists; exists y; split;
      [apply (proj2 HlD) | apply Hown; exact Hy].
Qed.

Lemma strongb_spec :
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool),
    reflects own ownb -> reflects beat beatb ->
    forall lD : list D, listing lD ->
    forall x, strongb_of ownb beatb lD x = true <->
              (forall y, own x y -> beat x y).
Proof.
  intros F D own beat ownb beatb Hown Hbeat lD HlD x; unfold strongb_of; split.
  - intros H y Ho.
    pose proof (proj1 (forallb_forall _ _) H y (proj2 HlD y)) as Hy.
    apply Hbeat. apply (proj1 (implb_true _ _) Hy). apply Hown; exact Ho.
  - intros H. apply forallb_forall. intros y _. apply implb_true.
    intros Ho. apply Hbeat. apply H. apply Hown; exact Ho.
Qed.

Lemma weakb_spec :
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool),
    reflects own ownb -> reflects beat beatb ->
    forall lD : list D, listing lD ->
    forall x, weakb_of ownb beatb lD x = true <->
              (exists y, own x y /\ beat x y).
Proof.
  intros F D own beat ownb beatb Hown Hbeat lD HlD x; unfold weakb_of; split.
  - intros H. apply existsb_exists in H. destruct H as [y [_ Hy]].
    apply andb_true_iff in Hy. destruct Hy as [Ho Hb].
    exists y; split; [apply Hown; exact Ho | apply Hbeat; exact Hb].
  - intros [y [Ho Hb]]. apply existsb_exists. exists y; split;
      [apply (proj2 HlD)|].
    apply andb_true_iff; split; [apply Hown; exact Ho | apply Hbeat; exact Hb].
Qed.

(* ========================================================================== *)
(*  Part C - Owner-side bridges                                               *)
(* ========================================================================== *)

Lemma owners_image :
  forall (F D : Type) (own : F -> D -> Prop) (ownb : F -> D -> bool)
         (Q : F -> Prop) (lF : list F) (lD : list D) (lW : list (FW Q)),
    reflects own ownb -> weak_owner_spec own Q ->
    listing lF -> listing lD -> listing lW ->
    forall b, In b (owners_of ownb lF lD) <->
              exists a, In a lW /\ proj1_sig a = b.
Proof.
  intros F D own ownb Q lF lD lW Hown HQ HlF HlD HlW b; unfold owners_of; split.
  - intros Hb. apply filter_In in Hb. destruct Hb as [_ Hb].
    apply (ownerb_spec F D own ownb Hown lD HlD) in Hb. apply HQ in Hb.
    exists (exist Q b Hb). split; [apply (proj2 HlW) | reflexivity].
  - intros [[x q] [_ E]]. cbn in E. subst b.
    apply filter_In. split; [apply (proj2 HlF)|].
    apply (ownerb_spec F D own ownb Hown lD HlD). apply HQ. exact q.
Qed.

(* D6. *)
Theorem strong_counting_form : strong_counting_form_statement.
Proof.
  intros F D own beat ownb beatb Q Hown Hbeat HQ HU lF lD lW HlF HlD HlW.
  assert (HndB : NoDup (owners_of ownb lF lD))
    by (unfold owners_of; apply NoDup_filter_l; exact (proj1 HlF)).
  assert (Hmap : most_p lW (strong_scope own beat Q) <->
                 most_p (owners_of ownb lF lD)
                        (fun x => strongb_of ownb beatb lD x = true)).
  { apply (most_p_map (FW Q) F (@proj1_sig F Q)).
    - apply proj1_sig_inj. exact HU.
    - exact (proj1 HlW).
    - exact HndB.
    - apply (owners_image F D own ownb Q lF lD lW); assumption.
    - intros [x q] _. unfold strong_scope. cbn. split.
      + intros H. apply (strongb_spec F D own beat ownb beatb Hown Hbeat lD HlD x).
        intros y Ho. exact (H (exist _ y Ho)).
      + intros H [y Ho]. cbn.
        exact (proj1 (strongb_spec F D own beat ownb beatb Hown Hbeat lD HlD x)
                 H y Ho). }
  pose proof (most_p_counting F (owners_of ownb lF lD)
                (strongb_of ownb beatb lD) HndB) as Hc.
  unfold most_strong, strong_reading_c. split; intro H.
  - apply Hc. apply Hmap. exact H.
  - apply Hmap. apply Hc. exact H.
Qed.

(* D7. *)
Theorem weak_counting_form : weak_counting_form_statement.
Proof.
  intros F D own beat ownb beatb Q Hown Hbeat HQ HU lF lD lW HlF HlD HlW.
  assert (HndB : NoDup (owners_of ownb lF lD))
    by (unfold owners_of; apply NoDup_filter_l; exact (proj1 HlF)).
  assert (Hmap : most_p lW (weak_scope own beat Q) <->
                 most_p (owners_of ownb lF lD)
                        (fun x => weakb_of ownb beatb lD x = true)).
  { apply (most_p_map (FW Q) F (@proj1_sig F Q)).
    - apply proj1_sig_inj. exact HU.
    - exact (proj1 HlW).
    - exact HndB.
    - apply (owners_image F D own ownb Q lF lD lW); assumption.
    - intros [x q] _. unfold weak_scope. cbn. split.
      + intros [[y Ho] Hb]. cbn in Hb.
        apply (weakb_spec F D own beat ownb beatb Hown Hbeat lD HlD x).
        exists y. split; assumption.
      + intros H.
        apply (weakb_spec F D own beat ownb beatb Hown Hbeat lD HlD x) in H.
        destruct H as [y [Ho Hb]]. exists (exist _ y Ho). exact Hb. }
  pose proof (most_p_counting F (owners_of ownb lF lD)
                (weakb_of ownb beatb lD) HndB) as Hc.
  unfold most_weak, weak_reading_c. split; intro H.
  - apply Hc. apply Hmap. exact H.
  - apply Hmap. apply Hc. exact H.
Qed.

(* [L21] (24) against the strong counting form. *)
Theorem truncated_strong_counting_form :
  truncated_strong_counting_form_statement.
Proof.
  intros F D own beat ownb beatb TrO trO Hown Hbeat HU Hrec
         lF lD lT HlF HlD HlT.
  assert (HndB : NoDup (owners_of ownb lF lD))
    by (unfold owners_of; apply NoDup_filter_l; exact (proj1 HlF)).
  assert (Hinj : forall a b : {x : F & TrO x}, projT1 a = projT1 b -> a = b).
  { intros [x u] [y v] H; cbn in H; subst y.
    rewrite (HU x u v); reflexivity. }
  assert (Hmap :
    most_p lT (fun z => forall y' : owned own (projT1 z),
                           beat (projT1 z) (proj1_sig y')) <->
    most_p (owners_of ownb lF lD)
           (fun x => strongb_of ownb beatb lD x = true)).
  { apply (most_p_map {x : F & TrO x} F (@projT1 F TrO)).
    - exact Hinj.
    - exact (proj1 HlT).
    - exact HndB.
    - intros b; unfold owners_of; split.
      + intros Hb. apply filter_In in Hb. destruct Hb as [_ Hb].
        apply (ownerb_spec F D own ownb Hown lD HlD) in Hb.
        destruct Hb as [y o].
        exists (existT TrO b (trO b (exist _ y o))).
        split; [apply (proj2 HlT) | reflexivity].
      + intros [[x t] [_ E]]. cbn in E. subst b.
        apply filter_In. split; [apply (proj2 HlF)|].
        apply (Hrec x (ownerb_of ownb lD x = true)).
        * intros b1 b2. apply UIP_dec. apply bool_dec.
        * intros [y o]. apply (ownerb_spec F D own ownb Hown lD HlD).
          exists y. exact o.
        * exact t.
    - intros [x t] _. cbn. split.
      + intros H. apply (strongb_spec F D own beat ownb beatb Hown Hbeat lD HlD x).
        intros y Ho. exact (H (exist _ y Ho)).
      + intros H [y Ho]. cbn.
        exact (proj1 (strongb_spec F D own beat ownb beatb Hown Hbeat lD HlD x)
                 H y Ho). }
  pose proof (most_p_counting F (owners_of ownb lF lD)
                (strongb_of ownb beatb lD) HndB) as Hc.
  unfold strong_reading_c. split; intro H.
  - apply Hc. apply Hmap. exact H.
  - apply Hmap. apply Hc. exact H.
Qed.

(* ========================================================================== *)
(*  Part D - Pair-side results                                                *)
(* ========================================================================== *)

Lemma FSig_key_inj :
  forall (F D : Type) (own : F -> D -> Prop), own_proofs_unique own ->
  forall z z' : FSig F D own,
    (Ranta.he F D own z, Ranta.it F D own z) =
    (Ranta.he F D own z', Ranta.it F D own z') -> z = z'.
Proof.
  intros F D own HU [x [y o]] [x' [y' o']] E.
  unfold Ranta.he, Ranta.it in E. cbn in E.
  injection E as E1 E2. subst x' y'. rewrite (HU x y o o'). reflexivity.
Qed.

Lemma pairs_image :
  forall (F D : Type) (own : F -> D -> Prop) (ownb : F -> D -> bool)
         (lF : list F) (lD : list D) (lS : list (FSig F D own)),
    reflects own ownb -> listing lF -> listing lD -> listing lS ->
    forall b, In b (pairs_of ownb lF lD) <->
              exists z, In z lS /\
                        (Ranta.he F D own z, Ranta.it F D own z) = b.
Proof.
  intros F D own ownb lF lD lS Hown HlF HlD HlS [x y]; unfold pairs_of; split.
  - intros Hb. apply filter_In in Hb. destruct Hb as [_ Hb]. cbn in Hb.
    apply Hown in Hb.
    exists (existT (fun x => {y : D & own x y}) x
              (existT (fun y => own x y) y Hb)).
    split; [apply (proj2 HlS) | reflexivity].
  - intros [[x' [y' o]] [_ E]]. unfold Ranta.he, Ranta.it in E. cbn in E.
    injection E as E1 E2. subst x' y'.
    apply filter_In. split.
    + apply in_prod_iff. split; [apply (proj2 HlF) | apply (proj2 HlD)].
    + cbn. apply Hown. exact o.
Qed.

(* D4. *)
Theorem strong_collection_counts_pairs :
  strong_collection_counts_pairs_statement.
Proof.
  intros F D own ownb Hown HU lF lD lS HlF HlD HlS.
  apply (image_length (FSig F D own) (F * D)
           (fun z => (Ranta.he F D own z, Ranta.it F D own z))).
  - apply FSig_key_inj; exact HU.
  - exact (proj1 HlS).
  - apply NoDup_filter_l.
    apply NoDup_list_prod; [exact (proj1 HlF) | exact (proj1 HlD)].
  - apply (pairs_image F D own ownb lF lD lS); assumption.
Qed.

(* D5. *)
Theorem pair_counting_form : pair_counting_form_statement.
Proof.
  intros F D own beat ownb beatb Hown Hbeat HU lF lD lS HlF HlD HlS.
  assert (HndB : NoDup (pairs_of ownb lF lD)).
  { unfold pairs_of. apply NoDup_filter_l.
    apply NoDup_list_prod; [exact (proj1 HlF) | exact (proj1 HlD)]. }
  assert (Hmap : most_p lS (pair_scope own beat) <->
                 most_p (pairs_of ownb lF lD)
                        (fun p => beatb (fst p) (snd p) = true)).
  { apply (most_p_map (FSig F D own) (F * D)
             (fun z => (Ranta.he F D own z, Ranta.it F D own z))).
    - apply FSig_key_inj. exact HU.
    - exact (proj1 HlS).
    - exact HndB.
    - apply (pairs_image F D own ownb lF lD lS); assumption.
    - intros z _. unfold pair_scope. cbn. split; intro H; apply Hbeat; exact H. }
  pose proof (most_p_counting (F * D)%type (pairs_of ownb lF lD)
                (fun p => beatb (fst p) (snd p)) HndB) as Hc.
  unfold most_pair, pair_reading_c. split; intro H.
  - apply Hc. apply Hmap. exact H.
  - apply Hmap. apply Hc. exact H.
Qed.

(* I2. *)
Theorem FSig_list_listing : FSig_list_listing_statement.
Proof.
  intros F D rb lF lD HlF HlD. unfold FSig_list.
  assert (HL : listing (sig_filter (fun p : F * D => rb (fst p) (snd p))
                          (list_prod lF lD))).
  { apply sig_filter_listing. split.
    - apply NoDup_list_prod; [exact (proj1 HlF) | exact (proj1 HlD)].
    - intros [x y]. apply in_prod_iff.
      split; [apply (proj2 HlF) | apply (proj2 HlD)]. }
  split.
  - apply NoDup_map_inj; [|exact (proj1 HL)].
    intros z z' E.
    apply (proj1_sig_inj (F * D) (fun p => rb (fst p) (snd p) = true)).
    + apply (bool_proofs_unique (F * D) (fun p => rb (fst p) (snd p))).
    + destruct z as [[x y] e], z' as [[x' y'] e'].
      assert (E1 := f_equal (Ranta.he F D (holds rb)) E).
      assert (E2 := f_equal (Ranta.it F D (holds rb)) E).
      unfold Ranta.he, Ranta.it, to_FSig in E1, E2. cbn in E1, E2.
      cbn. rewrite E1, E2. reflexivity.
  - intros [x [y o]].
    apply in_map_iff.
    exists (exist (fun p : F * D => rb (fst p) (snd p) = true) (x, y) o).
    split; [reflexivity | apply (proj2 HL)].
Qed.

(* ========================================================================== *)
(*  Part E - Functional ownership, and Sundholm's alternative                 *)
(* ========================================================================== *)

(* D8. *)
Theorem functional_readings_agree : functional_readings_agree_statement.
Proof.
  intros F D own beat Q HQ HUQ HU Hfun lS lW HlS HlW.
  assert (Hinj : forall z z' : FSig F D own,
             forward own Q HQ z = forward own Q HQ z' -> z = z').
  { intros [x [y o]] [x' [y' o']] E.
    assert (E1 := f_equal (@proj1_sig F Q) E).
    unfold forward, Ranta.he in E1. cbn in E1. subst x'.
    assert (E2 : y = y') by exact (Hfun x y y' o o'). subst y'.
    rewrite (HU x y o o'). reflexivity. }
  assert (Him : forall b, In b lW <->
                          exists z, In z lS /\ forward own Q HQ z = b).
  { intros b; split.
    - intros _. destruct b as [x q]. destruct (proj1 (HQ x) q) as [y o].
      exists (existT (fun x => {y : D & own x y}) x
                (existT (fun y => own x y) y o)).
      split; [apply (proj2 HlS)|].
      apply (proj1_sig_inj F Q HUQ). reflexivity.
    - intros _. apply (proj2 HlW). }
  assert (Hpt : forall z, In z lS ->
             (pair_scope own beat z <->
              strong_scope own beat Q (forward own Q HQ z))).
  { intros [x [y o]] _.
    unfold pair_scope, strong_scope, forward, Ranta.he, Ranta.it. cbn. split.
    - intros H [y' o']. cbn. rewrite <- (Hfun x y y' o o'). exact H.
    - intros H. exact (H (exist _ y o)). }
  split; [|split].
  - apply (image_length (FSig F D own) (FW Q) (forward own Q HQ));
      [exact Hinj | exact (proj1 HlS) | exact (proj1 HlW) | exact Him].
  - unfold most_pair, most_strong.
    apply (most_p_map (FSig F D own) (FW Q) (forward own Q HQ));
      [exact Hinj | exact (proj1 HlS) | exact (proj1 HlW) | exact Him
      | exact Hpt].
  - split.
    + apply (strong_implies_weak F D own beat Q HQ lW).
    + unfold most_weak, most_strong. apply most_p_mono.
      intros [x q] [[y o] Hb] [y' o']. cbn in *.
      rewrite <- (Hfun x y y' o o'). exact Hb.
Qed.

(* S3.  Our reading of Sundholm's (27), completed. *)
Theorem owner_count_by_A_injection : owner_count_by_A_injection_statement.
Proof.
  intros A B C f Hinj Hresp Honto lA lC inhb HlA HlC Hinh.
  apply (rel_bij_length C A
           (fun c x => exists z : {x : A & B x}, f z = c /\ projT1 z = x)).
  - exact (proj1 HlC).
  - apply NoDup_filter_l. exact (proj1 HlA).
  - intros c _. destruct (Honto c) as [z Hz]. exists (projT1 z). split.
    + apply filter_In. split; [apply (proj2 HlA)|].
      apply Hinh. constructor. exact (projT2 z).
    + exists z. split; [exact Hz | reflexivity].
  - intros x Hx. apply filter_In in Hx. destruct Hx as [_ Hx].
    apply Hinh in Hx. destruct Hx as [b].
    exists (f (existT B x b)). split; [apply (proj2 HlC)|].
    exists (existT B x b). split; reflexivity.
  - intros c c' x [z [Hz Hx]] [z' [Hz' Hx']]. subst c c'.
    apply Hresp. rewrite Hx, Hx'. reflexivity.
  - intros c x x' [z [Hz Hx]] [z' [Hz' Hx']]. subst x x'.
    apply Hinj. rewrite Hz, Hz'. reflexivity.
Qed.

(* ========================================================================== *)
(*  Part F - Fidelity to the appendices of [L21]                              *)
(* ========================================================================== *)

Fixpoint fin_list (k : nat) : list (Fin.t k) :=
  match k with
  | 0 => []
  | S k' => Fin.F1 :: map Fin.FS (fin_list k')
  end.

Lemma fin_list_length : forall k, length (fin_list k) = k.
Proof.
  induction k as [|k IH]; cbn; [reflexivity|].
  rewrite (len_map _ _ Fin.FS (fin_list k)), IH. reflexivity.
Qed.

Lemma fin_list_complete : forall k (i : Fin.t k), In i (fin_list k).
Proof.
  intros k i; induction i as [n|n i IH]; cbn;
    [left; reflexivity | right; apply in_map; exact IH].
Qed.

Lemma fin_list_NoDup : forall k, NoDup (fin_list k).
Proof.
  induction k as [|k IH]; cbn; constructor.
  - intros H. apply in_map_iff in H. destruct H as [x [E _]]. discriminate E.
  - apply NoDup_map_inj; [|exact IH]. intros a b E. apply Fin.FS_inj. exact E.
Qed.

Lemma two_k_gt : forall n k, k >= n / 2 + 1 -> 2 * k > n.
Proof.
  intros n k H. pose proof (Nat.mul_succ_div_gt n 2 (Nat.neq_succ_0 1)) as G.
  remember (n / 2) as q eqn:Eq. clear Eq. lia.
Qed.

Lemma k_ge : forall n k, 2 * k > n -> k >= n / 2 + 1.
Proof.
  intros n k H.
  assert (G : n / 2 < k) by (apply Nat.Div0.div_lt_upper_bound; lia).
  remember (n / 2) as q eqn:Eq. clear Eq. lia.
Qed.

Theorem most_fin_iff_most_p : most_fin_iff_most_p_statement.
Proof.
  intros A dom P [Hnd Hall]; split.
  - intros [k [Hk [f [Hf HP]]]].
    exists (map f (fin_list k)). split.
    + apply NoDup_map_inj; [exact Hf | apply fin_list_NoDup].
    + split; [intros a _; apply Hall|]. split.
      * rewrite (len_map _ _ f (fin_list k)), fin_list_length.
        apply two_k_gt. exact Hk.
      * intros a Ha. apply in_map_iff in Ha. destruct Ha as [i [E _]].
        subst a. apply HP.
  - intros [w [Hw [Hincl [Hsz HP]]]].
    destruct w as [|a0 w'].
    + cbn in Hsz. lia.
    + remember (a0 :: w') as w eqn:Ew.
      exists (length w). split; [apply k_ge; exact Hsz|].
      exists (fun i : Fin.t (length w) => nth (proj1_sig (Fin.to_nat i)) w a0).
      split.
      * intros i j E. apply Fin.to_nat_inj.
        apply (proj1 (NoDup_nth w a0) Hw);
          [exact (proj2_sig (Fin.to_nat i)) | exact (proj2_sig (Fin.to_nat j))
          | exact E].
      * intros i. apply HP. apply nth_In. exact (proj2_sig (Fin.to_nat i)).
Qed.

Fixpoint index_of {A : Type} (dec : forall a b : A, {a = b} + {a <> b})
  (a : A) (l : list A) : nat :=
  match l with
  | [] => 0
  | b :: l' => if dec a b then 0 else S (index_of dec a l')
  end.

Lemma index_of_lt :
  forall (A : Type) (dec : forall a b : A, {a = b} + {a <> b}) (a : A)
         (l : list A), In a l -> index_of dec a l < length l.
Proof.
  intros A dec a l; induction l as [|b l IH]; intros H; [destruct H|].
  cbn. destruct (dec a b) as [E|N]; [lia|].
  destruct H as [H|H]; [exfalso; apply N; symmetry; exact H|].
  specialize (IH H). lia.
Qed.

Lemma index_of_nth :
  forall (A : Type) (dec : forall a b : A, {a = b} + {a <> b}) (a : A)
         (l : list A) (d : A), In a l -> nth (index_of dec a l) l d = a.
Proof.
  intros A dec a l d; induction l as [|b l IH]; intros H; [destruct H|].
  cbn. destruct (dec a b) as [E|N]; [symmetry; exact E|].
  destruct H as [H|H]; [exfalso; apply N; symmetry; exact H|].
  exact (IH H).
Qed.

Lemma index_of_nth_inv :
  forall (A : Type) (dec : forall a b : A, {a = b} + {a <> b})
         (l : list A) (d : A) (i : nat),
    NoDup l -> i < length l -> index_of dec (nth i l d) l = i.
Proof.
  intros A dec l d; induction l as [|b l IH]; intros i Hnd Hi;
    [cbn in Hi; lia|].
  apply NoDup_cons_iff in Hnd. destruct Hnd as [Hnin Hnd].
  destruct i as [|i]; cbn.
  - destruct (dec b b) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
  - cbn in Hi. destruct (dec (nth i l d) b) as [E|N].
    + exfalso. apply Hnin. rewrite <- E. apply nth_In. lia.
    + rewrite (IH i Hnd); [reflexivity | lia].
Qed.

Theorem card_iff_fin : card_iff_fin_statement.
Proof.
  intros A n; split.
  - intros [f [g [Hgf Hfg]]]. exists (map f (fin_list n)). split; [split|].
    + apply NoDup_map_inj; [|apply fin_list_NoDup].
      intros i j E. rewrite <- (Hgf i), <- (Hgf j), E. reflexivity.
    + intros a. rewrite <- (Hfg a). apply in_map. apply fin_list_complete.
    + rewrite (len_map _ _ f (fin_list n)). apply fin_list_length.
  - intros Hdec [l [[Hnd Hall] Hlen]]. subst n.
    destruct l as [|a0 l'].
    + exists (fun i : Fin.t 0 => Fin.case0 (fun _ => A) i).
      exists (fun a : A => match Hall a with end).
      split; [intros i; exact (Fin.case0 _ i) | intros a; destruct (Hall a)].
    + remember (a0 :: l') as l eqn:El.
      exists (fun i : Fin.t (length l) => nth (proj1_sig (Fin.to_nat i)) l a0).
      exists (fun a : A => Fin.of_nat_lt (index_of_lt A Hdec a l (Hall a))).
      split.
      * intros i. apply Fin.to_nat_inj. rewrite Fin.to_nat_of_nat. cbn.
        apply index_of_nth_inv; [exact Hnd | exact (proj2_sig (Fin.to_nat i))].
      * intros a. rewrite Fin.to_nat_of_nat. cbn.
        apply index_of_nth. apply Hall.
Qed.

(* ========================================================================== *)
(*  Part G - The readings of every boolean model, and the three models        *)
(* ========================================================================== *)

(* Every boolean model on listed carriers meets the premises of the
   bridges.  This generalizes [below_model_instance] of the probe. *)
Lemma bool_model_premises :
  forall (F D : Type) (ob : F -> D -> bool) (lF : list F) (lD : list D),
    listing lF -> listing lD ->
    reflects (holds ob) ob /\ own_proofs_unique (holds ob) /\
    weak_owner_spec (holds ob) (ownerP ob lD) /\
    proofs_unique (ownerP ob lD) /\
    listing (sig_filter (ownerb_of ob lD) lF).
Proof.
  intros F D ob lF lD HlF HlD.
  split; [intros x y; split; intro H; exact H|].
  split; [intros x y p q; unfold holds in *; apply UIP_dec; apply bool_dec|].
  split.
  - intros x; unfold ownerP, ownerb_of, owner, holds; split.
    + intros H; apply existsb_exists in H; destruct H as [y [_ Hy]].
      exists y; exact Hy.
    + intros [y Hy]; apply existsb_exists; exists y; split;
        [apply (proj2 HlD) | exact Hy].
  - split.
    + intros x p q; unfold ownerP in *; apply UIP_dec; apply bool_dec.
    + apply sig_filter_listing; exact HlF.
Qed.

(* COROLLARY (new in the proof round).  On every boolean model with listed
   carriers, Luo's three formulas, read on types, are decided by counting. *)
Theorem bool_model_readings :
  forall (F D : Type) (ob bb : F -> D -> bool) (lF : list F) (lD : list D),
    listing lF -> listing lD ->
    (most_pair (holds ob) (holds bb) (FSig_list ob lF lD) <->
     pair_reading_c ob bb lF lD) /\
    (most_strong (holds ob) (holds bb) (ownerP ob lD)
       (sig_filter (ownerb_of ob lD) lF) <->
     strong_reading_c ob bb lF lD) /\
    (most_weak (holds ob) (holds bb) (ownerP ob lD)
       (sig_filter (ownerb_of ob lD) lF) <->
     weak_reading_c ob bb lF lD).
Proof.
  intros F D ob bb lF lD HlF HlD.
  destruct (bool_model_premises F D ob lF lD HlF HlD)
    as [Hro [HUo [HQ [HUQ HlW]]]].
  assert (Hrb : reflects (holds bb) bb)
    by (intros x y; split; intro H; exact H).
  split; [|split].
  - apply (pair_counting_form F D (holds ob) (holds bb) ob bb Hro Hrb HUo
             lF lD (FSig_list ob lF lD) HlF HlD).
    apply FSig_list_listing; assumption.
  - exact (strong_counting_form F D (holds ob) (holds bb) ob bb (ownerP ob lD)
             Hro Hrb HQ HUQ lF lD _ HlF HlD HlW).
  - exact (weak_counting_form F D (holds ob) (holds bb) ob bb (ownerP ob lD)
             Hro Hrb HQ HUQ lF lD _ HlF HlD HlW).
Qed.

(* COROLLARY.  On every such model the triples number as many as the
   computed pairs, and the owners' collection as many as the computed
   owners.  Stated with the same list expressions as the Examples of the
   statement file, so that no large term has to be converted. *)
Lemma bool_model_counts :
  forall (F D : Type) (ob : F -> D -> bool) (lF : list F) (lD : list D),
    listing lF -> listing lD ->
    length (FSig_list ob lF lD) = length (pairs_of ob lF lD) /\
    length (sig_filter (ownerb_of ob lD) lF) = length (owners_of ob lF lD).
Proof.
  intros F D ob lF lD HlF HlD.
  destruct (bool_model_premises F D ob lF lD HlF HlD)
    as [Hro [HUo [HQ [HUQ HlW]]]].
  split.
  - exact (strong_collection_counts_pairs F D (holds ob) ob Hro HUo lF lD
             (FSig_list ob lF lD) HlF HlD
             (FSig_list_listing F D ob lF lD HlF HlD)).
  - exact (weak_collection_counts_owners F D (holds ob) (ownerP ob lD)
             HQ HUQ lF (sig_filter (ownerb_of ob lD) lF) (ownerb_of ob lD)
             HlF HlW HQ).
Qed.

(* COROLLARY.  [L21] section 2, at the level of formulas (7), (12), (16):
   on the ten-farmer model (7) holds and (12) and (16) fail; the triples
   number 29 and the owners 10. *)
Theorem luo_ten_farmers_type_level :
  most_pair (holds ownB10) (holds beatB10) (FSig_list ownB10 dF10 dD29) /\
  ~ most_strong (holds ownB10) (holds beatB10) (ownerP ownB10 dD29)
      (sig_filter (ownerb_of ownB10 dD29) dF10) /\
  ~ most_weak (holds ownB10) (holds beatB10) (ownerP ownB10 dD29)
      (sig_filter (ownerb_of ownB10 dD29) dF10) /\
  length (FSig_list ownB10 dF10 dD29) = 29 /\
  length (sig_filter (ownerb_of ownB10 dD29) dF10) = 10.
Proof.
  pose proof (below_listing 10) as HlF. pose proof (below_listing 29) as HlD.
  destruct (bool_model_readings _ _ ownB10 beatB10 dF10 dD29 HlF HlD)
    as [Hp [Hs Hw]].
  destruct (bool_model_counts _ _ ownB10 dF10 dD29 HlF HlD) as [Hc1 Hc2].
  split; [apply Hp; exact luo_ten_pair_reading_true|].
  split; [intros H; apply luo_ten_strong_reading_false; apply Hs; exact H|].
  split; [intros H; apply luo_ten_weak_reading_false; apply Hw; exact H|].
  split.
  - exact (eq_trans Hc1 luo_ten_pairs).
  - exact (eq_trans Hc2 luo_ten_owners).
Qed.

(* COROLLARY.  [L21] (14)-(16) at type level: on the three-farmer model the
   weak reading holds and the strong reading fails. *)
Theorem three_farmers_type_level :
  most_weak (holds ownB3) (holds beatB3) (ownerP ownB3 dD6)
    (sig_filter (ownerb_of ownB3 dD6) dF3) /\
  ~ most_strong (holds ownB3) (holds beatB3) (ownerP ownB3 dD6)
      (sig_filter (ownerb_of ownB3 dD6) dF3).
Proof.
  pose proof (below_listing 3) as HlF. pose proof (below_listing 6) as HlD.
  destruct (bool_model_readings _ _ ownB3 beatB3 dF3 dD6 HlF HlD)
    as [_ [Hs Hw]].
  split; [apply Hw; exact sep_weak_reading_true|].
  intros H; apply sep_strong_reading_false; apply Hs; exact H.
Qed.

(* COROLLARY.  On the model of Ranta_GQ.sundholm_donkey_contrast all three
   type-level readings fail, as Sundholm's pair reading does there. *)
Theorem sundholm_model_type_level :
  ~ most_pair (holds Ranta_GQ.owns) (holds Ranta_GQ.beats)
      (FSig_list Ranta_GQ.owns Ranta_GQ.dom_men [Ranta_GQ.d1]) /\
  ~ most_strong (holds Ranta_GQ.owns) (holds Ranta_GQ.beats)
      (ownerP Ranta_GQ.owns [Ranta_GQ.d1])
      (sig_filter (ownerb_of Ranta_GQ.owns [Ranta_GQ.d1]) Ranta_GQ.dom_men) /\
  ~ most_weak (holds Ranta_GQ.owns) (holds Ranta_GQ.beats)
      (ownerP Ranta_GQ.owns [Ranta_GQ.d1])
      (sig_filter (ownerb_of Ranta_GQ.owns [Ranta_GQ.d1]) Ranta_GQ.dom_men).
Proof.
  destruct sundholm_model_carriers_listed as [HlF HlD].
  destruct (bool_model_readings _ _ Ranta_GQ.owns Ranta_GQ.beats
              Ranta_GQ.dom_men [Ranta_GQ.d1] HlF HlD) as [Hp [Hs Hw]].
  split; [|split].
  - intros H. apply Hp in H. unfold pair_reading_c in H.
    rewrite sundholm_model_pairs in H.
    exact (proj1 (proj2 Ranta_GQ.sundholm_donkey_contrast) H).
  - intros H. apply sundholm_model_strong_false. apply Hs. exact H.
  - intros H. apply sundholm_model_weak_false. apply Hw. exact H.
Qed.

(* ---- Assumption audit ---- *)
Print Assumptions strong_counting_form.
Print Assumptions weak_counting_form.
Print Assumptions truncated_strong_counting_form.
Print Assumptions strong_collection_counts_pairs.
Print Assumptions pair_counting_form.
Print Assumptions FSig_list_listing.
Print Assumptions functional_readings_agree.
Print Assumptions owner_count_by_A_injection.
Print Assumptions most_fin_iff_most_p.
Print Assumptions card_iff_fin.
Print Assumptions bool_model_readings.
Print Assumptions bool_model_counts.
Print Assumptions luo_ten_farmers_type_level.
Print Assumptions three_farmers_type_level.
Print Assumptions sundholm_model_type_level.
