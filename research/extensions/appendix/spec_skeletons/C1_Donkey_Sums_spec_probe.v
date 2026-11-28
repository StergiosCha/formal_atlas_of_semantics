(* ========================================================================== *)
(*  C1_Donkey_Sums_spec_probe.v                                               *)
(*  PROBE for target C1 (statement checkpoint, 14 November 2026).             *)
(*  NOT part of the repository.  NOT yet reviewed.                            *)
(* ========================================================================== *)
(*
   PURPOSE
     To test that the statements of C1_Donkey_Sums_spec.v which matter most
     are provable as worded and not vacuous.  Each result below is PROVED
     IN SCRATCH in the sense of COMMON_GUIDELINES.md rule 6 and amendment
     A2: its premises are the explicit hypotheses of its statement in the
     spec file, and [Print Assumptions] at the end reports any further
     dependency.  No Axiom, Parameter, Admitted or admit is used.

   NOT ATTEMPTED HERE (still only stated)
     card_iff_fin, most_fin_iff_most_p, strong_collection_counts_pairs,
     pair_counting_form, strong_counting_form, weak_counting_form,
     functional_readings_agree, truncated_strong_counting_form,
     owner_count_by_A_injection, FSig_list_listing.
*)

Require Import List Arith Lia Bool Eqdep_dec.
Import ListNotations.
Require mtt_ranta.Ranta mtt_ranta.Ranta_GQ.
Require Import C1_Donkey_Sums_spec.

(* ---- local helpers ---- *)

Lemma len_map : forall (A B : Type) (f : A -> B) (l : list A),
  length (map f l) = length l.
Proof.
  intros A B f l; induction l as [|a l IH]; cbn;
    [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma NoDup_map_inj : forall (A B : Type) (f : A -> B) (l : list A),
  (forall a b, f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hf H; induction H as [|a l Hnin Hnd IH]; cbn.
  - constructor.
  - constructor; [|exact IH].
    intro Hin; apply in_map_iff in Hin; destruct Hin as [b [Hb Hbl]].
    apply Hf in Hb; subst b; exact (Hnin Hbl).
Qed.

Lemma NoDup_filter_l : forall (A : Type) (f : A -> bool) (l : list A),
  NoDup l -> NoDup (filter f l).
Proof.
  intros A f l H; induction H as [|a l Hnin Hnd IH]; cbn; [constructor|].
  destruct (f a); [|exact IH].
  constructor; [|exact IH].
  intro Hin; apply Hnin; apply filter_In in Hin; exact (proj1 Hin).
Qed.

Lemma proj1_sig_inj : forall (A : Type) (Q : A -> Prop), proofs_unique Q ->
  forall a b : {x : A | Q x}, proj1_sig a = proj1_sig b -> a = b.
Proof.
  intros A Q HQ [x p] [y q] H; cbn in H; subst y.
  rewrite (HQ x p q); reflexivity.
Qed.

Lemma most_p_mono : forall (A : Type) (dom : list A) (P Q : A -> Prop),
  (forall x, P x -> Q x) -> most_p dom P -> most_p dom Q.
Proof.
  intros A dom P Q H [w [Hnd [Hincl [Hlen Hall]]]].
  exists w; split; [exact Hnd | split; [exact Hincl | split; [exact Hlen|]]].
  intros x Hx; apply H; apply Hall; exact Hx.
Qed.

(* ---- P1.  [L21] (10) ---- *)
Theorem card_subset_le : card_subset_le_statement.
Proof.
  intros A Q HQ lA lS [_ HA] [HS _].
  assert (E : length (map (@proj1_sig A Q) lS) = length lS) by apply len_map.
  rewrite <- E.
  apply NoDup_incl_length.
  - apply NoDup_map_inj; [apply proj1_sig_inj; exact HQ | exact HS].
  - intros x _; apply HA.
Qed.

(* ---- P2.  Type-valued fibres can enlarge a Sigma type.  This does not
   show that the premise of P1 is necessary for Prop-valued predicates. ---- *)
Theorem type_valued_fibres_can_increase_cardinality :
  type_valued_fibres_can_increase_cardinality_statement.
Proof.
  exists unit, (fun _ => bool), [tt],
    [existT (fun _ : unit => bool) tt true;
     existT (fun _ : unit => bool) tt false].
  split; [split | split; [split|]].
  - constructor; [intros [] | constructor].
  - intros []; left; reflexivity.
  - constructor.
    + intros [H|[]].
      assert (E := f_equal (fun s : {x : unit & bool} => projT2 s) H).
      cbn in E; discriminate E.
    + constructor; [intros [] | constructor].
  - intros [[] [|]]; cbn; auto.
  - cbn; lia.
Qed.

(* ---- P3.  D2: strong entails weak ---- *)
Theorem strong_implies_weak : strong_implies_weak_statement.
Proof.
  intros F D own beat Q HQ lW; unfold most_strong, most_weak.
  apply most_p_mono.
  intros [x q] Hs; unfold strong_scope, weak_scope in *; cbn in *.
  destruct (proj1 (HQ x) q) as [y o].
  exists (exist _ y o); exact (Hs (exist _ y o)).
Qed.

(* ---- P4.  D1: for "every" the three readings agree ---- *)
Theorem every_readings_agree : every_readings_agree_statement.
Proof.
  intros F D own beat Q HQ; unfold pair_scope, strong_scope; split; split.
  - intros H [x q] [y o]; cbn.
    exact (H (existT (fun x => {y : D & own x y}) x
                (existT (fun y => own x y) y o))).
  - intros H [x [y o]].
    exact (H (exist _ x (proj2 (HQ x) (ex_intro _ y o))) (exist _ y o)).
  - intros H x y o.
    exact (H (exist _ x (proj2 (HQ x) (ex_intro _ y o))) (exist _ y o)).
  - intros H [x q] [y o]; cbn. exact (H x y o).
Qed.

(* ---- P5.  D3: the weak collection counts owners ---- *)
Theorem weak_collection_counts_owners :
  weak_collection_counts_owners_statement.
Proof.
  intros F D own Q HQ HU lF lW ownerb [HndF HallF] [HndW HallW] Hb.
  assert (E : length (map (@proj1_sig F Q) lW) = length lW) by apply len_map.
  apply Nat.le_antisymm.
  - rewrite <- E.
    apply NoDup_incl_length.
    + apply NoDup_map_inj; [apply proj1_sig_inj; exact HU | exact HndW].
    + intros x Hx; apply in_map_iff in Hx.
      destruct Hx as [[x' q] [Hx' _]]; cbn in Hx'; subst x'.
      apply filter_In; split; [apply HallF|].
      apply Hb; apply HQ; exact q.
  - rewrite <- E.
    apply NoDup_incl_length.
    + apply NoDup_filter_l; exact HndF.
    + intros x Hx; apply filter_In in Hx; destruct Hx as [_ Hx].
      apply Hb in Hx; apply HQ in Hx.
      apply in_map_iff; exists (exist _ x Hx); split;
        [reflexivity | apply HallW].
Qed.

(* ---- P6.  Most: the weak form of Sundholm's proof object ---- *)
Theorem most_p_squashes_sundholm : most_p_squashes_sundholm_statement.
Proof.
  intros A dom P; split.
  - intros [w [Hnd [Hincl [Hlen Hall]]]]; constructor; exists w.
    split; [split; assumption | split; assumption].
  - intros [[w [[Hnd Hincl] [Hlen Hall]]]]; exists w.
    split; [exact Hnd | split; [exact Hincl | split; [exact Hlen | exact Hall]]].
Qed.

Theorem most_p_counting : most_p_counting_statement.
Proof.
  intros A dom p Hnd; split.
  - intros H; apply most_p_squashes_sundholm in H; destruct H as [W].
    exact (Ranta_GQ.most_wit_counts _ _ _ W).
  - intros H; apply most_p_squashes_sundholm; constructor.
    exact (Ranta_GQ.most_counts_wit _ _ _ Hnd H).
Qed.

(* ---- P7.  [L21] section 4 ---- *)
Theorem ex9_is_exists : ex9_is_exists_statement.
Proof.
  intros A P; split.
  - intros H; apply H; intros x p; exists x; exact p.
  - intros [x p] X k; exact (k x p).
Qed.

Definition ex22_is_strong : ex22_is_strong_statement.
Proof.
  intros A B; split.
  - intros e; exact (e {x : A & B x} (fun x b => existT _ x b)).
  - intros [x b] X k; exact (k x b).
Defined.

Theorem weak_sum_no_projection : weak_sum_no_projection_statement.
Proof.
  intros D PI proj Hproj y1 y2.
  rewrite <- (Hproj (fun _ => True) y1 I).
  rewrite (PI (fun _ => True) (ex_intro (fun _ : D => True) y1 I)
              (ex_intro (fun _ : D => True) y2 I)).
  apply Hproj.
Qed.

(* ---- P8.  Non-vacuity: the premises can be met with no axiom ---- *)

Lemma bool_proofs_unique : forall (A : Type) (qb : A -> bool),
  proofs_unique (fun x => qb x = true).
Proof. intros A qb x p q; apply UIP_dec; apply bool_dec. Qed.

(* [sig_filter], the computed list of {x | qb x = true}, is defined in the
   statement file since revision 3. *)

Lemma sig_filter_proj : forall (A : Type) (qb : A -> bool) (l : list A),
  map (@proj1_sig A (fun x => qb x = true)) (sig_filter qb l) = filter qb l.
Proof.
  intros A qb l; induction l as [|a l IH]; cbn; [reflexivity|].
  destruct (bool_dec (qb a) true) as [e|n]; cbn.
  - rewrite e, IH; reflexivity.
  - rewrite IH; destruct (qb a);
      [exfalso; apply n; reflexivity | reflexivity].
Qed.

(* The base list need only contain the objects that pass the test.  This is
   what lets a bounded carrier be listed from a list of numbers. *)
Theorem sig_filter_listing_gen :
  forall (A : Type) (qb : A -> bool) (lA : list A),
    NoDup lA -> (forall a, qb a = true -> In a lA) ->
    listing (sig_filter qb lA).
Proof.
  intros A qb lA Hnd Hall; split.
  - apply (NoDup_map_inv (@proj1_sig A (fun x => qb x = true))).
    rewrite sig_filter_proj; apply NoDup_filter_l; exact Hnd.
  - intros [x e].
    assert (Hin : In x (filter qb lA))
      by (apply filter_In; split; [apply Hall; exact e | exact e]).
    rewrite <- sig_filter_proj in Hin; apply in_map_iff in Hin.
    destruct Hin as [[x' e'] [Hx Hin]]; cbn in Hx; subst x'.
    rewrite (bool_proofs_unique A qb x e e'); exact Hin.
Qed.

Theorem sig_filter_listing : forall (A : Type) (qb : A -> bool) (lA : list A),
  listing lA -> listing (sig_filter qb lA).
Proof.
  intros A qb lA [Hnd Hall]; apply sig_filter_listing_gen;
    [exact Hnd | intros a _; apply Hall].
Qed.

(* The premises of P1 and P5 hold for every boolean predicate on a listed
   type, and the weak collection then has as many objects as the filter. *)
Theorem unique_proofs_instance :
  forall (A : Type) (qb : A -> bool) (lA : list A),
    listing lA ->
    proofs_unique (fun x => qb x = true) /\
    listing (sig_filter qb lA) /\
    length (sig_filter qb lA) = length (filter qb lA).
Proof.
  intros A qb lA H; split; [apply bool_proofs_unique|].
  split; [apply sig_filter_listing; exact H|].
  rewrite <- sig_filter_proj; symmetry; apply len_map.
Qed.

(* The truncation interface of Part 5 has an axiom-free instance. *)
Definition bool_truncation_instance : bool_truncation_instance_statement.
Proof.
  intros F D ownb lD [_ HallD]; split; [split|].
  - intros x [y o]; apply existsb_exists; exists y; split;
      [apply HallD | exact o].
  - intros x u v; apply UIP_dec; apply bool_dec.
  - intros x B k H.
    destruct (find (ownb x) lD) as [y|] eqn:E.
    + exact (k (exist _ y (proj2 (find_some _ _ E)))).
    + exfalso; apply existsb_exists in H; destruct H as [y [Hy Ho]].
      rewrite (find_none _ _ E y Hy) in Ho; discriminate Ho.
Defined.

(* ---- P9.  Part 5: a truncated collection counts owners ---- *)
Theorem truncated_counts_owners : truncated_counts_owners_statement.
Proof.
  intros F D own TrO trO HU Hrec lF lT ownerb [HndF HallF] [HndT HallT] Hb.
  assert (E : length (map (@projT1 F TrO) lT) = length lT) by apply len_map.
  assert (Hinj : forall a b : {x : F & TrO x}, projT1 a = projT1 b -> a = b).
  { intros [x u] [y v] H; cbn in H; subst y.
    rewrite (HU x u v); reflexivity. }
  apply Nat.le_antisymm.
  - rewrite <- E; apply NoDup_incl_length.
    + apply NoDup_map_inj; [exact Hinj | exact HndT].
    + intros x Hx; apply in_map_iff in Hx.
      destruct Hx as [[x' t] [Hx' _]]; cbn in Hx'; subst x'.
      apply filter_In; split; [apply HallF|].
      apply (Hrec x (ownerb x = true)).
      * intros b1 b2; apply UIP_dec; apply bool_dec.
      * intros [y o]; apply Hb; exists y; exact o.
      * exact t.
  - rewrite <- E; apply NoDup_incl_length.
    + apply NoDup_filter_l; exact HndF.
    + intros x Hx; apply filter_In in Hx; destruct Hx as [_ Hx].
      apply Hb in Hx; destruct Hx as [y o].
      apply in_map_iff; exists (existT _ x (trO x (exist _ y o))); split;
        [reflexivity | apply HallT].
Qed.

(* ---- P10.  Part 6: the mixed reading unfolds as expected ---- *)
Theorem mixed_reading_unfolds : mixed_reading_unfolds_statement.
Proof.
  intros P T C buy have pay; unfold mixed_reading; split.
  - intros H x y1 Hb Hh.
    destruct (H (exist _ x (conj (ex_intro _ y1 Hb) Hh)) (exist _ y1 Hb))
      as [[y2 Hy2] Hp]; cbn in *.
    exists y2; split; assumption.
  - intros H [x [Hb Hh]] [y1 Hy1]; cbn in *.
    destruct (H x y1 Hy1 Hh) as [y2 [Hy2 Hp]].
    exists (exist _ y2 Hy2); exact Hp.
Qed.

(* ---- P14-P17.  Revision 3, after Astra's review.  These are instance
   and scope results the review asked for; no bridge is proved. ---- *)

(* D0.  With functional ownership the literal existential has unique
   proofs, so nothing is assumed there. *)
Theorem functional_owner_proofs_unique :
  functional_owner_proofs_unique_statement.
Proof.
  intros F D own Hf HU x [y o] [y' o'].
  assert (E : y = y') by exact (Hf x y y' o o').
  subst y'. rewrite (HU x y o o'). reflexivity.
Qed.

Lemma below_listing : forall k : nat, listing (below_list k).
Proof.
  intro k; unfold below_list; apply sig_filter_listing_gen.
  - apply seq_NoDup.
  - intros n H; apply in_seq; apply Nat.ltb_lt in H; lia.
Qed.

(* I1.  The models of Part 7 meet every premise of the owner-side
   bridges, with complete lists of their carriers. *)
Theorem below_model_instance : below_model_instance_statement.
Proof.
  intros k m ob bb.
  split; [apply below_listing|].
  split; [apply below_listing|].
  split; [intros x y; split; intro H; exact H|].
  split; [intros x y; split; intro H; exact H|].
  split; [intros x y p q; unfold holds in *; apply UIP_dec; apply bool_dec|].
  split.
  - intros x; unfold ownerP, ownerb_of, owner, holds; split.
    + intros H; apply existsb_exists in H; destruct H as [y [_ Hy]].
      exists y; exact Hy.
    + intros [y Hy]; apply existsb_exists; exists y; split;
        [apply (proj2 (below_listing m)) | exact Hy].
  - split.
    + intros x p q; unfold ownerP in *; apply UIP_dec; apply bool_dec.
    + apply sig_filter_listing; apply below_listing.
Qed.

(* The model of Ranta_GQ.sundholm_donkey_contrast has complete lists of
   its two carriers already. *)
Example sundholm_model_carriers_listed :
  listing Ranta_GQ.dom_men /\ listing [Ranta_GQ.d1].
Proof.
  split; split.
  - repeat constructor; cbn; intuition discriminate.
  - intros []; cbn; auto.
  - repeat constructor; cbn; intuition.
  - intros []; cbn; auto.
Qed.

(* ---- P11-P13.  Part 8: Sundholm's A-injections ---- *)
Theorem injection_is_A_injection : injection_is_A_injection_statement.
Proof. intros A B C f Hf z w H; rewrite (Hf z w H); reflexivity. Qed.

Theorem A_injection_count_not_unique :
  A_injection_count_not_unique_statement.
Proof.
  split.
  - exists (fun _ => tt); split.
    + intros [[] b1] [[] b2] _; reflexivity.
    + intros []; exists (existT (fun _ : unit => bool) tt true); reflexivity.
  - exists (fun s : {x : unit & bool} => projT2 s); split.
    + intros [[] b1] [[] b2] _; reflexivity.
    + intros b; exists (existT (fun _ : unit => bool) tt b); reflexivity.
Qed.

Theorem forward_realizes_owner_count :
  forward_realizes_owner_count_statement.
Proof.
  intros F D own Q HQ HU; split; [|split].
  - intros z w H; exact (f_equal (@proj1_sig F Q) H).
  - intros z w H; apply (proj1_sig_inj F Q HU); exact H.
  - intros [x q]; destruct (proj1 (HQ x) q) as [y o].
    exists (existT (fun x => {y : D & own x y}) x
              (existT (fun y => own x y) y o)).
    apply (proj1_sig_inj F Q HU); reflexivity.
Qed.

(* ---- Assumption audit ---- *)
Print Assumptions injection_is_A_injection.
Print Assumptions A_injection_count_not_unique.
Print Assumptions forward_realizes_owner_count.
Print Assumptions truncated_counts_owners.
Print Assumptions mixed_reading_unfolds.
Print Assumptions card_subset_le.
Print Assumptions type_valued_fibres_can_increase_cardinality.
Print Assumptions functional_owner_proofs_unique.
Print Assumptions sig_filter_listing_gen.
Print Assumptions below_listing.
Print Assumptions below_model_instance.
Print Assumptions sundholm_model_carriers_listed.
Print Assumptions strong_implies_weak.
Print Assumptions every_readings_agree.
Print Assumptions weak_collection_counts_owners.
Print Assumptions most_p_squashes_sundholm.
Print Assumptions most_p_counting.
Print Assumptions ex9_is_exists.
Print Assumptions ex22_is_strong.
Print Assumptions weak_sum_no_projection.
Print Assumptions sig_filter_listing.
Print Assumptions unique_proofs_instance.
Print Assumptions bool_truncation_instance.
