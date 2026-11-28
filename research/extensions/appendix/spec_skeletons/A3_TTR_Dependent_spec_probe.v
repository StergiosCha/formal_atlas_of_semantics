(* ========================================================================== *)
(*  A3_TTR_Dependent_spec_probe.v                                             *)
(*  BOUNDED FEASIBILITY PROBE for the skeleton A3_TTR_Dependent_spec.v.       *)
(*  Scratch work, 14 November 2026.  NOT part of the repository and NOT a     *)
(*  development of the proofs: the target has not been selected.              *)
(* ========================================================================== *)
(*
   What this file does, and nothing more:
     Part A  checks the selected fragment against existing declarations;
     Part B  evaluates each candidate on concrete data (instances closed by
             computation and finite case analysis);
     Part C  records attempts to refute candidates, and three stronger
             statements that WERE refuted and are therefore not candidates;
     Part D  makes ONE attempt at the central generic lemma (candidate C1)
             and prints its assumptions.
   Candidates C2-C13 are not proved here in general.  An instance that
   holds is not a proof of the candidate; a refutation attempt that fails is
   not a proof either.
*)

Require Import List Bool.
Require ttr.TTR ttr.TTR_Model ttr.TTR_vs_MTT ttr.Witness_Contract.
Require mtt_ranta.MTT mtt_ranta.Ranta mtt_ranta.Shared_Examples.
Require Import A3_TTR_Dependent_spec.
Import ListNotations.
Import Two.

(* A finite-case tactic for the concrete instances below. *)
Ltac crush :=
  cbn in *;
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : exists _, _ |- _ => destruct H
         | H : False |- _ => destruct H
         | H : Some _ = Some _ |- _ => inversion H; subst; clear H; cbn in *
         | H : _ = _ |- _ => discriminate H
         end.

(* ========================================================================== *)
(*  Part A - the fragment against existing declarations                       *)
(* ========================================================================== *)

(* The selected two-field type is the two-field prefix of the two existing
   three-field record types, with the same labels. *)
Example fragment_is_prefix_of_man_runs_type :
  forall (Base Pred : Type) (ind : Base) (p q : Pred),
    firstn 2 (TTR_vs_MTT.man_runs_type Base Pred ind p q) =
    dep_rty ind (WC.atom p).
Proof. reflexivity. Qed.

Example fragment_is_prefix_of_discourse_record_type :
  forall (Base Pred : Type) (man : Base) (entered whistled : Pred),
    firstn 2 (Shared_Examples.discourse_record_type Base Pred man entered
                whistled) =
    dep_rty man (WC.atom entered).
Proof. reflexivity. Qed.

(* The EXISTING package layer of Witness_Contract already accepts the induced
   individuals as its carrier and the evidence families as Type-valued
   fibres.  A record type with TWO evidence fields about one subject would
   therefore correspond, on the package side, to an existing construction;
   nothing new would be needed there.  (Type-check only; the two-evidence-
   field record type is outside the selected fragment.) *)
Definition two_evidence_fields_package (D Base Pred : Type)
  (M : TTR_Model.model D Base Pred) (B : Base) (p q : Pred) : Type :=
  Witness_Contract.Packages.shared (Noun M B)
    (Ev M B (WC.atom p)) (Ev M B (WC.atom q)).
Check two_evidence_fields_package.

(* The existing example signature of TTR.v already has two individuals and a
   predicate true of one of them (man holds of john only).  Packaged as a
   model, it shows the same dependence as Two.dependency_matters. *)
Definition M_ex
  : TTR_Model.model TTR.Examples.ExD TTR.Examples.ExB TTR.Examples.ExP :=
  {| TTR_Model.basic_extension := TTR.Examples.ex_base_of;
     TTR_Model.ptype_extension := TTR.Examples.ex_holds |}.

Example existing_example_model_shows_dependency :
  TTR_Model.record_typing M_ex
    (mk_record TTR.Examples.d_john (TTR.VBase TTR.Examples.d_john))
    (dep_rty TTR.Examples.b_ind (WC.atom TTR.Examples.p_man)) /\
  ~ TTR_Model.record_typing M_ex
    (mk_record TTR.Examples.d_mary (TTR.VBase TTR.Examples.d_john))
    (dep_rty TTR.Examples.b_ind (WC.atom TTR.Examples.p_man)).
Proof.
  split; [cbn; repeat split; reflexivity|].
  intros H; crush.
Qed.

(* The existing loss-of-information model of TTR_vs_MTT: the predicate has
   evidence about the individual [false] only. *)
Example existing_loss_model_shows_dependency :
  TTR_Model.record_typing TTR_vs_MTT.LossOfInformation.M
    (mk_record false (TTR.VBase true)) (dep_rty false (WC.atom true)) /\
  ~ TTR_Model.record_typing TTR_vs_MTT.LossOfInformation.M
    (mk_record true (TTR.VBase true)) (dep_rty false (WC.atom true)).
Proof.
  split; [cbn; repeat split; reflexivity|].
  intros H; crush.
Qed.

(* ========================================================================== *)
(*  Part B - each candidate evaluated on concrete data                        *)
(* ========================================================================== *)

Definition run2 : WC.code PredT := WC.meet (WC.atom run) (WC.atom run).

(* C1: both sides true at the subject ann, both false at the subject bob,
   for an atomic code and for a meet. *)
Example C1_true_at_ann :
  TTR_Model.typing M_ann r_ann_e1 (TTR.VBase e1) (dep_ty run2) /\
  evidence_for M_ann run2 ann (TTR.VBase e1).
Proof. cbn; repeat split; reflexivity. Qed.

Example C1_false_at_bob :
  ~ TTR_Model.typing M_ann r_bob_e1 (TTR.VBase e1) (dep_ty run2) /\
  ~ evidence_for M_ann run2 bob (TTR.VBase e1).
Proof. split; intros H; crush. Qed.

(* C2: the two sides agree on three records where they hold and on four
   records where they fail. *)
Definition C2_rhs (r : TTR.rec Dom) : Prop :=
  exists d w, subject_of r = Some d /\
              TTR_Model.basic_extension M_ann d b_ind /\
              evidence_of r = Some w /\
              evidence_for M_ann (WC.atom run) d w.

Example C2_agrees_where_true :
  forall r, In r [r_ann_e1; r_extra; r_swapped] ->
    TTR_Model.record_typing M_ann r T /\ C2_rhs r.
Proof.
  intros r [<- | [<- | [<- | []]]];
    (split; [cbn; repeat split; reflexivity
            | exists ann, (TTR.VBase e1); repeat split; reflexivity]).
Qed.

Example C2_agrees_where_false :
  forall r,
    In r [r_bob_e1; [];
          [(lx, TTR.VRec []); (lc, TTR.VBase e1)];
          mk_record ann (TTR.VRec []);
          mk_record ann (TTR.VBase bob);
          mk_record e1 (TTR.VBase e1)] ->
    ~ TTR_Model.record_typing M_ann r T /\ ~ C2_rhs r.
Proof.
  intros r [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
    (split; intros H; unfold C2_rhs in *; crush).
Qed.

(* C3 and C4 at a concrete package and record. *)
Example C3_at_concrete_package :
  TTR_Model.record_typing M_ann (to_record s_ann_e2) T.
Proof. cbn; repeat split; reflexivity. Qed.

Example C4_observations_are_determined :
  forall s : package M_ann b_ind (WC.atom run),
    corresponds r_extra s ->
    subject s = ann /\ evidence s = TTR.VBase e1.
Proof.
  intros s [H1 H2]; cbn in H1, H2.
  injection H1 as H1; injection H2 as H2; split; symmetry; assumption.
Qed.

(* C5(a) at a concrete package: for every map meeting the specification of
   C4 and every typing derivation, the round trip returns the same subject
   and the same evidence object. *)
Example C5_at_concrete_package :
  forall of_record :
    (forall r : TTR.rec Dom,
       TTR_Model.record_typing M_ann r T -> package M_ann b_ind (WC.atom run)),
    (forall r H, corresponds r (of_record r H)) ->
    forall H : TTR_Model.record_typing M_ann (to_record s_ann_e2) T,
      subject (of_record (to_record s_ann_e2) H) = ann /\
      evidence (of_record (to_record s_ann_e2) H) = TTR.VBase e2.
Proof.
  intros f Hspec H.
  destruct (Hspec _ H) as [H1 H2]; cbn in H1, H2.
  injection H1 as H1; injection H2 as H2; split; symmetry; assumption.
Qed.

(* C6: r_ann_e1 and r_swapped are in the image up to equality of fields and
   have only the two labels of the type; r_extra fails both (skeleton E4). *)
Example C6_in_image :
  forall r, In r [r_ann_e1; r_swapped] ->
    (exists s : package M_ann b_ind (WC.atom run),
       same_fields (to_record s) r) /\
    only_type_labels r.
Proof.
  intros r [<- | [<- | []]]; split;
    try (exists s_ann_e1; intros [|[|l]]; reflexivity);
    (intros [|[|l]] H0 H1;
       [exfalso; apply H0; reflexivity
       | exfalso; apply H1; reflexivity
       | reflexivity]).
Qed.

Example C6_extra_field_fails_label_condition : ~ only_type_labels r_extra.
Proof.
  intros H.
  assert (E : TTR.rlookup r_extra 2 = None)
    by (apply H; intros E; discriminate E).
  discriminate E.
Qed.

(* C7 in a model where everything holds and in one where everything fails.
   The second part quantifies over ARBITRARY records, not only two-field
   ones. *)
Example C7_all_true_in_M_ann :
  (exists r, TTR_Model.record_typing M_ann r T) /\
  inhabited (package M_ann b_ind (WC.atom run)) /\
  inhabited (subject_cn M_ann b_ind (WC.atom run)) /\
  weak_reading M_ann b_ind (WC.atom run).
Proof.
  split; [exists r_ann_e1; cbn; repeat split; reflexivity|].
  split; [constructor; exact s_ann_e1|].
  split; [constructor; exact (forget_evidence s_ann_e1)|].
  exists (projT1 s_ann_e1); exists (TTR.VBase e1); reflexivity.
Qed.

Example C7_all_false_in_M_none :
  ~ (exists r, TTR_Model.record_typing M_none r T) /\
  ~ inhabited (package M_none b_ind (WC.atom run)) /\
  ~ inhabited (subject_cn M_none b_ind (WC.atom run)) /\
  ~ weak_reading M_none b_ind (WC.atom run).
Proof.
  split.
  - intros [r H].
    destruct (TTR.of_rty_field Dom BaseT PredT _ _ r T lc
                (TTR.TPty run [[lx]]) H eq_refl) as [w [_ Hw]].
    cbn in Hw.
    destruct (TTR.resolve_arg Dom r [lx]) as [d|]; cbn in Hw; [|destruct Hw].
    destruct w as [e | rr]; [discriminate Hw | destruct Hw].
  - split; [|split].
    + intros [[[d hd] [w hw]]]; cbn in hw.
      destruct w as [e | rr]; [discriminate hw | destruct hw].
    + intros [[[d hd] [w hw]]]; cbn in hw.
      destruct w as [e | rr]; [discriminate hw | destruct hw].
    + intros [[d hd] [w hw]]; cbn in hw.
      destruct w as [e | rr]; [discriminate hw | destruct hw].
Qed.

(* C8 at two concrete packages. *)
Example C8_at_concrete_packages :
  to_record s_ann_e1 <> to_record s_ann_e2 /\
  subject s_ann_e1 = subject s_ann_e2 /\
  evidence s_ann_e1 <> evidence s_ann_e2.
Proof. repeat split; try reflexivity; discriminate. Qed.

(* C9, C10, C11 along the exchange of the two individuals. *)
Example C9_C10_C11_along_swap :
  base_reflects M_ann M_bob b_ind swap /\
  dep_reflects M_ann M_bob swap (fun w => w) /\
  (forall d', exists d, swap d = d') /\
  TTR_Model.record_typing M_bob
    (mk_record (swap ann) ((fun w => w) (TTR.VBase e1))) T /\
  ~ TTR_Model.record_typing M_bob (mk_record (swap bob) (TTR.VBase e1)) T /\
  ~ TTR_Model.record_typing M_ann (mk_record bob (TTR.VBase e1)) T.
Proof.
  split; [intros d; destruct d; cbn; intros H; (exact H || discriminate H)|].
  split; [intros d p w; destruct d; destruct w as [e | rr]; cbn; intros H;
            (exact H || discriminate H || destruct H)|].
  split; [intros d'; exists (swap d'); destruct d'; reflexivity|].
  split; [cbn; repeat split; reflexivity|].
  split; intros H; crush.
Qed.

(* C12 in the admissible model M_ann. *)
Example C12_in_admissible_model :
  (TTR_Model.record_typing M_ann r_ann_e1 T /\
   exists d w, subject_of r_ann_e1 = Some d /\ evidence_of r_ann_e1 = Some w /\
               TTR_Model.ptype_extension M_ann run [d] w) /\
  (~ TTR_Model.record_typing M_ann r_bob_e1 T /\
   ~ exists d w, subject_of r_bob_e1 = Some d /\ evidence_of r_bob_e1 = Some w /\
                 TTR_Model.ptype_extension M_ann run [d] w).
Proof.
  split.
  - split; [cbn; repeat split; reflexivity|].
    exists ann, (TTR.VBase e1); repeat split; reflexivity.
  - split; intros H; crush.
Qed.

(* C13 at an atomic code. *)
Example C13_at_atom :
  @dep_ty BaseT PredT (WC.atom run) <> WC.ttr_code BaseT PredT (WC.atom run) /\
  ~ TTR_Model.typing M_ann [] (TTR.VBase e1) (dep_ty (WC.atom run)).
Proof. split; [discriminate | intros H; exact H]. Qed.

(* ========================================================================== *)
(*  Part C - refutation attempts                                              *)
(* ========================================================================== *)

(* C11, second hypothesis.  Surjectivity of the EVIDENCE map cannot be
   dropped either: with a constant evidence map from M_none to M_ann all four
   preservation and reflection hypotheses hold and the subject map is the
   identity, yet T is witnessed in M_ann only. *)
Example evidence_surjectivity_needed :
  base_preserves M_none M_ann b_ind (fun d => d) /\
  base_reflects M_none M_ann b_ind (fun d => d) /\
  dep_preserves M_none M_ann (fun d => d) (fun _ => TTR.VBase ann) /\
  dep_reflects M_none M_ann (fun d => d) (fun _ => TTR.VBase ann) /\
  (forall d' : Dom, exists d, (fun d => d) d = d') /\
  ~ (exists w : TTR.val Dom,
       (fun _ : TTR.val Dom => TTR.VBase ann) w = TTR.VBase e1) /\
  TTR_Model.record_typing M_ann r_ann_e1 T /\
  (forall d w, ~ TTR_Model.record_typing M_none (mk_record d w) T).
Proof.
  split; [intros d H; exact H|].
  split; [intros d H; exact H|].
  split; [intros d p w; destruct w as [e | rr]; cbn; intros H;
            (discriminate H || destruct H)|].
  split; [intros d p w; destruct d; cbn; intros H; discriminate H|].
  split; [intros d'; exists d'; reflexivity|].
  split; [intros [w H]; discriminate H|].
  split; [cbn; repeat split; reflexivity|].
  intros d w H; crush.
  destruct w as [e | rr]; crush.
Qed.

(* A list that is not functional on labels is identified, up to equality of
   fields, with its functional reading; C6 is not refuted by it. *)
Definition r_dup : TTR.rec Dom :=
  [(lx, TTR.VBase ann); (lc, TTR.VBase e1); (lc, TTR.VBase e2)].

Example C6_survives_duplicate_labels :
  TTR_Model.record_typing M_ann r_dup T /\
  same_fields (to_record s_ann_e1) r_dup /\
  ~ NoDup (map fst r_dup).
Proof.
  split; [cbn; repeat split; reflexivity|].
  split; [intros [|[|l]]; reflexivity|].
  intros H; inversion H as [|? ? _ H1]; subst.
  inversion H1 as [|? ? H2 _]; subst; apply H2; left; reflexivity.
Qed.

(* REFUTED STRONGER STATEMENT 1 (not a candidate).  Recovery of the record as
   a LIST fails: a package corresponds to r_swapped and to r_extra, and maps
   to neither. *)
Example refuted_list_level_recovery :
  corresponds r_swapped s_ann_e1 /\ to_record s_ann_e1 <> r_swapped /\
  corresponds r_extra s_ann_e1 /\ to_record s_ann_e1 <> r_extra.
Proof. repeat split; try reflexivity; discriminate. Qed.

(* REFUTED STRONGER STATEMENT 2 (not a candidate).  Membership in the
   dependent type is not a property of the evidence object alone: this is
   the formal content of "the dependency matters". *)
Example refuted_evidence_only_characterization :
  ~ exists Q : TTR.val Dom -> Prop,
      forall d w, TTR_Model.record_typing M_ann (mk_record d w) T <-> Q w.
Proof.
  intros [Q H].
  destruct (H ann (TTR.VBase e1)) as [H1 _].
  destruct (H bob (TTR.VBase e1)) as [_ H2].
  assert (Hq : Q (TTR.VBase e1)) by (apply H1; cbn; repeat split; reflexivity).
  specialize (H2 Hq); crush.
Qed.

(* REFUTED STRONGER STATEMENT 3 (not a candidate).  Nor is it a property of
   the subject alone: ann has evidence, but not every value is evidence. *)
Example refuted_subject_only_characterization :
  ~ exists Q : Dom -> Prop,
      forall d w, TTR_Model.record_typing M_ann (mk_record d w) T <-> Q d.
Proof.
  intros [Q H].
  destruct (H ann (TTR.VBase e1)) as [H1 _].
  destruct (H ann (TTR.VBase ann)) as [_ H2].
  assert (Hq : Q ann) by (apply H1; cbn; repeat split; reflexivity).
  specialize (H2 Hq); crush.
Qed.

(* ========================================================================== *)
(*  Part D - ONE attempt at the central generic lemma (candidate C1)          *)
(* ========================================================================== *)

Theorem probe_dep_field_adequacy : dep_field_adequacy_statement.
Proof.
  intros D Base Pred M c r d v Hs.
  unfold subject_of, lx in Hs.
  destruct (TTR.rlookup r 0) as [[d0 | rr] |] eqn:E; try discriminate Hs.
  injection Hs as ->.
  unfold evidence_for.
  induction c as [p | a IHa b IHb].
  - cbn. unfold TTR.resolve_arg, lx; cbn. rewrite E. reflexivity.
  - cbn. cbn in IHa, IHb. rewrite IHa, IHb. reflexivity.
Qed.

Print Assumptions probe_dep_field_adequacy.

(* Assumption audit of the instance checks and refutation records. *)
Print Assumptions fragment_is_prefix_of_man_runs_type.
Print Assumptions fragment_is_prefix_of_discourse_record_type.
Print Assumptions existing_example_model_shows_dependency.
Print Assumptions existing_loss_model_shows_dependency.
Print Assumptions C1_true_at_ann.
Print Assumptions C1_false_at_bob.
Print Assumptions C2_agrees_where_true.
Print Assumptions C2_agrees_where_false.
Print Assumptions C3_at_concrete_package.
Print Assumptions C4_observations_are_determined.
Print Assumptions C5_at_concrete_package.
Print Assumptions C6_in_image.
Print Assumptions C6_extra_field_fails_label_condition.
Print Assumptions C7_all_true_in_M_ann.
Print Assumptions C7_all_false_in_M_none.
Print Assumptions C8_at_concrete_packages.
Print Assumptions C9_C10_C11_along_swap.
Print Assumptions C12_in_admissible_model.
Print Assumptions C13_at_atom.
Print Assumptions evidence_surjectivity_needed.
Print Assumptions C6_survives_duplicate_labels.
Print Assumptions refuted_list_level_recovery.
Print Assumptions refuted_evidence_only_characterization.
Print Assumptions refuted_subject_only_characterization.
