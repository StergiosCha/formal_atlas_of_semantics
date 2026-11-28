(* Original locators are in the byte-identical input modules. Rooth
   1992 (2),(9),(25)-(27); CSM (3)-(5), (11), (37)-(44); Krifka 1993
   (32), pp.286-287; Karttunen 1977 pp.10-11; AMGL36 slides 6,14-19.
   Claude's review proofs of the four Krifka statements are reused.
   The comparison of CSM only and the projected dynamic operator is ours. *)
From Coq Require Import List.
Require Import AB1_Alternatives_spec KE1_AdditiveKe_spec
  KE2_DoubleAdditive_spec KE2_DoubleAdditive_spec_probe
  KF1_Krifka_spec KF1_review_probe_by_Claude Greek_Additive_Proofs.
Import ListNotations.

Theorem background_image : structured_image_statement.
Proof. intros X Y B f A h. exists f. split; [exact h | reflexivity]. Qed.

Theorem alternative_list_application : list_application_statement.
Proof.
  intros X Y fs xs y. rewrite in_flat_map. split.
  - intros [f [hf hy]]. apply in_map_iff in hy. destruct hy as [x [e hx]].
    exists f, x. split. { exact hf. } split. { exact hx. } symmetry. exact e.
  - intros [f [x [hf [hx e]]]]. exists f. split. { exact hf. }
    apply in_map_iff. exists x. split. { symmetry. exact e. } exact hx.
Qed.

Theorem additive_observation W : additive_erasure_statement W.
Proof.
  intros p FSV C w. unfold defined_true, flat_too. cbn. tauto.
Qed.

Theorem exclusive_observation W : exclusive_erasure_statement W.
Proof.
  intros p FSV C w stable. unfold defined_true, flat_only. cbn. split.
  - intros [sub [hp excluded]]. split. { exact sub. } split. { exact hp. }
    intros q hq neq holds. exact (neq (excluded q hq holds)).
  - intros [sub [hp excluded]]. split. { exact sub. } split. { exact hp. }
    intros q hq holds. apply (stable q hq). intro neq. exact (excluded q hq neq holds).
Qed.

Theorem true_answer_subset W : question_focus_statement W.
Proof. intros C FSV w sub q [member _]. apply sub. exact member. Qed.

Theorem witness_transport W : witness_transport_statement W.
Proof.
  intros X B A f x w hx neq holds. exists (B x). split.
  - exists x. split. { exact hx. } reflexivity.
  - split; assumption.
Qed.

Theorem licensed_additive : ke_use_statement.
Proof.
  intros W p FSV C tr a f w _.
  unfold defined_true. cbn. tauto.
Qed.

Theorem two_alternative_ke : additive_distribution_statement.
Proof.
  intros D W P x y w diff. rewrite (@distributive_pair D W P x y w).
  split.
  - intros [[_ [q [member [neq holds]]]] hx]. split. { exact hx. }
    destruct member as [e | e]; subst q.
    + exfalso. apply neq. reflexivity.
    + exact holds.
  - intros [hx hy]. split. { split. { intros q h. exact h. }
    exists (P y). split. { right. reflexivity. }
    split. { intro e. apply diff. symmetry. exact e. } exact hy. }
    exact hx.
Qed.

Theorem bisyndetic_pair : bisyndetic_statement.
Proof. intros D W P x y w. exact (@distributive_pair D W P x y w). Qed.

Theorem ke_alternative_generation : alternative_generation_statement.
Proof. intros D W P A f h. exact (background_image D (W -> Prop) P f A h). Qed.

Theorem double_implies_dist D W (P : D -> W -> Prop) :
  double_entails_distribution_statement P.
Proof. exact (@double_additive_forward D W P). Qed.

Theorem mutual_nominals D W (P : D -> W -> Prop) : mutual_antecedents_statement P.
Proof.
  intros Cx Cy x y w diff hy hx. split.
  - exact (@double_additive_backward D W P Cx Cy x y w diff hy hx).
  - exact (@double_additive_forward D W P Cx Cy x y w).
Qed.

(* In a surviving world all, and only, the prejacent's output assignments
   survive. Exclusion looks for any alternative output at that world.
   It is independent of which prejacent assignment is under examination. *)
Section Krifka.
Variables W D : Type.
Variables P : update W D.
Variable C : update W D -> Prop.
Variable s : state W D.

Theorem surviving_assignments w :
  world_content (only P C s) w -> forall g, only P C s w g <-> P s w g.
Proof.
  intros [h [support [_ exclude]]] g. split.
  - intros [_ [hg _]]. exact hg.
  - intro hg. split. { exact support. } split; assumption.
Qed.

Theorem no_alternatives_on_supported_input :
  prejacent_supported P s ->
  (forall Q, ~ C Q) ->
  forall w g, only P C s w g <-> P s w g.
Proof.
  intros support empty w g. split.
  - intros [_ [h _]]. exact h.
  - intro h. split. { exact support. } split. { exact h. }
    intros [Q [member _]]. exact (empty Q member).
Qed.

(* Fix the same proper alternatives on both sides. Prejacent support
   is global on s; the CSM focus-context inclusion is an extra input.
   Constructively the positive equality form also displays its stability. *)
Theorem krifka_csm_only (p : W -> Prop) alts FSV w :
  prejacent_supported (test p) s ->
  subset alts FSV ->
  (forall q, alts q -> ~~ (q = p) -> q = p) ->
  (world_content (only (test p)
    (lifted_alternatives (fun q => alts q /\ q <> p)) s) w <->
   world_content s w /\ defined_true (only_csm p FSV alts) w).
Proof.
  intros supported included stable.
  rewrite (rv_static_bridge W D p alts s w supported).
  rewrite (exclusive_observation W p FSV alts w stable). tauto.
Qed.
End Krifka.

Check background_image. Print Assumptions background_image.
Check alternative_list_application. Print Assumptions alternative_list_application.
Check additive_observation. Print Assumptions additive_observation.
Check exclusive_observation. Print Assumptions exclusive_observation.
Check true_answer_subset. Print Assumptions true_answer_subset.
Check witness_transport. Print Assumptions witness_transport.
Check licensed_additive. Print Assumptions licensed_additive.
Check two_alternative_ke. Print Assumptions two_alternative_ke.
Check bisyndetic_pair. Print Assumptions bisyndetic_pair.
Check ke_alternative_generation. Print Assumptions ke_alternative_generation.
Check double_implies_dist. Print Assumptions double_implies_dist.
Check mutual_nominals. Print Assumptions mutual_nominals.
(* Exact original KF1 statements, all four already proved in Claude's probe. *)
Check rv_static_bridge. Print Assumptions rv_static_bridge.
Check rv_marker_preservation. Print Assumptions rv_marker_preservation.
Check rv_no_alternative_projection. Print Assumptions rv_no_alternative_projection.
Check rv_failed_presupposition. Print Assumptions rv_failed_presupposition.
Check rv_bridge_needs_support. Print Assumptions rv_bridge_needs_support.
Check surviving_assignments. Print Assumptions surviving_assignments.
Check no_alternatives_on_supported_input. Print Assumptions no_alternatives_on_supported_input.
Check krifka_csm_only. Print Assumptions krifka_csm_only.

(* Check on a named statement prints its alias. Expand each here as well
   to put all ordinary premises in the auditable transcript. *)
Print structured_image_statement. Print list_application_statement.
Print additive_erasure_statement. Print exclusive_erasure_statement.
Print question_focus_statement. Print witness_transport_statement.
Print ke_use_statement. Print additive_distribution_statement.
Print bisyndetic_statement. Print alternative_generation_statement.
Print double_entails_distribution_statement. Print mutual_antecedents_statement.
Print original_revised_observation_statement. Print unrestricted_two_distinct_statement.
Print entity_proposition_bridge_statement.
Print static_bridge_statement. Print marker_preservation_statement.
Print no_alternative_projection_statement. Print failed_presupposition_statement.
