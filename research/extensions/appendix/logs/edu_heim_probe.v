(* Read-only probe: prints the checked statements used in the edu dossier.
   It adds no declaration to the repository and is compiled only in the clone. *)
From Coq Require Import List Arith Bool Lia.
From dynamic Require Import Heim1982 Heim1982_Examples Heim1982_Extensions
  Heim1982_Indexed Heim1982_Binding Heim1982_Integration Heim1982_EndToEnd
  Heim1982_Policies.
Set Printing Width 96.

(* --- core definitions the accommodation statements unfold to --- *)
Print File.
Print world_content.
Print negative_result.
Print extension_at.
Print filter.
Print licensed.
Print definite.
Print indefinite.
Print unary.
Print condition_B.

(* --- local against global: definitions --- *)
Print description_body.
Print description_repair.
Print local_result.
Print global_result.
Print RepairSite.
Print selected_negation.
Print at_request.

(* --- local against global: statements --- *)
Check @no_repair_blocks_fresh_description.
Check @selected_local_is_a_valid_run.
Check @selected_global_is_a_valid_run.
Check @local_truth_condition.
Check @global_truth_condition.
Check @local_world_truth.
Check @global_world_truth.
Check @local_global_domain_difference.
Check @local_negation_accommodation.
Check @global_negation_accommodation.

(* --- the two finite models --- *)
Print NegationModels.F.
Print NegationModels.absent.
Print NegationModels.king.
Print NegationModels.lunch.
Print NegationModels.no_lunch.
Check NegationModels.absent_king_local_true_global_false.
Check NegationModels.existing_king_same_truth_different_next_pronoun.
Print RequirementModels.no_king.
Print RequirementModels.lunch.
Print RequirementModels.king_file.
Print RequirementModels.king_body.
Check RequirementModels.local_global_accommodation_differ.

(* --- worlds against assignments --- *)
Print RequirementModels.is_true.
Print RequirementModels.G.
Check RequirementModels.world_preservation_is_not_Sat_preservation.
Check @existentially_supported_introduction_preserves_worlds.
Check @fresh_indefinite_truth.
Print bridge_only.
Print world_safe.
Print assignment_safe.
Print included.
Check @assignment_safe_implies_world_safe.
Check @world_safe_preserves_worlds.
Check @assignment_safe_preserves_every_assignment.
Check @world_safe_characterizes_world_preservation.
Check world_safe_is_strictly_more_permissive.
Check bridge_only_is_strictly_more_permissive.
Check SeparatingModels.same_world_content_different_anaphoric_truth.
Check SeparatingModels.scope_blocks_later_pronoun.
Check @negation_does_not_export.

(* --- assumption queries for the statements the activity relies on --- *)
Print Assumptions local_truth_condition.
Print Assumptions global_truth_condition.
Print Assumptions local_world_truth.
Print Assumptions global_world_truth.
Print Assumptions local_global_domain_difference.
Print Assumptions selected_local_is_a_valid_run.
Print Assumptions selected_global_is_a_valid_run.
Print Assumptions NegationModels.absent_king_local_true_global_false.
Print Assumptions NegationModels.existing_king_same_truth_different_next_pronoun.
Print Assumptions RequirementModels.local_global_accommodation_differ.
Print Assumptions RequirementModels.world_preservation_is_not_Sat_preservation.
Print Assumptions existentially_supported_introduction_preserves_worlds.
Print Assumptions world_safe_characterizes_world_preservation.
Print Assumptions assignment_safe_preserves_every_assignment.
Print Assumptions world_safe_is_strictly_more_permissive.
Print Assumptions SeparatingModels.same_world_content_different_anaphoric_truth.
