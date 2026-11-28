(* C1 proof-round cross-review by Astra, 14 November 2026.
   New review evidence only. No C1 or C2 input is modified.
   The contract assignments check exact statement types, not source fidelity. *)
Require Import List Arith Lia.
Import ListNotations.
Require Import C1_Donkey_Sums_spec C1_Donkey_Sums_spec_probe C1_Donkey_Sums_proofs.
Set Printing Depth 200.

Definition review_contract_card_iff_fin : card_iff_fin_statement := card_iff_fin.
Print card_iff_fin_statement.
Check card_iff_fin.
Print Assumptions card_iff_fin.

Definition review_contract_most_fin_iff_most_p : most_fin_iff_most_p_statement := most_fin_iff_most_p.
Print most_fin_iff_most_p_statement.
Check most_fin_iff_most_p.
Print Assumptions most_fin_iff_most_p.

Definition review_contract_most_p_squashes_sundholm : most_p_squashes_sundholm_statement := most_p_squashes_sundholm.
Print most_p_squashes_sundholm_statement.
Check most_p_squashes_sundholm.
Print Assumptions most_p_squashes_sundholm.

Definition review_contract_most_p_counting : most_p_counting_statement := most_p_counting.
Print most_p_counting_statement.
Check most_p_counting.
Print Assumptions most_p_counting.

Definition review_contract_card_subset_le : card_subset_le_statement := card_subset_le.
Print card_subset_le_statement.
Check card_subset_le.
Print Assumptions card_subset_le.

Definition review_contract_type_valued_fibres_can_increase_cardinality : type_valued_fibres_can_increase_cardinality_statement := type_valued_fibres_can_increase_cardinality.
Print type_valued_fibres_can_increase_cardinality_statement.
Check type_valued_fibres_can_increase_cardinality.
Print Assumptions type_valued_fibres_can_increase_cardinality.

Definition review_contract_every_readings_agree : every_readings_agree_statement := every_readings_agree.
Print every_readings_agree_statement.
Check every_readings_agree.
Print Assumptions every_readings_agree.

Definition review_contract_strong_implies_weak : strong_implies_weak_statement := strong_implies_weak.
Print strong_implies_weak_statement.
Check strong_implies_weak.
Print Assumptions strong_implies_weak.

Definition review_contract_functional_owner_proofs_unique : functional_owner_proofs_unique_statement := functional_owner_proofs_unique.
Print functional_owner_proofs_unique_statement.
Check functional_owner_proofs_unique.
Print Assumptions functional_owner_proofs_unique.

Definition review_contract_weak_collection_counts_owners : weak_collection_counts_owners_statement := weak_collection_counts_owners.
Print weak_collection_counts_owners_statement.
Check weak_collection_counts_owners.
Print Assumptions weak_collection_counts_owners.

Definition review_contract_strong_collection_counts_pairs : strong_collection_counts_pairs_statement := strong_collection_counts_pairs.
Print strong_collection_counts_pairs_statement.
Check strong_collection_counts_pairs.
Print Assumptions strong_collection_counts_pairs.

Definition review_contract_pair_counting_form : pair_counting_form_statement := pair_counting_form.
Print pair_counting_form_statement.
Check pair_counting_form.
Print Assumptions pair_counting_form.

Definition review_contract_strong_counting_form : strong_counting_form_statement := strong_counting_form.
Print strong_counting_form_statement.
Check strong_counting_form.
Print Assumptions strong_counting_form.

Definition review_contract_weak_counting_form : weak_counting_form_statement := weak_counting_form.
Print weak_counting_form_statement.
Check weak_counting_form.
Print Assumptions weak_counting_form.

Definition review_contract_functional_readings_agree : functional_readings_agree_statement := functional_readings_agree.
Print functional_readings_agree_statement.
Check functional_readings_agree.
Print Assumptions functional_readings_agree.

Definition review_contract_ex9_is_exists : ex9_is_exists_statement := ex9_is_exists.
Print ex9_is_exists_statement.
Check ex9_is_exists.
Print Assumptions ex9_is_exists.

Definition review_contract_ex22_is_strong : ex22_is_strong_statement := ex22_is_strong.
Print ex22_is_strong_statement.
Check ex22_is_strong.
Print Assumptions ex22_is_strong.

Definition review_contract_weak_sum_no_projection : weak_sum_no_projection_statement := weak_sum_no_projection.
Print weak_sum_no_projection_statement.
Check weak_sum_no_projection.
Print Assumptions weak_sum_no_projection.

Definition review_contract_truncated_counts_owners : truncated_counts_owners_statement := truncated_counts_owners.
Print truncated_counts_owners_statement.
Check truncated_counts_owners.
Print Assumptions truncated_counts_owners.

Definition review_contract_truncated_strong_counting_form : truncated_strong_counting_form_statement := truncated_strong_counting_form.
Print truncated_strong_counting_form_statement.
Check truncated_strong_counting_form.
Print Assumptions truncated_strong_counting_form.

Definition review_contract_bool_truncation_instance : bool_truncation_instance_statement := bool_truncation_instance.
Print bool_truncation_instance_statement.
Check bool_truncation_instance.
Print Assumptions bool_truncation_instance.

Definition review_contract_mixed_reading_unfolds : mixed_reading_unfolds_statement := mixed_reading_unfolds.
Print mixed_reading_unfolds_statement.
Check mixed_reading_unfolds.
Print Assumptions mixed_reading_unfolds.

Definition review_contract_below_model_instance : below_model_instance_statement := below_model_instance.
Print below_model_instance_statement.
Check below_model_instance.
Print Assumptions below_model_instance.

Definition review_contract_FSig_list_listing : FSig_list_listing_statement := FSig_list_listing.
Print FSig_list_listing_statement.
Check FSig_list_listing.
Print Assumptions FSig_list_listing.

Definition review_contract_injection_is_A_injection : injection_is_A_injection_statement := injection_is_A_injection.
Print injection_is_A_injection_statement.
Check injection_is_A_injection.
Print Assumptions injection_is_A_injection.

Definition review_contract_A_injection_count_not_unique : A_injection_count_not_unique_statement := A_injection_count_not_unique.
Print A_injection_count_not_unique_statement.
Check A_injection_count_not_unique.
Print Assumptions A_injection_count_not_unique.

Definition review_contract_owner_count_by_A_injection : owner_count_by_A_injection_statement := owner_count_by_A_injection.
Print owner_count_by_A_injection_statement.
Check owner_count_by_A_injection.
Print Assumptions owner_count_by_A_injection.

Definition review_contract_forward_realizes_owner_count : forward_realizes_owner_count_statement := forward_realizes_owner_count.
Print forward_realizes_owner_count_statement.
Check forward_realizes_owner_count.
Print Assumptions forward_realizes_owner_count.

(* The majority threshold does not validate Most on an empty domain. *)
Example review_empty_most : forall (A : Type) (P : A -> Prop),
  ~ most_p ([] : list A) P.
Proof.
  intros A P [w [Hnd [Hin [Hsz Hall]]]].
  destruct w as [|x w].
  - cbn in Hsz. lia.
  - exact (Hin x (or_introl eq_refl)).
Qed.

(* Without Q <-> owner, a non-owner can make a universal scope vacuously
   true. This tests why C1's weak_owner_spec premise matters. *)
Definition review_nonowners : list (FW (fun _ : unit => True)) :=
  [exist (fun _ : unit => True) tt I].

Example review_owner_premise_matters :
  most_strong (fun _ _ : unit => False) (fun _ _ : unit => False)
    (fun _ : unit => True) review_nonowners /\
  ~ most_weak (fun _ _ : unit => False) (fun _ _ : unit => False)
    (fun _ : unit => True) review_nonowners.
Proof.
  split.
  - unfold most_strong, most_p. exists review_nonowners. split.
    + constructor. intros []. constructor.
    + split. intros x H. exact H.
      split. cbn. lia.
      intros z _ [y Hy]. exact Hy.
  - intros [w [Hnd [Hin [Hsz Hall]]]].
    destruct w as [|z w].
    + cbn in Hsz. unfold review_nonowners in Hsz. cbn in Hsz. lia.
    + destruct (Hall z (or_introl eq_refl)) as [[y Hy] Hb]. exact Hy.
Qed.

Check bool_model_readings.
Check bool_model_counts.
Check luo_ten_farmers_type_level.
Check three_farmers_type_level.
Check sundholm_model_type_level.
Print Assumptions bool_model_readings.
Print Assumptions bool_model_counts.
Print Assumptions luo_ten_farmers_type_level.
Print Assumptions three_farmers_type_level.
Print Assumptions sundholm_model_type_level.
Print Assumptions review_empty_most.
Print Assumptions review_owner_premise_matters.
