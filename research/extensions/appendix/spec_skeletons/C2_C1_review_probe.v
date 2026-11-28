(* C2 cross-review of the C1 statement snapshot, 14 November 2026.
   These counterexamples concern completeness premises, not the computed
   numerical results. No C1 source file is edited. *)
Require Import List Arith Lia.
Import ListNotations.
Require Import C1_Donkey_Sums_spec.

Example C2_review_ten_farmers_not_listing_nat : ~ listing dF10.
Proof.
  intros [_ H]. specialize (H 10).
  unfold dF10 in H. apply in_seq in H. lia.
Qed.

Example C2_review_donkeys_not_listing_nat : ~ listing dD29.
Proof.
  intros [_ H]. specialize (H 29).
  unfold dD29 in H. apply in_seq in H. lia.
Qed.

(* A literal existential owner collection CAN have a closed listing in
   a particular model. This does not supply proof irrelevance in general. *)
Definition C2_review_unit_own (_ _ : unit) : Prop := True.
Definition C2_review_unit_owner : FEx C2_review_unit_own :=
  exist (owner C2_review_unit_own) tt (ex_intro _ tt I).

Example C2_review_literal_existential_listing :
  listing [C2_review_unit_owner].
Proof.
  split.
  - constructor. intro H. inversion H. constructor.
  - intros [x [y H]]. destruct x, y, H. left. reflexivity.
Qed.

Check C2_review_ten_farmers_not_listing_nat.
Print Assumptions C2_review_ten_farmers_not_listing_nat.
Check C2_review_donkeys_not_listing_nat.
Print Assumptions C2_review_donkeys_not_listing_nat.
Check C2_review_literal_existential_listing.
Print Assumptions C2_review_literal_existential_listing.

(* Display the exact premises as well as the global dependency checks. *)
Print card_subset_le_statement.
Print card_bound_needs_unique_proofs_statement.
Print weak_sum_no_projection_statement.
Print pair_counting_form_statement.
Print strong_counting_form_statement.
Print weak_counting_form_statement.
