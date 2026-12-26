Require Import MurraySpec.
Require Import dynamic.Heim1982 inquisitive.Questions_Partitions.
Set Implicit Arguments.
Section Results.
Context {W D : Type}.
Lemma restriction_content (F : @File W D) p w :
  world_content (restrict F p) w <-> world_content F w /\ p w.
Proof.
  unfold world_content, restrict; simpl; split.
  - intros [g [HF Hp]]; split; [exists g; exact HF|exact Hp].
  - intros [[g HF] Hp]; exists g; split; assumption.
Qed.
Theorem plain_intersection : @plain_intersection_statement W D.
Proof. intros F p w; apply restriction_content. Qed.
Theorem report_commitment : @report_commitment_statement W D.
Proof.
  intros F p e w; unfold accept, report; simpl.
  rewrite !restriction_content; unfold retained; tauto.
Qed.
Theorem english_commitment : @english_commitment_statement W D.
Proof.
  intros F p e diamond w; unfold accept, english; simpl.
  rewrite !restriction_content; tauto.
Qed.
Theorem report_denial : @report_denial_statement W D.
Proof.
  intros F p e d w; unfold deny, accept, direct, report; simpl.
  rewrite !restriction_content; tauto.
Qed.
Theorem direct_denial_impossible : @direct_denial_impossible_statement W D.
Proof.
  intros F p e d w; unfold deny, accept, direct; simpl.
  rewrite !restriction_content; tauto.
Qed.
Theorem english_exclusion : @english_exclusion_statement W D.
Proof.
  intros F p e diamond d H w; unfold deny, accept, direct, english; simpl.
  rewrite !restriction_content; specialize (H w); tauto.
Qed.
Theorem weakening : @weakening_statement W D.
Proof.
  intros F p e diamond H w; unfold accept, direct, english; simpl.
  rewrite !restriction_content; specialize (H w); tauto.
Qed.
Theorem collapse_iff : @collapse_iff_statement W D.
Proof.
  intros F p e; split.
  - intros H w HF He; specialize (H w).
    unfold accept, report, direct in H; simpl in H.
    rewrite !restriction_content in H; tauto.
  - intros H w; specialize (H w).
    unfold accept, report, direct; simpl.
    rewrite !restriction_content; tauto.
Qed.
Theorem file_support : @file_support_statement W D.
Proof.
  intros F p HF w g h Ha; unfold restrict; simpl.
  assert (Hagree : agree (dom F) g h).
  { intros i Hi; apply Ha; left; exact Hi. }
  specialize (HF w g h Hagree); tauto.
Qed.
Theorem content_preserved : @content_preserved_statement W D.
Proof. intros; unfold content_preserved_statement; simpl; tauto. Qed.
End Results.
Theorem polar_control : forall W, @polar_control_statement W.
Proof.
  intros W p; unfold polar, whether.
  apply (proj1 (question_is_partition W)).
Qed.
Check restriction_content. Print Assumptions restriction_content.
Check plain_intersection. Print Assumptions plain_intersection.
Check report_commitment. Print Assumptions report_commitment.
Check english_commitment. Print Assumptions english_commitment.
Check report_denial. Print Assumptions report_denial.
Check direct_denial_impossible. Print Assumptions direct_denial_impossible.
Check english_exclusion. Print Assumptions english_exclusion.
Check weakening. Print Assumptions weakening.
Check content_preserved. Print Assumptions content_preserved.
Check polar_control. Print Assumptions polar_control.
Check loss_survives. Print Assumptions loss_survives.
Check loss_fails_parenthetical. Print Assumptions loss_fails_parenthetical.
Check loss_fails_declaration. Print Assumptions loss_fails_declaration.
Check english_without_win. Print Assumptions english_without_win.
Check win_positive. Print Assumptions win_positive.
Check polar_separates. Print Assumptions polar_separates.

Check collapse_iff. Print Assumptions collapse_iff.
Check file_support. Print Assumptions file_support.
(* Expose premises hidden by statement abbreviations in Check output. *)
Print english_exclusion_statement.
Print weakening_statement.
Print collapse_iff_statement.
Print file_support_statement.
