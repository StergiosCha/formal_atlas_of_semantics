From Coq Require Import Arith Bool.
From Checkpoint Require MachineProofs.
From Programmable Require Import Classifiers CooperJoint CooperExistence CooperProperty PropertySpaceStatements.

Lemma classifier_apply n c r i : projection n r 0=Some (ind i) ->
 apply_name (record_test n c) r = Some (choice_result (C.answer c (observe n r i))).
Proof.
 intros P. destruct r as [j|f|fs|t|]; try discriminate.
 cbn [apply_name]. now rewrite P.
Qed.

Lemma classifier_graph n c r y : apply_name (record_test n c) r=Some y <->
 exists i, projection n r 0=Some (ind i) /\ y=choice_result (C.answer c (observe n r i)).
Proof.
 split.
 - destruct r as [j|f|fs|t|]; try discriminate. cbn [apply_name].
   destruct (projection n (record fs) 0) as [[i|f|other|t|]|] eqn:P; try discriminate.
   intros [= <-]. eauto.
 - intros [i [P ->]]. now apply classifier_apply.
Qed.

Lemma choice_is_type k w b : W (S k) w (rec_univ k) (choice_result b).
Proof. destruct b; apply record_universe; split; [reflexivity|exact I|reflexivity|exact I]. Qed.

Theorem classifier_typed : classifier_typed_statement.
Proof.
 intros k w c. apply (proj2 (arrow_clause (S k) w Arg (rec_univ k) eq_refl
   (proj1 (proj2 (order_universes k w))))).
 exists (record_test (S k) c). split; [reflexivity|]. split.
 - intro r; rewrite test_defined; apply property_domain.
 - intros r y H. apply classifier_graph in H. destruct H as [i [_ ->]]. apply choice_is_type.
Qed.

Theorem coverage : coverage_statement.
Proof.
 intros em p Total. destruct (C.all_total_have_classifier em p Total) as [c R].
 exists c. intros k w. split; [apply classifier_typed|].
 intros r i b P. rewrite (classifier_apply _ _ _ _ P), <-(R _ _).
 split; [intro E; apply choice_result_inj; congruence|intros ->; reflexivity].
Qed.

Theorem classifier_storage : classifier_storage_statement.
Proof.
 intros k w c i; cbv zeta. split.
 - apply argument_characterization; exists i; reflexivity.
 - split.
   + pose proof (classifier_typed k w c) as [F H]. unfold Store,W.
     cbn [formed spec_ok]. rewrite F. split; [reflexivity|]. split; [reflexivity|].
     split; [exists (named (record_test (S k) c));split;[reflexivity|exact H]|exact I].
   + set (x := {| K.individual:=i; K.content:=Some (C.number_of c) |}).
     exists (named (record_test (S k) c)), (C.answer c x). split; [reflexivity|].
     split; [apply classifier_typed|]. split; [reflexivity|].
     split; [apply choice_is_type|apply C.answer_correct].
Qed.

Theorem separating_program : separating_program_statement.
Proof.
 intro em. assert (T : K.total K.has_code).
 { intro r. eexists. apply MachineProofs.inspects_storage. }
 destruct (coverage em K.has_code T) as [c G]. exists c. intros k w.
 destruct (G k w) as [W A]. split; [exact W|]. split.
 - change (apply_name (record_test (S k) c) (argument 0) = Some (choice_result false)).
   apply (proj2 (A (argument 0) 0 false eq_refl)). exists 2; reflexivity.
 - change (apply_name (record_test (S k) c) (carries (S k) 0 c) = Some (choice_result true)).
   apply (proj2 (A (carries (S k) 0 c) 0 true eq_refl)). exists 2; reflexivity.
Qed.

Theorem exact_space : exact_space_statement.
Proof.
 intros k w f. split.
 - intro H. pose proof (proj1 (property_field_input (S k) w 0)) as X.
   apply (proj2 (arrow_clause (S k) w Arg (rec_univ k) eq_refl
      (proj1 (proj2 (order_universes k w))))) in H.
   destruct H as [g [-> [D R]]]. pose proof (proj1 (D _) X) as At.
   destruct g; try (exfalso; apply At; reflexivity).
   + exfalso. specialize (R _ _ (eq_refl : apply_name (id_records order) (argument 0) = Some (argument 0))).
     exact (proj2 R).
   + left. do 2 f_equal. apply dog_domain_determines_order. intro r.
     rewrite <-(D r). apply property_domain.
   + right. exists test. assert (E : order = S k).
     { apply dog_domain_determines_order. intro r.
       rewrite <-(test_defined order test r),<-(D r). apply property_domain. }
     now subst.
 - intros [->|[c ->]]; [apply property_typed|apply classifier_typed].
Qed.

Theorem strict_limit : strict_limit_statement.
Proof.
 intros k w. split.
 - intro r. rewrite argument_characterization. unfold const_ind_record.
   destruct (projection (S k) r 0) as [[i|f|fs|t|]|]; split; intro H;
      try (destruct H as [i E]; discriminate); try (exfalso; apply H; reflexivity).
   + discriminate.
   + now exists i.
 - split.
   + intros r y E. unfold const_ind_record in E.
     destruct (projection (S k) r 0) as [[i|f|fs|t|]|]; try discriminate.
     injection E as <-. apply record_universe. split; [reflexivity|exact I].
   + intros [f [W G]]. specialize (G _ (proj1 (property_field_input (S k) w 0))).
     apply exact_space in W. destruct W as [->|[c ->]]; [discriminate|].
     change (Some (choice_result (C.answer c (K.bare 0))) = Some (code Arg)) in G.
     destruct (C.answer c (K.bare 0)); discriminate.
Qed.
