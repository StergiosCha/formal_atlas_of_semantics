From Coq Require Import List Arith Bool.
From General Require Import JointCodec CodecProofs TreeMachine TreeNumbering RepresentationStatements.
From Programmable Require CooperProperty CooperExistence.
Import ListNotations.

Theorem input_alignment : input_alignment_statement.
Proof. intros k w r; symmetry; apply P.argument_characterization. Qed.
Theorem output_alignment : output_alignment_statement.
Proof. intros k w t; symmetry; apply J.record_universe. Qed.
Theorem readback : readback_statement.
Proof. intros k p. unfold read_value,program_value. rewrite Nat.eqb_refl. apply source_number_round_trip. Qed.
Lemma program_value_injective k p q : program_value k p=program_value k q -> p=q.
Proof. intro E. apply (f_equal (read_value k)) in E. rewrite !readback in E; congruence. Qed.
Lemma program_adequate k p : sound_program k p <-> domain_total k p /\ output_safe k p.
Proof.
 split.
 - intro H. split.
   + intros r R. destruct (H r R) as [t [A B]]. exists (encode_ty t); exact B.
   + intros r out R Run. destruct (H r R) as [t [A B]]. exists t.
     split; [exact A|eapply TM.deterministic; eassumption].
 - intros [T Safe] r R. destruct (T _ R) as [out Run].
   destruct (Safe r out R Run) as [t [A ->]]. exists t; auto.
Qed.
Lemma stored_application k p r y : application k (program_value k p) r y <->
 exists t, y=J.code t /\ typed_result k p r t.
Proof.
 split.
 - intros [q [t [E [-> V]]]]. rewrite readback in E; injection E as <-. eauto.
 - intros [t [-> B]]. exists p,t. split; [apply readback|auto].
Qed.
Lemma stored_property k p : property k (program_value k p) <-> sound_program k p.
Proof.
 split; [intros [q [E Q]]; apply program_value_injective in E; now subst|].
 intro P0; exists p; auto.
Qed.
Theorem fixed_order_representation : fixed_order_representation_statement.
Proof.
 intros k p. rewrite <-program_adequate,stored_property. split; [|tauto]. intro S.
 split; [exact S|]. intros r t; rewrite stored_application. split.
 - intros [u [E B]]. congruence.
 - intro B; exists t; auto.
Qed.

Theorem self_input : self_input_statement.
Proof.
 intros k w i p S. cbv zeta.
 assert (R : input_at k (bearing k i p)) by (exists i; reflexivity).
 split; [apply input_alignment; exact R|]. split; [reflexivity|].
 split; [now apply stored_property|].
 destruct (S _ R) as [t [A Run]]. exists t. split.
 - apply stored_application. exists t. split; [reflexivity|]. split; [exact R|]. split; assumption.
 - now apply output_alignment.
Qed.
Theorem graph_domain : graph_domain_statement.
Proof.
 intros k f [p [-> S]] r; split.
 - intro R. destruct (S _ R) as [t [A Run]]. exists (J.code t).
   apply stored_application. exists t. split; [reflexivity|]. split; [exact R|]. split; assumption.
 - intros [y [q [t [_ [_ [R _]]]]]]. exact R.
Qed.
Theorem graph_unique : graph_unique_statement.
Proof.
 intros em k f r y z [p [t [F [-> [_ [_ H]]]]]] [q [u [G [-> [_ [_ L]]]]]].
 assert (p=q) by congruence. subst q. f_equal.
 apply (proj1 (codec_faithful em)). exact (TM.deterministic _ _ _ _ H L).
Qed.

Theorem exact_represented_graphs : exact_represented_graphs_statement.
Proof.
 intros k G. split.
 - intros [p [Tot [Safe E]]]. exists (program_value k p). split.
   + apply stored_property,program_adequate; auto.
   + intros r y; rewrite stored_application; apply E.
 - intros [f [[p [-> S]] E]]. exists p. apply program_adequate in S as [T Safe].
   split; [exact T|]. split; [exact Safe|]. intros r y. rewrite E,stored_application. reflexivity.
Qed.
