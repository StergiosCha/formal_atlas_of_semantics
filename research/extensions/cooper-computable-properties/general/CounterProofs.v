From General Require Import JointCodec CodecProofs TreeMachine TreeSimulation Wire NaturalAdequacy
 RepresentationStatements RepresentationProofs EnlargedArrow FixedCalculus CalculusProofs CounterStatements.

Theorem counter_representation : counter_representation_statement.
Proof.
 intros k p g H A q f. assert (Run:forall r,input_at k r ->
     TM.halts q (encode_obj r) (encode_ty (g r))).
 { intros r R; apply compiled_native; auto. }
 assert (S:sound_program k q).
 { intros r R. exists (g r). split; auto. }
 destruct (proj1 (program_adequate k q) S) as [T Safe].
 split; [auto|]. split; [intro w;right;apply stored_property;exact S|]. split.
 - intros r R y;split;[intro HH;eapply TM.deterministic;[exact HH|apply Run;exact R]|intros ->;auto].
 - intros w i r. assert (R:input_at k r) by (exists i;reflexivity).
   assert (B:typed_result k q r (g r)) by (split; [exact R|]; split;auto).
   split;[apply input_alignment;exact R|]. split;[reflexivity|].
   split;[apply stored_application;exists (g r);auto|].
   split;[apply output_alignment;auto|].
   exact (proj1 (proj2 (self_term_correct k w q i T Safe)) (g r) B).
Qed.

Theorem counter_graph : counter_graph_statement.
Proof.
 intros em k p g H A f r y. unfold f. rewrite stored_application.
 split.
 - intros [t [-> [R [_ Run]]]]. split;[exact R|].
   f_equal. apply (proj1 (codec_faithful em)).
   eapply TM.deterministic; [exact Run|apply compiled_native,H,R].
 - intros [R ->]. exists (g r); split; [reflexivity|]. split;[exact R|].
   split;[auto|apply compiled_native,H,R].
Qed.
