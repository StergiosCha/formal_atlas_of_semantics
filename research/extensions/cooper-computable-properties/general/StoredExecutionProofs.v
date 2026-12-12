From General Require Import JointCodec TreeMachine NaturalAdequacy
  RepresentationStatements RepresentationProofs CounterStatements StoredExecution.

Theorem invalid_input_no_run k r : ~input_at k r ->
  forall f fuel, run_stored k f r fuel = None.
Proof.
  intros Invalid f fuel. unfold run_stored.
  destruct (J.projection (S k) r 0) as [[i|h|fs|t|]|] eqn:Field; try reflexivity.
  exfalso. apply Invalid. now exists i.
Qed.

Theorem stored_run : stored_run_statement.
Proof.
  intros k p r out. unfold returns,run_stored.
  destruct (J.projection (S k) r 0) as [[i|h|fs|t|]|] eqn:Field;
    try solve [split; [intros [fuel E]; discriminate|intros [[j E] _]; congruence]].
  rewrite readback. split.
    + intro Run. split; [now exists i|exact Run].
    + intros [_ Run]. exact Run.
Qed.

Theorem executable_domain : executable_domain_statement.
Proof.
  intros k w p Safe r. rewrite <-(input_alignment k w r).
  split.
  - intro InDomain. destruct (Safe r InDomain) as [t [_ Halt]].
    exists (encode_ty t). apply stored_run. now split.
  - intros [out Run]. apply stored_run in Run. exact (proj1 Run).
Qed.

Theorem application_execution : application_execution_statement.
Proof.
  intros k p r t. rewrite stored_application, (stored_run k p r (encode_ty t)).
  split.
  - intros [u [Eq [InDomain [Form Run]]]]. injection Eq as <-. auto.
  - intros [Form [InDomain Run]]. exists t. repeat split; try assumption; apply Form.
Qed.

Theorem executable_counter_graph : executable_counter_graph_statement.
Proof.
  intros k p g Computes r out. rewrite (stored_run k (compile_tree_function p) r out).
  split; intros [InDomain Claim]; split; try exact InDomain.
  - eapply TM.deterministic; [exact Claim|apply compiled_native, Computes, InDomain].
  - rewrite Claim. apply compiled_native, Computes, InDomain.
Qed.
