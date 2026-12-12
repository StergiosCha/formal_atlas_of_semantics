From Coq Require Import Arith.
From Checkpoint Require Import OwnerStatements OwnerProofs OwnerGraphStatements.

Theorem graph_execution : graph_execution_statement.
Proof.
  intros rows r. rewrite owner_evaluation. unfold selected_record, selection.
  destruct (read_dog r) as [d|]; [destruct (first_hit Nat.eqb d rows) as [[o e]|]|]; reflexivity.
Qed.

Theorem exact_dependent_graph : exact_dependent_graph_statement.
Proof.
  intros w rows; split.
  - intros [Domain [Range _]] d de Dog.
    set (r := dog_record d de).
    destruct (proj1 (Domain r) (canonical_dog _ _ _ Dog)) as [out G].
    destruct (Range _ _ G) as [d' [Key Good]].
    assert (K : read_dog r = Some d) by reflexivity.
    assert (d'=d) by congruence. subst d'.
    destruct G as [_ S]. unfold selected_record,selection in S. rewrite K in S.
    destruct (first_hit Nat.eqb d rows) as [[o e]|] eqn:E; [|discriminate].
    injection S as <-. exists o,e. split; [reflexivity|]. now apply typed_owner in Good.
  - intro Cover. split.
    + intro r. split; [|intros [out [R _]]; exact R].
      intro R. destruct (typed_dog_fields w r R) as [d [de [Key D]]].
      destruct (Cover d de D) as [o [e [Hit Own]]]. exists (owner_record o e).
      split; [exact R|]. unfold selected_record,selection. now rewrite Key,Hit.
    + split.
      * intros r out [R E]. destruct (typed_dog_fields _ _ R) as [d [de [Key D]]].
        destruct (Cover d de D) as [o [e [Hit Own]]].
        unfold selected_record, selection in E. rewrite Key,Hit in E; injection E as <-.
        exists d. split; [exact Key|]. now apply typed_owner.
      * intros r a b [_ A] [_ B]; congruence.
Qed.
