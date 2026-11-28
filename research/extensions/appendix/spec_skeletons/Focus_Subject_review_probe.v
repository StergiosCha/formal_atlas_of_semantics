(* Rule 8. Concrete premises for the two Door examples in Focus_Subject_spec.
   No proof of either general statement is attempted here. *)
Require Focus_Subject_spec.
Module F := Focus_Subject_spec.
Module D := F.Door.

Example ordinary_is_selected :
  D.alternatives D.gate_preserved D.door.
Proof. left. reflexivity. Qed.

Example gate_and_door_differ_for_john :
  D.gate_preserved true <> D.door true.
Proof.
  intro same.
  assert (h : D.door true false).
  { rewrite <- same. exact I. }
  discriminate h.
Qed.

Example positive_forward_compatibility :
  forall q, D.alternatives D.gate_preserved q ->
    @F.VP.peq bool bool q D.door -> q true = D.door true.
Proof.
  intros q [e | e] h.
  - subst q. reflexivity.
  - subst q. discriminate (proj1 (h true false) I).
Qed.

Example positive_converse_premise :
  forall q, D.alternatives D.gate_preserved q -> q true true ->
    ~ @F.VP.peq bool bool q D.door -> q true <> D.door true.
Proof.
  intros q [e | e] _ h.
  - subst q. exfalso. apply h. intros p w. reflexivity.
  - subst q. exact gate_and_door_differ_for_john.
Qed.

Example gate_supplies_a_true_proper_witness :
  D.alternatives D.gate_preserved D.gate_preserved /\
  D.gate_preserved true true /\ ~ @F.VP.peq bool bool D.gate_preserved D.door.
Proof.
  split. { right. reflexivity. }
  split. { exact I. }
  intro h. discriminate (proj1 (h true false) I).
Qed.

Example lost_converse_premise_fails :
  ~ (forall q, D.alternatives D.gate_lost q -> q true true ->
    ~ @F.VP.peq bool bool q D.door -> q true <> D.door true).
Proof.
  intro reflect.
  assert (selected : D.alternatives D.gate_lost D.gate_lost).
  { right. reflexivity. }
  assert (distinct : ~ @F.VP.peq bool bool D.gate_lost D.door).
  { intro h. exact (proj1 (h false true) eq_refl). }
  apply (reflect D.gate_lost selected eq_refl distinct).
  reflexivity.
Qed.

Print Assumptions ordinary_is_selected.
Print Assumptions gate_and_door_differ_for_john.
Print Assumptions positive_forward_compatibility.
Print Assumptions positive_converse_premise.
Print Assumptions gate_supplies_a_true_proper_witness.
Print Assumptions lost_converse_premise_fails.
