(* Cooper (2023), p. 104 (30), A10 p. 406 and A11.2 pp. 409-410.
   A program can supply a unary dependent field through a joint function name
   with the same typed graph. The program and graph comparison are ours. *)
From Coq Require Import List.
From Programmable Require CooperJoint CooperProperty.
From General Require Import RepresentationStatements WitnessPrograms.
From TreeCompat Require MachineObstruction PayloadObstruction.
Module J := CooperJoint.
Module P := CooperProperty.
Module I := MachineObstruction.
Module O := PayloadObstruction.
Import ListNotations.

Definition named_graph_at k f p := forall r y,
  application k (program_value k p) r y <-> J.apply_name f r = Some y.

Definition field_schema l f path base :=
  J.schema (J.extend l (J.by_paths f [path]) base).

Definition named_field_statement := forall k w p f l path base,
  sound_program k p -> named_graph_at k f p ->
  J.fresh l base -> J.formed (J.schema base) (S k) = true ->
  (forall r, J.W (S k) w (J.schema base) r -> J.resolve (S k) r path <> None) ->
  J.introduction k w l base f [path] [J.Arg] /\
  forall r, J.W (S k) w (field_schema l f path base) r <->
    J.W (S k) w (J.schema base) r /\
    exists y x t, J.projection (S k) r l = Some y /\ J.resolve (S k) r path = Some x /\
      J.W (S k) w J.Arg x /\ application k (program_value k p) x (J.code t) /\
      J.W (S k) w t y.

Definition argument_field := J.extend 0 (J.fixed J.Arg) J.no_specs.
Definition dog_evidence_type k := field_schema 1 (J.record_dog (S k)) [0] argument_field.
Definition with_evidence i e :=
  J.record (J.slot 0 (P.argument i) (J.slot 0 e J.no_fields)).

Definition dog_field_statement := forall k w,
  named_graph_at k (J.record_dog (S k)) dog_program /\
  J.introduction k w 1 argument_field (J.record_dog (S k)) [[0]] [J.Arg] /\
  forall i e, J.W (S k) w (dog_evidence_type k) (with_evidence i e) <->
              J.W (S k) w (J.Res i) e.

(* The property at the next order can return this field-bearing type itself. *)
Definition returning_dependent_type_statement := forall k w,
  let t := dog_evidence_type k in
  let p := constant_type t in
  property (S k) (program_value (S k) p) /\
  (forall r, input_at (S k) r -> application (S k) (program_value (S k) p) r (J.code t)) /\
  J.W (S k) w t (with_evidence 0 (P.evidence (J.ind 0))) /\
  (forall e, ~J.W (S k) w t (with_evidence 1 e)).

Definition rank_only_instance mode p :=
  let f := J.id_ind in
  typed_result 1 p (O.self_input mode f) (O.answer_type mode f) /\
  forall w ts, ~J.introduction 0 w 1 (O.base_fields mode f) f [[0]] ts.

Definition actual_unlicensed_outputs_statement :=
  rank_only_instance O.Direct I.direct_machine /\ rank_only_instance O.ViaType I.type_machine.

Example licensed_output_rank k : J.formed (dog_evidence_type k) (S k) = true.
Proof. reflexivity. Qed.
