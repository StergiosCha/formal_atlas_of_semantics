(* Statement checkpoint, 21 Nov 2026. Piwek 1998, chapter 3, pp. 43-44,
   (31)-(32). Compare the bounded projection operation in DTS_Resolution.v,
   after Bekki and Mineshima 2017, sections 3.4-3.6, pp. 28-30.
   The map into this particular Atlas telescope and the two-world model
   are ours. *)
From Coq Require Import List.
Require mtt_ranta.DTS_Resolution.
Import ListNotations.
Module R := DTS_Resolution.

Section Room.
Variable E : Type.
Variables Room EnteredByJohn Lamp Chandelier : E -> Prop.
(* Piwek's x, y, z after the first sentence, p. 43. *)
Definition shape := [R.entity; R.evidence; R.evidence].
Definition room_context : R.telescope E shape :=
  R.bind_entity E _ (fun r => R.bind_evidence E _ (Room r) (fun _ =>
    R.bind_evidence E _ (EnteredByJohn r) (fun _ => R.done E))).
Definition Env := R.environment E room_context.
Definition room_of (e : Env) : E := projT1 e.

(* Piwek p. 44: a function supplies an entity from the room and its
   room proof. Another supplies evidence that the resulting entity is
   a lamp. Both are part of the interpreter's background. *)
Variable lamp_of : forall r : E, Room r -> E.
Variable lamp_evidence : forall r h, Lamp (lamp_of r h).
Definition candidate (e : Env) : E :=
  lamp_of (room_of e) (projT1 (projT2 e)).
Definition inferred_lamp (e : Env) : Lamp (candidate e) :=
  lamp_evidence (room_of e) (projT1 (projT2 e)).

(* Our proposition for filling Piwek's two gaps with this entity.
   Keeping both components in sig records the identity of the entity and
   the evidence still required by the descriptive noun. *)
Definition filled (e : Env) :=
  exists pair : {x : E | Chandelier x}, proj1_sig pair = candidate e.

Definition direct_projection_statement : Prop :=
  forall e : Env,
    R.search shape = [0] /\
    nth_error (R.erase E room_context e) 0 = Some (Some (room_of e)).

Definition bridge_completion_statement : Prop :=
  forall e : Env, filled e <-> Chandelier (candidate e).
End Room.

Module Model.
Inductive entity := room | fixture.
Definition room_pred (x : entity) := x = room.
Definition entered (x : entity) := x = room.
Definition lamp (x : entity) := x = fixture.
Definition lamp_of (r : entity) (_ : room_pred r) := fixture.
Definition room_env : Env entity room_pred entered :=
  existT _ room (existT _ eq_refl (existT _ eq_refl tt)).
Definition fixture_evidence (r : entity) (h : room_pred r) :
    lamp (lamp_of r h) := eq_refl.
Definition before_or_after (identified : bool) (x : entity) : Prop :=
  lamp x /\ identified = true.
Definition is_filled (w : bool) :=
  filled entity room_pred entered (before_or_after w) lamp_of room_env.

(* The room is available directly. The inferred fixture is absent from
   the image of the projection search, yet the background supplies it. *)
Example a_function_supplies_another_entity :
  R.resolve shape [0] (R.hole 0) = Some (R.ref 0) /\
  R.erase entity (room_context entity room_pred entered) room_env =
    [Some room; None; None] /\
  candidate entity room_pred entered lamp_of room_env = fixture /\
  lamp (candidate entity room_pred entered lamp_of room_env) /\
  fixture <> room.
Proof.
  split. { reflexivity. } split. { reflexivity. } split. { reflexivity. }
  split. { exact (inferred_lamp entity room_pred entered lamp lamp_of fixture_evidence room_env). }
  discriminate.
Qed.

(* Two interpretations of the same relevant background. The added premise
   selects the world where the fixture is a chandelier. No object is added. *)
Example status_of_the_missing_evidence :
  (forall w x, before_or_after w x -> lamp x) /\
  ~ is_filled false /\ is_filled true.
Proof.
  split. { intros w x [hl _]. exact hl. }
  split.
  - intros [[x [hl impossible]] _]. discriminate impossible.
  - exists (exist _ fixture (conj eq_refl eq_refl)). reflexivity.
Qed.
End Model.
Print direct_projection_statement.
Print bridge_completion_statement.
Print Assumptions Model.a_function_supplies_another_entity.
Print Assumptions Model.status_of_the_missing_evidence.
