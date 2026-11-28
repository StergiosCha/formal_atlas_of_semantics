(* Piwek 1998, pp. 43-44, (31)-(32); source, assumptions and examples
   are recorded in Piwek_Chandelier_spec.v. *)
Require Import Piwek_Chandelier_spec.

Theorem projection_returns_the_room :
  forall E room entered, direct_projection_statement E room entered.
Proof.
  intros E room entered env. split; reflexivity.
Qed.

Theorem completing_this_lamp_requires_its_chandelier_evidence :
  forall E room entered chandelier supply,
    bridge_completion_statement E room entered chandelier supply.
Proof.
  intros E room entered chandelier supply env. split.
  - intros [[x evidence] same]. cbn in same.
    rewrite <- same. exact evidence.
  - intro evidence. exists (exist _ _ evidence). reflexivity.
Qed.

(* A second possible bridge (Piwek, section 3.4) needs a further
   determination of which lamp is intended. Agreement on the room,
   and even evidence that both candidates are chandeliers, cannot
   determine a unique candidate without another premise. This finite
   interpretation is ours. *)
Module TwoLamps.
Inductive entity := room | ceiling | wall.
Definition is_room (r : entity) := r = room.
Definition entered (r : entity) := r = room.
Definition room_env : Env entity is_room entered :=
  existT _ room (existT _ eq_refl (existT _ eq_refl tt)).
Definition ceiling_supply (r : entity) (_ : is_room r) := ceiling.
Definition wall_supply (r : entity) (_ : is_room r) := wall.
Definition chandelier (x : entity) := x <> room.

Example two_licensed_completions :
  filled entity is_room entered chandelier ceiling_supply room_env /\
  filled entity is_room entered chandelier wall_supply room_env /\
  candidate entity is_room entered ceiling_supply room_env <>
    candidate entity is_room entered wall_supply room_env.
Proof.
  split.
  - apply completing_this_lamp_requires_its_chandelier_evidence. discriminate.
  - split.
    + apply completing_this_lamp_requires_its_chandelier_evidence. discriminate.
    + discriminate.
Qed.
End TwoLamps.
