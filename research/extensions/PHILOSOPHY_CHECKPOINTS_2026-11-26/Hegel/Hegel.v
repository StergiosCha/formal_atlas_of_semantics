(* Statement checkpoint. Phenomenology of Spirit, Sense-certainty, paragraphs
   95-97. Written at night, examined at noon. The two anchoring policies and
   truth-valued observation are ours. See CONNECTION_SPEC.md. *)
From Coq Require Import Bool.
Inductive Words := now_is_night.
Record Token (Time : Type) := write { words : Words; produced : Time }.
Arguments write {Time}. Arguments words {Time}. Arguments produced {Time}.
Inductive Policy := production | encounter.
Definition anchor {Time} (policy : Policy) (t : Token Time) (read_at : Time) :=
  match policy with production => produced t | encounter => read_at end.
Definition interpret {Time} (night : Time -> bool) (policy : Policy)
    (t : Token Time) (read_at : Time) :=
  match words t with now_is_night => night (anchor policy t read_at) end.
Definition fresh {Time} (time : Time) := write now_is_night time.

Definition agreement_iff_statement := forall (Time : Type) (night : Time -> bool) t r,
  interpret night production t r = interpret night encounter t r <->
  night (produced t) = night r.
Definition words_alone_statement := forall (Time : Type) (night : Time -> bool) t u,
  night t <> night u -> ~ exists answer : Words -> bool,
    forall when_, answer (words (fresh when_)) = interpret night production (fresh when_) when_.
Definition fresh_policies_agree_statement := forall (Time : Type) (night : Time -> bool) t,
  interpret night production (fresh t) t = interpret night encounter (fresh t) t.

Inductive Moment := evening | midnight | noon.
Definition is_night t := match t with noon => false | _ => true end.
Definition inscription := fresh midnight.
Example inscription_at_noon :
  interpret is_night production inscription noon = true /\
  interpret is_night encounter inscription noon = false.
Proof. split; reflexivity. Qed.
Example fresh_at_noon :
  words inscription = words (fresh noon) /\
  interpret is_night production (fresh noon) noon = false /\
  interpret is_night encounter (fresh noon) noon = false.
Proof. repeat split. Qed.
Example distinct_nighttimes_agree :
  anchor production (fresh evening) midnight <> anchor encounter (fresh evening) midnight /\
  interpret is_night production (fresh evening) midnight =
    interpret is_night encounter (fresh evening) midnight.
Proof. split; [discriminate | reflexivity]. Qed.
Example same_token_at_production :
  interpret is_night production inscription midnight = true /\
  interpret is_night encounter inscription midnight = true.
Proof. split; reflexivity. Qed.

(* Paragraph 97 prompts a second question about what the utterance picks out.
   An interpretation can select a singular time even when the truth of this
   one sentence is too coarse to recover it. This distinction is ours. *)
Definition time_from_truth_statement := forall (Time : Type) (night : Time -> bool) t u,
  t <> u -> night t = night u -> ~ exists recover : bool -> Time,
    forall r, recover (interpret night encounter (fresh r) r) = anchor encounter (fresh r) r.
Example two_nights_one_truth :
  evening <> midnight /\ is_night evening = is_night midnight /\
  anchor encounter inscription evening = evening /\ anchor encounter inscription midnight = midnight.
Proof. split; [discriminate |]. repeat split. Qed.
