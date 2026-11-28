(* Two proofs of the unmodified DeGroote_Discourse statement checkpoint.
   De Groote, SALT XVI (2006), section 2, p. 3, (3), gives the continuation
   composition. Its relational instance and the comparison to the Atlas's
   DRT/DPL translation are our results. *)
From dynamic Require Import DPL DRT_to_DPL.
Require Import DeGroote_Discourse_spec.
Import DeGroote_Discourse.

Theorem relational_composition_preserved : composition_statement.
Proof.
  intros C r s e k.
  split.
  - intros [g [[f [first second]] observed]].
    exists f. split.
    + exact first.
    + exists g. split; assumption.
  - intros [f [first [g [second observed]]]].
    exists g. split.
    + exists f. split; assumption.
    + exact observed.
Qed.

Theorem atlas_continuation_preserved : atlas_observation_statement.
Proof.
  intros sig m box f k observer_respects_values.
  split.
  - intros [g [verified observed]].
    destruct (drt_to_dpl m box f g verified) as [h [translated same_values]].
    exists h. split.
    + exact translated.
    + exact (proj1 (observer_respects_values g h same_values) observed).
  - intros [g [translated observed]].
    exists g. split.
    + exact (dpl_to_drt m box f g translated).
    + exact observed.
Qed.
