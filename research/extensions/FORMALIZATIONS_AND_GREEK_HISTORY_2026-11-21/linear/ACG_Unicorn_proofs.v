(* Two proofs of the unmodified ACG_Unicorn statement checkpoint.
   De Groote, ACL 2001, section 2.3, pp. 254-255: terms (2)-(3),
   L12, L13 and their images. The separation model is an Atlas example. *)
Require Import ACG_Unicorn_spec.
Import ACG_Unicorn.

Theorem unicorn_reading_equations : reading_equations_statement.
Proof.
  intro m.
  split; reflexivity.
Qed.

Theorem unicorn_surface_reflection_fails : surface_reflection_fails_statement.
Proof.
  intro reflects.
  destruct separating_instance as [equal_strings distinct_readings].
  exact (distinct_readings (reflects de_re de_dicto equal_strings separating_model)).
Qed.
