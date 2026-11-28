(* Bounded scratch probe for Cooper 2023, section 1.4.3.1, (25)-(28).
   Both orders of computing the binary arguments.  This covers arbitrary
   substitutions in HUG_Syntax's variable/constant grammar, arbitrary
   candidate evidence, and every assignment in HUG_Comparison_spec.
   Hypotheses and kernel dependencies printed by the verification driver. *)
Require Import HUG_Syntax HUG_Comparison_spec.

Theorem substitution_paths_and_membership :
  subst_paths_statement /\ event_substitution_statement.
Proof.
  split.
  - intros V W s env a b ba db ev. destruct a, b; reflexivity.
  - intros V W s env a b ba db ev m. destruct a, b; reflexivity.
Qed.
