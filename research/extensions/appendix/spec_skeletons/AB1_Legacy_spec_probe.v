(* Diagnostic probe ONLY. Do not import this into any clean target.
   Rechecks the already recorded additive_new axiom inconsistency, and
   checks exact conversion of its two usable definition bodies.
   An axiom-free proof of equivalence of definition bodies does not repair
   the legacy module or justify using its other theorems. *)
From Coq Require Import List.
Require Import additive_new AB1_Alternatives_spec.
Module L := additive_new.AlternativeSemantics.

Example old_additive_body : forall C p w,
  L.too_semantics C p w <-> flat_too p (fun q => In q C) w.
Proof. intros; reflexivity. Qed.
Example old_exclusive_body : forall C p w,
  L.only_semantics C p w <-> flat_only p (fun q => In q C) w.
Proof. intros; reflexivity. Qed.
Example old_pointwise_application : forall (X Y : Type)
  (fs : list (X -> Y)) (xs : list X),
  L.pointwise_alt fs xs = flat_map (fun f => map f xs) fs.
Proof. intros X Y fs xs. destruct fs; reflexivity. Qed.
Example legacy_axioms_inconsistent : False.
Proof.
  apply L.john_neq_mary.
  exact (L.predicate_injective (fun _ _ => True) L.john L.mary eq_refl).
Qed.
Print Assumptions old_additive_body.
Print Assumptions old_exclusive_body.
Print Assumptions old_pointwise_application.
Print Assumptions legacy_axioms_inconsistent.
