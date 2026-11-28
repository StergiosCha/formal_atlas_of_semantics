(* C9B small review probes, 15 November 2026. Not integrated.
   OUR finite red-table instance of [CL20] section 7.1 p.154 and
   [XLC23] author manuscript example 6 pp.15-16, Appendix C pp.26-27.
   This tests the source-shaped Sigma projection in Set, not just an
   arbitrary injection. It does not formalize source coercion derivations.
   Claude's C9 review lemmas are reused unchanged, not re-proved. *)

Require Import Coq.Logic.JMeq C2_CN_Dual_spec C9_Theorem71_spec_probe.
Require Import C9B_Relational_NOT_spec C9_review_probe_by_Claude.

Module C9BReview.
Definition red (b : bool) : Prop := if b then True else False.
Definition RedTable : Set := {b : bool | red b}.
Definition red_table : RedTable := exist red true I.
Definition table_of : RedTable -> bool := @proj1_sig bool red.

Example redtable_singleton : forall x y : RedTable, x = y.
Proof.
  intros [x px] [y py]. destruct x, y; simpl in *; try contradiction.
  destruct px, py. reflexivity.
Qed.
Example redtable_projection_is_injective : injective table_of.
Proof. intros x y _. exact (redtable_singleton x y). Qed.
Example redtable_has_member_and_nonmember :
  (exists x : bool, red x) /\ (exists x : bool, ~ red x).
Proof. split; [exists true; exact I | exists false; exact (fun p => p)]. Qed.

(* General collapse result instantiated with all premises explicit. *)
Example redtable_conditional_contradiction :
  (forall x : RedTable, JMeq x (table_of x)) ->
  (forall x y : bool, JMeq x y -> x = y) -> False.
Proof.
  intros Hc Hk. apply (review_lib_sigma_two_witnesses bool red Hc Hk).
  - exists true. exact I.
  - exists false. exact (fun p => p).
Qed.

(* In this finite instance, a stronger check needs no collapse premise:
   native type-index elimination transports the singleton property.
   No JMeq_eq, proof irrelevance or classical theorem is used. *)
Example redtable_native_compatibility_impossible :
  ~ (forall x : RedTable, JMeq x (table_of x)).
Proof.
  intro Hc.
  assert (Hbool : forall x y : bool, x = y).
  { exact (match Hc red_table in (@JMeq _ _ T t)
                 return (forall x y : T, x = y)
           with JMeq_refl => redtable_singleton end). }
  discriminate (Hbool true false).
Qed.
Example redtable_source_shaped_axiom_impossible :
  ~ (injective table_of -> forall x : RedTable, JMeq x (table_of x)).
Proof.
  intros H. apply redtable_native_compatibility_impossible.
  exact (H redtable_projection_is_injective).
Qed.

(* Preservation of the relation interface does not preserve native HEq.
   This is a closed separation at the exact C2 native interpretation. *)
Example finite_relation_is_not_native :
  C9B.same_object C9B.Small tt C9B.Large true /\
  ~ native_heq unit tt bool true.
Proof. split; [reflexivity | exact (native_unit_bool_separated tt true)]. Qed.
End C9BReview.

Check C9BReview.redtable_singleton.
Check C9BReview.redtable_projection_is_injective.
Check C9BReview.redtable_has_member_and_nonmember.
Check C9BReview.redtable_conditional_contradiction.
Check C9BReview.redtable_native_compatibility_impossible.
Check C9BReview.redtable_source_shaped_axiom_impossible.
Check C9BReview.finite_relation_is_not_native.
Print Assumptions C9BReview.redtable_singleton.
Print Assumptions C9BReview.redtable_projection_is_injective.
Print Assumptions C9BReview.redtable_has_member_and_nonmember.
Print Assumptions C9BReview.redtable_conditional_contradiction.
Print Assumptions C9BReview.redtable_native_compatibility_impossible.
Print Assumptions C9BReview.redtable_source_shaped_axiom_impossible.
Print Assumptions C9BReview.finite_relation_is_not_native.
