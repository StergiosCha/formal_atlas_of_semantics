From November Require Import CooperJoint.

Definition OriginalArg := schema (plain 0 (basic Ind) no_specs).
Definition OriginalPropTy k := arr OriginalArg (rec_univ k).

Theorem original_property_type_empty : forall k w a,
 ~W (S k) w (OriginalPropTy k) a.
Proof.
 intros k w a [_ H]. destruct a as [|f| | |]; try contradiction.
 change (graph (holds OriginalArg (S k) w) (named f)
               (fun _ y => holds (rec_univ k) (S k) w y)) in H.
 destruct H as [D R].
 set (r := record (slot 0 (ind 1) no_fields)).
 assert (input : holds OriginalArg (S k) w r).
 { split; [reflexivity|]. split; [exists (ind 1); split; [reflexivity|exact I]|exact I]. }
 apply D in input. destruct f; try (exfalso; apply input; reflexivity).
 exact (R r r eq_refl).
Qed.

Theorem original_empty_graph_present : forall k w,
 W (S k) w (arr (OriginalPropTy k) void) (named empty_fn).
Proof.
 intros k w. apply (proj2 (proj2 (@arrow_clause (S k) w (OriginalPropTy k) void
   ltac:(simpl; apply PeanoNat.Nat.ltb_lt; auto) eq_refl) (named empty_fn))).
 exists empty_fn. split; [reflexivity|]. split.
 - intro x. split; [intro P; exfalso; exact (@original_property_type_empty k w x P)|].
   intro N; exfalso; apply N. destruct x; reflexivity.
 - intros x y. destruct x; discriminate.
Qed.

Print Assumptions original_property_type_empty.
Print Assumptions original_empty_graph_present.
