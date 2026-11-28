(* Statement checkpoint, 15 November 2026. Not integrated.
   Chatzikyriakidis and Spathas, AMGL36, Thessaloniki, 24 April 2015,
   Bisyndetic Distributive Conjunction and Additive ke under a Diachronic
   Perspective. Source: AUTHOR-SUPPLIED SLIDE TRANSCRIPTION in this chat.
   Slides 6, 13-19, 21. Original slide PDF not inspected for this target.
   Slide numbers below are those in the supplied transcription.
   This talk proposes additive -> bisyndetic. The three-author paper's
   tentative distributive -> additive suggestion is NOT silently replaced.

   Source formulas: slide 6 original and revised additive, slide 18 double
   revised additive, slides 14/18 two-individual distributive reading.
   Our choices: explicit world argument, separate presupposition/assertion
   fields, pointwise conjunction of packets, contextual candidate sets.
   The source's unrestricted existential is recovered by all_candidates.
   The finite atomic DIST interface comes from KE1. It is not the slide's
   unqualified quantification over all subparts, which needs clarification.
   These are statements, not proofs of a diachronic development. *)
From Coq Require Import List Bool.
Require Import AB1_Alternatives_spec KE1_AdditiveKe_spec.
Import ListNotations.
Set Implicit Arguments.

Section DoubleAdditive.
Variables D W : Type.
Variable P : D -> W -> Prop.
Definition all_candidates : D -> Prop := fun _ => True.
Definition antecedent (C : D -> Prop) x w :=
  exists y, C y /\ y <> x /\ P y w.
(* Slide 6. The first version asserts P(x), the revised version also
   asserts the existential that both versions presuppose. *)
Definition original_additive C x : packet W :=
  {| presupposition := antecedent C x; assertion := P x |}.
Definition revised_additive C x : packet W :=
  {| presupposition := antecedent C x;
     assertion := fun w => P x w /\ antecedent C x w |}.
(* Slide 18, with pointwise conjunction of the two predicate meanings. *)
Definition double_additive Cx Cy x y : packet W :=
  {| presupposition := fun w => antecedent Cx x w /\ antecedent Cy y w;
     assertion := fun w =>
       (P x w /\ antecedent Cx x w) /\ (P y w /\ antecedent Cy y w) |}.

Definition original_revised_observation_statement : Prop :=
  forall C x w, defined_true (original_additive C x) w <->
                defined_true (revised_additive C x) w.
Definition double_entails_distribution_statement : Prop :=
  forall Cx Cy x y w, defined_true (double_additive Cx Cy x y) w ->
  DIST P [x; y] w.
(* Slide 19: each named associate supplies the other's existential.
   With contextual restriction, availability must also be displayed. *)
Definition mutual_antecedents_statement : Prop :=
  forall Cx Cy x y w, x <> y -> Cx y -> Cy x ->
  (DIST P [x; y] w <-> defined_true (double_additive Cx Cy x y) w).
Definition unrestricted_two_distinct_statement : Prop :=
  forall x y w, x <> y ->
  (DIST P [x; y] w <->
   defined_true (double_additive all_candidates all_candidates x y) w).
(* The talk distinguishes INDIVIDUAL alternatives, whereas CSM (5b)
   distinguishes PROPOSITION alternatives. This extra condition is local
   to the selected P and C, never a universal injectivity axiom. *)
Definition entity_proposition_bridge_statement : Prop :=
  forall C x w,
  (forall y, C y -> y <> x -> P y <> P x) ->
  (antecedent C x w <->
   exists q, image P C q /\ q <> P x /\ q w).
End DoubleAdditive.

Module Models.
Definition P (x : bool) (_ : unit) := x = true \/ x = false.
Example double_additive_with_mutual_witnesses :
  defined_true (double_additive P (fun _ => True) (fun _ => True) true false) tt.
Proof.
  assert (Ha : antecedent P (fun _ => True) true tt).
  { exists false. repeat split; try exact I; try discriminate. right; reflexivity. }
  assert (Hb : antecedent P (fun _ => True) false tt).
  { exists true. repeat split; try exact I; try discriminate. left; reflexivity. }
  split; [split; assumption |]. split; split; try assumption.
  - left; reflexivity.
  - right; reflexivity.
Qed.
Example restricted_context_blocks_converse :
  DIST P [true; false] tt /\
  ~ defined_true (double_additive P (fun _ => False) (fun _ => True) true false) tt.
Proof.
  split.
  - intros x _. destruct x; [left | right]; reflexivity.
  - intros [[H _] _]. destruct H as [y [H _]]. exact H.
Qed.
Example coincident_associates_do_not_supply_each_other :
  DIST (fun (_ : unit) (_ : unit) => True) [tt; tt] tt /\
  ~ defined_true (double_additive (fun (_ : unit) (_ : unit) => True)
      (fun _ => True) (fun _ => True) tt tt) tt.
Proof.
  split; [intros z Hz; exact I |]. intros [[H _] _].
  destruct H as [[] [_ [H _]]]. apply H. reflexivity.
Qed.
(* Different individuals can have identical proposition meanings.
   Then slide 6's individual condition succeeds but CSM (5b)'s
   proposition-distinctness condition fails for this generated image. *)
Example individual_distinctness_is_not_proposition_distinctness :
  antecedent (fun (_ : bool) (_ : unit) => True) (fun _ => True) true tt /\
  ~ exists q, image (fun (_ : bool) (_ : unit) => True) (fun _ => True) q /\
       q <> (fun _ : unit => True) /\ q tt.
Proof.
  split.
  - exists false. repeat split; try exact I; discriminate.
  - intros [q [[x [_ H]] [Hne _]]]. apply Hne. exact H.
Qed.
End Models.
Check original_revised_observation_statement.
Check double_entails_distribution_statement.
Check mutual_antecedents_statement.
Check unrestricted_two_distinct_statement.
Check entity_proposition_bridge_statement.
Print Assumptions Models.double_additive_with_mutual_witnesses.
Print Assumptions Models.restricted_context_blocks_converse.
Print Assumptions Models.coincident_associates_do_not_supply_each_other.
Print Assumptions Models.individual_distinctness_is_not_proposition_distinctness.
