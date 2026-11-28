(* Philippe de Groote, Towards a Montagovian Account of Dynamics, SALT XVI
   (2006), pp. 1-16. Section 2, p. 3, (1)-(3): discourse and composition.
   Section 3, p. 4, (4)-(5): choice oracles, finite sets and insertion.
   Section 4, p. 10, (43)-(44): the revised indefinite and its restriction.
   Atlas: dynamic.DRT_to_DPL, release 1235ebb. The lift from relations, the
   interpretation of active assignment slots and the finite example are ours.
   Symbolic obligations are Definitions. Only concrete examples are proved. *)

From Coq Require Import List Bool.
From dynamic Require Import DPL DRT_to_DPL.
Import ListNotations.

Module DeGroote_Discourse.

Definition discourse (C : Type) := C -> (C -> Prop) -> Prop.

(* Eq. (3): [[D.S]] e k = [[D]] e (fun f => [[S]] f k). *)
Definition follow {C} (d s : discourse C) : discourse C :=
  fun e k => d e (fun f => s f k).

Definition lift {C} (r : C -> C -> Prop) : discourse C :=
  fun e k => exists f, r e f /\ k f.

Definition rel_seq {C} (r s : C -> C -> Prop) (e g : C) :=
  exists f, r e f /\ s f g.

Definition composition_statement : Prop :=
  forall C (r s : C -> C -> Prop) e k,
  lift (rel_seq r s) e k <-> follow (lift r) (lift s) e k.

Definition respects_values {sig : signature} (m : model sig)
  (k : G m -> Prop) := forall g h, same m g h -> (k g <-> k h).

Definition atlas_observation_statement : Prop :=
  forall sig (m : model sig) (box : drs sig) f k,
  respects_values m k ->
  (lift (verifies m box) f k <-> lift (sem m (tr box)) f k).

(* A closed nonidentity instance of eq. (3). Both components inspect or
   change the input, and the final continuation inspects the output. *)
Definition flip (e f : bool) : Prop := f = negb e.
Definition test_true (e f : bool) : Prop := e = true /\ f = e.

Example composition_instance :
  lift (rel_seq flip test_true) false (fun f => f = true) /\
  follow (lift flip) (lift test_true) false (fun f => f = true).
Proof.
  split.
  - exists true. split; [exists true |]; repeat split.
  - exists true. split; [reflexivity | exists true]; repeat split.
Qed.

(* Source p. 4 treats finite sets as a possible choice of context. A
   predicate represents set membership here. Our closed examples generate
   only finite contexts from empty by insertion. *)
Definition context (E : Type) := E -> Prop.
Definition empty_ctx {E} : context E := fun _ => False.
Definition insert {E} (x : E) (e : context E) : context E :=
  fun y => y = x \/ e y.

(* Eq. (43), with contexts concretized as sets. *)
Definition indefinite {E} (n vp : E -> discourse (context E))
  : discourse (context E) :=
  fun e k => exists x, n x e (fun f => vp x (insert x f) k).

Definition static_property {E} (p : E -> Prop) (x : E)
  : discourse (context E) := fun e k => p x /\ k e.
Definition unchanged {C} : discourse C := fun e k => k e.
Definition final_truth {C : Type} : C -> Prop := fun _ => True.

(* The active slot list belongs to the comparison. An Atlas assignment is
   total, including at unused variable numbers. *)
Definition from_slots {E} (active : list Var) (g : Var -> E) : context E :=
  fun x => exists v, In v active /\ g v = x.

(* To compare a pronoun, record when its target slot is accessible and
   which individual the source's oracle returns. These are assumptions
   on a selected reading. No source oracle is defined by this file. *)
Definition selector_agrees {E} (select : context E -> E)
  (active : list Var) (g : Var -> E) (slot : Var) : Prop :=
  In slot active /\ select (from_slots active g) = g slot.

Definition farmer_demo (x : bool) : Prop := x = true.
Definition came_demo (_ : bool) : Prop := True.
Definition someone_came : discourse (context bool) :=
  indefinite (static_property farmer_demo) (static_property came_demo).
Definition next_mentions_true (e : context bool) : Prop := e true.

Example source_final_agreement :
  someone_came empty_ctx final_truth /\
  unchanged (@empty_ctx bool) final_truth.
Proof.
  split; [exists true; repeat split | exact I].
Qed.

Example source_next_distinguishes :
  someone_came empty_ctx next_mentions_true /\
  ~ unchanged empty_ctx next_mentions_true.
Proof.
  split.
  - exists true. split; [reflexivity |]. split; [exact I | left; reflexivity].
  - exact (fun impossible => impossible).
Qed.

Definition demo_model :=
  M_dk bool false farmer_demo (fun _ => False)
    (fun _ _ => False) (fun _ _ => False).
Definition start : G demo_model := fun _ => false.
Definition introduced : G demo_model :=
  fun v => match v with 0 => true | S _ => false end.
Definition intro_box : drs Σ_dk := Box [0] [c_farmer].
Definition skip_box : drs Σ_dk := Box [] [].

Example atlas_intro_witness : verifies demo_model intro_box start introduced.
Proof.
  split.
  - intros [|v] outside.
    + exfalso. apply outside. left. reflexivity.
    + reflexivity.
  - split; [reflexivity | exact I].
Qed.

Example atlas_skip_witness : verifies demo_model skip_box start start.
Proof. split; [intros; reflexivity | exact I]. Qed.

(* Use the released DRT-to-DPL theorem that supplies a pointwise-equal
   output. There is no function-extensionality step in these examples. *)
Example dpl_final_agreement :
  lift (sem demo_model (tr intro_box)) start final_truth /\
  lift (sem demo_model (tr skip_box)) start final_truth.
Proof.
  destruct (drt_to_dpl demo_model intro_box start introduced atlas_intro_witness)
    as [g [first _]].
  destruct (drt_to_dpl demo_model skip_box start start atlas_skip_witness)
    as [h [second _]].
  split; [exists g | exists h]; split; assumption || exact I.
Qed.

Example dpl_next_distinguishes :
  lift (sem demo_model (tr intro_box)) start
    (fun g => next_mentions_true (from_slots [0] g)) /\
  ~ lift (sem demo_model (tr skip_box)) start
    (fun g => next_mentions_true (from_slots [] g)).
Proof.
  split.
  - destruct (drt_to_dpl demo_model intro_box start introduced atlas_intro_witness)
      as [g [result pointwise]].
    exists g. split; [exact result |]. exists 0.
    split; [left; reflexivity |]. symmetry. exact (pointwise 0).
  - intros [g [_ [v [absent _]]]]. exact absent.
Qed.

(* A single continuation on assignments also separates these boxes, with
   the specified start value. This time the empty-box conclusion uses the
   opposite direction of the imported theorem, dpl_to_drt. *)
Definition reads_slot0 (g : G demo_model) : Prop := g 0 = true.

Example same_slot_observer_distinguishes :
  lift (sem demo_model (tr intro_box)) start reads_slot0 /\
  ~ lift (sem demo_model (tr skip_box)) start reads_slot0.
Proof.
  split.
  - destruct (drt_to_dpl demo_model intro_box start introduced atlas_intro_witness)
      as [g [result pointwise]].
    exists g. split; [exact result |]. symmetry. exact (pointwise 0).
  - intros [g [result positive]].
    destruct (dpl_to_drt demo_model skip_box start g result) as [fixed _].
    assert (at_zero : g 0 = false) by (apply (fixed 0); cbn; auto).
    unfold reads_slot0 in positive. rewrite at_zero in positive. discriminate.
Qed.

(* Compare the two implementations at the very same membership observer,
   reflected on the assignment side through the declared slot list. *)
Example cross_representation_instance :
  (someone_came empty_ctx next_mentions_true <->
   lift (sem demo_model (tr intro_box)) start
     (fun g => next_mentions_true (from_slots [0] g))) /\
  (unchanged empty_ctx next_mentions_true <->
   lift (sem demo_model (tr skip_box)) start
     (fun g => next_mentions_true (from_slots [] g))).
Proof.
  destruct source_next_distinguishes as [source_yes source_no].
  destruct dpl_next_distinguishes as [atlas_yes atlas_no].
  split; split; intro observed; auto; contradiction.
Qed.

End DeGroote_Discourse.
