(* Statement checkpoint, 15 November 2026. Not integrated.
   Source fragments: Rooth 1992, consulted preprint pp. 2-5, 10-12,
   equations (2), (9), (25)-(27). Chatzikyriakidis, Michelioudakis and
   Spathas 2015, printed pp. 167-168, (1)-(5).
   Our infrastructure: predicate-valued sets, image, packets separating
   presupposition and assertion, and explicit comparison statements.
   No claim that these structures encode all of any source.
   Every *_statement is ONLY STATED. Closed Examples are instance checks.
   Proposition identity is Coq equality of intensions, NOT equality of
   truth values at the current world. No predicate injectivity is assumed. *)
From Coq Require Import List Bool.
Import ListNotations.
Set Implicit Arguments.

Definition image {X Y : Type} (B : X -> Y) (A : X -> Prop) : Y -> Prop :=
  fun y => exists x, A x /\ y = B x.
Definition subset {X : Type} (A B : X -> Prop) := forall x, A x -> B x.
Definition seteq {X : Type} (A B : X -> Prop) := forall x, A x <-> B x.

(* Rooth's substitution alternatives and Krifka's (background, focus)
   can be compared by this image, once the candidate set has been fixed.
   Recovering the background or candidate labels from the image is NOT
   included. Krifka's proper-alternative restrictions remain an input. *)
Definition structured_image_statement : Prop :=
  forall (X Y : Type) (B : X -> Y) (f : X) A,
  A f -> image B A (B f).
Definition list_application_statement : Prop :=
  forall (X Y : Type) (fs : list (X -> Y)) (xs : list X) y,
  In y (flat_map (fun f => map f xs) fs) <->
  exists f x, In f fs /\ In x xs /\ y = f x.

Section Propositions.
Variable W : Type.
Definition proposition := W -> Prop.
Definition alternatives := proposition -> Prop.
Record packet := { presupposition : W -> Prop; assertion : W -> Prop }.
Definition defined_true (s : packet) w := presupposition s w /\ assertion s w.
(* Comparison-added projection test, not a complete theory of negation. *)
Definition negate (s : packet) : packet :=
  {| presupposition := presupposition s; assertion := fun w => ~ assertion s w |}.

(* CSM (5b), keeping the material before the dot as a presupposition. *)
Definition also (p : proposition) (FSV C : alternatives) : packet :=
  {| presupposition := fun w => subset C FSV /\
       exists q, C q /\ q <> p /\ q w;
     assertion := p |}.
(* CSM (5a), including its positive equality conclusion as printed. *)
Definition only_csm (p : proposition) (FSV C : alternatives) : packet :=
  {| presupposition := fun _ => subset C FSV;
     assertion := fun w => p w /\ forall q, C q -> q w -> q = p |}.
(* The two legacy definitions, abstracted over their old global World.
   Exact conversion to the old constants is checked in a SEPARATE probe.
   Neither legacy file is imported into this clean development. *)
Definition flat_too (p : proposition) (C : alternatives) w :=
  p w /\ exists q, C q /\ q <> p /\ q w.
Definition flat_only (p : proposition) (C : alternatives) w :=
  p w /\ forall q, C q -> q <> p -> ~ q w.
(* Karttunen 1977, pp. 10-11: TRUE answers, not all possible answers. *)
Definition true_answers (C : alternatives) w : alternatives :=
  fun q => C q /\ q w.

Definition additive_erasure_statement : Prop :=
  forall p FSV C w,
  defined_true (also p FSV C) w <-> subset C FSV /\ flat_too p C w.
(* Reverse conversion from exclusion to the printed positive equality
   needs stability of equality on the relevant alternatives. Classical
   logic suffices, but is not imported or silently imposed. *)
Definition exclusive_erasure_statement : Prop :=
  forall p FSV C w,
  (forall q, C q -> ~~ (q = p) -> q = p) ->
  (defined_true (only_csm p FSV C) w <-> subset C FSV /\ flat_only p C w).
Definition question_focus_statement : Prop :=
  forall C FSV w, subset C FSV -> subset (true_answers C w) FSV.
Definition witness_transport_statement : Prop :=
  forall (X : Type) (B : X -> proposition) A f x w,
  A x -> B x <> B f -> B x w ->
  exists q, image B A q /\ q <> B f /\ q w.
End Propositions.

(* A concrete guard against the legacy universal injectivity assumption. *)
Example distinct_labels_can_have_one_meaning :
  true <> false /\
  (fun (_ : bool) (_ : bool) => True) true =
  (fun (_ : bool) (_ : bool) => True) false.
Proof. split; [discriminate | reflexivity]. Qed.

(* Losing the assertion/presupposition split changes a negated reading.
   Here the prejacent is false and there is no additive antecedent. *)
Example negation_does_not_repair_missing_additive_presupposition :
  ~ flat_too (fun _ : unit => False) (fun _ => False) tt /\
  ~ defined_true (negate (also (fun _ : unit => False)
       (fun _ => True) (fun _ => False))) tt.
Proof.
  split.
  - intros [H _]. exact H.
  - intros [[_ [q [H _]]] _]. exact H.
Qed.

Check structured_image_statement.
Check additive_erasure_statement.
Check exclusive_erasure_statement.
Check witness_transport_statement.
Print Assumptions distinct_labels_can_have_one_meaning.
Print Assumptions negation_does_not_repair_missing_additive_presupposition.
