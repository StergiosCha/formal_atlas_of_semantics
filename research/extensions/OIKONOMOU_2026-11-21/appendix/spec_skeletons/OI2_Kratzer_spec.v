(* OI2 interoperability with the pinned Atlas definitions, scoped to
   modal quantification. Oikonomou (26), (70), (74)-(76), pp. 1215,
   1231, 1234. Our correspondence takes the domain as an explicit input.
   Kratzer 1977, Atlas shallow/kratzer2.v, KratzerClean Parts 1-3.
   These are statement types. No identification of desire and modal
   base, epistemic uncertainty, or the treatment of force is assumed. *)
Require Import MontagueFragment kratzer2 OI2_Imperatives_spec.
Import MontagueFragment.MontagueWorldTime KratzerClean.

Definition kratzer_force_bridge_statement : Prop :=
  forall (background : ConversationalBackground) (i : Index)
         (domain : Index -> Prop) (p : t),
    (forall j, domain j <-> kratzer_accessibility background i j) ->
    (possible domain p <-> kratzer_can background p i) /\
    (necessary domain p <-> kratzer_must background p i).

(* Specific nonempty domain represented by the empty list of constraints.
   Identity of these concrete terms checks interoperability by conversion. *)
Example empty_base_can_agrees :
  forall (i : Index) (p : t),
    possible (kratzer_accessibility (fun _ => nil) i) p =
    kratzer_can (fun _ => nil) p i.
Proof. reflexivity. Qed.
Example empty_base_must_agrees :
  forall (i : Index) (p : t),
    necessary (kratzer_accessibility (fun _ => nil) i) p =
    kratzer_must (fun _ => nil) p i.
Proof. reflexivity. Qed.
