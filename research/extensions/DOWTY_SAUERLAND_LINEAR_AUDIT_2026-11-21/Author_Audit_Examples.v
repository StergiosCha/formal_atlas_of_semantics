(* A source audit of the descriptions at Linglib daf7d986, NOT, noun
   carriers and the Greek genitive example. Original C2 and C9 interfaces.
   Sources, positions and qualifications in AUTHOR_WORK.md. *)
Require Import C2_CN_Dual_spec C9_Theorem71_spec.
Definition vacant := { x : unit | False }.
Definition inclusion (x : vacant) : unit := proj1_sig x.
Definition eliminate {X : Type} (x : vacant) : X :=
  match proj2_sig x return X with end.
Example proper_empty :
  (exists u : unit, ~ exists x : vacant, inclusion x = u) /\ injective inclusion.
Proof.
  split; [exists tt; intros [x _]; exact (eliminate x) |
          intros x y h; exact (eliminate x)].
Qed.
Example empty_A3 (C : Type) : C9.A3_statement vacant unit C inclusion.
Proof. intros _ p z h x. exact (eliminate x). Qed.
Example empty_A4 (C : Type) : C9.A4_statement vacant unit C inclusion.
Proof. intros _ p h x. exact (eliminate x). Qed.
Example empty_A5 (C : Type) : C9.A5_statement vacant unit C inclusion.
Proof. intros _ p [x _]. exact (eliminate x). Qed.

(* An object of the slice of types over unit is any map to unit. Two
   different maps from the one-element carrier to the Boolean carrier
   give two distinct commuting triangles over unit. *)
Definition carrier_map (_ : bool) := tt.
Example slice_map_can_identify : carrier_map true = carrier_map false /\ true <> false.
Proof. split; [reflexivity | discriminate]. Qed.
Example competing_coercions :
  exists f g : unit -> bool,
  (forall x, carrier_map (f x) = x) /\ (forall x, carrier_map (g x) = x) /\
  f tt <> g tt.
Proof. exists (fun _ => true), (fun _ => false).
       repeat split; try (intros []; reflexivity); discriminate.
Qed.

(* (22), p.286. The two readings are distinct even though the two
   prepositional dependents have the same marking in both analyses. *)
Inductive party := mayor | children.
Definition describes (agent theme : party) :=
  match agent, theme with children, mayor => true | _,_ => false end.
Example reversed_roles_change_truth :
  describes children mayor = true /\ describes mayor children = false.
Proof. split; reflexivity. Qed.
Print Assumptions proper_empty.
Check empty_A3. Print Assumptions empty_A3.
Check empty_A4. Print Assumptions empty_A4.
Check empty_A5. Print Assumptions empty_A5.
Print Assumptions slice_map_can_identify. Print Assumptions competing_coercions.
Print Assumptions reversed_roles_change_truth.


(* Common-carrier reading of DOES as the negation of NOT. The operand
   is true at one representative and false at the other. *)
Definition over_not (P : bool -> Prop) (b : bool) :=
  forall x, carrier_map x = carrier_map b -> ~ P x.
Example image_equality_A1_fails :
  ~ over_not (fun x => x = true) false /\ false <> true.
Proof. split; [intros h; exact (h true eq_refl eq_refl) | discriminate]. Qed.
Print Assumptions image_equality_A1_fails.
