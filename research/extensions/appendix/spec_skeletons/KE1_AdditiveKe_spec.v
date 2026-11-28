(* Statement checkpoint, 15 November 2026. Not integrated.
   Chatzikyriakidis, Michelioudakis and Spathas, Greek Focus Operators
   and Their Associates, consulted pp. 167-179, especially (3)-(5) p.168,
   (11) p.170, (25)-(34) pp.173-175, (37)-(47) pp.176-178.
   Source read in full. See dossier for hash and bibliographic limits.
   Added: binary tree addresses, two-world examples, finite plural atoms,
   and an explicit comparison to distribution. These do not derive the
   historical change, V movement, or the complete Greek clause structure.
   The source's diachronic suggestion remains a suggestion.
   No import of additive_new: its global axioms are not our premises.
   *_statement declarations are only stated. Closed Examples are checked. *)
From Coq Require Import List Bool Arith.
Require Import AB1_Alternatives_spec.
Import ListNotations.
Set Implicit Arguments.

(* OUR finite tree representation of the sisterhood requirement (11).
   Paths address a stipulated base tree, not a string or a derived LF. *)
Inductive tree := Leaf (label : nat) | Branch (left right : tree).
Fixpoint node_at (s : tree) (p : list bool) : option tree :=
  match p, s with
  | [], _ => Some s
  | false :: ps, Branch l _ => node_at l ps
  | true :: ps, Branch _ r => node_at r ps
  | _, _ => None
  end.
Fixpoint siblings (p q : list bool) : bool :=
  match p, q with
  | [b], [c] => negb (Bool.eqb b c)
  | b :: ps, c :: qs => Bool.eqb b c && siblings ps qs
  | _, _ => false
  end.
Definition licensed s p q :=
  (exists x, node_at s p = Some x) /\ (exists y, node_at s q = Some y) /\
  siblings p q = true.
(* Licensing is separate from truth, not a switch making the sentence false. *)
Definition ke_use_statement : Prop :=
  forall W (p : W -> Prop) FSV C tr op_path focus_path w,
  licensed tr op_path focus_path ->
  (defined_true (also p FSV C) w <->
    subset C FSV /\ p w /\ exists q, C q /\ q <> p /\ q w).

(* OUR explicit finite sums. Duplication does not affect universal DIST.
   No existential choice of an arbitrary collective predicate is allowed. *)
Definition DIST {D W : Type} (P : D -> W -> Prop) (atoms : list D) w :=
  forall x, In x atoms -> P x w.
Inductive conjunction_reading := Collective | Distributive.
Definition single_ke {D W : Type} (P : D -> W -> Prop)
  (Collect : list D -> W -> Prop) r atoms w :=
  match r with Collective => Collect atoms w | Distributive => DIST P atoms w end.
Definition double_ke {D W : Type} (P : D -> W -> Prop) atoms w := DIST P atoms w.
Definition two_meanings {D W : Type} (P : D -> W -> Prop) x y :=
  fun q => q = P x \/ q = P y.

(* A source-motivated correspondence of DEFINED TRUTH, not a derivation
   of presupposition from conjunction or a theorem about language change.
   Distinct proposition meanings are required, not injectivity of EVERY P. *)
Definition additive_distribution_statement : Prop :=
  forall (D W : Type) (P : D -> W -> Prop) x y w,
  P x <> P y ->
  (defined_true (also (P x) (two_meanings P x y) (two_meanings P x y)) w
   <-> double_ke P [x; y] w).
Definition bisyndetic_statement : Prop :=
  forall (D W : Type) (P : D -> W -> Prop) x y w,
  double_ke P [x; y] w <-> P x w /\ P y w.
Definition alternative_generation_statement : Prop :=
  forall (D W : Type) (P : D -> W -> Prop) (A : D -> Prop) f,
  A f -> image P A (P f).

(* Stipulated structure for (25): ke [door red]. Licensing the whole
   sister does not license a proper subconstituent, even when stressed. *)
Definition ke_door_red := Branch (Leaf 0) (Branch (Leaf 1) (Leaf 2)).
Example whole_sister_licensed : licensed ke_door_red [false] [true].
Proof. repeat split; try reflexivity; eexists; reflexivity. Qed.
Example embedded_color_not_sister : ~ licensed ke_door_red [false] [true; true].
Proof. intros [_ [_ H]]. discriminate. Qed.
Example embedded_door_not_sister : ~ licensed ke_door_red [false] [true; false].
Proof. intros [_ [_ H]]. discriminate. Qed.
(* If attachment changes, narrow door focus becomes possible: (26). *)
Definition ke_door_then_red := Branch (Branch (Leaf 0) (Leaf 1)) (Leaf 2).
Example reattached_door_licensed : licensed ke_door_then_red [false; false] [false; true].
Proof. repeat split; try reflexivity; eexists; reflexivity. Qed.

Module LiftingExample.
(* x=true is George, x=false is Maria. Both lift individually at w=true.
   At w=false only George does. The meanings remain intensionally distinct. *)
Definition lifted (x w : bool) : Prop := x = true \/ w = true.
Definition C := two_meanings lifted true false.
Example meanings_distinct : lifted false <> lifted true.
Proof.
  intro H. assert (K : lifted true false) by (left; reflexivity).
  rewrite <- H in K. destruct K; discriminate.
Qed.
Example additive_and_distribution_in_same_model :
  defined_true (also (lifted true) C C) true /\ double_ke lifted [true; false] true.
Proof.
  split.
  - split.
    + split; [intros q H; exact H |].
      exists (lifted false). repeat split.
      * right; reflexivity.
      * exact meanings_distinct.
      * right; reflexivity.
    + left; reflexivity.
  - intros x H. right; reflexivity.
Qed.
Example singleton_distribution_does_not_supply_additivity :
  DIST lifted [true] false /\ ~ presupposition (also (lifted true) C C) false.
Proof.
  split.
  - intros x [H | []]. subst x. left; reflexivity.
  - intros [_ [q [[H | H] [Hne Hq]]]].
    + apply Hne; exact H.
    + subst q. destruct Hq; discriminate.
Qed.
(* A collectively true predicate need not be distributively true. *)
Example collective_is_not_bisyndetic :
  single_ke (fun (_ : bool) (_ : unit) => False)
    (fun atoms _ => atoms = [true; false]) Collective [true; false] tt /\
  ~ double_ke (fun (_ : bool) (_ : unit) => False) [true; false] tt.
Proof. split; [reflexivity | intro H; apply (H true); left; reflexivity]. Qed.
End LiftingExample.

Check additive_distribution_statement.
Check ke_use_statement.
Print Assumptions whole_sister_licensed.
Print Assumptions embedded_color_not_sister.
Print Assumptions embedded_door_not_sister.
Print Assumptions reattached_door_licensed.
Print Assumptions LiftingExample.meanings_distinct.
Print Assumptions LiftingExample.additive_and_distribution_in_same_model.
Print Assumptions LiftingExample.singleton_distribution_does_not_supply_additivity.
Print Assumptions LiftingExample.collective_is_not_bisyndetic.
