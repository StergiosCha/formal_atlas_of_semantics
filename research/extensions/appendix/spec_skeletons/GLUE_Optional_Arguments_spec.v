(*
  GLUE_Optional_Arguments_spec.v | statement checkpoint, 22 November 2026.
  Asudeh and Giorgolo (2012), Flexible Composition for Optional and Derived
  Arguments, LFG12, registered PDF. PDF page numbers count the title page.
  Question: when does an optional lexical premise close the patient of eat?
  Sources: section 4.1, PDF pp. 9-11, (22)-(26), and Figures 6-7, PDF p. 19.
  The lexical meanings and resource labels below implement that fragment.
  Our term representation, usage checker, signed count and test model are
  implementation choices. Only closed Examples are proved at this checkpoint.
*)
From Coq Require Import List Bool Arith.PeanoNat ZArith.
Import ListNotations.

(* Four local Glue labels, as instantiated in Figures 6 and 7. The printed
   p (implicit patient) and c (overt cake) are renamed Obj across sequents.
   Subj and Obj stay different labels even though both denote individuals. *)
Inductive ty := Obj | Subj | Ev | Sent | Arr (a b : ty).
Infix "--o" := Arr (at level 55, right associativity).
Definition patient_frame := Obj --o Subj --o Sent.
Definition event_property := Ev --o Sent.
Definition transitive := Obj --o Subj --o event_property.

Inductive item := Eat | Devour | CloseObj | Kim | Cake | Noon | Past.
Definition item_eq_dec (x y : item) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition items := [Eat; Devour; CloseObj; Kim; Cake; Noon; Past].

(* (23), (26) and Figures 6-7. CloseObj acts after an event is fixed.
   Both examples use the object-first verb in (23). (24) licenses changing
   argument order by an ordinary linear abstraction and application. *)
Definition item_type (l : item) : ty :=
  match l with
  | Eat | Devour => transitive
  | CloseObj => patient_frame --o Subj --o Sent
  | Kim => Subj
  | Cake => Obj
  | Noon => event_property --o event_property
  | Past => event_property --o Sent
  end.

(* Our explicit, exchange-permitting implementation of linear implication.
   Lexical leaves are labelled premises, never automatic structural rules. *)
Inductive var : list ty -> ty -> Type :=
| here {g a} : var (a::g) a
| next {g a b} : var g a -> var (b::g) a.
Inductive term (g : list ty) : ty -> Type :=
| bound {a} : var g a -> term g a
| lex (l : item) : term g (item_type l)
| app {a b} : term g (a --o b) -> term g a -> term g b
| lam (a : ty) {b} : term (a::g) b -> term g (a --o b).
Arguments bound {g a} _.
Arguments lex {g} _.
Arguments app {g a b} _ _.
Arguments lam {g} a {b} _.

Fixpoint position {g a} (v : var g a) : nat :=
  match v with here => 0 | next u => S (position u) end.
Fixpoint uses {g a} (t : term g a) (n : nat) : nat :=
  match t with
  | bound v => if Nat.eqb (position v) n then 1 else 0
  | lex _ => 0
  | app f x => uses f n + uses x n
  | lam _ body => uses body (S n)
  end.
Fixpoint linear_binders {g a} (t : term g a) : bool :=
  match t with
  | bound _ | lex _ => true
  | app f x => linear_binders f && linear_binders x
  | lam _ body => Nat.eqb (uses body 0) 1 && linear_binders body
  end.
Fixpoint leaves {g a} (t : term g a) : list item :=
  match t with
  | bound _ => []
  | lex l => [l]
  | app f x => leaves f ++ leaves x
  | lam _ body => leaves body
  end.

(* Closed proofs consume exactly the supplied multiset and use each bound
   assumption once. This definition does not consult the object balance. *)
Definition licensed {a} (pool : list item) (t : term [] a) : bool :=
  linear_binders t &&
  forallb (fun l => Nat.eqb (count_occ item_eq_dec (leaves t) l)
                             (count_occ item_eq_dec pool l)) items.
Definition derives (pool : list item) (a : ty) : Prop :=
  exists t : term [] a, licensed pool t = true.

Inductive verb := eat | devour.
Definition verb_item (v : verb) := match v with eat => Eat | devour => Devour end.
Definition entry {g} (v : verb) : term g transitive :=
  match v with eat => lex Eat | devour => lex Devour end.
Definition pool_for (v : verb) (overt select_closure : bool) : list item :=
  [verb_item v; Kim; Noon; Past] ++
  (if overt then [Cake] else []) ++ (if select_closure then [CloseObj] else []).
(* The devour entry (26) supplies no closure. Its legal selections below
   always use select_closure=false. No optionality assumption for eat is
   built into derives or into the lexical type of the shared verb. *)

(* Closed proof terms for the printed examples. at_event abstracts over the
   patient and subject after fixing an event, using all three exactly once. *)
Definition at_event (v : verb) : term [Ev] patient_frame :=
  lam Obj (lam Subj
    (app (app (app (entry v) (bound (next here))) (bound here))
         (bound (next (next here))))).
Definition fig6 : term [] Sent :=
  app (lex Past) (app (lex Noon)
    (lam Ev (app (app (lex CloseObj) (at_event eat)) (lex Kim)))).
Definition overt_term (v : verb) : term [] Sent :=
  app (lex Past) (app (lex Noon) (app (app (entry v) (lex Cake)) (lex Kim))).
Definition fig7 := overt_term eat.

Example fig6_licensed : licensed (pool_for eat false true) fig6 = true.
Proof. reflexivity. Qed.
Example fig7_licensed : licensed (pool_for eat true false) fig7 = true.
Proof. reflexivity. Qed.
Example overt_devour_licensed : licensed (pool_for devour true false) (overt_term devour) = true.
Proof. reflexivity. Qed.
Example fig6_with_stray_cake : licensed (pool_for eat true true) fig6 = false.
Proof. reflexivity. Qed.
Example fig7_with_unused_closure : licensed (pool_for eat true true) fig7 = false.
Proof. reflexivity. Qed.
Example unused_bound_assumption :
  licensed [Kim] (lam Ev (lex Kim)) = false.
Proof. reflexivity. Qed.
Example repeated_bound_assumption :
  licensed [] (lam (Ev --o Ev --o Sent) (lam Ev
    (app (app (bound (next here)) (bound here)) (bound here)))) = false.
Proof. reflexivity. Qed.

(* Our signed patient count. Each arrow consumes its domain and produces its
   codomain. The proposed invariant below quantifies over every closed term. *)
Fixpoint obj_charge (a : ty) : Z :=
  match a with
  | Obj => 1%Z
  | Arr dom cod => (obj_charge cod - obj_charge dom)%Z
  | _ => 0%Z
  end.
Definition pool_charge (pool : list item) : Z :=
  fold_right (fun l z => (obj_charge (item_type l) + z)%Z) 0%Z pool.
Definition resource_balance_statement : Prop :=
  forall pool a, derives pool a -> pool_charge pool = obj_charge a.
Definition eat_selection_statement : Prop :=
  forall (overt selected : bool),
    derives (pool_for eat overt selected) Sent <-> selected = negb overt.
Definition devour_selection_statement : Prop :=
  forall overt : bool, derives (pool_for devour overt false) Sent <-> overt = true.
Example four_eat_balances :
  map pool_charge [pool_for eat false false; pool_for eat false true;
                   pool_for eat true false; pool_for eat true true] =
  [(-1)%Z; 0%Z; 0%Z; 1%Z].
Proof. reflexivity. Qed.
Example bare_devour_balance : pool_charge (pool_for devour false false) = (-1)%Z.
Proof. reflexivity. Qed.

(* Interpretation of the lexical constructors, (23), (26), Figures 6-7,
   in an arbitrary event model. cake denotes the contextually fixed referent
   of "the cake". We do not implement the iota-description's presupposition. *)
Record model := {
  ind : Type; event : Type; kim : ind; cake : ind;
  eating : event -> Prop; devouring : event -> Prop;
  agent : event -> ind; patient : event -> ind;
  food_for : ind -> ind -> Prop; at_noon : event -> Prop; past : event -> Prop
}.
Fixpoint value (m : model) (a : ty) : Type :=
  match a with
  | Obj | Subj => ind m
  | Ev => event m
  | Sent => Prop
  | Arr dom cod => value m dom -> value m cod
  end.
Definition lexical_value (m : model) (l : item) : value m (item_type l) :=
  match l as l' return value m (item_type l') with
  | Eat => fun y x e => eating m e /\ agent m e = x /\ patient m e = y
  | Devour => fun y x e => devouring m e /\ agent m e = x /\ patient m e = y
  | CloseObj => fun p subject => exists y, p y subject /\ food_for m y subject
  | Kim => kim m
  | Cake => cake m
  | Noon => fun p e => p e /\ at_noon m e
  | Past => fun p => exists e, p e /\ past m e
  end.
Fixpoint environment (m : model) (g : list ty) : Type :=
  match g with [] => unit | a::tail => (value m a * environment m tail)%type end.
Fixpoint lookup {g a} (m : model) (v : var g a) : environment m g -> value m a :=
  match v in var g' a' return environment m g' -> value m a' with
  | here => fun rho => fst rho
  | next u => fun rho => lookup m u (snd rho)
  end.
Fixpoint interpret {g a} (m : model) (t : term g a) : environment m g -> value m a :=
  match t in term _ b return environment m g -> value m b with
  | bound v => lookup m v
  | lex l => fun _ => lexical_value m l
  | app f x => fun rho => interpret m f rho (interpret m x rho)
  | lam _ body => fun rho x => interpret m body (x, rho)
  end.
Definition reading (m : model) (t : term [] Sent) := interpret m t tt.

(* The printed truth conditions independently transcribed from the bottom
   lines of Figures 6-7. Preservation is proposed for the two displayed
   derivations. It does not quantify over the readings of arbitrary proofs. *)
Definition fig6_truth (m : model) : Prop :=
  exists e x, eating m e /\ agent m e = kim m /\ patient m e = x /\
    food_for m x (kim m) /\ at_noon m e /\ past m e.
Definition fig7_truth (m : model) : Prop :=
  exists e, eating m e /\ agent m e = kim m /\ patient m e = cake m /\
    at_noon m e /\ past m e.
Definition figure_readings_statement : Prop :=
  forall m, (reading m fig6 <-> fig6_truth m) /\ (reading m fig7 <-> fig7_truth m).

(* Our finite model distinguishes the two readings using a single event. *)
Inductive person_or_thing := kim_i | cake_i | soup_i.
Definition lunch : model := {|
  ind := person_or_thing; event := unit; kim := kim_i; cake := cake_i;
  eating := fun _ => True; devouring := fun _ => False;
  agent := fun _ => kim_i; patient := fun _ => soup_i;
  food_for := fun x y => x = soup_i /\ y = kim_i;
  at_noon := fun _ => True; past := fun _ => True
|}.
Example soup_lunch : reading lunch fig6 /\ ~ reading lunch fig7.
Proof.
  split.
  - exists tt. split.
    + split.
      * exists soup_i. repeat split.
      * exact I.
    + exact I.
  - intros [e [[[ _ [_ impossible]] _] _]]. discriminate.
Qed.

(* A second independent control keeps the overt cake and the eating event.
   Only the source's food-for condition can block the implicit reading. *)
Definition cake_lunch : model := {|
  ind := person_or_thing; event := unit; kim := kim_i; cake := cake_i;
  eating := fun _ => True; devouring := fun _ => False;
  agent := fun _ => kim_i; patient := fun _ => cake_i;
  food_for := fun _ _ => False; at_noon := fun _ => True; past := fun _ => True
|}.
Example cake_without_food_for : reading cake_lunch fig7 /\ ~ reading cake_lunch fig6.
Proof.
  split.
  - exists tt. repeat split.
  - intros [e [[[x [_ no_food]] _] _]]. exact no_food.
Qed.

Print resource_balance_statement.
Print eat_selection_statement.
Print devour_selection_statement.
Print figure_readings_statement.
Check fig6_licensed.
Print Assumptions fig6_licensed.
Check fig7_licensed.
Print Assumptions fig7_licensed.
Check overt_devour_licensed.
Print Assumptions overt_devour_licensed.
Check fig6_with_stray_cake.
Print Assumptions fig6_with_stray_cake.
Check fig7_with_unused_closure.
Print Assumptions fig7_with_unused_closure.
Check unused_bound_assumption.
Print Assumptions unused_bound_assumption.
Check repeated_bound_assumption.
Print Assumptions repeated_bound_assumption.
Check four_eat_balances.
Print Assumptions four_eat_balances.
Check bare_devour_balance.
Print Assumptions bare_devour_balance.
Check soup_lunch.
Print Assumptions soup_lunch.
Check cake_without_food_for.
Print Assumptions cake_without_food_for.
