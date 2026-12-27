(* Statement file. Ranta 2004, Grammatical Framework: A Type-Theoretical
   Grammar Formalism, author preprint p.16, sections 4.3-4.4. Ranta's
   Connect is encoded below. All syntax, times, and tests are our choices. *)
Require Import List Arith.
Require mtt_ranta.Ranta.
Import ListNotations.
Set Implicit Arguments.

Section Routes.
Context {City Leg : Type}.
Variables origin dest : Leg -> City.
Variables depart arrive : Leg -> nat.

(* Our input trees retain the grouping of an unchecked abstract term. *)
Inductive plan : Type :=
| direct : Leg -> plan
| change : plan -> plan -> plan.
Fixpoint first (t : plan) : Leg :=
  match t with direct a => a | change l _ => first l end.
Fixpoint final (t : plan) : Leg :=
  match t with direct a => a | change _ r => final r end.

(* Section 4.3. A proof of Before refers to the two services at the
   transfer, including when a subtree is a composite connection. *)
Definition Before (l r : plan) := arrive (final l) < depart (first r).
Inductive Train : City -> City -> plan -> Type :=
| service : forall a, Train (origin a) (dest a) (direct a)
| Connect : forall A B C l r, Train A B l -> Train B C r ->
    Before l r -> Train A C (change l r).

(* Our structural check. *)
Definition transfer (a b : Leg) :=
  dest a = origin b /\ arrive a < depart b.
Fixpoint valid (t : plan) : Prop :=
  match t with
  | direct _ => True
  | change l r => valid l /\ valid r /\ transfer (final l) (first r)
  end.

(* Section 4.4 motivates our separate visible sequence. The first leg
   is kept separately to exclude empty routes without a dummy leg. *)
Fixpoint rest (t : plan) : list Leg :=
  match t with
  | direct _ => []
  | change l r => rest l ++ first r :: rest r
  end.
Definition visible (t : plan) := first t :: rest t.
Fixpoint follows (a : Leg) (xs : list Leg) : Prop :=
  match xs with
  | [] => True
  | b :: ys => transfer a b /\ follows b ys
  end.
Fixpoint ending (a : Leg) (xs : list Leg) : Leg :=
  match xs with [] => a | b :: ys => ending b ys end.
Definition flat (A C : City) (xs : list Leg) : Prop :=
  match xs with
  | [] => False
  | a :: ys => A = origin a /\ C = dest (ending a ys) /\ follows a ys
  end.

Definition adjacency_statement : Prop :=
  forall t, ending (first t) (rest t) = final t /\
            (valid t <-> follows (first t) (rest t)).
(* Atlas Ranta.tequiv supplies two functions, with no proof equality. *)
Definition reconstruction_statement : Type :=
  forall A C t, Ranta.tequiv (Train A C t) (flat A C (visible t)).
Definition regroup_statement : Type :=
  forall t u, visible t = visible u ->
    forall A C, Ranta.tequiv (Train A C t) (Train A C u).
Definition check_statement : Type :=
  (forall a b : City, {a = b} + {a <> b}) ->
  forall A C t, (Train A C t + Ranta.rnot (Train A C t))%type.
End Routes.

(* Ranta's route in section 4.3. Only the first two services and
   their cities come from the text. All other data are ours. *)
Inductive town := Gothenburg | Copenhagen | Hamburg | Berlin.
Inductive train_id := T487 | T36 | Early | Wrong | Onward.
Definition start (a : train_id) :=
  match a with T487 => Gothenburg | Wrong => Berlin | Onward => Hamburg
  | _ => Copenhagen end.
Definition stop (a : train_id) :=
  match a with T487 => Copenhagen | Onward => Berlin | _ => Hamburg end.
Definition leaves (a : train_id) :=
  match a with T487 => 7 | Early => 10 | Onward => 16 | _ => 11 end.
Definition reaches (a : train_id) :=
  match a with T487 => 10 | Onward => 18 | _ => 15 end.
Definition trip := change (direct T487) (direct T36).
Example shown_services : visible trip = [T487;T36].
Proof. reflexivity. Qed.
Example same_words :
  visible (change trip (direct Onward)) =
  visible (change (direct T487) (change (direct T36) (direct Onward))).
Proof. reflexivity. Qed.
