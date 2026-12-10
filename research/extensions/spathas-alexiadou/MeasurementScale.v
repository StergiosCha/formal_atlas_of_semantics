(* Rational degrees and finite pluralities. The interval representation is
   ours, following Spathas & Alexiadou 2023, (122)-(129), pp. 34-35. *)
From Coq Require Import QArith List Bool.
From model_theoretic Require Import Scale_Structure GQ_Properties.
Open Scope Q_scope.

Definition unit_degree := in_scale TotallyClosed.

(* The domain starts at lo and extends to ceiling, if any. The predicate
   holds from lo through observed. observed is NOT the domain maximum. *)
Record degree_interval := interval {
  lo : Q;
  observed : Q;
  ceiling : option Q
}.

Definition domain_contains (i : degree_interval) (d : Q) : Prop :=
  lo i <= d /\ match ceiling i with Some t => d <= t | None => True end.

Definition true_at (i : degree_interval) (d : Q) : Prop :=
  domain_contains i d /\ d <= observed i.

Definition ordered (i : degree_interval) : bool :=
  Qle_bool 0 (lo i) && Qle_bool (lo i) (observed i) &&
  match ceiling i with Some t => Qle_bool (observed i) t | None => true end.

Inductive endpoint := Bottom | Top.

Definition endpoint_value (side : endpoint) (i : degree_interval) : option Q :=
  match side with Bottom => Some (lo i) | Top => ceiling i end.

(* Undefinedness is observable, including division by zero. *)
Definition positive_ratio (a b : Q) : option Q :=
  if Qlt_le_dec 0 b then Some (a / b) else None.

Definition endpoint_ratio (side : endpoint) (i : degree_interval) : option Q :=
  if ordered i then
    match endpoint_value side i with
    | Some b => positive_ratio (observed i - lo i) b
    | None => None
    end
  else None.

(* Finite pluralities use the Atlas's abstract subsets and cardinalities.
   NoDup makes counting membership independent of repeated enumeration. *)
Record population (A : Type) := {
  members : list A;
  distinct_members : NoDup members
}.
Arguments members {A} _.

Definition count {A} (p : population A) (xs : @eset A) : Q :=
  inject_Z (Z.of_nat (cardl (members p) xs)).

Definition part_of {A} (p : population A) := sub (members p).

Definition scaled_count {A} (p : population A) (xs : @eset A) (k : Q) : Q :=
  count p xs / k.   (* Only used as a measure with a positive k. *)

Definition maximum_on_parts {A} (p : population A) (whole : @eset A)
    (mu : @eset A -> Q) (m : Q) : Prop :=
  (exists x, part_of p x whole /\ mu x == m) /\
  (forall x, part_of p x whole -> mu x <= m).
