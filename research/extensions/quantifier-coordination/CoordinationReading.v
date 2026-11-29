(* Cross-check against the actual typed Partee/Rooth derivations from
   the previous Atlas checkpoint, section IV.A, Jan. 1982, pp. 7-8. *)
From Coq Require Import List Bool Arith.
Require Import QuantifierCoordination ParteeRooth.

Section Derivations.
Context {U : Type}.
Variable E : list U.
Definition represents (P : U -> Prop) (X : @G.eset U) :=
  forall x, In x E -> (P x <-> X x = true).
(* This interpretation observes the Rocq predicates with Boolean
   representatives on E. All scopes used in the theorem have one.
   No decision procedure from arbitrary propositions to booleans is used. *)
Definition interpret_np (q : @G.quantifier U) : meaning U gq :=
  fun P => exists X, represents P X /\ q X = true.
Definition interpret_verb (v : U -> U -> bool) : meaning U low_tv :=
  fun object subject => v object subject = true.
Definition low_reading q v w subject : Prop :=
  raise_tv (meet U low_tv (interpret_verb v) (interpret_verb w))
    (interpret_np q) subject.
Definition high_reading q v w subject : Prop :=
  meet U high_tv (raise_tv (interpret_verb v)) (raise_tv (interpret_verb w))
    (interpret_np q) subject.

Definition readings_statement : Prop :=
  forall q : @G.quantifier U, G.ExtQ E q -> forall subject : U,
  distributes q <-> forall v w, low_reading q v w subject <-> high_reading q v w subject.
End Derivations.

Definition semantic_classification_statement {U : Type} (E : list U) : Prop :=
  forall q : @G.quantifier U, G.ExtQ E q -> normalized q -> forall subject : U,
    (forall v w, low_reading E q v w subject <-> high_reading E q v w subject) <->
    exists B, nonempty E B /\ generates E B q.

(* Limit of our finite classification, independent of B&C's claims.
   On natural numbers the cofinite quantifier is Prop-valued. For a
   Boolean scope it holds when every value beyond a cutoff is true.
   Its denotation on computable scopes need not itself be decidable. *)
Definition cofinite (X : nat -> bool) := exists k, forall n, k <= n -> X n = true.
Definition infinite_boundary_statement : Prop :=
   cofinite G.full /\ ~ cofinite G.empty /\
   (forall X Y, cofinite (G.inter X Y) <-> cofinite X /\ cofinite Y) /\
   (forall a b X, cofinite (fun n => X (swap Nat.eq_dec a b n)) <-> cofinite X) /\
   ~ exists B : nat -> Prop, forall X, cofinite X <-> forall n, B n -> X n = true.

(* On the infinite carrier this quantifies over simultaneous renamings
   with a named inverse, including those that move infinitely many names. *)
Definition cofinite_renaming_statement : Prop :=
  forall (f inv : nat -> nat), (forall x, inv (f x) = x) ->
  (forall x, f (inv x) = x) -> forall X, cofinite (fun n => X (f n)) <-> cofinite X.
