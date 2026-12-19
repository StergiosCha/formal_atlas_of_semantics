(* Link (1983), reprint pp.130-131 (15)-(19). Our nonzero
   formulation, predicates compared pointwise. FinStar follows the
   Atlas implementation. CompleteStar uses arbitrary inhabited families. *)
Require Import Mereology.
Section Support.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Definition atoms x a := Atomic R a /\ R a x.
Definition Below x y := forall a, atoms x a -> atoms y a.
Definition AllAtoms (P:A->Prop) := forall a,P a -> Atomic R a.
Definition CompleteStar (P:A->Prop) x :=
 exists Q:A->Prop, (exists y,Q y) /\ (forall y,Q y -> P y) /\ Fu2 R Q x.
Inductive FinStar (P:A->Prop) : A->Prop :=
| base : forall x,P x -> FinStar P x
| step : forall x y, FinStar P x -> FinStar P y -> FinStar P (j x y).
Definition Prime := forall a x y, Atomic R a -> R a (j x y) -> R a x \/ R a y.
Definition Distributes (P:A->Prop) x := forall a,atoms x a -> P a.
End Support.
Definition representation_statement :=
 forall A (R:A->A->Prop), HasAtoms R -> Tarski R ->
 (forall x y, R x y <-> Below R x y) /\
 (forall P, AllAtoms R P -> (exists x,P x) -> exists! z, forall a, atoms R z a <-> P a).
Definition prime_statement :=
 forall A (R:A->A->Prop) j, Order R -> HasAtoms R -> Joins R j ->
 (Prime R j <-> BinaryFusion R j).
Definition star_statement :=
 forall A (R:A->A->Prop) j, Order R -> HasAtoms R -> BinaryFusion R j ->
 forall P, AllAtoms R P -> forall z, FinStar j (Atomic R) z ->
 (FinStar j P z <-> Distributes R P z).
Definition complete_star_statement :=
 forall A (R:A->A->Prop), Order R -> HasAtoms R -> forall P, AllAtoms R P ->
 forall z, CompleteStar R P z <-> Distributes R P z.

(* A two-atom domain, also used for events in Krifka's example. *)
Inductive PairSum := Left | Right | Both.
Definition sub (x y:PairSum) := x=y \/ y=Both.
Definition combine x y := match x,y with
 | Left,Left => Left | Right,Right => Right | _,_ => Both end.
Example left_in_sum : atoms sub (combine Left Right) Left.
Proof. split;[intros a [h|h];congruence|now right]. Qed.
Example genuinely_plural : ~Atomic sub Both.
Proof. intro h. specialize (h Left (or_intror eq_refl)). discriminate. Qed.
