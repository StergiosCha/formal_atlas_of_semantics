(* Common ordered vocabulary. Hovda draft pp.4-9,16-19. Nonempty
   families only in existence axioms. The relation is initially arbitrary. *)
Set Implicit Arguments.
Section Core.
Context {A:Type} (R:A->A->Prop).
Definition Trans := forall x y z, R x y -> R y z -> R x z.
Definition Order := (forall x, R x x) /\ Trans /\ (forall x y, R x y -> R y x -> x=y).
Definition Proper x y := R x y /\ x <> y.
Definition Over x y := exists u, R u x /\ R u y.
Definition Atomic x := forall u, R u x -> u=x.
Definition HasAtoms := forall x, exists a, Atomic a /\ R a x.
Definition Strong := forall y z, (forall x, R x y -> Over x z) -> R y z.
Definition Upper (P:A->Prop) z := forall x, P x -> R x z.
Definition LUB P z := Upper P z /\ forall y, Upper P y -> R z y.
Definition Fu1 (P:A->Prop) t := forall y, Over y t <-> exists x, P x /\ Over y x.
Definition Fu2 P t := Upper P t /\ forall y, R y t -> exists x, P x /\ Over y x.
Definition Filtration := forall (P:A->Prop) z, (exists x,P x) -> LUB P z -> forall y, R y z -> exists x, P x /\ Over y x.
Definition Pair (x y u:A) := u=x \/ u=y.
Definition Joins (j:A->A->A) := forall x y, LUB (Pair x y) (j x y).
Definition BinaryFusion (j:A->A->A) := forall x y, Fu2 (Pair x y) (j x y).
Definition HasSums (F:(A->Prop)->A->Prop) :=
 forall P:A->Prop, (exists x, P x) -> exists z, F P z.
Definition Tarski := Trans /\
 forall P:A->Prop, (exists x, P x) -> exists! z, Fu2 P z.
End Core.
Arguments Pair {_} _ _ _.
Definition hovda_statement := forall A (R:A->A->Prop),
 (Tarski R <-> Order R /\ Strong R /\ HasSums (Fu1 R)) /\
 (Tarski R <-> Order R /\ Strong R /\ Filtration R /\ HasSums (LUB R)).
Definition three_statement := forall A (R:A->A->Prop), Tarski R ->
 forall (P:A->Prop) z, (exists x,P x) -> (Fu1 R P z <-> Fu2 R P z) /\ (Fu2 R P z <-> LUB R P z).

(* Atlas control. Every two elements of this chain overlap. *)
Definition chain (a b:bool) := a=false \/ b=true.
Example overlap_too_weak :
 Fu1 chain (fun b => b=true) false /\ ~ Fu2 chain (fun b => b=true) false.
Proof.
 split.
 - intro y. split;intro h.
   + exists true. split;[auto|exists false;split;left;auto].
   + exists false;split;left;auto.
 - intros [up _]. destruct (up true eq_refl);discriminate.
Qed.
