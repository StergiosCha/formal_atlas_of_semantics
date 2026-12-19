(* Atlas foundations extension. Ackermann codes of hereditarily finite
   sets. Compare Hamkins and Kikuchi, Set-theoretic mereology (2016),
   arXiv:1601.06593, results on definability and the singleton operation.
   Here there is no appeal to a model of ZFC. Zero codes the empty set.
   The previous Infinite_spec.mem uses a different convention at zero. *)
From Coq Require Import NArith.
Require Import Mereology.
Open Scope N_scope.
Definition member (x y:N) := N.testbit y x=true.
Definition subset x y := forall a, member a x -> member a y.
Definition singleton (x:N) := 2^x.
Inductive Formula :=
| Eq (i j:nat) | Sub (i j:nat) | Bottom
| Conj (p q:Formula) | Disj (p q:Formula) | Imp (p q:Formula)
| All (i:nat) (p:Formula) | SomeV (i:nat) (p:Formula).
Definition env := nat->N.
Definition put (s:env) (i:nat) (x:N) : env := fun j=>if Nat.eqb i j then x else s j.
Fixpoint sat (p:Formula) (s:env) : Prop :=
 match p with
 | Eq i j=>s i=s j | Sub i j=>subset (s i) (s j) | Bottom=>False
 | Conj a b=>sat a s /\ sat b s | Disj a b=>sat a s \/ sat b s
 | Imp a b=>sat a s -> sat b s
 | All i a=>forall x,sat a (put s i x)
 | SomeV i a=>exists x,sat a (put s i x)
 end.
Definition inclusion_statement :=
 Order subset /\ (forall x y, member x y <-> subset (singleton x) y) /\
 ~ exists p, forall s:env, sat p s <-> member (s 0%nat) (s 1%nat).
Example membership_intransitive :
 member 0 1 /\ member 1 2 /\ ~member 0 2.
Proof. repeat split;discriminate. Qed.
