(* Hovda pp.10-11 and 14-19. Atlas separates the two logical moves. *)
Require Import Mereology.
Definition Weak {A:Type} (R:A->A->Prop) :=
 forall x y, Proper R x y -> exists z, R z y /\ ~Over R x z.
Definition CLM {A:Type} (R:A->A->Prop) := Order R /\ Weak R /\ HasSums (Fu2 R).
Definition Stable {A:Type} := forall x y:A, (~x<>y) -> x=y.
Definition clm_statement :=
 (forall A (R:A->A->Prop), @Stable A -> CLM R -> Tarski R) /\
 ((forall p:Prop,p \/ ~p) -> forall A (R:A->A->Prop), Tarski R -> CLM R).
Example singleton_clm : CLM (fun _ _:unit=>True).
Proof.
 split;[unfold Order,Trans;repeat split;auto;intros [] [];auto|].
 split;[intros [] [] [_ h];contradiction|].
 intros P [x hx]. exists tt. split;[unfold Upper;auto|intros u _;exists x;split;[auto|exists tt;auto]].
Qed.
