(* Question: when do small parts generate exactly P?
   Champollion, Parts of a Whole (OUP 2017), ch.4 pp.94-95 (62)-(64).
   FinStar implements our nonempty finite reading. The remaining tests
   and model conditions after USR are Atlas constructions. *)
Require Export Mereology Link_spec AtomicSums Krifka_spec.
Section SR.
Context {A D:Type} (j:A->A->A) (P:A->Prop) (d:A->D) (g:D->Prop).
Definition Piece y := P y /\ g (d y).
Definition LocalSR := FinStar j Piece.
Definition USR := forall x, P x -> LocalSR x.
Definition generation_statement : Prop :=
 (USR /\ ClosedSum j P) <-> (forall x, P x <-> LocalSR x).
End SR.

Section Cover.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Definition Covered (Q:A->Prop) x :=
 forall a, atoms R x a -> exists y, Q y /\ R a y /\ R y x.
Definition Plural x :=
 exists a b, atoms R x a /\ atoms R x b /\ a<>b.
Definition ExactlyTwo x :=
 exists a b, a<>b /\ forall u, atoms R x u <-> u=a \/ u=b.
Definition cover_statement : Prop :=
 Order R -> HasAtoms R -> Strong R -> Joins R j -> BinaryFusion R j ->
 forall Q x, FinStar j (Atomic R) x ->
 (FinStar j Q x <-> Covered Q x).
Definition pairs_statement : Prop :=
 (forall x y:A, {x=y}+{x<>y}) ->
 Order R -> HasAtoms R -> Strong R -> Joins R j -> BinaryFusion R j ->
 (forall x, FinStar j (Atomic R) x) ->
 (exists x, Plural x) ->
 ClosedSum j Plural /\ USR j Plural (fun x=>x) ExactlyTwo /\
 ~USR j Plural (fun x=>x) (Atomic R).
End Cover.

Example closure_needed :
 USR Link_spec.combine (Atomic sub) (fun x=>x) (Atomic sub) /\
 ~ (forall x, Atomic sub x <->
 LocalSR Link_spec.combine (Atomic sub) (fun y=>y) (Atomic sub) x).
Proof.
 split;[intros x ax;constructor;split;exact ax|].
 intro h. apply genuinely_plural,h.
 apply (step Link_spec.combine _ Left Right);constructor;split;unfold Atomic,sub;intuition congruence.
Qed.
Check closure_needed.
Print Assumptions closure_needed.
