(* Atlas comparison proposed here for Champollion (2017), ch.4 p.94
   (64). VectorSums and Vectors_spec supply the independent fusion
   analysis. We add lifting by a witness and a distinct-count test. *)
From Coq Require Export List Vectors.Vector Sorting.Permutation.
Require Export StratificationSpec VectorSums Vectors_spec SumExamples.
Section V.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Definition LiftTest (t:forall n,Vector.t A n->Prop) x :=
 exists n (v:Vector.t A n),fuses R v x /\ t n v.
Definition transport_statement : Prop :=
 forall (t:forall n,Vector.t A n->Prop) (g:A->Prop) (P:A->Prop),
 (forall x,P x -> exists n (v:Vector.t A n), fuses R v x) ->
 (forall n (v:Vector.t A n) x, fuses R v x -> (t n v <-> g x)) ->
 (USR j P (fun x=>x) (LiftTest t) <-> USR j P (fun x=>x) g).
Definition count_test (dec:forall a b:A,{a=b}+{a<>b}) (k:nat) n (v:Vector.t A n) :=
 List.length (List.nodup dec (Vector.to_list v)) = k.
Definition count_test_statement : Prop :=
 Order R -> forall dec k n (v:Vector.t A n) x,
 fuses R v x -> (count_test dec k n v <-> Count R k x).
Definition two_statement : Prop := forall x,ExactlyTwo R x <-> Count R 2 x.
End V.
Example raw_bound_fails :
 Permutation (Vector.to_list abvec) (Vector.to_list bavec) /\
 fuses sub abvec Both /\ fuses sub bavec Both /\ fuses sub aabvec Both /\
 List.length (Vector.to_list abvec) <= 2 /\
 ~ List.length (Vector.to_list aabvec) <= 2.
Proof.
 destruct reordering_and_repetition as [a [b [c _]]].
 split;[apply perm_swap|]. split;auto. split;auto. split;auto.
 simpl. split;[auto|intro h;inversion h;subst;inversion H0;subst;inversion H1].
Qed.

(* Our combined test, with existence of presentations derived from finiteness. *)
Definition finite_vectors_statement {A:Type} (R:A->A->Prop) j : Prop :=
 Order R -> HasAtoms R -> Joins R j -> BinaryFusion R j ->
 forall x, FinStar j (Atomic R) x -> exists n (v:Vector.t A n),fuses R v x.
Definition vector_pairs_statement {A:Type} (R:A->A->Prop) j : Prop :=
 forall dec, Order R -> HasAtoms R -> Strong R -> Joins R j -> BinaryFusion R j ->
 (forall x, FinStar j (Atomic R) x) -> (exists x,Plural R x) ->
 USR j (Plural R) (fun x=>x) (LiftTest R (count_test dec 2)).
Check raw_bound_fails.
Print Assumptions raw_bound_fails.
