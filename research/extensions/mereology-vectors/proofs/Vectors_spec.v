(* Atlas comparison with Dependent Events and Located Vectors (1 Dec),
   Lemma 1, Proposition 4, and the event layer. Vectors enumerate
   individuals using the equality on A. Count uses all atoms of a sum.
   With P the nominal restriction, each such atom must also satisfy P. *)
From Coq Require Import List Sorting.Permutation Vectors.Vector.
Require Import DVE_Selection DVE_Unification Mereology Link_spec Krifka_spec.
Section Vectors.
Context {A:Type} (R:A->A->Prop).
Definition fuses {n} (v:Vector.t A n) x :=
 AllAtoms R (support v) /\ Fu2 R (support v) x.
Definition distinct {n} (v:Vector.t A n) := List.NoDup (Vector.to_list v).
Definition Count n x := exists l,enumerates (atoms R x) l /\ List.length l=n.
Definition Numeral (P:A->Prop) n x :=
 exists v:Vector.t A n, distinct v /\ fuses v x /\ included (support v) P.
Record Presentation := present {
 size:nat;
 data:Vector.t A size;
 total:A;
 cert:fuses data total
}.
Definition same_members (v w:Presentation) := same_extension (support (data v)) (support (data w)).
End Vectors.
Arguments total {_ _} _.
Arguments data {_ _} _.
Arguments cert {_ _} _.
Definition vector_statement :=
 forall A (R:A->A->Prop), Order R -> HasAtoms R -> Strong R ->
 forall n m (v:Vector.t A n) (w:Vector.t A m) x y,
 fuses R v x -> fuses R w y ->
 (x=y <-> same_extension (support v) (support w)) /\
 (distinct v -> distinct w -> (x=y <-> Permutation (Vector.to_list v) (Vector.to_list w))).
Definition count_statement :=
 forall A (R:A->A->Prop), Order R -> forall n (v:Vector.t A n) x,
 fuses R v x -> (Count R n x <-> distinct v).
Definition observation_statement :=
 forall A (R:A->A->Prop), Order R -> HasAtoms R -> Strong R ->
 forall O (q:Presentation R->O),
 (search_is_test _ _ O (@total A R) q <->
 forall v w,same_members R v w -> q v=q w).
Definition numeral_statement :=
 forall A E (R:A->A->Prop) (S:E->E->Prop) (t:A->E->Prop),
 Order R -> Order S -> HasAtoms S -> Strong S -> UE R S t -> UO R S t ->
 forall P n, Qua S (projects t (Numeral R P n)).
Definition abvec := Vector.of_list (Left::Right::List.nil).
Definition bavec := Vector.of_list (Right::Left::List.nil).
Definition aabvec := Vector.of_list (Left::Left::Right::List.nil).
Example same_but_longer : same_extension (support abvec) (support aabvec) /\ ~distinct aabvec.
Proof.
 split;[intro x;unfold support;simpl;tauto|].
 unfold distinct;simpl. intro h;inversion h;subst. simpl in *. tauto.
Qed.
