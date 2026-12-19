(* Comparisons via the December supplement's support and enumerates.
   All types of observations in the fibre test use actual equality. *)
From Coq Require Import Vectors.Vector List Sorting.Permutation Setoid Lia.
Require Import DVE_Unification DVE_Selection Mereology Link_spec AtomicSums
 SumExamples Krifka_spec Krifka Vectors_spec.
Section V.
Context {A:Type} (R:A->A->Prop).
Lemma vector_atoms (ord:Order R) n (v:Vector.t A n) x :
 fuses R v x -> same_extension (atoms R x) (support v).
Proof. intros [all f]. exact (atoms_of_atoms _ ord _ all _ f). Qed.
Lemma realize (ord:Order R) (ha:HasAtoms R) n (v:Vector.t A n) x :
 same_extension (atoms R x) (support v) -> fuses R v x.
Proof.
 intro eq. split;[intros a pa;apply eq in pa;exact (proj1 pa)|].
 destruct (rebuild _ ord ha x) as [up full]. split.
 - intros a pa. apply up. now apply eq.
 - intros y yx. destruct (full y yx) as [a [aa o]]. exists a. split;[now apply eq|auto].
Qed.
(* Existence for every nonempty input uses binary sums alone. *)
Lemma list_sum (ord:Order R) j (bin:BinaryFusion R j) :
 forall l:list A,l<>nil -> exists x,Fu2 R (fun a=>List.In a l) x.
Proof.
 induction l as [|a l ih];[tauto|]. intros _. destruct l as [|b l].
 - exists a. split;[intros u [<-|[]];apply (proj1 ord)|].
   intros y ya. exists a. split;[now left|exists y;split;[apply (proj1 ord)|auto]].
 - destruct (ih ltac:(discriminate)) as [x [up full]].
   destruct (bin a x) as [bound fill]. pose proof (proj1 (proj2 ord)) as tr.
   exists (j a x). split.
   + intros u [<-|h];[apply bound;now left|]. eapply tr;[exact (up _ h)|apply bound;now right].
   + intros y h. destruct (fill _ h) as [u [[->| ->] o]].
     * exists a;split;[now left|auto].
     * destruct o as [w [wy wx]]. destruct (full w wx) as [z [hz [r [rw rz]]]].
       exists z. split;[now right|exists r;split;[exact (tr _ _ _ rw wy)|auto]].
Qed.
Theorem vector_exists (ord:Order R) j (bin:BinaryFusion R j) n (v:Vector.t A n) :
 AllAtoms R (support v) -> (n>0 <-> exists x, fuses R v x).
Proof.
 intro all. pose proof (VectorSpec.length_to_list _ _ v) as len. split.
 - intro pos. assert (ne:Vector.to_list v<>nil) by (intro h;rewrite h in len;simpl in len;lia).
   destruct (list_sum ord _ bin _ ne) as [x fx]. exists x;split;auto.
 - intros [x [_ [_ fill]]]. destruct (fill x (proj1 ord x)) as [a [h _]].
   unfold support in h. destruct (Vector.to_list v);simpl in *;[contradiction|lia].
Qed.
Theorem count_quantized (ord:Order R) (ha:HasAtoms R) (ss:Strong R) n :
 Qua R (Count R n).
Proof.
 intros x y [l [[dl el] ll]] [m [[dm em] lm]] [yx ne].
 assert (ml:List.incl m l).
 { intros a h. apply el. apply em in h. exact (proj1 (proj1 (support_test _ ord ha) ss y x) yx a h). }
 pose proof (@NoDup_length_incl A m l dm ltac:(lia) ml) as back.
 apply ne. apply (same_parts _ ord ha ss). intro a. rewrite <-em,<-el. split;auto.
Qed.
Theorem numeral_count (ord:Order R) (ha:HasAtoms R) P n x :
 Numeral R P n x <-> Count R n x /\ Distributes R P x.
Proof.
 split.
 - intros [v [d [f incl]]]. pose proof (vector_atoms ord _ v x f) as eq. split.
   + exists (Vector.to_list v). split;[split;[exact d|intro a;symmetry;apply eq]|apply VectorSpec.length_to_list].
   + intros a h. apply incl. now apply eq.
 - intros [[l [[dl el] <-]] dis]. exists (Vector.of_list l).
   split;[unfold distinct;now rewrite Vector.to_list_of_list_opp|]. split.
   + apply (realize ord ha). intro a. unfold support. rewrite Vector.to_list_of_list_opp. symmetry;apply el.
   + unfold included,support. rewrite Vector.to_list_of_list_opp. intros a h. apply dis;now apply el.
Qed.
Theorem numeral_quantized (ord:Order R) (ha:HasAtoms R) (ss:Strong R) P n :
 Qua R (Numeral R P n).
Proof.
 intros x y a b. apply (count_quantized ord ha ss n);apply (numeral_count ord ha P);auto.
Qed.
End V.
Theorem fusion_kernel : vector_statement.
Proof.
 intros A R o ha ss n m v w x y h k.
 pose proof (vector_atoms _ o n v x h) as a. pose proof (vector_atoms _ o m w y k) as b.
 unfold same_extension in a,b.
 assert (eq:x=y <-> same_extension (support v) (support w)).
 { rewrite (same_parts _ o ha ss). split;intros test z;[rewrite <-(a z),<-(b z)|rewrite (a z),(b z)];apply test. }
 split;[auto|]. intros dv dw. rewrite eq. split.
 - intro h'. exact (NoDup_Permutation dv dw h').
 - intros perm z. split;unfold support;apply Permutation_in;auto. now symmetry.
Qed.
Theorem distinct_count : count_statement.
Proof.
 intros A R o n v x f. pose proof (vector_atoms _ o _ _ _ f) as eq.
 pose proof (VectorSpec.length_to_list _ _ v) as len. split.
 - intros [l [[d e] h]]. eapply NoDup_incl_NoDup;[exact d|lia|].
   intros a ha. apply e in ha. now apply eq.
 - intro d. exists (Vector.to_list v). split;[split;[auto|intro a;symmetry;apply eq]|auto].
Qed.
Theorem observed_after_fusion : observation_statement.
Proof.
 intros A R o ha ss O q. rewrite <-fibre_constancy. split;intros test v w h;apply test.
 - apply (proj2 (proj1 (fusion_kernel _ _ o ha ss _ _ _ _ _ _ (cert v) (cert w))));auto.
 - apply (proj1 (proj1 (fusion_kernel _ _ o ha ss _ _ _ _ _ _ (cert v) (cert w))));auto.
Qed.

Theorem number_unique A (R:A->A->Prop) n m x :
 Count R n x -> Count R m x -> n=m.
Proof.
 intros [l [e <-]] [k [f <-]]. exact (cardinal_unique _ l k e f).
Qed.
Example reordering_and_repetition :
 fuses sub abvec Both /\ fuses sub bavec Both /\ fuses sub aabvec Both /\
 Count sub 2 Both /\ ~Count sub 3 Both /\
 Vector.hd abvec <> Vector.hd bavec.
Proof.
 assert (a:Atomic sub Left) by (unfold Atomic,sub;intuition congruence).
 assert (b:Atomic sub Right) by (unfold Atomic,sub;intuition congruence).
 pose proof genuinely_plural as c.
 assert (h:fuses sub abvec Both).
 { apply (realize _ pair_order pair_atoms). intros [];unfold atoms,support;cbn;
   unfold sub in *;intuition congruence. }
 assert (two:Count sub 2 Both).
 { apply (distinct_count _ _ pair_order _ _ _ h).
   unfold distinct;cbn;repeat constructor;simpl;intuition discriminate. }
 split;[auto|]. split.
 - apply (realize _ pair_order pair_atoms). intros [];unfold atoms,support;cbn;
   unfold sub in *;intuition congruence.
 - split.
   + apply (realize _ pair_order pair_atoms). intro u.
     transitivity (support abvec u);[apply (vector_atoms _ pair_order _ _ _ h)|apply (proj1 same_but_longer)].
   + split;[auto|]. split;[intro k;pose proof (number_unique _ _ _ _ _ two k);discriminate|discriminate].
Qed.
