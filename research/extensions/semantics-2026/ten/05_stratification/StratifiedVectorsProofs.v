Require Import DVE_Selection DVE_Unification.
Require Import StratifiedVectorsSpec StratificationProofs.

Section V.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Theorem transport : transport_statement R j.
Proof.
 intros t g P present agree.
 assert (eq:forall y,Piece P (fun a=>a) (LiftTest R t) y <->
                      Piece P (fun a=>a) g y).
 { intros y. split.
   - intros [py [n [v [f tv]]]]. split;auto. now apply (agree n v y f).
   - intros [py gy]. split;auto. destruct (present y py) as [n [v f]].
     exists n,v. split;auto. now apply (agree n v y f). }
 split;intros h x px; specialize (h x px);unfold LocalSR in *;clear px;
 induction h as [y p|u v _ hu _ hv];[apply base;apply eq|apply step|apply base;apply eq|apply step];auto.
Qed.

Theorem count_test_correct : count_test_statement R.
Proof.
 intros o dec k n v x f.
 pose proof (vector_atoms _ o _ _ _ f) as e.
 set (l:=List.nodup dec (Vector.to_list v)).
 assert (cnt:Count R (List.length l) x).
 { exists l. split;[split;[apply NoDup_nodup|intro a;unfold l;rewrite nodup_In;symmetry;apply e]|auto]. }
 split;[intro h;rewrite <-h;exact cnt|apply (number_unique _ _ _ _ _ cnt)].
Qed.

Theorem two_count : two_statement R.
Proof.
 clear j. intro x. split.
 - intros [a [b [ne e]]]. exists (a::b::List.nil). split;[split|auto].
   + repeat constructor;simpl;intuition congruence.
   + intro u. rewrite e. simpl. intuition congruence.
 - intros [l [[nd el] len]]. destruct l as [|a [|b [|c l]]];try discriminate.
   exists a,b. split.
   + inversion nd;subst. intro eq. subst. apply H1. now left.
   + intro u. rewrite <-el. simpl. intuition congruence.
Qed.

Theorem cumulative_if_two :
 (forall a b:A,{a=b}+{a<>b}) ->
 Order R -> HasAtoms R -> Strong R -> Joins R j -> BinaryFusion R j ->
 (forall x, FinStar j (Atomic R) x) -> Two (Plural R) -> Cum j (Plural R).
Proof.
 intros dec o ha ss js bin fin tw. split;auto.
 destruct tw as [x [y [px _]]].
 exact (proj1 (pairs R j dec o ha ss js bin fin (ex_intro _ x px))).
Qed.
End V.

Theorem finite_vectors {A:Type} (R:A->A->Prop) j : finite_vectors_statement R j.
Proof.
 intros o ha joins bin x fin. induction fin as [a aa|x y _ hx _ hy].
 - exists 1,(Vector.of_list (a::List.nil)). apply (realize _ o ha). intro u.
   unfold support. simpl. split.
   + intros [_ ua]. left. symmetry. exact (aa u ua).
   + intros [<-|[]]. split;[auto|exact (proj1 o a)].
 - destruct hx as [n [v fv]],hy as [m [w fw]].
   exists (n+m),(Vector.append v w). apply (realize _ o ha). intro u.
   unfold support. rewrite VectorSpec.to_list_append,in_app_iff.
   pose proof (vector_atoms _ o _ _ _ fv u) as ev.
   pose proof (vector_atoms _ o _ _ _ fw u) as ew.
   unfold support in ev,ew. rewrite <-ev,<-ew.
   rewrite (union_support _ (proj1 (proj2 o)) _ _ (bin x y) u).
   split.
   + intros [z [[->| ->] h]];auto.
   + intros [h|h];[exists x|exists y];split;unfold Pair;auto.
Qed.

Theorem vector_pairs {A:Type} (R:A->A->Prop) j : vector_pairs_statement R j.
Proof.
 intros dec o ha ss joins bin fin pl.
 assert (agree:forall n (v:Vector.t A n) x, fuses R v x ->
      (count_test dec 2 n v <-> ExactlyTwo R x)).
 { intros n v x fx. rewrite (two_count R x).
   exact (count_test_correct R o dec 2 n v x fx). }
 apply (proj2 (transport R j _ _ (Plural R)
        (fun x _ => finite_vectors R j o ha joins bin x (fin x)) agree)).
 exact (proj1 (proj2 (pairs R j dec o ha ss joins bin fin pl))).
Qed.

Definition decide_pair (x y:PairSum) : {x=y}+{x<>y}.
Proof. decide equality. Defined.

Example vector_pair_instance :
 USR Link_spec.combine (Plural sub) (fun x=>x)
    (LiftTest sub (count_test decide_pair 2)) /\
 ~USR Link_spec.combine (Plural sub) (fun x=>x) (Atomic sub) /\
 count_test decide_pair 2 3 aabvec.
Proof.
 destruct reordering_and_repetition as [f [_ [g [cnt _]]]].
 assert (pl:Plural sub Both).
 { destruct (proj2 (two_count sub Both) cnt) as [a [b [ne e]]].
   exists a,b. split;[apply e;auto|split;[apply e;auto|auto]]. }
 assert (finite:forall x, FinStar Link_spec.combine (Atomic sub) x).
 { intros [];[apply base|apply base|apply all_people];unfold Atomic,sub;intuition congruence. }
 split.
 - exact (vector_pairs sub Link_spec.combine decide_pair pair_order pair_atoms pair_strong pair_joins pair_binary finite
                 (ex_intro _ Both pl)).
 - split;[|reflexivity].
   exact (proj2 (proj2 (pairs sub Link_spec.combine decide_pair pair_order pair_atoms pair_strong pair_joins pair_binary finite
                 (ex_intro _ Both pl)))).
Qed.
Check transport.
Print Assumptions transport.
Check count_test_correct.
Print Assumptions count_test_correct.
Check two_count.
Print Assumptions two_count.
Check cumulative_if_two.
Print Assumptions cumulative_if_two.
Check finite_vectors.
Print Assumptions finite_vectors.
Check vector_pairs.
Print Assumptions vector_pairs.
Check vector_pair_instance.
Print Assumptions vector_pair_instance.
