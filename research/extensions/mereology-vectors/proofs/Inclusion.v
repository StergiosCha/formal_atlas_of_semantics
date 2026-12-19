(* A concrete separation by swapping the two bottom bit positions.
   This is an automorphism of inclusion. It moves the singleton of
   the empty set while fixing the empty set. *)
From Coq Require Import NArith Bool Setoid Lia.
Require Import Mereology Inclusion_spec.
Open Scope N_scope.
Definition index (i:N) := if i=?0 then 1 else if i=?1 then 0 else i.
Definition swap (x:N) :=
 if Bool.eqb (N.testbit x 0) (N.testbit x 1) then x else N.lxor x 3.
Lemma high i : i<>0 -> i<>1 -> N.testbit 3 i=false.
Proof. intros. apply N.bits_above_log2. change (1<i). lia. Qed.
Lemma swap_spec x i : N.testbit (swap x) i=N.testbit x (index i).
Proof.
 unfold swap,index. destruct (N.eq_dec i 0) as [->|n].
 - rewrite (N.eqb_refl 0). destruct (N.testbit x 0) eqn:h0, (N.testbit x 1) eqn:h1;
     cbn [Bool.eqb];try rewrite N.lxor_spec;now rewrite h0.
 - rewrite (proj2 (N.eqb_neq _ _) n).
   destruct (N.eq_dec i 1) as [->|m].
   + rewrite (N.eqb_refl 1). destruct (N.testbit x 0) eqn:h0, (N.testbit x 1) eqn:h1;
       cbn [Bool.eqb];try rewrite N.lxor_spec;now rewrite h1.
   + rewrite (proj2 (N.eqb_neq _ _) m).
     destruct (Bool.eqb _ _);[auto|now rewrite N.lxor_spec,high,xorb_false_r].
Qed.
Lemma index_twice i : index (index i)=i.
Proof.
 destruct (N.eq_dec i 0) as [->|n];[reflexivity|].
 destruct (N.eq_dec i 1) as [->|m];[reflexivity|].
 assert (index i=i) by (unfold index;now rewrite (proj2 (N.eqb_neq _ _) n),(proj2 (N.eqb_neq _ _) m)).
 now rewrite H,H.
Qed.
Lemma swap_twice x : swap (swap x)=x.
Proof. apply N.bits_inj. intro i. now rewrite !swap_spec,index_twice. Qed.
Lemma swap_preserves x y : subset (swap x) (swap y) <-> subset x y.
Proof.
 assert (h:forall u v,subset u v -> subset (swap u) (swap v)).
 { intros u v sub i. unfold member. rewrite !swap_spec. apply sub. }
 split;auto. intro a. apply h in a. now rewrite !swap_twice in a.
Qed.
Lemma update s t : (forall i,t i=swap (s i)) -> forall i x j,put t i (swap x) j=swap (put s i x j).
Proof. intros h i x j. unfold put. destruct (Nat.eqb i j);auto. Qed.
Lemma invariant p : forall s t, (forall i,t i=swap (s i)) -> (sat p s <-> sat p t).
Proof.
 induction p;intros s t h;cbn [sat].
 - rewrite h,h. split;[now intros ->|intro eq;apply (f_equal swap) in eq;now rewrite !swap_twice in eq].
 - now rewrite h,h,swap_preserves.
 - tauto.
 - now rewrite (IHp1 _ _ h),(IHp2 _ _ h).
 - now rewrite (IHp1 _ _ h),(IHp2 _ _ h).
 - now rewrite (IHp1 _ _ h),(IHp2 _ _ h).
 - split;intros all x.
   + specialize (all (swap x)). apply (proj1 (IHp _ _ (update s t h i (swap x)))) in all.
     now rewrite swap_twice in all.
   + apply (proj2 (IHp _ _ (update s t h i x))). apply all.
 - split;intros [x hx].
   + exists (swap x). now apply (proj1 (IHp _ _ (update s t h i x))).
   + exists (swap x). apply (proj2 (IHp _ _ (update s t h i (swap x)))). now rewrite swap_twice.
Qed.
Theorem inclusion_vs_membership : inclusion_statement.
Proof.
 split.
 - split;[unfold subset;auto|]. split;[unfold Trans,subset;eauto|].
   intros x y xy yx. apply N.bits_inj. intro i. apply Bool.eq_true_iff_eq. split;[apply xy|apply yx].
 - split.
   + intros x y. split.
     * intros m z h. unfold member,singleton in h. rewrite N.pow2_bits_eqb,N.eqb_eq in h. now subst.
     * intro h. apply h. apply N.pow2_bits_true.
   + intros [p def]. set (s:=fun i:nat=>N.of_nat i).
     pose proof (invariant p s (fun i=>swap (s i)) (fun _=>eq_refl)) as test.
     rewrite !def in test. change (member 0 1 <-> member 0 2) in test.
     pose proof (proj1 test eq_refl). discriminate.
Qed.
