Require Export StratificationSpec.
Theorem generation {A D:Type} j P (d:A->D) g : generation_statement j P d g.
Proof.
 split.
 - intros [h c] x. split;[apply h|].
   unfold LocalSR. intro f. induction f as [x [px _]|x y _ hx _ hy];auto.
 - intro e. split.
   + intros x px. now apply e.
   + intros x y px py. apply e,step;now apply e.
Qed.

Section C.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Theorem cover : cover_statement R j.
Proof.
 intros o ha ss joins bin Q x fin.
 pose proof (proj1 o) as rf. pose proof (proj1 (proj2 o)) as tr.
 split.
 - clear fin. intro f. induction f as [x q|x y _ hx _ hy].
   + intros a [_ ax]. exists x;auto.
   + intros a [aa az]. destruct (proj2 (binary_criterion _ _ _ o ha joins) bin a x y aa az) as [ax|ay].
     * destruct (hx a (conj aa ax)) as [u [qu [au ux]]].
       exists u. split;auto. split;auto. apply (tr _ x _ ux). apply (proj1 (joins x y));now left.
     * destruct (hy a (conj aa ay)) as [u [qu [au uy]]].
       exists u. split;auto. split;auto. apply (tr _ y _ uy). apply (proj1 (joins x y));now right.
 - intro cov.
   assert (sandwich:forall u, FinStar j (Atomic R) u -> R u x ->
           exists y, FinStar j Q y /\ R u y /\ R y x).
   { intros u f. induction f as [a aa|u v _ hu _ hv];intro ux.
     - destruct (cov a (conj aa ux)) as [y [qy [ay yx]]].
       exists y. split;[constructor;auto|auto].
     - destruct (joins u v) as [up least].
       destruct (hu (tr _ _ _ (up u (or_introl eq_refl)) ux)) as [s [fs [us sx]]].
       destruct (hv (tr _ _ _ (up v (or_intror eq_refl)) ux)) as [t [ft [vt tx]]].
       destruct (joins s t) as [bound lub].
       exists (j s t). split;[apply step;auto|]. split.
       + apply least. intros z [->| ->].
         * apply (tr _ s _ us). apply bound;now left.
         * apply (tr _ t _ vt). apply bound;now right.
       + apply lub. intros z [->| ->];auto. }
   destruct (sandwich x fin (rf x)) as [y [fy [xy yx]]].
   now rewrite (proj2 (proj2 o) _ _ xy yx).
Qed.

Theorem pairs : pairs_statement R j.
Proof.
 intros dec o ha ss joins bin fin [x px].
 pose proof (proj1 o) as rf. pose proof (proj1 (proj2 o)) as tr.
 assert (lift:forall y z, Plural R y -> R y z -> Plural R z).
 { intros y z [a [b [[aa ay] [[ab by'] ne]]]] yz.
   exists a,b. exact (conj (conj aa (tr _ _ _ ay yz)) (conj (conj ab (tr _ _ _ by' yz)) ne)). }
 split.
 - intros y z py _. apply (lift y _ py). apply (proj1 (joins y z));now left.
 - split.
   + intros z [b [c [bz [cz ne]]]].
     apply (proj2 (cover o ha ss joins bin _ z (fin z))).
     intros a az.
     assert (other:exists u, atoms R z u /\ a<>u).
     { (* constructive choice needs a decidable comparison with b *)
       destruct (dec a b) as [->|neq];[exists c|exists b];auto. }
     destruct other as [u [uz diff]].
     destruct (joins a u) as [up least].
     assert (aj:R a (j a u)) by (apply up;now left).
     assert (uj:R u (j a u)) by (apply up;now right).
     exists (j a u). split.
     * split.
       -- exists a,u. exact (conj (conj (proj1 az) aj) (conj (conj (proj1 uz) uj) diff)).
       -- exists a,u. split;auto. intro w. split.
          ++ intros [aw h]. destruct (proj2 (binary_criterion _ _ _ o ha joins) bin w a u aw h) as [i|i].
             ** left. exact (proj1 az w i).
             ** right. exact (proj1 uz w i).
          ++ intros [->| ->];split;unfold atoms in *;tauto.
     * split;auto. apply least. intros y [->| ->];unfold atoms in *;tauto.
   + intro h. specialize (h x px). unfold LocalSR in h. clear px.
     induction h as [x [[a [b [[aa ax] [[ab bx] ne]]]] atom]|u v _ hu _ hv];auto.
     apply ne. now rewrite (atom a ax),(atom b bx).
Qed.
End C.
Check generation.
Print Assumptions generation.
Check cover.
Print Assumptions cover.
Check pairs.
Print Assumptions pairs.
