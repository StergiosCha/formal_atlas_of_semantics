(* Separate audit for the released Link1983 signature and its axioms.
   Source locations in PL_Covers_spec. *)
From Coq Require Import List.
Require Import KE1_AdditiveKe_spec PL_Covers_spec PL_LinkBoundary Mereology Link_spec AtomicSums.
Theorem uniform_agreement : uniform_agreement_statement.
Proof.
 intros A G f r cover group names. split.
 - intros test g. split.
   + intros [cg rg]. apply (proj2 (test (fun u => exists a, In a names /\ f a = u))).
     * intros a ha;exists a;auto.
     * exact cg.
     * exact rg.
   + intros [a [ha <-]]. apply (proj1 (test (fun u => cover u /\ r u group))).
     * intros u hu ru;auto.
     * exact ha.
 - intros eq vp. split.
   + intros all a ha. destruct (proj2 (eq (f a)) (ex_intro _ a (conj ha eq_refl))).
     now apply all.
   + intros all u c h. destruct (proj1 (eq u) (conj c h)) as [a [ha <-]]. now apply all.
Qed.
Theorem link_john_mary : link_john_mary_statement.
Proof.
 intro only. apply (proj2 (uniform_agreement _ _ (fun x:L.Entity=>x) L.part_of L.Atom L.john_and_mary (L.john::L.mary::nil))).
 intro g. split.
 - intros [ag pg]. exists g. simpl. destruct (only g ag pg);auto.
 - intros [a [[e|[e|[]]] eq]];simpl in eq;subst g;subst a.
   + exact (conj L.john_atom L.john_in_plural).
   + split;[exact L.mary_atom|]. apply L.part_of_def.
     unfold L.john_and_mary. rewrite L.sum_assoc, (L.sum_comm L.mary L.john).
     now rewrite <- L.sum_assoc,L.sum_idem.
Qed.
Theorem legacy_star (P:L.Entity->Prop) x :
 L.Star P x <-> FinStar L.sum P x.
Proof.
 split;intro h;induction h;[apply base|apply step|apply L.star_base|apply L.star_sum];auto.
Qed.
Example third_breaks_fusion :
 ~Prime le join /\ ~Fu2 le (Pair john mary) (join john mary).
Proof.
 destruct laws_and_atoms as [_ [_ [_ [_ [_ [_ [at3 _]]]]]]].
 split.
 - intro p. destruct (p third john mary at3 eq_refl);discriminate.
 - intros [_ fill]. destruct (fill third eq_refl) as [x [[->| ->] o]];
   pose proof (atom_overlap le _ _ at3 o);discriminate.
Qed.
