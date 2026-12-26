Require Import JointSpec FibresProofs BranchingProofs.
Require mtt_ranta.Donkey_Sums mtt_ranta.Ranta_GQ.
Import ListNotations.

Lemma all_rows {T:Type} (l:list T) (q:T->bool) :
 at_least l (length l) full q=true <-> forall t,In t l -> q t=true.
Proof.
 unfold at_least. rewrite Nat.leb_le.
 change (length l <= length (filter q l) <-> forall t,In t l -> q t=true).
 induction l as [|x l ih];simpl.
 - split;[tauto|lia].
 - pose proof (filter_length_le q l).
   destruct (q x) eqn:e.
   + split.
     * intros h t [<-|i];[exact e|apply (proj1 ih (le_S_n _ _ h) t i)].
     * intro h. apply le_n_S,ih. intros t i. apply h. now right.
   + split;[lia|intro h;specialize (h x (or_introl eq_refl));congruence].
Qed.

Section Link.
Context {S P F:Type} (ss:list S) (ps:list P) (has:S->P->bool).
Lemma row_threshold s :
 served ps has s <-> at_least ps (majority ps) full (has s)=true.
Proof.
 unfold served,at_least. rewrite Ranta_GQ.most_c_threshold,Nat.leb_le.
 reflexivity.
Qed.
Theorem first_iteration : individual_statement ss ps has.
Proof.
 intros [_ enum]. unfold individual,iterated. rewrite all_rows. split.
 - intros h s _. apply row_threshold,h.
 - intros h s. apply row_threshold,h,enum.
Qed.

Theorem shared_first : Donkey_Sums.listing ss -> shared ss ps has -> first ps has.
Proof.
 intros ls h. apply (first_iteration ls).
 exact (branch_iteration ss ps full full has _ _ h).
Qed.

Variable buy:@triples S P F.
Theorem rectangular_majority : shared_statement ss ps has buy.
Proof.
 intros ls lp ne ref rect. split;[|apply shared_first;auto].
 intro h. destruct ss as [|a tail];[contradiction|].
 exists full,(has a). split;[intros t i e;reflexivity|].
 split;[intros t i e;reflexivity|]. split;[apply all_rows;intros;reflexivity|].
 split.
 - rewrite threshold_swap. apply row_threshold,h.
 - intros s p _ _ _ ap.
   destruct (proj1 (ref a p) ap) as [f af].
   destruct (nonempty ps buy has lp ref s (h s)) as [q [g [_ sg]]].
   apply ref. exists f. apply rect.
   split;[exists q,g;auto|]. split;[exists a,f;auto|exists a,p;auto].
Qed.

Theorem preserving_majority :
 Donkey_Sums.listing ss -> Donkey_Sums.listing ps -> ss<>[] ->
 reflection_ok buy has ->
 (forall k, reads buy k <-> reads (unlinked buy) k) ->
 (first ps has <-> shared ss ps has).
Proof.
 intros ls lp ne ref preserve.
 exact (rectangular_majority ls lp ne ref (proj1 (erasure buy) preserve)).
Qed.
End Link.

Lemma class_listing : Donkey_Sums.listing class_list.
Proof. split;[repeat constructor;simpl;intuition discriminate|intros [];simpl;auto]. Qed.
Lemma faculty_listing : Donkey_Sums.listing faculty.
Proof. split;[repeat constructor;simpl;intuition discriminate|intros [];simpl;auto]. Qed.
Lemma one_reflects r : reflection_ok (one_flower r) r.
Proof. intros s p. split;[intro h;exists tt;exact h|intros [f h];exact h]. Qed.

Example individual_only :
 reflection_ok (one_flower overlap) overlap /\
 first faculty overlap /\ ~shared class_list faculty overlap /\
 ~reads (unlinked (one_flower overlap)) (one_flower overlap).
Proof.
 split;[apply one_reflects|].
 split;[apply (first_iteration class_list _ _ class_listing);exact (proj1 overlapping_rows)|].
 split.
 - intro h. destruct (complete_search _ _ _ _ _ _ _ h) as [xs [ys hit]].
   change (search class_list faculty full full overlap 2 2=Some (xs,ys)) in hit.
   rewrite (proj2 overlapping_rows) in hit. discriminate.
 - intro rect. specialize (rect true C tt).
   assert (u:unlinked (one_flower overlap) true C tt).
   { split;[exists A,tt;reflexivity|]. split;[exists false,tt|exists true,A];reflexivity. }
   specialize (rect u). discriminate.
Qed.

Example common_majority :
 reads (unlinked (one_flower common_ab)) (one_flower common_ab) /\
 first faculty common_ab /\ shared class_list faculty common_ab.
Proof.
 assert (rect:reads (unlinked (one_flower common_ab)) (one_flower common_ab)).
 { intros s p f [_ [[t [g h]] _]]. exact h. }
 assert (yes:first faculty common_ab).
 { apply (first_iteration class_list _ _ class_listing). exact (proj1 identical_rows). }
 split;[auto|]. split;[auto|].
 exact (proj1 (rectangular_majority _ _ _ _ class_listing faculty_listing
       ltac:(discriminate) (one_reflects _) rect) yes).
Qed.

(* Study 01's original purchases preserve a common professor set but
   retain professor-specific flowers. *)
Example rectangularity_unnecessary :
 reflection_ok purchases both /\ shared [tt] [true;false] both /\
 ~reads (unlinked purchases) purchases.
Proof.
 split.
 - intros s p. split;[intro h;exists p;reflexivity|intros;reflexivity].
 - split;[|exact lost_link].
   exists full,full. split;[intros s i t;reflexivity|].
   split;[intros p i t;reflexivity|].
   split;[reflexivity|]. split;[reflexivity|intros;reflexivity].
Qed.

(* With no students and no professors, even rectangular purchases
   cannot supply the nonempty strict majority of recipients. *)
Example empty_counterexample :
 let ss := @nil Empty_set in let ps := @nil Empty_set in
 let r := fun (_ _:Empty_set) (_:unit) => False in
 let h := fun (_ _:Empty_set) => false in
 Donkey_Sums.listing ss /\ Donkey_Sums.listing ps /\
 reflection_ok r h /\ reads (unlinked r) r /\
 first ps h /\ ~shared ss ps h.
Proof.
 simpl. assert (ls:Donkey_Sums.listing (@nil Empty_set)) by (split;[constructor|intros []]).
 split;[auto|]. split;[auto|]. split;[intros []|]. split;[intros []|].
 split;[intros []|]. intros [X [Y [_ [_ [_ [hy _]]]]]]. discriminate.
Qed.
Check all_rows.
Print Assumptions all_rows.
Check row_threshold.
Print Assumptions row_threshold.
Check first_iteration.
Print Assumptions first_iteration.
Check shared_first.
Print Assumptions shared_first.
Check rectangular_majority.
Print Assumptions rectangular_majority.
Check preserving_majority.
Print Assumptions preserving_majority.
Check class_listing.
Print Assumptions class_listing.
Check faculty_listing.
Print Assumptions faculty_listing.
Check one_reflects.
Print Assumptions one_reflects.
Check individual_only.
Print Assumptions individual_only.
Check common_majority.
Print Assumptions common_majority.
Check rectangularity_unnecessary.
Print Assumptions rectangularity_unnecessary.
Check empty_counterexample.
Print Assumptions empty_counterexample.
