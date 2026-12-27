From Coq Require Import Arith.
Require Import DimensionsSpec.
Import ListNotations.
Section P.
Context {D:Type} (b:D->bool).
Lemma failure_split (l:list D) :
 cnt D l b + length (failed b l) = length l.
Proof. apply cnt_split_general. Qed.
Lemma failed_iff (H:D->Prop) (r:reflects H b) l a :
 In a (failed b l) <-> In a l /\ ~ H a.
Proof.
 unfold failed. rewrite filter_In,negb_true_iff, <-(r a).
 destruct (b a);intuition discriminate.
Qed.
Lemma all_iff (l:list D) :
 AllD b l <-> forall a,In a l -> b a=true.
Proof.
 unfold AllD,every_c,cnt. induction l as [|a l ih];simpl.
 - firstorder.
 - pose proof (filter_length_le b l).
   destruct (b a) eqn:e.
   + split.
     * intros h x [<-|i];[auto|apply ih;auto;lia].
     * intro h. simpl. f_equal. apply ih. intros x i. apply h. now right.
   + split;[lia|intro h;specialize (h _ (or_introl eq_refl));congruence].
Qed.

(* This is a Type-valued witness selected by filtering, even though
   the source negative judgment has type Prop. *)
Definition failed_witness (H:D->Prop) (l:list D)
 (r:reflects H b) (cover:forall a,In a l) (s:Sick H) :
 MTT.strong_some D (fun d=> ~ H d).
Proof.
 destruct (failed b l) as [|a tl] eqn:fl.
 - exfalso. apply s. intro d. apply r. apply (proj1 (all_iff l)).
   + unfold AllD,every_c. pose proof (failure_split l). rewrite fl in H0. simpl in H0. lia.
   + apply cover.
 - exists a. apply (proj1 (failed_iff H r l a)). rewrite fl. now left.
Defined.

Theorem reflected_readings : healthy_statement b.
Proof.
 intros H l r cover. split.
 - rewrite all_iff. unfold Healthy,MTT.every. split.
   + intros h a _. apply r,h.
   + intros h a. apply r,h,cover.
 - split.
   + split.
     * intro s. exact (MTT.strong_some_to_some D _ (failed_witness H l r cover s)).
     * intros [d bad] all. exact (bad (all d)).
   + unfold MTT.some,SomeD,some_c,cnt. split.
     * intros [d hd]. apply (in_length_pos D _ d),filter_In. split;[apply cover|apply r;exact hd].
     * intro h. destruct (length_pos_ex D _ h) as [a i]. apply filter_In in i.
       exists a. apply r. tauto.
Qed.

Theorem single_exception : exception_statement b.
Proof.
 intros H l a r nd. split.
 - intros [ia [bad others]].
   assert (mem:In a (failed b l)) by (apply (failed_iff H r);auto).
   (* Split at the known occurrence. No comparison operation on D is needed. *)
   destruct (in_split _ _ mem) as [u [v e]].
   pose proof (NoDup_filter (fun d=>negb (b d)) nd) as uniq.
   fold (failed b l) in uniq. rewrite e in uniq.
   pose proof (NoDup_remove_2 _ _ _ uniq) as noagain.
   assert (none:forall d,In d (u++v) -> False).
   { intros d i.
     assert (md:In d (failed b l)).
     { rewrite e. apply in_app_or in i. apply in_or_app.
       destruct i as [i|i];[now left|right;now right]. }
     apply (failed_iff H r) in md. destruct md as [id neg].
     apply neg,others;auto. intros ->. contradiction. }
   rewrite e. destruct u as [|x u],v as [|y v];try reflexivity.
   + exfalso. apply (none y). now left.
   + exfalso. apply (none x). now left.
   + exfalso. apply (none x). now left.
 - intro one. assert (mem:In a (failed b l)) by (rewrite one;now left).
   apply (failed_iff H r) in mem. split;[tauto|]. split;[tauto|].
   intros d i ne. apply r. destruct (b d) eqn:e;[auto|].
   assert (bad:In d (failed b l)) by (unfold failed;apply filter_In;rewrite e;auto).
   rewrite one in bad. simpl in bad. intuition congruence.
Qed.
End P.

Section Quantification.
Context {D:Type} (b:D->bool).
Theorem sum_panel : panel_statement b.
Proof.
 intros l k. unfold MostD,most_c,cnt. rewrite filter_app,!length_app.
 pose proof (failure_split b l) as sl. pose proof (failure_split b k) as sk.
 unfold cnt in sl,sk. lia.
Qed.
Theorem pivot : pivot_statement b.
Proof.
 intros l a. pose proof (failure_split b l) as sum.
 unfold MostD,most_c,cnt in *. simpl. destruct (b a);simpl;lia.
Qed.
Theorem strength l :
 (l<>[] -> AllD b l -> MostD b l) /\ (MostD b l -> SomeD b l).
Proof. split;[apply every_c_most|apply most_c_some]. Qed.

Definition majority_evidence l (nd:NoDup l) (yes:MostD b l) :
 most_wit D l (fun d=>b d=true) := most_counts_wit D l b nd yes.
Theorem evidence_exact l : NoDup l ->
 (MostD b l <-> inhabited (most_wit D l (fun d=>b d=true))).
Proof.
 intro nd. split;[intro yes;constructor;exact (majority_evidence l nd yes)|].
 intros [w]. exact (most_wit_counts D l b w).
Qed.

Theorem except_majority (H:D->Prop) l a :
 reflects H b -> NoDup l -> Except H l a ->
 (MostD b l <-> 3 <= length l).
Proof.
 intros r nd ex. apply (single_exception b H l a r nd) in ex.
 pose proof (failure_split b l) as sum. rewrite ex in sum. simpl in sum.
 unfold MostD,most_c. lia.
Qed.

Theorem canonical_repair (H:D->Prop) (r:reflects H b) l :
 repair H l (failed b l) /\
 (forall removed,repair H l removed -> incl (failed b l) removed).
Proof.
 split.
 - intros d i. destruct (b d) eqn:e;[right;apply r;auto|left].
   unfold failed. apply filter_In. rewrite e;auto.
 - intros removed ok d i. apply (failed_iff b H r) in i.
   destruct (ok d (proj1 i));tauto.
Qed.
Theorem repair_budget : budget_statement b.
Proof.
 intros H l k r nd. destruct (canonical_repair H r l) as [fixes least].
 split.
 - intros [removed [bound ok]].
   eapply Nat.le_trans;[|exact bound]. apply NoDup_incl_length.
   + apply NoDup_filter;auto.
   + apply least,ok.
 - intro bound. exists (failed b l);auto.
Qed.
Theorem repair_test (eqd:forall a c:D,{a=c}+{a<>c}) (H:D->Prop) l removed :
 repair H l removed <-> covers_except H l removed.
Proof.
 split.
 - intros ok d i ne. destruct (ok d i);tauto.
 - intros ok d i. destruct (in_dec eqd d removed);[now left|right;apply ok;auto].
Qed.
End Quantification.

(* A.2 HEALTHY3 and HEALTHY4 are aborted in the paper. The model
   below refutes both implications. *)
Example failed_implications :
 MTT.some Health dan /\ MTT.some Health (fun d=> ~dan d) /\ Sick dan /\
 ~(MTT.some Health dan -> Healthy dan) /\
 ~(MTT.some Health (fun d=> ~dan d) -> Healthy dan).
Proof.
 assert (one:MTT.some Health dan) by (exists Heart;reflexivity).
 assert (bad:MTT.some Health (fun d=> ~dan d)) by (exists Blood;discriminate).
 assert (s:Sick dan) by (intro h;specialize (h Blood);discriminate).
 unfold Sick in *;tauto.
Qed.
Example blood_exception :
 Except dan panel Blood /\ ~Healthy dan /\ MostD two_ok panel /\
 ~MostD two_ok [Heart;Blood].
Proof.
 split.
 - split;[now right;left|]. split;[discriminate|].
   intros [] i ne;[reflexivity|contradiction|reflexivity].
 - split;[exact (proj1 (proj2 (proj2 failed_implications)))|].
   unfold MostD,most_c,cnt. simpl;lia.
Qed.
Example no_single_repair :
 ~exists removed, length removed<=1 /\ repair (fun d=>just_heart d=true) panel removed.
Proof.
 intro one.
 assert (nd:NoDup panel) by (repeat constructor;simpl;intuition discriminate).
 pose proof (proj1 (repair_budget just_heart _ panel 1 (fun d=>iff_refl _) nd) one) as bound.
 simpl in bound;lia.
Qed.
Example duplicate_dimension :
 ~MostD two_ok [Heart;Blood] /\ MostD two_ok [Heart;Heart;Blood] /\
 Except dan [Blood;Blood] Blood /\ failed two_ok [Blood;Blood]<>[Blood] /\
 repair dan [Blood;Blood] [Blood].
Proof.
 split;[unfold MostD,most_c,cnt;simpl;lia|].
 split;[unfold MostD,most_c,cnt;simpl;lia|].
 split.
 - split;[now left|]. split;[discriminate|].
   intros d [<-|[<-|[]]];contradiction.
 - split;[discriminate|]. intros d [<-|[<-|[]]];left;now left.
Qed.
Example opposite_pivots :
 MostD two_ok [Heart] /\ ~MostD two_ok [Blood;Heart] /\
 MostD two_ok [Cholesterol;Blood;Heart].
Proof. unfold MostD,most_c,cnt;simpl;lia. Qed.
Example empty_panel :
 AllD just_heart [] /\ ~MostD just_heart [] /\ ~SomeD just_heart [] /\
 ~Healthy (fun d=>just_heart d=true).
Proof.
 split;[reflexivity|]. split;[unfold MostD,most_c,cnt;simpl;lia|].
 split;[unfold SomeD,some_c,cnt;simpl;lia|]. intro h. specialize (h Blood). discriminate.
Qed.

(* The singleton exception is returned as actual evidence. *)
Example blood_selected :
 let r : reflects dan two_ok := fun _=>iff_refl _ in
 let l : forall d, In d panel :=
     fun d=>match d as x return In x panel with
       | Heart => or_introl eq_refl
       | Blood => or_intror (or_introl eq_refl)
       | Cholesterol => or_intror (or_intror (or_introl eq_refl))
       end in
 MTT.strong_witness Health (fun d=> ~dan d)
   (failed_witness two_ok dan panel r l (proj1 (proj2 (proj2 failed_implications))))=Blood.
Proof. reflexivity. Qed.
Check failure_split.
Print Assumptions failure_split.
Check failed_iff.
Print Assumptions failed_iff.
Check all_iff.
Print Assumptions all_iff.
Check failed_witness.
Print Assumptions failed_witness.
Check reflected_readings.
Print Assumptions reflected_readings.
Check single_exception.
Print Assumptions single_exception.
Check sum_panel.
Print Assumptions sum_panel.
Check pivot.
Print Assumptions pivot.
Check strength.
Print Assumptions strength.
Check majority_evidence.
Print Assumptions majority_evidence.
Check evidence_exact.
Print Assumptions evidence_exact.
Check except_majority.
Print Assumptions except_majority.
Check canonical_repair.
Print Assumptions canonical_repair.
Check repair_budget.
Print Assumptions repair_budget.
Check repair_test.
Print Assumptions repair_test.
Check failed_implications.
Print Assumptions failed_implications.
Check blood_exception.
Print Assumptions blood_exception.
Check no_single_repair.
Print Assumptions no_single_repair.
Check duplicate_dimension.
Print Assumptions duplicate_dimension.
Check opposite_pivots.
Print Assumptions opposite_pivots.
Check empty_panel.
Print Assumptions empty_panel.
Check blood_selected.
Print Assumptions blood_selected.
