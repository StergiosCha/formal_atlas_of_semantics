Require Import PolyadicSpec.
Import ListNotations.
Section TV.
Context {E:Type}.
Lemma delayed (l:list (@Modifier E)) (v:Arity (length l)) b x y :
 supply l (extend _ v b) x y <-> supply l v x y /\ b x y.
Proof. revert v. induction l;intro v;[reflexivity|apply IHl]. Qed.

Theorem normalize_vp : @normal_statement E.
Proof.
 intros b l x y. induction l as [|m t ih].
 - simpl. unfold vp;simpl;tauto.
 - change (supply t (extend _ (modified b (length t)) (fun x y=>m (b x) y)) x y <-> b x y /\ forall a,In a (m::t) -> a (b x) y).
   rewrite delayed. fold (vp b t). rewrite ih. simpl.
   split.
   + intros [[base all] here]. split;[exact base|]. intros a [<-|p];[exact here|exact (all a p)].
   + intros [base all]. split;[split;[exact base|intros a h;apply all;now right]|apply all;now left].
Qed.

Theorem drop_labels (b:@Verb E) l r x y :
 incl r l -> vp b l x y -> vp b r x y.
Proof.
 intros inc h. apply normalize_vp in h. apply normalize_vp. firstorder.
Qed.
Theorem permute (b:@Verb E) l r x y :
 Permutation l r -> (vp b l x y <-> vp b r x y).
Proof.
 intro p. split;apply drop_labels;intros a h;eapply Permutation_in;[symmetry;exact p|exact h|exact p|exact h].
Qed.

Theorem nested_exact : @guard_statement E.
Proof.
 intros v ext. split.
 - intro h. exists (proj1_sig v (fun _=>True)). intros P y.
   specialize (h (fun _=>True) P y).
   rewrite (ext _ P (fun z=>conj (@proj2 True (P z)) (fun p=>conj I p)) y) in h. tauto.
 - intros [g eq] P G y. rewrite !eq. tauto.
Qed.

(* Any package gives the same truth conditions as its single parallel test. *)
Theorem one_package (b:@Verb E) (a:MTT.VAdv E) x y :
 vp b [proj1_sig a] x y <-> proj1_sig a (b x) y.
Proof.
 split;[intros [_ h];exact h|intro h;split;[exact (MTT.adv_veridical E (b x) a y h)|exact h]].
Qed.
End TV.

Lemma labels {L:Type} (rho:L->MTT.VAdv unit) xs :
 lit rho xs <-> forall a,In a xs -> proj1_sig (rho a) (fun _=>True) tt.
Proof.
 unfold lit. rewrite (@normalize_vp unit _ _ _ _). split.
 - intros [_ test] a h. apply test. apply in_map_iff. exists a;auto.
 - intro h. split;[auto|]. intros m i. apply in_map_iff in i. destruct i as [a [<- i]]. auto.
Qed.
Theorem uniform_entailment : support_statement.
Proof.
 intros L xs ys. split.
 - intro ent. pose (rho:=fun a=>MTT.quickly unit (fun _=>In a xs)).
   assert (h:lit rho xs) by (apply labels;intros a i;split;auto).
   intros a i. exact (proj2 (proj1 (labels rho ys) (ent rho h) a i)).
 - intros inc rho h. apply labels. intros a i. exact (proj1 (labels rho xs) h a (inc a i)).
Qed.

Example nesting_gap :
 extensional (proj1_sig everywhere) /\ ~nesting (proj1_sig everywhere) /\
 vp (fun _ _:bool=>True) [proj1_sig local_guard;proj1_sig everywhere] true true /\
 ~proj1_sig everywhere (proj1_sig local_guard (fun _=>True)) true.
Proof.
 split.
 - intros P Q e z. simpl. firstorder.
 - split.
   + intro h. specialize (h (fun _=>True) (fun x=>x=true) true). simpl in h.
     pose proof (proj2 h (conj I (conj eq_refl (conj I (fun _=>I))))) as bad.
     discriminate (proj2 (proj2 bad false)).
   + split;[repeat split;auto|intros [_ all];discriminate (proj2 (all false))].
Qed.
Example duplication_and_drop :
 (forall rho, lit rho [true;false;true] <-> lit rho [false;true]) /\
 ~(forall rho,lit rho [true] -> lit rho [true;false]).
Proof.
 split.
 - intro rho. split;apply (proj2 (uniform_entailment _ _ _));intro x;simpl;tauto.
 - intro h. pose proof (proj1 (uniform_entailment _ _ _) h false (or_intror (or_introl eq_refl))) as bad.
   simpl in bad. intuition discriminate.
Qed.

(* The singleton support test already decides entailment for ALL raw models. *)
Theorem all_models (L:Type) (xs ys:list L) :
 incl ys xs <->
 forall (E:Type) (b:@Verb E) (rho:L->@Modifier E) x y,
 vp b (map rho xs) x y -> vp b (map rho ys) x y.
Proof.
 split.
 - intros h E b rho x y. apply drop_labels. intros a ha.
   apply in_map_iff in ha. destruct ha as [z [<- hz]]. apply in_map,h,hz.
 - intro h. apply (proj1 (uniform_entailment L xs ys)). intro rho.
   exact (h unit (fun _ _=>True) (fun a=>proj1_sig (rho a)) tt tt).
Qed.

Theorem sequential_criterion {E:Type} (m:MTT.VAdv E) :
 extensional (proj1_sig m) ->
 ((forall (b:@Verb E) G x y,
    proj1_sig m (proj1_sig (MTT.quickly E G) (b x)) y <->
    vp b [proj1_sig (MTT.quickly E G);proj1_sig m] x y) <->
  fixed_guard (proj1_sig m)).
Proof.
 intro e. rewrite <-(nested_exact m e). split.
 - intros all P G y. specialize (all (fun _=>P) G y y). unfold vp in all;simpl in all. tauto.
 - intros h b G x y. specialize (h (b x) G y). unfold vp;simpl. tauto.
Qed.

Example local_case {E:Type} (G:E->Prop) :
 extensional (proj1_sig (MTT.quickly E G)) /\ fixed_guard (proj1_sig (MTT.quickly E G)).
Proof.
 split;[intros P Q e y;simpl;rewrite e;reflexivity|exists G;intros;reflexivity].
Qed.
Check delayed.
Print Assumptions delayed.
Check normalize_vp.
Print Assumptions normalize_vp.
Check drop_labels.
Print Assumptions drop_labels.
Check permute.
Print Assumptions permute.
Check nested_exact.
Print Assumptions nested_exact.
Check one_package.
Print Assumptions one_package.
Check labels.
Print Assumptions labels.
Check uniform_entailment.
Print Assumptions uniform_entailment.
Check nesting_gap.
Print Assumptions nesting_gap.
Check duplication_and_drop.
Print Assumptions duplication_and_drop.
Check all_models.
Print Assumptions all_models.
Check sequential_criterion.
Print Assumptions sequential_criterion.
Check local_case.
Print Assumptions local_case.
