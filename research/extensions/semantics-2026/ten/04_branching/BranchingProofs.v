Require Export BranchingSpec.
Import ListNotations.

Section Single.
Context {U:Type}.
Lemma threshold_swap (E:list U) k A X :
 at_least E k A X = at_least E k X A.
Proof.
 unfold at_least. f_equal. apply card_ext. intros x _. unfold inter. apply andb_comm.
Qed.

Lemma threshold_up (E:list U) k : MonUp E (at_least E k).
Proof.
 destruct (monotonicity_profile E) as [_ [_ [_ [h _]]]]. exact (proj1 (h k)).
Qed.

Lemma prefix_incl (l:list U) k : incl (firstn k l) l.
Proof.
 intros x h. rewrite <-(firstn_skipn k l). apply in_or_app. now left.
Qed.

Lemma prefix_nodup (l:list U) k : NoDup l -> NoDup (firstn k l).
Proof.
 revert l. induction k;intros [|a l] h; simpl;try constructor.
 - inversion h;subst. intro i. apply H1. exact (prefix_incl l k a i).
 - apply IHk. inversion h;auto.
Qed.

Lemma selections_correct (l:list U) :
 NoDup l -> forall k xs, In xs (selections k l) ->
 NoDup xs /\ length xs=k /\ incl xs l.
Proof.
 intro nd. induction nd as [|a l fresh nd ih];intros [|k] xs h;simpl in h;
 try contradiction;try solve [destruct h as [<-|[]];split;[constructor|split;[auto|apply incl_nil_l]]].
 apply in_app_or in h. destruct h as [h|h].
 - apply in_map_iff in h. destruct h as [ys [<- hy]].
   destruct (ih k ys hy) as [d [len inside]].
   split;[constructor;[intro p;apply fresh,inside,p|auto]|].
   split;[simpl;now rewrite len|]. intros u [<-|i];[now left|right;auto].
 - destruct (ih _ _ h) as [d [len inside]].
   split;auto. split;auto. intros u i;right;auto.
Qed.

Lemma selections_prefix (l:list U) (P:U->bool) k :
 k <= length (filter P l) -> In (firstn k (filter P l)) (selections k l).
Proof.
 revert k. induction l as [|a l ih];intros [|k] h;
 try solve [simpl;auto];simpl in h;try lia.
 simpl. apply in_or_app. destruct (P a) eqn:e.
 - left. simpl. apply in_map. apply ih. simpl in h;lia.
 - right. exact (ih _ h).
Qed.

Definition member (dec:forall a b:U,{a=b}+{a<>b}) (l:list U) x :=
 if in_dec dec x l then true else false.
Lemma member_spec dec (l:list U) x : member dec l x=true <-> In x l.
Proof. unfold member. destruct (in_dec dec x l);intuition discriminate. Qed.

Lemma side_witness (E:list U) (A:U->bool) m xs (dec:forall a b:U,{a=b}+{a<>b}) :
 side E A m xs -> sub E (member dec xs) A /\ at_least E m (member dec xs) A=true.
Proof.
 intros [nd [len incls]].
 assert (under:sub E (member dec xs) A).
 { intros x _ mem. apply member_spec in mem. apply incls,filter_In in mem. tauto. }
 split;auto. unfold at_least. apply Nat.leb_le. rewrite <-len.
 apply NoDup_incl_length;auto. intros x i. apply filter_In. specialize (incls x i).
 apply filter_In in incls. split;[tauto|]. apply andb_true_iff. split;[apply member_spec;auto|tauto].
Qed.
End Single.

Section B.
Context {U V:Type} (E:list U) (F:list V) (A:U->bool) (B:V->bool)
        (R:U->V->bool) (m n:nat).
Theorem branch_iteration : iteration_statement E F A B R m n.
Proof.
 intros [X [Y [_ [_ [hx [hy edge]]]]]].
 rewrite threshold_swap in hx. rewrite threshold_swap in hy.
 unfold iterated. refine (threshold_up E m A X _ _ hx).
 intros x ix tx. refine (threshold_up F n B Y _ _ hy).
 intros y iy ty. now apply edge.
Qed.

Lemma from_rectangle (du:forall x y:U,{x=y}+{x<>y}) (dv:forall x y:V,{x=y}+{x<>y}) xs ys :
 rectangle E F A B R m n xs ys -> branching E F A B R m n.
Proof.
 intros [sx [sy edges]].
 destruct (side_witness _ _ _ _ du sx) as [ux hx].
 destruct (side_witness _ _ _ _ dv sy) as [uy hy].
 exists (member du xs),(member dv ys).
 split;auto. split;auto. split;auto. split;auto.
 intros x y _ _ tx ty. apply edges;now apply member_spec in tx,ty.
Qed.

Lemma common_iff xs y :
 In y (common F B R xs) <->
 In y F /\ B y=true /\ forall x,In x xs -> R x y=true.
Proof. unfold common. rewrite filter_In,andb_true_iff,forallb_forall. reflexivity. Qed.

Theorem sound_search : sound_statement E F A B R m n.
Proof.
 intros de df xs ys h. unfold search in h.
 destruct (find _ _) as [l|] eqn:hit;try discriminate.
 inversion h;subst. apply find_some in hit. destruct hit as [il good].
 destruct (selections_correct _ (NoDup_filter A de) _ _ il) as [d [len subl]].
 unfold enough in good. apply Nat.leb_le in good.
 split;[unfold side;auto|]. split.
 - split;[apply prefix_nodup,NoDup_filter;auto|].
   split;[rewrite length_firstn;now apply Nat.min_l|].
   intros y i. apply prefix_incl,common_iff in i. apply filter_In. tauto.
 - intros x y i h'. apply prefix_incl,common_iff in h'. apply (proj2 (proj2 h'));auto.
Qed.

Theorem complete_search : complete_statement E F A B R m n.
Proof.
 intros [X [Y [sx [sy [hx [hy edges]]]]]].
 unfold at_least in hx,hy. apply Nat.leb_le in hx,hy.
 assert (eq:filter (inter X A) E = filter X (filter A E)).
 { clear hx sx edges. induction E as [|a l ih];[auto|].
   simpl. unfold inter in *. rewrite ih. destruct (A a),(X a) eqn:e;simpl;try rewrite e;auto. }
 unfold card,cardl in hx. rewrite eq in hx.
 set (xs:=firstn m (filter X (filter A E))).
 assert (ix:In xs (selections m (filter A E))) by (apply selections_prefix;auto).
 assert (good:enough F B R n xs=true).
 { unfold enough. apply Nat.leb_le. eapply Nat.le_trans;[exact hy|].
   change (card F (inter Y B) <= card F (fun y=> B y && forallb (fun x=>R x y) xs)).
   apply card_mono. intros y iy ty. apply andb_true_iff in ty. apply andb_true_iff.
   split;[tauto|]. apply forallb_forall. intros x i.
   unfold xs in i. apply prefix_incl,filter_In in i. destruct i as [i tx].
   apply filter_In in i. apply edges;tauto. }
 unfold search. destruct (find _ _) as [l|] eqn:hit.
 - eauto.
 - apply find_none with (x:=xs) in hit;congruence.
Qed.

Theorem certificates : certificate_statement E F A B R m n.
Proof.
 intros de df du dv.
 assert (back:(exists xs ys,search E F A B R m n = Some (xs,ys)) ->
                branching E F A B R m n).
 { intros [xs [ys h]]. exact (from_rectangle du dv xs ys (sound_search de df _ _ h)). }
 split.
 - split.
   + intro b. destruct (complete_search b) as [xs [ys h]].
     exists xs,ys. exact (sound_search de df _ _ h).
   + intros [xs [ys h]]. exact (from_rectangle du dv _ _ h).
 - split;[split;[exact complete_search|exact back]|].
   split.
   + intros f b. destruct (complete_search b) as [xs [ys h]]. congruence.
   + intro nb. destruct (search E F A B R m n) as [[xs ys]|] eqn:h;auto.
     exfalso. apply nb,back. exists xs,ys;auto.
Qed.
End B.

(* Computational certificate. The negative case needs no equality
   decision because it relies only on completeness. *)
Definition decide_rectangle {U V:Type} (E:list U) (F:list V) A B R m n
 (de:NoDup E) (df:NoDup F) :
 {p:list U * list V | rectangle E F A B R m n (fst p) (snd p)} +
 {~branching E F A B R m n}.
Proof.
 destruct (search E F A B R m n) as [[xs ys]|] eqn:h.
 - left. exists (xs,ys). exact (sound_search _ _ _ _ _ _ _ de df xs ys h).
 - right. intro b. destruct (complete_search _ _ _ _ _ _ _ b) as [xs [ys hit]]. congruence.
Defined.

Lemma students_nd : NoDup students.
Proof. repeat constructor;simpl;intuition discriminate. Qed.
Lemma books_nd : NoDup books.
Proof. repeat constructor;simpl;intuition discriminate. Qed.

Example branching_gap :
 iterated students books full full disjoint_reads 2 2=true /\
 ~branching students books full full disjoint_reads 2 2 /\
 branching students books full full shared_reads 2 2 /\
 iterated students books full full shared_reads 2 2=true.
Proof.
 split;[reflexivity|]. split.
 - intro b. destruct (complete_search _ _ _ _ _ _ _ b) as [xs [ys h]].
   rewrite (proj2 disjoint_run) in h;discriminate.
 - split;[|reflexivity].
   apply (proj2 (proj1 (proj2 (certificates students books full full shared_reads 2 2
                         students_nd books_nd Nat.eq_dec Nat.eq_dec)))).
   exists [0;1],[0;1];reflexivity.
Qed.

Example degrees_insufficient :
 degrees blocks=degrees cycle4 /\
 branching four four full full blocks 2 2 /\
 ~branching four four full full cycle4 2 2.
Proof.
 split;[reflexivity|]. split.
 - apply (proj2 (proj1 (proj2 (certificates four four full full blocks 2 2
                         books_nd books_nd Nat.eq_dec Nat.eq_dec)))).
   exists [0;1],[0;1];reflexivity.
 - intro b. destruct (complete_search _ _ _ _ _ _ _ b) as [xs [ys h]].
   rewrite (proj2 (proj2 (proj2 equal_degrees))) in h;discriminate.
Qed.

Lemma strict_threshold {U:Type} (E:list U) A X k :
 sub E X A -> (k < card E X <-> at_least E (S k) X A=true).
Proof.
 intro sx. unfold at_least. rewrite Nat.leb_le.
 assert (eq:card E (inter X A)=card E X).
 { apply card_ext. intros x i. unfold inter. destruct (X x) eqn:e;[rewrite (sx x i e)|];auto. }
 rewrite eq. reflexivity.
Qed.
Theorem strict_bridge {U V:Type} (E:list U) (F:list V) A B R k l :
 more_branch E F A B R k l <-> branching E F A B R (S k) (S l).
Proof.
 split;intros [X [Y [sx [sy [hx [hy edges]]]]]];exists X,Y.
 - rewrite <-(strict_threshold _ _ _ k sx),<-(strict_threshold _ _ _ l sy). auto.
 - rewrite (strict_threshold _ _ _ k sx),(strict_threshold _ _ _ l sy). auto.
Qed.

Example duplicate_failure :
 branching [0;0] books full full shared_reads 2 2 /\
 ~exists xs ys,rectangle [0;0] books full full shared_reads 2 2 xs ys.
Proof.
 split.
 - exists full,(fun y=>y <? 2). repeat split;try reflexivity.
   intros x y _ _ _ h. exact h.
 - intros [xs [ys [[nd [len subx]] _]]].
   assert (small: length xs <= length [0]).
   { apply NoDup_incl_length;auto. intros x i. specialize (subx x i). simpl in *. tauto. }
   simpl in small;lia.
Qed.
Check threshold_swap.
Print Assumptions threshold_swap.
Check threshold_up.
Print Assumptions threshold_up.
Check prefix_incl.
Print Assumptions prefix_incl.
Check prefix_nodup.
Print Assumptions prefix_nodup.
Check selections_correct.
Print Assumptions selections_correct.
Check selections_prefix.
Print Assumptions selections_prefix.
Check member_spec.
Print Assumptions member_spec.
Check side_witness.
Print Assumptions side_witness.
Check branch_iteration.
Print Assumptions branch_iteration.
Check from_rectangle.
Print Assumptions from_rectangle.
Check common_iff.
Print Assumptions common_iff.
Check sound_search.
Print Assumptions sound_search.
Check complete_search.
Print Assumptions complete_search.
Check certificates.
Print Assumptions certificates.
Check decide_rectangle.
Print Assumptions decide_rectangle.
Check students_nd.
Print Assumptions students_nd.
Check books_nd.
Print Assumptions books_nd.
Check branching_gap.
Print Assumptions branching_gap.
Check degrees_insufficient.
Print Assumptions degrees_insufficient.
Check strict_threshold.
Print Assumptions strict_threshold.
Check strict_bridge.
Print Assumptions strict_bridge.
Check duplicate_failure.
Print Assumptions duplicate_failure.
