Require Import Mereology Hovda Regions_spec.
From Coq Require Import List.
Lemma self w : refines w w.
Proof. exists nil;auto. Qed.
Lemma extend u v w : refines u v -> refines v w -> refines u w.
Proof. intros [a ->] [b ->]. exists (a++b). apply app_assoc. Qed.
Definition lower (P:node->Prop) := forall w,P w -> forall u,refines u w -> P u.
Lemma dense_lower P : lower (dense P).
Proof. intros w d u uw v vu. apply d. exact (extend _ _ _ vu uw). Qed.
Lemma include_dense P : lower P -> forall w,P w -> dense P w.
Proof. intros lo w pw u uw. exists u;split;[apply self|exact (lo _ pw _ uw)]. Qed.
Lemma region_lower x : lower (holds x).
Proof.
 intros w h u uw. apply (regular x u).
 exact (dense_lower _ w (proj1 (regular x w) h) u uw).
Qed.
Definition complete P (lo:lower P) (ne:exists w,P w) : Region.
Proof.
 refine (region (dense P) _ _).
 - destruct ne as [w h]. exists w. now apply include_dense.
 - intro w. split;[apply include_dense;apply dense_lower|].
   intros dd u uw. destruct (dd u uw) as [v [vu d]].
   destruct (d v (self v)) as [t [tv pt]]. exists t. split;[eapply extend;eauto|auto].
Defined.
Lemma least P lo ne x : (forall w,P w -> holds x w) -> inside (complete P lo ne) x.
Proof.
 intros incl w d. apply (regular x w). intros u uw.
 destruct (d u uw) as [v [vu pv]]. exists v;auto.
Qed.
Lemma cone_lower w : lower (fun u=>refines u w).
Proof. intros v vw u uv. exact (extend _ _ _ uv vw). Qed.
Definition cone w := complete _ (cone_lower w) (ex_intro (fun u=>refines u w) w (self w)).
Lemma at_node w : holds (cone w) w.
Proof. apply include_dense;[apply cone_lower|apply self]. Qed.
Lemma cone_inside x w : holds x w -> inside (cone w) x.
Proof. intro h. apply least. exact (region_lower x w h). Qed.
Lemma cone_intersection w x : Over inside (cone w) x -> exists v,refines v w /\ holds x v.
Proof.
 intros [z [zc zx]]. destruct (inhabited z) as [u zu].
 destruct (zc u zu u (self u)) as [v [vu vw]].
 exists v. split;[auto|exact (region_lower x u (zx _ zu) v vu)].
Qed.
Lemma separated w : ~Over inside (cone (true::w)) (cone (false::w)).
Proof.
 intro h. destruct (cone_intersection _ _ h) as [v [vt hv]].
 destruct (hv _ (self v)) as [t [tv tf]]. exact (branches_separate _ _ (extend _ _ _ tv vt) tf).
Qed.
Lemma divisible x : exists y z,inside y x /\ inside z x /\ ~Over inside y z /\ ~inside x y.
Proof.
 destruct (inhabited x) as [w hw].
 assert (below:forall b,inside (cone (b::w)) x).
 { intro b. apply cone_inside. apply (region_lower _ _ hw). exists (b::nil);auto. }
 exists (cone (true::w)),(cone (false::w)). split;[apply below|]. split;[apply below|].
 split;[apply separated|]. intro h. apply (separated w).
 exists (cone (false::w)). split;[intros u a;apply h;now apply (below false)|intros u a;auto].
Qed.
Lemma region_trans : Trans inside.
Proof. unfold Trans,inside;eauto. Qed.
Lemma region_strong : Strong inside.
Proof.
 intros x y over w hx. apply (regular y w). intros u uw.
 apply cone_intersection. apply over. apply cone_inside. exact (region_lower _ w hx u uw).
Qed.
Lemma region_fusion : HasSums (Fu2 inside).
Proof.
 intros F ne. set (P:=fun w=>exists x,F x /\ holds x w).
 assert (lo:lower P).
 { intros w [x [fx hx]] u uw. exists x. split;[auto|exact (region_lower _ w hx u uw)]. }
 assert (some:exists w,P w).
 { destruct ne as [x fx]. destruct (inhabited x) as [w h]. exists w,x;auto. }
 exists (complete P lo some). split.
 - intros x fx w hx. apply include_dense;[exact lo|exists x;auto].
 - intros y sub. destruct (inhabited y) as [u hu].
   destruct (sub u hu u (self u)) as [v [vu [x [fx hx]]]].
   exists x. split;auto. exists (cone v). split;apply cone_inside;[exact (region_lower _ _ hu _ vu)|auto].
Qed.
Theorem atomless_regions : atomless_statement.
Proof.
 split;[exists (cone nil);auto|]. split;[unfold inside;auto|].
 split;[exact region_trans|]. split;[exact region_strong|]. split;[exact divisible|].
 intros F ne. destruct (region_fusion F ne) as [z f].
 pose proof (fusion_to_lub inside region_trans region_strong F) as lub.
 exists z. split;auto. split;[exact (lub z f)|].
 intros y fy. split;[apply (proj2 (lub _ fy));apply f|apply (proj2 (lub _ f));apply fy].
Qed.
