From Coq Require Import List Bool.
Require Import EpistemicSpec.
Import ListNotations YalcinFinite.
Section Proofs.
Context {W:Type} (worlds:list W) (val:W->nat->bool)
 (attitude:nat->W->W->bool).
Theorem acceptance_inclusion : acceptance_inclusion_statement worlds val attitude.
Proof. unfold acceptance_inclusion_statement, accepts, InqB.sub, information, truthset; firstorder. Qed.
Theorem factual_preservation : factual_preservation_statement worlds val attitude.
Proof.
 unfold factual_preservation_statement. induction p; intros s w; simpl;
 rewrite ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.
Theorem acceptance_might : acceptance_might_statement worlds val attitude.
Proof.
 unfold acceptance_might_statement, accepts, inhabited. intros s p [v [Hv Hs]].
 split.
 - intro H. specialize (H v Hv Hs). simpl in H.
   apply existsb_exists in H. destruct H as [u [Hu H]];
   apply andb_true_iff in H. exists u; tauto.
 - intros [u [Hu [Hs' Hp]]]. intros w Hw Hsw. simpl.
   apply existsb_exists. exists u. split; auto. apply andb_true_iff; auto.
Qed.
Theorem contradiction : contradiction_statement worlds val attitude.
Proof.
 unfold contradiction_statement. intros s p Hne H.
 assert (Ha : accepts worlds val attitude s p).
 { intros w Hw Hs. specialize (H w Hw Hs). simpl in H.
   apply andb_true_iff in H; tauto. }
 assert (Hm : accepts worlds val attitude s (Might (Neg p))).
 { intros w Hw Hs. specialize (H w Hw Hs). simpl in H.
   apply andb_true_iff in H; tauto. }
 apply (acceptance_might s (Neg p) Hne) in Hm.
 destruct Hm as [w [Hw [Hs Hn]]]. simpl in Hn.
 rewrite (Ha w Hw Hs) in Hn. discriminate.
Qed.
Theorem supposition_shift : supposition_shift_statement worlds val attitude.
Proof.
 unfold supposition_shift_statement, accepts. intros a p s w. simpl.
 rewrite forallb_forall. split.
 - intros H v Hv Ht. specialize (H v Hv). rewrite Ht in H; simpl in H; exact H.
 - intros H v Hv. destruct (attitude a w v) eqn:E; simpl; auto.
Qed.
Theorem supposition_might : supposition_might_statement worlds val attitude.
Proof.
 unfold supposition_might_statement. intros a p s w H.
 pose proof supposition_shift as HS. unfold supposition_shift_statement in HS.
 rewrite HS. apply acceptance_might; exact H.
Qed.
Theorem supposition_contradiction : supposition_contradiction_statement worlds val attitude.
Proof.
 unfold supposition_contradiction_statement. intros a p s w H.
 destruct (eval worlds val attitude (Suppose a (Conj p (Might (Neg p)))) s w) eqn:E; auto.
 exfalso. apply (supposition_shift a _ s w) in E. exact (contradiction _ _ H E).
Qed.
Theorem veltman_bridge : veltman_bridge_statement worlds val attitude.
Proof.
 unfold veltman_bridge_statement. intros p s Hne.
 rewrite (acceptance_might s (embed p) Hne).
 unfold V1_Veltman_spec.beq, V1_Veltman_spec.might.
 destruct (V1_Veltman_spec.compatible worlds val p s) eqn:E.
 - split; [intros _ w; reflexivity|]. intros _.
   unfold V1_Veltman_spec.compatible in E. apply existsb_exists in E.
   destruct E as [w [Hw H]]. apply andb_true_iff in H.
   exists w. rewrite (factual_preservation p s w). tauto.
 - split.
   + intros [w [Hw [Hs Hp]]]. rewrite (factual_preservation p s w) in Hp.
     assert (C: V1_Veltman_spec.compatible worlds val p s = true).
     { unfold V1_Veltman_spec.compatible. apply existsb_exists.
       exists w; split; auto. apply andb_true_iff; auto. }
     congruence.
   + intro H. destruct Hne as [w [Hw Hs]]. specialize (H w). congruence.
Qed.
Theorem supposition_veltman : supposition_veltman_statement worlds val attitude.
Proof.
 unfold supposition_veltman_statement. intros a p s w H.
 pose proof supposition_shift as HS. unfold supposition_shift_statement in HS.
 rewrite HS. apply veltman_bridge; exact H.
Qed.
End Proofs.
Check acceptance_inclusion.
Print Assumptions acceptance_inclusion.
Check factual_preservation.
Print Assumptions factual_preservation.
Check acceptance_might.
Print Assumptions acceptance_might.
Check contradiction.
Print Assumptions contradiction.
Check supposition_shift.
Print Assumptions supposition_shift.
Check supposition_might.
Print Assumptions supposition_might.
Check supposition_contradiction.
Print Assumptions supposition_contradiction.
Check veltman_bridge.
Print Assumptions veltman_bridge.

Check supposition_veltman.
Print Assumptions supposition_veltman.
(* Expand the statement aliases so the ordinary premises appear in logs. *)
Print acceptance_inclusion_statement.
Print factual_preservation_statement.
Print acceptance_might_statement.
Print contradiction_statement.
Print supposition_shift_statement.
Print supposition_might_statement.
Print supposition_contradiction_statement.
Print veltman_bridge_statement.
Print supposition_veltman_statement.
