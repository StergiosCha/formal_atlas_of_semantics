From Coq Require Import List Arith Lia.
Require Import FramesSpec.
Import ListNotations Frames.
Theorem argument_domain : argument_statement.
Proof.
 intros R r. unfold frame, current. cbn.
 destruct (TTR.rlookup r 0) as [[n|rr]|] eqn:E; cbn.
 - split; intros [H _]; split; auto. exists n; reflexivity.
 - split; intros [H K]; [destruct K as [n K]; discriminate|tauto].
 - split; intros [H K]; [destruct K as [n K]; discriminate|tauto].
Qed.
Theorem witness : witness_statement.
Proof.
 intros R r. split.
 - unfold says, TTR_Model.inhabited_at. split.
   + intros [v H]. destruct v as [n|rr]; cbn in H; [contradiction|].
     destruct (TTR.rlookup rr 2); cbn in H; tauto.
   + intro H. exists evidence. cbn. tauto.
 - intro H. cbn. tauto.
Qed.
Lemma canonical_frame : forall n, frame (canonical n).
Proof.
 intro n; split.
 - unfold TTR.wf_rec, canonical; cbn. constructor; [simpl; tauto|constructor].
 - exists n; reflexivity.
Qed.
Theorem erasure_exact : erasure_exact_statement.
Proof.
 intros R; split.
 - intros [P H] r s n Fr Fs Hr Hs.
   pose proof (proj1 (witness R r)) as Wr.
   pose proof (proj1 (witness R s)) as Ws.
   rewrite <- Wr, <- Ws, (H r Fr), (H s Fs).
   unfold erased; rewrite Hr,Hs. split; intros [m [E HP]];
    inversion E; subst; eexists; eauto.
 - intro H. exists (fun n => R (canonical n)). intros r Fr.
   rewrite (proj1 (witness R r)). split.
   + intro Hr. destruct Fr as [WF [n Hn]]. exists n; split; auto.
     apply (H r (canonical n) n); auto using canonical_frame.
     split; auto. exists n; auto.
   + intros [n [Hn HC]]. apply (H r (canonical n) n); auto using canonical_frame.
Qed.
Theorem run_projects : run_statement.
Proof. intro P. exists P. intros r _. apply (proj1 (witness (erased P) r)). Qed.
Lemma pair_frame : forall n p, frame [(0,TTR.VBase n);(1,TTR.VBase p)].
Proof.
 intros; split.
 - unfold TTR.wf_rec; cbn. repeat constructor; simpl; intuition discriminate.
 - exists n; reflexivity.
Qed.
Theorem separation : separation_statement.
Proof.
 repeat split; try apply pair_frame; try reflexivity.
 - apply (proj1 (witness rise warm)); exact rise_instance.
 - intro H. apply no_rise_instance. apply (proj1 (witness rise cool)); exact H.
 - intro H. apply erasure_exact in H.
   apply no_rise_instance. apply (H warm cool 20); try apply pair_frame;
   try reflexivity. exact rise_instance.
Qed.
Theorem history_preserved : history_statement.
Proof.
 intros r s H0 H1. rewrite (proj1 (witness rise r)), (proj1 (witness rise s)).
 unfold rise. rewrite H0,H1. reflexivity.
Qed.
Theorem conjunction_preserved : compose_statement.
Proof.
 intros R S HR HS. apply erasure_exact in HR. apply erasure_exact in HS.
 apply erasure_exact. intros r s n Fr Fs H0 H1.
 rewrite (HR r s n Fr Fs H0 H1), (HS r s n Fr Fs H0 H1). reflexivity.
Qed.
Check witness. Print Assumptions witness.
Check erasure_exact. Print Assumptions erasure_exact.
Check run_projects. Print Assumptions run_projects.
Check separation. Print Assumptions separation.
Check history_preserved. Print Assumptions history_preserved.
Check conjunction_preserved. Print Assumptions conjunction_preserved.
Check current_agrees. Print Assumptions current_agrees.
Check rise_instance. Print Assumptions rise_instance.
Check no_rise_instance. Print Assumptions no_rise_instance.
Print witness_statement. Print erasure_exact_statement. Print run_statement.
Print separation_statement. Print history_statement. Print compose_statement.

Check argument_domain. Print Assumptions argument_domain. Print argument_statement.
