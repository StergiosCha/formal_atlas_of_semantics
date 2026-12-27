From Coq Require Import List Arith Lia.
Require Import NliSpec.
Import ListNotations.
Definition valid_facts G fs := Forall (fun x => derives G (snd x) (fst x)) fs.
Lemma decompose_sound : forall A G t, derives G t A -> valid_facts G (decompose A t).
Proof.
 induction A; intros G t H; simpl; constructor; auto.
 unfold valid_facts in *; apply Forall_app; split; [apply IHA1; eapply d_first|apply IHA2; eapply d_second]; exact H.
Qed.
Lemma facts_from_sound : forall rest G n,
 (forall k A, nth_error rest k=Some A -> derives G (hyp (n+k)) A) -> valid_facts G (facts_from rest n).
Proof.
 induction rest as [|B rest IH]; intros G n H; simpl; [constructor|].
 unfold valid_facts; apply Forall_app; split.
 - apply decompose_sound. specialize (H 0 B eq_refl). rewrite Nat.add_0_r in H; exact H.
 - apply IH; intros k A E. replace (S n+k) with (n+S k) by lia. apply H; exact E.
Qed.
Lemma facts_sound : forall G, valid_facts G (facts G).
Proof. intros G; apply facts_from_sound; intros k A E; simpl; constructor; exact E. Qed.
Lemma find_sound : forall fs G A t,
 valid_facts G fs -> find_fact A fs=Some t -> derives G t A.
Proof.
 induction fs as [|[B u] fs IH]; intros G A t H E; simpl in E; try discriminate.
 inversion H as [|? ? Hu Hfs]; subst; simpl in Hu.
 destruct (formula_eq_dec A B); [subst; inversion E; subst; exact Hu|eapply IH; eauto].
Qed.
Lemma arrows_sound : forall fs G A query t,
 valid_facts G fs -> (forall B u, query B=Some u -> derives G u B) ->
 try_arrows query A fs=Some t -> derives G t A.
Proof.
 induction fs as [|[B v] fs IH]; intros G A query t H HQ E; simpl in E; try discriminate.
 inversion H as [|? ? Hv Hfs]; subst; simpl in Hv.
 destruct B as [n| |B1 B2|B1 B2].
 - eapply IH; eauto.
 - eapply IH; eauto.
 - eapply IH; eauto.
 - destruct (formula_eq_dec A B2).
   + subst; destruct (query B1) as [u|] eqn:Eq.
     * inversion E; subst; eapply d_app; [exact Hv|eapply HQ; exact Eq].
     * eapply IH; eauto.
   + eapply IH; eauto.
Qed.
Theorem search_sound : search_sound_statement.
Proof.
 unfold search_sound_statement; induction fuel as [|k IH]; intros G A t H; simpl in H; [discriminate|].
 destruct (find_fact A (facts G)) as [u|] eqn:Ef.
 - inversion H; subst; eapply find_sound; eauto using facts_sound.
 - destruct A.
   + eapply arrows_sound; eauto using facts_sound.
   + eapply arrows_sound; eauto using facts_sound.
   + destruct (search k G A1) as [u|] eqn:E1; try discriminate.
     destruct (search k G A2) as [v|] eqn:E2; try discriminate.
     inversion H; subst; constructor; eapply IH; eauto.
   + destruct (search k (A1::G) A2) as [u|] eqn:Eu; inversion H; subst.
     constructor; eapply IH; eauto.
Qed.
Theorem labels_sound : labels_sound_statement.
Proof.
 intros fuel G A t; unfold judge.
 destruct (search fuel G A) as [u|] eqn:E; split; intros H; try discriminate.
 - inversion H; subst; eapply search_sound; eauto.
 - destruct (search fuel G (arrow A bottom)) as [v|] eqn:En; discriminate.
 - destruct (search fuel G (arrow A bottom)) as [v|] eqn:En; inversion H; subst.
   eapply search_sound; eauto.
Qed.
Theorem exclusivity : exclusivity_statement.
Proof.
 intros G A HC [[t Ht] [u Hu]]; apply (HC (app u t)); eapply d_app; eauto.
Qed.
Section Interpretation.
Variable lexical : nat -> Type.
Lemma hypothesis_realizes : forall G n A, nth_error G n=Some A ->
 inhabited (DTS.resolution (environment lexical G) (meaning lexical A)).
Proof.
 induction G as [|B G IH]; intros [|n] A H; try discriminate.
 - inversion H; subst. constructor. exact (@fst (meaning lexical A) (environment lexical G)).
 - destruct (IH n A H) as [f]; constructor; exact (fun c => f (snd c)).
Qed.
Theorem realization : realization_statement lexical.
Proof.
 intros G A t H; induction H.
 - eapply hypothesis_realizes; eauto.
 - destruct IHderives1 as [f], IHderives2 as [g].
   constructor; exact (fun c => existT (fun _ : meaning lexical A => meaning lexical B) (f c) (g c)).
 - destruct IHderives as [f]. constructor; exact (fun c => projT1 (f c)).
 - destruct IHderives as [f]. constructor; exact (fun c => projT2 (f c)).
 - destruct IHderives as [f]. constructor; exact (fun c a => f (a,c)).
 - destruct IHderives1 as [f], IHderives2 as [g]. constructor; exact (fun c => f c (g c)).
Qed.
Theorem model_consistency : model_consistency_statement lexical.
Proof.
 intros G [env] t H; destruct (realization G bottom t H) as [f]; exact (match f env with end).
Qed.
End Interpretation.
Theorem timeout_not_refutation : timeout_not_refutation_statement.
Proof.
 split; [reflexivity|].
 exists (app (hyp 1) (app (hyp 0) (hyp 2))).
 apply (search_sound 3 chain R); reflexivity.
Qed.
Theorem inconsistent_both : inconsistent_both_statement.
Proof. exists (hyp 0),(hyp 1); split; constructor; reflexivity. Qed.
Lemma find_complete : forall fs A t,
 In (A,t) fs -> exists u, find_fact A fs=Some u.
Proof.
 induction fs as [|[B v] fs IH]; intros A t H; [contradiction|].
 simpl; destruct (formula_eq_dec A B) as [E|E].
 - eexists; reflexivity.
 - destruct H as [H|H].
   + injection H as HAB Hvt; exfalso; apply E; symmetry; exact HAB.
   + eapply IH; exact H.
Qed.
Theorem forward_complete : forward_complete_statement.
Proof.
 intros G A t k H; destruct (find_complete (facts G) A t H) as [u Hu].
 exists u; simpl; rewrite Hu; reflexivity.
Qed.
Theorem independent_control : independent_control_statement.
Proof.
 split; intros t H.
 - destruct (realization without_Q [P] Q t H) as [f].
   exact (match f (tt,tt) with end).
 - destruct (realization all_true [P] (arrow Q bottom) t H) as [f].
   exact (match f (tt,tt) tt with end).
Qed.
Check search_sound. Print Assumptions search_sound.
Check labels_sound. Print Assumptions labels_sound.
Check exclusivity. Print Assumptions exclusivity.
Check realization. Print Assumptions realization.
Check model_consistency. Print Assumptions model_consistency.
Check timeout_not_refutation. Print Assumptions timeout_not_refutation.
Check inconsistent_both. Print Assumptions inconsistent_both.
Check forward_complete. Print Assumptions forward_complete.
Check independent_control. Print Assumptions independent_control.
Check shallow_unknown. Print Assumptions shallow_unknown.
Check deeper_yes. Print Assumptions deeper_yes.
Check sigma_forward. Print Assumptions sigma_forward.
Check certified_no. Print Assumptions certified_no.
Check implication_intro. Print Assumptions implication_intro.
Check both_intro. Print Assumptions both_intro.
Check unrelated_unknown. Print Assumptions unrelated_unknown.
