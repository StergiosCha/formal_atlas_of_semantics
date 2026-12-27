From Coq Require Import List Arith Lia.
Require Import ParallelismSpec.
Import ListNotations.
Lemma nodup_double : forall (xs : list nat), NoDup (xs ++ xs) <-> xs = [].
Proof.
 intros [|a xs].
 - simpl; split; auto; constructor.
 - split.
   + intros H; inversion H as [|? ? Hnot Hnd]; subst.
     exfalso; apply Hnot; apply in_or_app; right; simpl; auto.
   + discriminate.
Qed.
Theorem no_unresolved_copy : no_unresolved_copy_statement.
Proof. intros s; apply nodup_double. Qed.
Lemma fill_preserves G hs sigma s out :
  R.sound_substitution G sigma -> R.well_formed G hs s -> fill sigma s = Some out ->
  R.well_formed G [] out /\ slots out = [].
Proof.
  revert out; induction s as [p t|a IH|a IHa b IHb]; intros out HS HW HE; simpl in HE.
  - destruct (R.instantiate sigma t) as [u|] eqn:Et; try discriminate.
    inversion HE; subst; simpl. split.
    + eapply R.substitution_preserves_typing; eauto.
    + destruct t as [n|i]; simpl in Et.
      * inversion Et; reflexivity.
      * destruct (sigma i); inversion Et; reflexivity.
  - destruct (fill sigma a) as [a'|] eqn:Ea; try discriminate.
    inversion HE; subst; simpl. eapply IH; eauto.
  - destruct (fill sigma a) as [a'|] eqn:Ea; try discriminate.
    destruct (fill sigma b) as [b'|] eqn:Eb; try discriminate.
    inversion HE; subst; simpl. destruct HW as [Ha Hb].
    destruct (IHa a' HS Ha eq_refl) as [Ta Sa].
    destruct (IHb b' HS Hb eq_refl) as [Tb Sb].
    split; [split; assumption|rewrite Sa,Sb; reflexivity].
Qed.
Theorem fill_sound : fill_sound_statement.
Proof.
 intros G hs sigma s out HS HW HF.
 destruct (fill_preserves G hs sigma s out HS HW HF) as [Ht Hs].
 repeat split; auto. apply no_unresolved_copy; exact Hs.
Qed.
Theorem resolve_before_copy : resolve_before_copy_statement.
Proof. intros sigma s out H; simpl; rewrite H; reflexivity. Qed.
Theorem candidates : candidates_statement.
Proof. intros n; unfold candidate,local_shape; simpl; lia. Qed.
Theorem sharing_sound : sharing_sound_statement.
Proof.
 intros t n H; split; [apply map_length|]. unfold shared_choices.
 induction (leaves t); simpl; constructor; auto.
Qed.
Theorem sharing_uniform : sharing_uniform_statement.
Proof. intros t n m H; apply in_map_iff in H; destruct H as [i [E _]]; symmetry; exact E. Qed.
Theorem pair_exact : pair_exact_statement.
Proof.
 intros a b; split.
 - intros [n [H E]]; simpl in E; inversion E; subst.
   apply candidates in H; destruct H; subst; auto.
 - intros [[-> ->]|[-> ->]]; [exists 0|exists 1]; split; [apply candidates; auto|reflexivity|apply candidates; auto|reflexivity].
Qed.
Theorem fixed_reading_bridge : forall E global English American think believe,
  fixed_reading_bridge_statement E global English American think believe.
Proof.
 intros E global English American think believe a b.
 constructor; split.
 - intros [HL HR]; split; intros x Hx; [apply (HL (existT _ x Hx))|apply (HR (existT _ x Hx))].
 - intros [HL HR]; split; intros [x Hx]; [apply HL|apply HR]; exact Hx.
Qed.
Theorem genuine_separation : genuine_separation_statement.
Proof.
 split.
 - constructor. exists 0,1; split; [apply candidates; auto|].
   split; [apply candidates; auto|exact mixed_inhabited].
 - intros [[n [Hn H]]]; apply candidates in Hn; destruct Hn; subst.
   + exact (no_bound H).
   + exact (no_free H).
Qed.
Check no_unresolved_copy. Print Assumptions no_unresolved_copy.
Check fill_sound. Print Assumptions fill_sound.
Check resolve_before_copy. Print Assumptions resolve_before_copy.
Check candidates. Print Assumptions candidates.
Check sharing_sound. Print Assumptions sharing_sound.
Check sharing_uniform. Print Assumptions sharing_uniform.
Check pair_exact. Print Assumptions pair_exact.
Check fixed_reading_bridge. Print Assumptions fixed_reading_bridge.
Check genuine_separation. Print Assumptions genuine_separation.
Check mixed_inhabited. Print Assumptions mixed_inhabited.
Check no_bound. Print Assumptions no_bound.
Check no_free. Print Assumptions no_free.
Check distinct_bound_referents. Print Assumptions distinct_bound_referents.
Check unresolved_copy_fails. Print Assumptions unresolved_copy_fails.
Check resolved_copy_passes. Print Assumptions resolved_copy_passes.
Check positive_shared_bound. Print Assumptions positive_shared_bound.
Check positive_shared_free. Print Assumptions positive_shared_free.
