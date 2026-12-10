(* Scratch proofs for Spathas & Alexiadou (2023). Each generalization is
   phrased in the semantics and finite interpretation of SA_Measurement. *)
From Coq Require Import QArith Lqa Lia List Bool.
From model_theoretic Require Import GQ_Properties Scale_Structure.
From Measurement Require Import SA_Measurement.
Open Scope Q_scope.

Lemma ordered_closed : forall b y t, 0 <= b -> b <= y -> y <= t ->
  ordered (interval b y (Some t)) = true.
Proof.
  intros b y t Hb Hy Ht. unfold ordered; simpl.
  rewrite !andb_true_iff, !Qle_bool_iff. auto.
Qed.

Lemma positive_ratio_value : forall a b, 0 < b -> positive_ratio a b = Some (a/b).
Proof.
  intros a b Hb. unfold positive_ratio. destruct (Qlt_le_dec 0 b); [reflexivity|lra].
Qed.

Lemma top_percentage : forall n b y t, 0 <= b -> b <= y -> y <= t -> 0 < t ->
  percentage n Top (interval b y (Some t)) =
  Some (Qle_bool (n/100) ((y-b)/t)).
Proof.
  intros n b y t Hb Hy Ht Hp.
  unfold percentage, endpoint_ratio. rewrite (ordered_closed _ _ _ Hb Hy Ht).
  cbn [endpoint_value lo observed ceiling]. rewrite positive_ratio_value by exact Hp. reflexivity.
Qed.

Lemma bottom_percentage : forall n b y t, 0 < b -> b <= y -> y <= t ->
  percentage n Bottom (interval b y (Some t)) =
  Some (Qle_bool (n/100) ((y-b)/b)).
Proof.
  intros n b y t Hb Hy Ht. unfold percentage, endpoint_ratio.
  rewrite (ordered_closed _ _ _ (Qlt_le_weak _ _ Hb) Hy Ht).
  cbn [endpoint_value lo observed ceiling]. rewrite positive_ratio_value by exact Hb. reflexivity.
Qed.

Theorem absolute_entails_relative : absolute_entails_relative_statement.
Proof.
  intros n b y Hn [_ Hb] [_ Hy] Hp Hby.
  unfold share_comparison.
  rewrite top_percentage by lra. rewrite bottom_percentage by lra.
  intro H; injection H as H. f_equal. apply Qle_bool_iff in H. apply Qle_bool_iff.
  apply Qle_shift_div_l; [exact Hp|].
  setoid_replace ((y-b)/1) with (y-b) in H by field.
  assert (0 <= n/100) by (apply Qle_shift_div_l; lra).
  apply Qle_trans with ((n/100)*1); [|lra].
  change (n/100*b <= n/100*1).
  setoid_rewrite (Qmult_comm (n/100)).
  apply Qmult_le_compat_r; assumption.
Qed.

Theorem unbounded_juxtaposition : unbounded_juxtaposition_statement.
Proof.
  intros n d side. unfold percentage, endpoint_ratio, juxtaposed.
  destruct (ordered (interval 0 d None)); [destruct side|]; reflexivity.
Qed.

Theorem shared_upper_licensing : shared_upper_licensing_statement.
Proof.
  intros b y upper Hdiff Hjuxt. unfold endpoint_ratio. rewrite Hdiff, Hjuxt.
  unfold juxtaposed. cbn [endpoint_value lo observed ceiling]. destruct upper as [t|].
  - unfold positive_ratio. destruct (Qlt_le_dec 0 t) as [Hp|Hz].
    + split; split; intros; eauto.
    + split; split; intros [x H]; try discriminate. destruct H as [E Hx].
      inversion E; subst. lra.
  - split; split; intros [x H]; try discriminate. destruct H as [E _]. discriminate.
Qed.

Lemma count_nonnegative : forall A (p : population A) xs, 0 <= count p xs.
Proof.
  intros A p xs. unfold count. change (inject_Z 0 <= inject_Z (Z.of_nat (cardl (members p) xs))).
  rewrite <- Zle_Qle. lia.
Qed.

Lemma count_inclusion : forall A (p : population A) xs ys, part_of p xs ys ->
  count p xs <= count p ys.
Proof.
  intros A p xs ys H. unfold count. rewrite <- Zle_Qle.
  apply Nat2Z.inj_le. apply cardl_mono. exact H.
Qed.

Lemma scaled_inclusion : forall A (p : population A) xs ys k, 0 < k ->
    part_of p xs ys -> scaled_count p xs k <= scaled_count p ys k.
Proof.
  intros A p xs ys k Hk Hsub. unfold scaled_count, Qdiv.
  apply Qmult_le_compat_r; [now apply count_inclusion|].
  apply Qlt_le_weak, Qinv_lt_0_compat, Hk.
Qed.

Lemma intersection_parts : forall A (p : population A) xs ys,
    part_of p (inter xs ys) xs /\ part_of p (inter xs ys) ys.
Proof.
  intros A p xs ys; split; intros x Hin Hx;
    unfold inter in Hx; apply andb_true_iff in Hx; tauto.
Qed.

Lemma part_of_intersection : forall A (p : population A) x s h,
  part_of p x s -> part_of p x h -> part_of p x (inter s h).
Proof.
  intros A p x s h Hs Hh i Hi Hx. unfold inter.
  apply andb_true_iff; split; auto.
Qed.

Theorem restricted_maxima : restricted_maxima_statement.
Proof.
  intros A p s h k Hk. destruct (intersection_parts A p s h) as [Hs Hh].
  split; split.
  - exists s; split; [apply sub_refl|reflexivity].
  - intros x Hx; now apply scaled_inclusion.
  - exists (inter s h); repeat split; assumption.
  - intros x Hxs Hxh. apply scaled_inclusion; [exact Hk|].
    now apply part_of_intersection.
Qed.

Theorem partitive_cancellation : partitive_cancellation_statement.
Proof. intros h s k Hs Hk. field; split; lra. Qed.

Theorem partitive_truth : partitive_truth_statement.
Proof.
  intros n h s k Hh Hhs Hs Hk. unfold partitive_percentage.
  destruct (Qlt_le_dec 0 k) as [_|Hk']; [|lra].
  assert (Hlo : 0 <= h/k) by (apply Qle_shift_div_l; lra).
  assert (Hhi : h/k <= s/k).
  { unfold Qdiv. apply Qmult_le_compat_r; [exact Hhs|].
    apply Qlt_le_weak, Qinv_lt_0_compat, Hk. }
  assert (Hceil : 0 < s/k) by (apply Qlt_shift_div_l; lra).
  unfold juxtaposed. rewrite top_percentage by lra.
  setoid_replace (h/k-0) with (h/k) by ring.
  now rewrite (partitive_cancellation h s k Hs Hk).
Qed.

Theorem finite_forward : finite_forward_statement.
Proof.
  intros A p s h n k Hs Hk. unfold in_partitive.
  apply partitive_truth; [apply count_nonnegative| |exact Hs|exact Hk].
  apply count_inclusion. apply intersection_parts.
Qed.

Theorem half_threshold : half_threshold_statement.
Proof.
  intros h s k Hs Hk Hh Hhs Heq. rewrite partitive_truth by assumption.
  assert (Hhalf : 50/100 == (1#2)) by reflexivity. rewrite Hhalf.
  assert (Hscale : (h/s)*s == h) by (field; lra).
  split.
  - split.
    + intro H; injection H as H; apply Qle_bool_iff in H.
      pose proof (Qmult_le_compat_r _ _ s H (Qlt_le_weak _ _ Hs)). lra.
    + intro H; f_equal. apply Qle_bool_iff, Qle_shift_div_l; lra.
  - split.
    + intro H. rewrite H in Hscale. lra.
    + intro H. apply Qle_antisym.
      * apply Qle_shift_div_r; lra.
      * apply Qle_shift_div_l; lra.
Qed.

Theorem finite_degree_predicate : finite_degree_predicate_statement.
Proof.
  intros A p s h k d Hk.
  destruct (restricted_maxima A p s h k Hk) as [[_ Hwhole] [_ Hboth]].
  destruct (intersection_parts A p s h) as [His Hih].
  change
    (((0 <= d /\ d <= scaled_count p s k) <-> nominal_degree p s k d) /\
    (((0 <= d /\ d <= scaled_count p s k) /\
       d <= scaled_count p (inter s h) k) <-> hired_degree p s h k d)).
  split; split.
  - intros [Hd Hs]. split; [exact Hd|]. exists s. split; [apply sub_refl|exact Hs].
  - intros [Hd [x [Hx Hdx]]]. split; [exact Hd|].
    eapply Qle_trans; [exact Hdx|now apply Hwhole].
  - intros [[Hd _] Hi]. split; [exact Hd|]. exists (inter s h); auto.
  - intros [Hd [x [Hs [Hh Hdx]]]].
    split; [split; [exact Hd|eapply Qle_trans; [exact Hdx|now apply Hwhole]]|].
    eapply Qle_trans; [exact Hdx|now apply Hboth].
Qed.

Theorem no_counts_only_absolute : no_counts_only_absolute_statement.
Proof.
  intros [f H]. pose proof (H 100%nat 200%nat 75%nat 100%nat) as HB.
  pose proof (H 100%nat 400%nat 75%nat 100%nat) as HC.
  assert (B : f 100%nat 75%nat = Some false) by (rewrite HB by lia; exact (proj1 (proj2 context_B))).
  assert (C : f 100%nat 75%nat = Some true) by (rewrite HC by lia; exact (proj1 (proj2 context_C))).
  congruence.
Qed.

Theorem density_has_no_maximum : density_has_no_maximum_statement.
Proof.
  intros miles Hm [n Hmax]. specialize (Hmax (S n)).
  unfold signs_per_mile, Qdiv in Hmax.
  apply (proj1 (Qmult_le_r _ _ _ (Qinv_lt_0_compat _ Hm))) in Hmax.
  rewrite <- Zle_Qle in Hmax. lia.
Qed.

Theorem exact_readings_disjoint : exact_readings_disjoint_statement.
Proof.
  intros n b y Hn [Hb _] [_ Hy] Hp Hby [Htop Hbottom].
  unfold exact_percentage, endpoint_ratio, share_comparison in Htop, Hbottom.
  rewrite (ordered_closed b y 1 Hb Hby Hy) in Htop, Hbottom.
  cbn [endpoint_value ceiling observed lo] in Htop, Hbottom.
  rewrite positive_ratio_value in Htop by reflexivity.
  rewrite positive_ratio_value in Hbottom by exact Hp.
  injection Htop as Etop; injection Hbottom as Ebottom.
  apply Qeq_bool_iff in Etop, Ebottom.
  setoid_replace ((y-b)/1) with (y-b) in Etop by field.
  assert (Ht : 0 < n/100) by (apply Qlt_shift_div_l; lra).
  assert (He : b*((y-b)/b) == y-b) by (apply Qmult_div_r; lra).
  rewrite <- Ebottom in He.
  assert (Hprod : (n/100)*(1-b) == 0) by nra.
  apply Qmult_integral in Hprod; destruct Hprod; lra.
Qed.
