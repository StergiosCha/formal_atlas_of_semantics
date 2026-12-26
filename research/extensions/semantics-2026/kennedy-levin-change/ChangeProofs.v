(* ChangeProofs.v -- proofs of the statements in ChangeSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import QArith Lqa List.
Import ListNotations.
Require Scale_Structure.
Require Davidson1967.
From CHANGE Require Import ChangeSpec.
Open Scope Q_scope.

(* ---------------- General lemmas ---------------- *)
Lemma diff_cases : forall (X T : Type) (m : X -> T -> Q) d x t,
  (m x t <= d /\ diff m d x t = d) \/ (d < m x t /\ diff m d x t = m x t).
Proof.
  intros X T m d x t. unfold diff. destruct (Qle_bool (m x t) d) eqn:E.
  - left. split; [apply Qle_bool_iff; exact E | reflexivity].
  - right. split; [| reflexivity]. apply Qnot_le_lt. intros H.
    apply Qle_bool_iff in H. congruence.
Qed.

Lemma derived_min : forall S d, S d -> is_min (derived S d) d.
Proof.
  intros S d H. split; [split; [exact H | apply Qle_refl] |].
  intros e [_ He]; exact He.
Qed.

Lemma derived_max : forall S d hi, S d -> (is_max (derived S d) hi <-> is_max S hi).
Proof.
  intros S d hi H. split.
  - intros [[H1 H2] H3]. split; [exact H1 |]. intros e He.
    destruct (Qlt_le_dec e d) as [L | L]; [lra | apply H3; split; assumption].
  - intros [H1 H2]. split; [split; [exact H1 | exact (H2 d H)] |].
    intros e [He _]; exact (H2 e He).
Qed.

Lemma min_std_derived : forall S d v, S d -> (min_std (derived S d) v <-> d < v).
Proof.
  intros S d v H. split.
  - intros (lo & [[_ L] _] & Hv). lra.
  - intros Hv. exists d. split; [exact (derived_min S d H) | exact Hv].
Qed.

Lemma max_std_derived : forall S d v,
  S d -> (max_std (derived S d) v <-> max_std S v).
Proof.
  intros S d v H. unfold max_std. split; intros (hi & Hm & E); exists hi;
    (split; [apply (derived_max S d hi H); exact Hm | exact E]).
Qed.

(* A maximal degree is the maximum, up to ==. *)
Lemma max_std_eq : forall S M v, is_max S M -> (max_std S v <-> v == M).
Proof.
  intros S M v [H1 H2]. split.
  - intros (hi & [K1 K2] & E). pose proof (H2 hi K1). pose proof (K2 M H1). lra.
  - intros E. exists M. split; [split; assumption | exact E].
Qed.

Lemma max_std_dec : forall S v w, S v -> S w -> v <= w -> max_std S v -> max_std S w.
Proof.
  intros S v w Hv Hw L (hi & [K1 K2] & E). exists hi. split; [split; assumption |].
  pose proof (K2 w Hw). lra.
Qed.

Lemma DA_min_iff : forall (X Event : Type) (init fin : Event -> Q) S
    (m : X -> Q -> Q) x e, (forall y t, S (m y t)) ->
  (DA_min init fin S m x e <-> m x (init e) < m x (fin e)).
Proof.
  intros X Event init fin S m x e H. unfold DA_min, moc.
  rewrite (min_std_derived S _ _ (H x (init e))).
  destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[L E] | [L E]];
    rewrite E; split; intros K; lra.
Qed.

Lemma DA_max_iff : forall (X Event : Type) (init fin : Event -> Q) S
    (m : X -> Q -> Q) x e, (forall y t, S (m y t)) ->
  (DA_max init fin S m x e <->
     pos_max S m x (fin e) \/ pos_max S m x (init e)).
Proof.
  intros X Event init fin S m x e H. unfold DA_max, moc, pos_max.
  rewrite (max_std_derived S _ _ (H x (init e))).
  destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[L E] | [L E]];
    rewrite E; split; intros K; auto; destruct K as [K | K]; auto.
  - exact (max_std_dec S _ _ (H _ _) (H _ _) L K).
  - exact (max_std_dec S _ _ (H _ _) (H _ _) (Qlt_le_weak _ _ L) K).
Qed.

Lemma amount_cases : forall (X Event : Type) (init fin : Event -> Q)
    (m : X -> Q -> Q) x e,
  (m x (fin e) <= m x (init e) /\ amount init fin m x e == 0) \/
  (m x (init e) < m x (fin e) /\
   amount init fin m x e == m x (fin e) - m x (init e)).
Proof.
  intros X Event init fin m x e. unfold amount, moc.
  destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[L E] | [L E]];
    rewrite E; [left | right]; split; lra.
Qed.

(* ---------------- The small model ---------------- *)
Lemma ramp_cases : forall t,
  (t <= 0 /\ ramp t = 0) \/ (0 < t /\ 1 <= t /\ ramp t = 1) \/
  (0 < t /\ t < 1 /\ ramp t = t).
Proof.
  intros t. unfold ramp. destruct (Qle_bool t 0) eqn:E.
  - left. split; [apply Qle_bool_iff; exact E | reflexivity].
  - assert (0 < t).
    { apply Qnot_le_lt. intros H. apply Qle_bool_iff in H. congruence. }
    right. destruct (Qle_bool 1 t) eqn:F.
    + left. repeat split; auto. apply Qle_bool_iff; exact F.
    + right. repeat split; auto. apply Qnot_le_lt. intros K.
      apply Qle_bool_iff in K. congruence.
Qed.

Lemma dry_closed : forall x t, Closed (dry x t).
Proof.
  intros x t. unfold Closed. simpl.
  destruct (ramp_cases t) as [[A E] | [(A & B & E) | (A & B & E)]];
    destruct x; simpl; try rewrite E; split; lra.
Qed.

Lemma closed_max : is_max Closed 1.
Proof. split; [split; lra | intros e [_ H]; exact H]. Qed.

Lemma is_dry_iff : forall x t, is_dry x t <-> dry x t == 1.
Proof. intros x t. exact (max_std_eq Closed 1 _ closed_max). Qed.

Lemma dried_min_iff : forall x e,
  dried_min x e <-> dry x (ibeg e) < dry x (iend e).
Proof. intros x e. exact (DA_min_iff _ _ ibeg iend Closed dry x e dry_closed). Qed.

Lemma dried_max_iff : forall x e,
  dried_max x e <-> dry x (iend e) == 1 \/ dry x (ibeg e) == 1.
Proof.
  intros x e. rewrite <- !is_dry_iff.
  exact (DA_max_iff _ _ ibeg iend Closed dry x e dry_closed).
Qed.

Lemma shirt_steady : steady ibeg iend dry shirt (0, 1).
Proof.
  intros s t. unfold ibeg, iend. simpl. intros H1 H2 H3.
  destruct (ramp_cases s) as [[A E] | [(A & B & E) | (A & B & E)]];
    destruct (ramp_cases t) as [[A' E'] | [(A' & B' & E') | (A' & B' & E')]];
    rewrite E, E'; lra.
Qed.

(* Closed comparisons between rational constants. *)
Ltac compute_q := unfold ibeg, iend, proper, Qlt, Qle, Qeq in *;
  vm_compute; try reflexivity; try discriminate; try (intros; discriminate).

(* ---------------- Statement 1 ---------------- *)
Theorem comparative : comparative_statement.
Proof.
  repeat apply conj.
  - intros X s m x Hs. unfold K.AP_max. apply max_std_eq.
    destruct s; simpl in Hs; try discriminate Hs;
      (split; [simpl; lra | intros e He; simpl in He; lra]).
  - intros X s m x Hs. unfold K.AP_min. split.
    + intros (lo & [H1 _] & H2). destruct s; simpl in *; try discriminate Hs; lra.
    + intros H. exists 0. split; [| exact H].
      destruct s; simpl in Hs; try discriminate Hs;
        (split; [simpl; lra | intros e He; simpl in He; lra]).
  - intros X T S m x c t H. unfold K.more.
    rewrite (min_std_derived S _ _ (H c t)).
    destruct (diff_cases X T m (m c t) x t) as [[L E] | [L E]];
      rewrite E; split; intros; lra.
  - intros X T S m x c t H N. rewrite (max_std_derived S _ _ (H c t)).
    destruct (diff_cases X T m (m c t) x t) as [[L E] | [L E]]; rewrite E.
    + split; intros J; [destruct (N J) |].
      destruct N. exact (max_std_dec S _ _ (H _ _) (H _ _) L J).
    + reflexivity.
  - apply (max_std_derived Closed _ _ (dry_closed shirt 1)).
    apply (max_std_eq Closed 1 _ closed_max). compute_q.
  - intros H. apply (max_std_eq Closed 1 _ closed_max) in H. revert H. compute_q.
Qed.

(* ---------------- Statement 2 ---------------- *)
Lemma has_max_derived : forall S d, S d -> (has_max (derived S d) <-> has_max S).
Proof.
  intros S d H. split; intros [hi K]; exists hi; apply (derived_max S d hi H); exact K.
Qed.

Lemma open_contextual : forall S, ~ has_min S -> ~ has_max S ->
  forall r, available S r <-> r = Contextual.
Proof.
  intros S H1 H2 r. destruct r; simpl; split; intros K;
    try discriminate K; try contradiction; try reflexivity; split; assumption.
Qed.

Theorem scale_inheritance : scale_inheritance_statement.
Proof.
  split; [exact derived_min |]. split; [exact has_max_derived |].
  split; [| split; [| split]].
  - intros S d H. simpl. split; [exists d; exact (derived_min S d H) |].
    split; [| exact (has_max_derived S d H)].
    intros [N _]. apply N. exists d. exact (derived_min S d H).
  - intros s d H. simpl. rewrite (has_max_derived _ d H).
    exact (proj2 (K.endpoints s)).
  - apply open_contextual.
    + intros H. apply (proj1 (K.endpoints K.TotallyOpen)) in H. discriminate H.
    + intros H. apply (proj2 (K.endpoints K.TotallyOpen)) in H. discriminate H.
  - apply open_contextual.
    + intros [d [H1 H2]]. assert (d <= d * (1 # 2)) by (apply H2; lra). lra.
    + intros [d [H1 H2]]. assert (d + 1 <= d) by (apply H2; lra). lra.
Qed.

(* ---------------- Statement 3 ---------------- *)
Theorem atelic_truth : atelic_truth_statement.
Proof.
  split.
  - intros X Event init fin S m x e H.
    rewrite (DA_min_iff X Event init fin S m x e H). unfold K.more. split.
    + reflexivity.
    + unfold BECOME, K.AP_rel. split.
      * intros L. exists (m x (init e)). split; [apply H |]. split; lra.
      * intros (c & _ & N & L). apply Qnot_lt_le in N. lra.
  - split.
    + apply dried_min_iff. compute_q.
    + intros H. apply is_dry_iff in H. revert H. compute_q.
Qed.

(* ---------------- Statement 4 ---------------- *)
Theorem subinterval : subinterval_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros X S m x e H. split.
    + intros K s t H1 H2 H3.
      apply (DA_min_iff X ivl ibeg iend S m x (s, t) H).
      apply K; [exact H2 | split; assumption].
    + intros St e' P [H1 H2]. apply (DA_min_iff _ _ _ _ S m x e' H).
      exact (St _ _ H1 P H2).
  - split; [apply dried_min_iff; compute_q |].
    split; [compute_q |]. split; [split; compute_q |].
    intros H. apply dried_min_iff in H. revert H. compute_q.
  - intros X S m x t H (e & H1 & H2 & St & _).
    exists (ibeg e, t). split; [exact H1 |]. split; [apply Qle_refl |].
    apply (DA_min_iff X ivl ibeg iend S m x (ibeg e, t) H).
    apply St; [apply Qle_refl | exact H1 | apply Qlt_le_weak; exact H2].
  - split.
    + exists (0, 1). split; [compute_q |]. split; [compute_q |].
      split; [exact shirt_steady |]. apply dried_max_iff. left. compute_q.
    + intros (e & P & L & H). apply dried_max_iff in H. unfold proper in P.
      simpl in H.
      destruct (ramp_cases (iend e)) as [[A E] | [(A & B & E) | (A & B & E)]];
      destruct (ramp_cases (ibeg e)) as [[A' E'] | [(A' & B' & E') | (A' & B' & E')]];
        rewrite E, E' in H; destruct H; lra.
  - intros X Event init fin S m x e H N K.
    apply (DA_max_iff _ _ _ _ S m x e H) in K.
    apply N. destruct K as [(hi & K & _) | (hi & K & _)]; exists hi; exact K.
Qed.

(* ---------------- Statement 5 ---------------- *)
Theorem telic_truth : telic_truth_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros X Event init fin S m x e H.
    pose proof (DA_max_iff X Event init fin S m x e H) as I.
    split; [exact I |]. intros N.
    assert (J : DA_max init fin S m x e <-> pos_max S m x (fin e)).
    { rewrite I. split; [intros [K | K]; [exact K | destruct (N K)] | auto]. }
    split; [exact J |]. split.
    + rewrite J. unfold BECOME. split; [intros K; split; assumption | intros [_ K]; exact K].
    + intros K. apply J in K. apply (DA_min_iff _ _ _ _ S m x e H).
      apply Qnot_le_lt. intros L. apply N.
      exact (max_std_dec S _ _ (H _ _) (H _ _) L K).
  - split; [apply dried_max_iff; right; compute_q |]. split.
    + intros K. apply dried_min_iff in K. revert K. compute_q.
    + intros K. apply is_dry_iff in K. revert K. compute_q.
  - intros X S m x e H St. split.
    + intros e' P [H1 H2] L K. unfold proper in P.
      apply (DA_max_iff _ _ _ _ S m x e' H) in K.
      assert (B : forall t, ibeg e <= t -> t < iend e -> ~ pos_max S m x t).
      { intros t T1 T2 (hi & [_ M] & E).
        pose proof (St t (iend e) T1 T2 (Qle_refl _)).
        pose proof (M _ (H x (iend e))). lra. }
      destruct K as [K | K]; revert K; apply B; lra.
    + intros K P s H1 H2. unfold proper in P.
      apply (DA_max_iff _ _ _ _ S m x (s, iend e) H). left. simpl.
      apply (DA_max_iff _ _ _ _ S m x e H) in K.
      destruct K as [K | K]; [exact K |].
      refine (max_std_dec S _ _ (H _ _) (H _ _) _ K).
      apply Qlt_le_weak. apply St; [apply Qle_refl | exact P | apply Qle_refl].
  - intros X Event init fin m x e s L. unfold BECOME, moc.
    destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[A E] | [A E]];
      rewrite E; split.
    + intros; lra.
    + intros [_ K]; lra.
    + intros K; split; [intros K'; lra | exact K].
    + intros [_ K]; exact K.
  - split; [compute_q |]. intros K. revert K. compute_q.
    intros K; apply K; reflexivity.
Qed.

(* ---------------- Statement 6 ---------------- *)
Theorem one_standard : one_standard_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros X Event init fin S m M H HM x e. unfold DA_max.
    rewrite (max_std_derived S _ _ (H x (init e))). exact (max_std_eq S M _ HM).
  - intros [P HP].
    assert (A : proper (1 # 4, 1 # 2)) by compute_q.
    assert (B : dried_min shirt (1 # 4, 1 # 2)) by (apply dried_min_iff; compute_q).
    apply (HP shirt _ A) in B.
    assert (C : dried_min rug (1 # 4, 1 # 2)) by (apply (HP rug _ A); exact B).
    apply dried_min_iff in C. revert C. compute_q.
  - intros X Event init fin S m H x e.
    rewrite (DA_min_iff _ _ _ _ S m x e H).
    destruct (amount_cases X Event init fin m x e) as [[L E] | [L E]];
      rewrite E; split; intros; lra.
  - intros [P HP].
    assert (A : proper (1 # 2, 1)) by compute_q.
    assert (A' : proper (0, 1 # 2)) by compute_q.
    assert (B : dried_max shirt (1 # 2, 1)) by (apply dried_max_iff; left; compute_q).
    apply (HP shirt _ A) in B.
    assert (C : dried_max shirt (0, 1 # 2)) by (apply (HP shirt _ A'); exact B).
    apply dried_max_iff in C. destruct C as [C | C]; revert C; compute_q.
  - intros [s Hs]. destruct (Qlt_le_dec 0 s) as [L | L].
    + (* a smaller positive change *)
      set (t := if Qlt_le_dec s 1 then s * (1 # 2) else 1 # 2).
      assert (T : 0 < t /\ t < 1 /\ t < s).
      { unfold t. destruct (Qlt_le_dec s 1); repeat split; lra. }
      destruct T as (T1 & T2 & T3).
      assert (E : dry shirt t = t).
      { simpl. destruct (ramp_cases t) as [[A E] | [(A & B & E) | (A & B & E)]];
          [lra | lra | exact E]. }
      assert (K : dried_min shirt (0, t)).
      { apply dried_min_iff. unfold ibeg, iend, fst, snd. rewrite E.
        change (dry shirt 0) with 0. exact T1. }
      apply (Hs shirt (0, t) T1) in K.
      destruct (amount_cases thing ivl ibeg iend dry shirt (0, t)) as [[_ F] | [_ F]];
        change (dry shirt (iend (0, t))) with (dry shirt t) in F;
        change (dry shirt (ibeg (0, t))) with 0 in F; rewrite ?E in F; lra.
    + assert (A : proper (0, 1)) by compute_q.
      assert (K : dried_min rug (0, 1)).
      { apply (Hs rug _ A). eapply Qle_trans; [exact L |]. compute_q. }
      apply dried_min_iff in K. revert K. compute_q.
Qed.

(* ---------------- Statement 7 ---------------- *)
(* On steady change a shorter part has a strictly smaller amount. *)
Lemma steady_parts : forall (X : Type) (m : X -> Q -> Q) x e e',
  (forall s t, s == t -> m x s == m x t) ->
  steady ibeg iend m x e -> proper e' -> part e' e ->
  0 < amount ibeg iend m x e' /\
  amount ibeg iend m x e' <= amount ibeg iend m x e /\
  (ibeg e < ibeg e' \/ iend e' < iend e ->
   amount ibeg iend m x e' < amount ibeg iend m x e).
Proof.
  intros X m x e e' Ext St P [H1 H2]. unfold proper in P.
  pose proof (St _ _ H1 P H2) as M.
  assert (M1 : m x (ibeg e) <= m x (ibeg e') /\
               (ibeg e < ibeg e' -> m x (ibeg e) < m x (ibeg e'))).
  { assert (B : ibeg e' <= iend e) by lra.
    split; [| intros L; exact (St _ _ (Qle_refl _) L B)].
    destruct (Qlt_le_dec (ibeg e) (ibeg e')) as [L | L].
    - apply Qlt_le_weak. exact (St _ _ (Qle_refl _) L B).
    - assert (E : ibeg e == ibeg e') by lra. rewrite (Ext _ _ E). apply Qle_refl. }
  assert (M2 : m x (iend e') <= m x (iend e) /\
               (iend e' < iend e -> m x (iend e') < m x (iend e))).
  { assert (B : ibeg e <= iend e') by lra.
    split; [| intros L; exact (St _ _ B L (Qle_refl _))].
    destruct (Qlt_le_dec (iend e') (iend e)) as [L | L].
    - apply Qlt_le_weak. exact (St _ _ B L (Qle_refl _)).
    - assert (E : iend e' == iend e) by lra. rewrite (Ext _ _ E). apply Qle_refl. }
  destruct M1 as [M1 M1'], M2 as [M2 M2'].
  destruct (amount_cases X ivl ibeg iend m x e) as [[A E] | [A E]]; [lra |].
  destruct (amount_cases X ivl ibeg iend m x e') as [[A' E'] | [A' E']]; [lra |].
  rewrite E, E'. split; [lra |]. split; [lra |].
  intros [L | L]; [specialize (M1' L) | specialize (M2' L)]; lra.
Qed.

Theorem measure_phrase : measure_phrase_statement.
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - intros X Event init fin S m x e d H D.
    rewrite (DA_min_iff _ _ _ _ S m x e H). unfold mu_amount.
    destruct (amount_cases X Event init fin m x e) as [[L E] | [L E]];
      rewrite E; repeat split; intros; lra.
  - intros X m x e d D St E Ext. unfold mu_amount. split; [lra |].
    intros e' P Pt L K.
    destruct (steady_parts X m x e e' Ext St P Pt) as (_ & _ & B).
    specialize (B L). lra.
  - split; [exact shirt_steady |]. split; compute_q.
  - split.
    + intros X Event init fin m x e d H. unfold mu_printed, moc.
      destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[L E] | [L E]];
        rewrite E; lra.
    + split; compute_q. intros K; apply K; reflexivity.
  - intros X Event init fin S m x e lo small H Hlo [K _].
    unfold moc in K.
    assert (L : lo <= m x (init e)).
    { destruct Hlo as [[_ M] | [_ M]]; apply M;
        [apply H | split; [apply H | apply Qle_refl]]. }
    destruct (diff_cases X Q m (m x (init e)) x (fin e)) as [[A E] | [A E]];
      rewrite E in K; lra.
  - intros X m x e small Ext St [_ A] e' P Pt.
    destruct (steady_parts X m x e e' Ext St P Pt) as (B & C & _).
    split; lra.
Qed.

(* The hypotheses of parts (b) and (f) can be met together: the shirt dries
   by exactly 1 in (0,1). *)
Example measure_hypotheses_met :
  0 < 1 /\ steady ibeg iend dry shirt (0, 1) /\
  amount ibeg iend dry shirt (0, 1) == 1 /\
  (forall s t, s == t -> dry shirt s == dry shirt t) /\
  slightly_amended 1 (amount ibeg iend dry shirt (0, 1)).
Proof.
  split; [compute_q |]. split; [exact shirt_steady |]. split; [compute_q |].
  split; [| split; compute_q].
  intros s t H. simpl.
  destruct (ramp_cases s) as [[A E] | [(A & B & E) | (A & B & E)]];
    destruct (ramp_cases t) as [[A' E'] | [(A' & B' & E') | (A' & B' & E')]];
    rewrite E, E'; lra.
Qed.

(* ---------------- Statement 8 ---------------- *)
Theorem davidson : davidson_statement.
Proof.
  split; [| split].
  - intros X Event init fin S m caused a x keep full H N.
    assert (I : forall e, caused a e -> DA_max init fin S m x e ->
                DA_min init fin S m x e).
    { intros e Hc. apply telic_truth; [exact H | exact (N e Hc)]. }
    assert (C : forall e, completely init fin S m x e <-> DA_max init fin S m x e)
      by (intros e; reflexivity).
    split.
    + intros Inc R. apply (Dv.drop_modifiers X Event _ a x keep full Inc).
      destruct R as (e & [R1 R2] & R3). exists e.
      split; [split; [exact R1 | exact (I e R1 R2)] | exact R3].
    + split.
      * intros (e & [R1 R2] & R3). exists e.
        split; [split; [exact R1 | exact (I e R1 R2)] |].
        constructor; [apply C; exact R2 | exact R3].
      * intros (e & [R1 _] & R3). inversion R3; subst. exists e.
        split; [split; [exact R1 | apply C; assumption] | assumption].
  - intros [P HP].
    assert (A : proper (0, 1)) by compute_q.
    assert (B : dried_max shirt (0, 1)) by (apply dried_max_iff; left; compute_q).
    apply (HP shirt _ A) in B. destruct B as [_ B].
    assert (C : dried_max towel (0, 1)).
    { apply (HP towel _ A). split; [apply dried_min_iff; compute_q | exact B]. }
    apply dried_max_iff in C. destruct C as [C | C]; revert C; compute_q.
  - cbv zeta. split; [| split; [| split]].
    + intros e -> K. apply is_dry_iff in K. revert K. compute_q.
    + exists (0, 1). split; [split; [reflexivity |] |].
      * apply dried_max_iff. left. compute_q.
      * constructor; [compute_q | constructor].
    + exists (0, 1). split; [split; [reflexivity |] |].
      * apply dried_min_iff. compute_q.
      * constructor; [compute_q | constructor].
    + intros (e & [-> K] & _). apply dried_max_iff in K.
      destruct K as [K | K]; revert K; compute_q.
Qed.

Print Assumptions comparative.
Print Assumptions scale_inheritance.
Print Assumptions atelic_truth.
Print Assumptions subinterval.
Print Assumptions telic_truth.
Print Assumptions one_standard.
Print Assumptions measure_phrase.
Print Assumptions davidson.
Print Assumptions measure_hypotheses_met.
