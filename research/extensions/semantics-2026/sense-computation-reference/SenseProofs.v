(* SenseProofs.v -- proofs of the statements in SenseSpec.v. *)

From Coq Require Import List Arith Bool Lia Setoid.
Import ListNotations.
Require montague.PTQ.
From Sense Require Import SenseSpec.

Ltac tm_ind t :=
  induction t as [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb
                 |N IHN B IHB|N IHN B IHB|N IHN B IHB|m B IHB
                 |a IHa|a IHa|x y|p x y|p x|v c IHc x].
Ltac conjs := repeat match goal with H : _ /\ _ |- _ => destruct H end.

(* ---------------- the program, as a function ---------------- *)
Section Core.
Variables (E W : Type) (I : interp E W).

(* The value the program computes: the output of (16), clause by clause. *)
Fixpoint val (t : lf) : (nat -> E) -> W -> Prop :=
  match t with
  | Not a => fun z i => ~ val a z i
  | And a b => fun z i => val a z i /\ val b z i
  | Or a b => fun z i => val a z i \/ val b z i
  | If a b => fun z i => val a z i -> val b z i
  | Every N B => fun z i => forall x, val N (x .: z) i -> val B (x .: z) i
  | An N B => fun z i => exists x, val N (x .: z) i /\ val B (x .: z) i
  | No N B => fun z i => ~ exists x, val N (x .: z) i /\ val B (x .: z) i
  | Nm m B => fun z i => exists x, x = v_name I m /\ val B (x .: z) i
  | Nec a => fun z i => forall j, acc I i j -> val a z j
  | Pos a => fun z i => exists j, acc I i j /\ val a z j
  | Is x y => fun z _ => z x = z y
  | P2 p x y => fun z i => v_p2 I p (z x) (z y) i
  | P1 p x => fun z i => v_p1 I p (z x) i
  | Att v c x => fun z i => v_att I v (inst 0 z c) (z x) i
  end.

Lemma D_val : forall s n t R, D I s n t R -> R = val t.
Proof. induction 1; simpl; subst; reflexivity. Qed.

Lemma D_scoped : forall s n t R, D I s n t R -> scoped n t.
Proof. induction 1; simpl; intuition. Qed.

Lemma total : forall t n, scoped n t -> D I false n t (val t).
Proof.
  tm_ind t; simpl; intros n Hs; conjs.
  - apply D_not; auto.
  - apply D_and; auto.
  - apply D_or; auto.
  - apply D_if; auto.
  - apply (D_every I false n N B (val B) (val N)); auto.
  - apply (D_an I false n N B (val B) (val N)); auto.
  - apply (D_no I false n N B (val B) (val N)); auto.
  - apply (D_nm I false n m B (val B)); auto.
  - apply D_nec; auto.
  - apply D_pos; auto.
  - apply D_is; auto; intro X; discriminate X.
  - apply D_p2; auto; intro X; discriminate X.
  - apply D_p1; auto.
  - apply D_att; auto; intro X; discriminate X.
Qed.

Lemma val_r : forall t z i, val t z i <-> r I t z i.
Proof.
  tm_ind t; intros z i; simpl; try reflexivity.
  - rewrite IHa; reflexivity.
  - rewrite IHa, IHb; reflexivity.
  - rewrite IHa, IHb; reflexivity.
  - rewrite IHa, IHb; reflexivity.
  - setoid_rewrite IHN; setoid_rewrite IHB; reflexivity.
  - setoid_rewrite IHN; setoid_rewrite IHB; reflexivity.
  - setoid_rewrite IHN; setoid_rewrite IHB; reflexivity.
  - split.
    + intros [x [-> H]]; apply IHB; exact H.
    + intros H; exists (v_name I m); split; [reflexivity | apply IHB; exact H].
  - setoid_rewrite IHa; reflexivity.
  - setoid_rewrite IHa; reflexivity.
Qed.

Lemma D_r : forall s n t R, D I s n t R -> forall z i, R z i <-> r I t z i.
Proof. intros s n t R H z i. rewrite (D_val _ _ _ _ H). apply val_r. Qed.

Lemma agree_cons : forall n (z z' : nat -> E) x,
  (forall j, j < n -> z j = z' j) ->
  forall j, j < S n -> (x .: z) j = (x .: z') j.
Proof. intros n z z' x Hz [|j] Hj; simpl; [reflexivity | apply Hz; lia]. Qed.

Lemma inst_ext : forall (c : lf) k n (z z' : nat -> E),
  scoped (k + n) c -> (forall j, j < n -> z j = z' j) ->
  inst k z c = inst k z' c.
Proof.
  assert (L : forall k n (z z' : nat -> E) x, x < k + n ->
            (forall j, j < n -> z j = z' j) -> ileaf k z x = ileaf k z' x).
  { intros k n z z' x Hx Hz. unfold ileaf.
    destruct (x <? k) eqn:Ex; [reflexivity|].
    apply Nat.ltb_ge in Ex. f_equal. apply Hz. lia. }
  intros c; tm_ind c; simpl; intros k n z z' Hs Hz; conjs; f_equal;
    try (eapply L; eassumption);
    try (match goal with
         | IH : forall k n z z', scoped (k + n) ?c -> _ |- inst ?k0 _ ?c = _ =>
             apply (IH k0 n); assumption
         end).
Qed.

Lemma r_ext : forall (t : lf) n (z z' : nat -> E), scoped n t ->
  (forall j, j < n -> z j = z' j) -> forall i, r I t z i <-> r I t z' i.
Proof.
  intros t; tm_ind t; simpl; intros n z z' Hs Hz i; conjs.
  - rewrite (IHa n z z') by assumption; reflexivity.
  - rewrite (IHa n z z'), (IHb n z z') by assumption; reflexivity.
  - rewrite (IHa n z z'), (IHb n z z') by assumption; reflexivity.
  - rewrite (IHa n z z'), (IHb n z z') by assumption; reflexivity.
  - assert (A1 : forall x, r I N (x .: z) i <-> r I N (x .: z') i)
      by (intro; apply (IHN (S n)); [assumption | apply agree_cons; assumption]).
    assert (A2 : forall x, r I B (x .: z) i <-> r I B (x .: z') i)
      by (intro; apply (IHB (S n)); [assumption | apply agree_cons; assumption]).
    setoid_rewrite A1; setoid_rewrite A2; reflexivity.
  - assert (A1 : forall x, r I N (x .: z) i <-> r I N (x .: z') i)
      by (intro; apply (IHN (S n)); [assumption | apply agree_cons; assumption]).
    assert (A2 : forall x, r I B (x .: z) i <-> r I B (x .: z') i)
      by (intro; apply (IHB (S n)); [assumption | apply agree_cons; assumption]).
    setoid_rewrite A1; setoid_rewrite A2; reflexivity.
  - assert (A1 : forall x, r I N (x .: z) i <-> r I N (x .: z') i)
      by (intro; apply (IHN (S n)); [assumption | apply agree_cons; assumption]).
    assert (A2 : forall x, r I B (x .: z) i <-> r I B (x .: z') i)
      by (intro; apply (IHB (S n)); [assumption | apply agree_cons; assumption]).
    setoid_rewrite A1; setoid_rewrite A2; reflexivity.
  - apply (IHB (S n)); [assumption | apply agree_cons; assumption].
  - assert (A : forall j, r I a z j <-> r I a z' j)
      by (intro; apply (IHa n); assumption).
    setoid_rewrite A; reflexivity.
  - assert (A : forall j, r I a z j <-> r I a z' j)
      by (intro; apply (IHa n); assumption).
    setoid_rewrite A; reflexivity.
  - rewrite (Hz x), (Hz y) by assumption; reflexivity.
  - rewrite (Hz x), (Hz y) by assumption; reflexivity.
  - rewrite (Hz x) by assumption; reflexivity.
  - rewrite (inst_ext c 0 n z z') by assumption.
    rewrite (Hz x) by assumption; reflexivity.
Qed.

End Core.

(* ---------------- Statement 1 ---------------- *)
Theorem program_correct : program_correct_statement.
Proof.
  intros E W I. split; [|split; [|split]].
  - intros n t Hs. exists (val E W I t). apply total; exact Hs.
  - intros s n t R H. split; [exact (D_scoped _ _ _ _ _ _ _ H) | exact (D_r _ _ _ _ _ _ _ H)].
  - intros s n t R H z z' Hz i.
    rewrite (D_r _ _ _ _ _ _ _ H z i), (D_r _ _ _ _ _ _ _ H z' i).
    apply (r_ext E W I t n); [exact (D_scoped _ _ _ _ _ _ _ H) | exact Hz].
  - intros s n t R R' H H'.
    rewrite (D_val _ _ _ _ _ _ _ H), (D_val _ _ _ _ _ _ _ H'). reflexivity.
Qed.

(* ---------------- Statement 2 ---------------- *)
Lemma strict_liberal : forall E W (I : interp E W) n t R,
  D I true n t R -> D I false n t R.
Proof.
  intros E W I n t R H.
  induction H; econstructor; eauto; intro X; discriminate X.
Qed.

Theorem printed_program : printed_program_statement.
Proof.
  intros E W I p1 p2.
  split; [exact (strict_liberal E W I)|].
  split.
  { exact (D_if I true 0 _ _ _ _
             (D_an I true 0 _ _ _ _ (D_p1 I true 1 walk 0 ltac:(lia))
                                    (D_p1 I true 1 woman 0 ltac:(lia)))
             (D_no I true 0 _ _ _ _ (D_p1 I true 1 talk 0 ltac:(lia))
                                    (D_p1 I true 1 man 0 ltac:(lia)))). }
  split.
  { exact (D_an I true 0 _ _ _ _
             (D_every I true 1 _ _ _ _
                (D_p2 I true 2 kiss 0 1 ltac:(lia) ltac:(lia) ltac:(intros _; lia))
                (D_p1 I true 2 boy 0 ltac:(lia)))
             (D_p1 I true 1 girl 0 ltac:(lia))). }
  split.
  { exact (D_an I true 0 _ _ _ _
             (D_nec I true 1 _ _
                (D_every I true 1 _ _ _ _
                   (D_p2 I true 2 kiss 0 1 ltac:(lia) ltac:(lia) ltac:(intros _; lia))
                   (D_p1 I true 2 unicorn 0 ltac:(lia))))
             (D_p1 I true 1 man 0 ltac:(lia))). }
  split.
  { assert (S1 : scoped 2 (If (P1 walk 1) no_man_talks))
      by (unfold no_man_talks; simpl; lia).
    assert (S2 : true = true -> 0 = 0 /\ ~ occurs 0 (If (P1 walk 1) no_man_talks))
      by (intros _; unfold no_man_talks; simpl; lia).
    exact (D_an I true 0 _ _ _ _
             (D_nm I true 1 mary _ _
                (D_att I true 2 aware (If (P1 walk 1) no_man_talks) 0
                   S1 ltac:(lia) S2))
             (D_p1 I true 1 woman 0 ltac:(lia))). }
  split.
  { intros [R H]. unfold t10i in H. inversion H; subst.
    match goal with H' : D _ _ _ (Att _ _ _) _ |- _ => inversion H'; subst end.
    match goal with H' : true = true -> _ |- _ =>
      destruct (H' eq_refl) as [_ Hn]; apply Hn; simpl; reflexivity end. }
  split.
  { assert (S1 : scoped 1 (P1 run 0)) by (simpl; lia).
    exact (D_nm I false 0 mary _ _
             (D_att I false 1 try (P1 run 0) 0 S1 ltac:(lia)
                ltac:(intro X; discriminate X))). }
  split.
  { intros [R H]. unfold t_refl in H. inversion H; subst.
    match goal with H' : D _ _ _ (P2 _ _ _) _ |- _ => inversion H'; subst end.
    match goal with H' : true = true -> _ |- _ => exact (H' eq_refl eq_refl) end. }
  exact (D_an I false 0 _ _ _ _
           (D_p2 I false 1 love 0 0 ltac:(lia) ltac:(lia) ltac:(intro X; discriminate X))
           (D_p1 I false 1 man 0 ltac:(lia))).
Qed.

(* ---------------- identity of senses: two invariants ---------------- *)
Fixpoint size {L : Type} (t : tm L) : nat :=
  match t with
  | Not a | Nec a | Pos a => S (size a)
  | And a b | Or a b | If a b | Every a b | An a b | No a b =>
      S (size a + size b)
  | Nm _ a => S (size a)
  | Att _ c _ => S (size c)
  | _ => 1
  end.

Lemma qeq_size : forall L (t u : tm L), qeq t u -> size t = size u.
Proof. induction 1; simpl; lia. Qed.

Fixpoint noand {L : Type} (t : tm L) : Prop :=
  match t with
  | And _ _ => False
  | Not a | Nec a | Pos a => noand a
  | Or a b | If a b | Every a b | An a b | No a b => noand a /\ noand b
  | Nm _ a => noand a
  | Att _ c _ => noand c
  | _ => True
  end.

Lemma qeq_noand : forall L (t u : tm L), qeq t u ->
  (noand t -> t = u) /\ (noand u -> t = u).
Proof.
  induction 1; simpl; conjs;
    try (split; intro Hn; conjs; solve [contradiction | reflexivity
          | symmetry; auto | f_equal; auto]).
  split; intro Hn.
  - assert (t = u) by auto; subst; auto.
  - assert (u = v) by auto; subst; auto.
Qed.

Lemma inst_qeq : forall E (t u : lf), qeq t u ->
  forall k (z : nat -> E), qeq (inst k z t) (inst k z u).
Proof.
  induction 1; intros k z; simpl;
    [ apply q_swap | apply q_refl | apply q_sym; auto
    | eapply q_trans; eauto | apply q_not; auto | apply q_and; auto
    | apply q_or; auto | apply q_if; auto | apply q_every; auto
    | apply q_an; auto | apply q_no; auto | apply q_nm; auto
    | apply q_nec; auto | apply q_pos; auto | apply q_att; auto ].
Qed.

Lemma d_ne_e : t10d <> t10e.
Proof. unfold t10d, t10e, a_woman_walks, no_man_talks; congruence. Qed.

Lemma d_e_same : forall (E W : Type) (I : interp E W) (n1 v1 n2 v2 : lf) z i,
  r I (If (An n1 v1) (No n2 v2)) z i <-> r I (If (An n2 v2) (No n1 v1)) z i.
Proof. intros; simpl; tauto. Qed.

(* ---------------- Statement 3 ---------------- *)
Theorem hyperintensional : hyperintensional_statement.
Proof.
  split; [exact d_e_same|].
  split; [exact d_ne_e|].
  split.
  { intros t; tm_ind t; intro H; try discriminate H.
    injection H as H. exact (IHa H). }
  split.
  { split.
    - intros H P.
      specialize (H unit unit
        (mk_interp unit unit (fun _ => tt) (fun _ _ _ => P)
           (fun _ _ _ _ => True) (fun _ _ => True) (fun _ _ _ _ => True))
        (P1 man 0) (fun _ => tt) tt).
      simpl in H. apply H.
    - intros dne E W I t z i. simpl. split; [apply dne | tauto]. }
  split.
  { intros a b Hab. split; [|apply q_swap].
    intro H. injection H as H1 H2. exact (Hab H1). }
  split.
  { intros t H. apply qeq_size in H. simpl in H. lia. }
  intro H. apply qeq_noand in H. destruct H as [H _].
  apply d_ne_e. apply H.
  unfold t10d, a_woman_walks, no_man_talks; simpl; tauto.
Qed.

(* ---------------- Statement 4 ---------------- *)
Lemma qeq_r : forall (E W : Type) (I : interp E W), respects I ->
  forall t u : lf, qeq t u -> forall z i, r I t z i <-> r I u z i.
Proof.
  intros E W I HR t u H.
  induction H; intros z i; simpl.
  - tauto.
  - reflexivity.
  - symmetry; apply IHqeq.
  - etransitivity; [apply IHqeq1 | apply IHqeq2].
  - rewrite IHqeq; reflexivity.
  - rewrite IHqeq1, IHqeq2; reflexivity.
  - rewrite IHqeq1, IHqeq2; reflexivity.
  - rewrite IHqeq1, IHqeq2; reflexivity.
  - setoid_rewrite IHqeq1; setoid_rewrite IHqeq2; reflexivity.
  - setoid_rewrite IHqeq1; setoid_rewrite IHqeq2; reflexivity.
  - setoid_rewrite IHqeq1; setoid_rewrite IHqeq2; reflexivity.
  - apply IHqeq.
  - setoid_rewrite IHqeq; reflexivity.
  - setoid_rewrite IHqeq; reflexivity.
  - apply HR. apply inst_qeq. exact H.
Qed.

Definition I13 : interp unit unit :=
  mk_interp unit unit (fun _ => tt) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ => True)
    (fun _ c _ _ => c = inst 0 (fun _ => tt) t10d).

Definition Iswap : interp unit unit :=
  mk_interp unit unit (fun _ => tt) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ => True)
    (fun _ c _ _ => c = And (P1 man (Ent tt)) (P1 walk (Ent tt))).

Definition I7 : interp unit unit :=
  mk_interp unit unit (fun _ => tt) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ => True)
    (fun _ c _ _ => c = inst 0 (fun _ => tt) all_ww).

Theorem attitudes : attitudes_statement.
Proof.
  split.
  { exists unit, unit, I13, (fun _ => tt), tt.
    assert (K : noand (inst 0 (fun _ : nat => tt) t10d)) by (simpl; tauto).
    split; [|split].
    - intros v c c' x i Hq. simpl. apply qeq_noand in Hq. destruct Hq as [H1 H2].
      split; intro Hc.
      + subst c. symmetry. apply H1. exact K.
      + subst c'. apply H2. exact K.
    - simpl. reflexivity.
    - simpl. intro H. cbv in H. discriminate H. }
  split; [exact qeq_r|].
  split.
  { exists unit, unit, Iswap,
      (Nm mary (Att believe (And (P1 man 0) (P1 walk 0)) 0)),
      (Nm mary (Att believe (And (P1 walk 0) (P1 man 0)) 0)),
      (fun _ => tt), tt.
    split; [|split].
    - apply q_nm. apply q_att. apply q_swap.
    - simpl. reflexivity.
    - simpl. intro H. cbv in H. discriminate H. }
  split.
  { intros E W I HI z i. simpl. split; intros H x Hx.
    - apply HI. exact Hx.
    - exact Hx. }
  exists unit, unit, I7, (fun _ => tt), tt.
  split; [|split].
  - intros x i. simpl. tauto.
  - simpl. reflexivity.
  - simpl. intro H. cbv in H. discriminate H.
Qed.

(* ---------------- Statement 5 ---------------- *)
Definition Itriv : interp unit unit :=
  mk_interp unit unit (fun _ => tt) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ => True) (fun _ _ _ _ => True).

Lemma determined_iff : forall t, determined t <-> scoped 0 t.
Proof.
  intros t; split.
  - intros H. destruct (H unit unit Itriv) as [R HR].
    exact (D_scoped _ _ _ _ _ _ _ HR).
  - intros H E W I. exists (val E W I t). apply total; exact H.
Qed.

Lemma se_char : forall G b, strictly_entail G b <->
  (forall x, In x (b :: G) -> scoped 0 x) /\
  (forall (E W : Type) (I : interp E W) z w,
     (forall x, In x G -> r I x z w) -> r I b z w).
Proof.
  intros G b; split.
  - intros [Hd H]; split.
    + intros x Hx; apply determined_iff; auto.
    + intros E W I z w Hr.
      destruct (Hd b (or_introl eq_refl) E W I) as [Rb Db].
      apply (D_r _ _ _ _ _ _ _ Db). apply (H E W I Rb z w Db).
      intros x Hx Rx Dx. apply (D_r _ _ _ _ _ _ _ Dx). auto.
  - intros [Hs H]; split.
    + intros x Hx; apply determined_iff; auto.
    + intros E W I Rb z w Db Hx. apply (D_r _ _ _ _ _ _ _ Db). apply H.
      intros x Hin.
      pose proof (total E W I x 0 (Hs x (or_intror Hin))) as Dx.
      apply (D_r _ _ _ _ _ _ _ Dx). exact (Hx x Hin _ Dx).
Qed.

Lemma se1 : forall a b, strictly_entail [a] b <->
  (scoped 0 a /\ scoped 0 b) /\
  (forall (E W : Type) (I : interp E W) z w, r I a z w -> r I b z w).
Proof.
  intros a b. rewrite se_char. split.
  - intros [Hs H]. split.
    + split; apply Hs; simpl; auto.
    + intros E W I z w Ha. apply H. intros x [<- | []]. exact Ha.
  - intros [[Sa Sb] H]. split.
    + intros x [<- | [<- | []]]; assumption.
    + intros E W I z w Hx. apply H. apply Hx. left; reflexivity.
Qed.

Lemma se2 : forall a b c, strictly_entail [a; b] c <->
  (scoped 0 a /\ scoped 0 b /\ scoped 0 c) /\
  (forall (E W : Type) (I : interp E W) z w,
     r I a z w -> r I b z w -> r I c z w).
Proof.
  intros a b c. rewrite se_char. split.
  - intros [Hs H]. split.
    + repeat split; apply Hs; simpl; auto.
    + intros E W I z w Ha Hb. apply H. intros x [<- | [<- | []]]; assumption.
  - intros [[Sa [Sb Sc]] H]. split.
    + intros x [<- | [<- | [<- | []]]]; assumption.
    + intros E W I z w Hx. apply H; apply Hx; simpl; auto.
Qed.

Lemma d_e_scoped : scoped 0 t10d /\ scoped 0 t10e.
Proof. unfold t10d, t10e, a_woman_walks, no_man_talks; simpl; lia. Qed.

Theorem entailment : entailment_statement.
Proof.
  split.
  { intros a Ha. apply se1. split; [split; exact Ha | auto]. }
  split.
  { intros a b c H1 H2. apply se1 in H1. apply se1 in H2. apply se1.
    destruct H1 as [[Sa Sb] H1], H2 as [[_ Sc] H2].
    split; [split; assumption | intros; apply H2, H1; assumption]. }
  split.
  { destruct d_e_scoped as [Sd Se]. split; [|split; [|exact d_ne_e]].
    - apply se1. split; [split; assumption|].
      intros E W I z w. apply (d_e_same E W I).
    - apply se1. split; [split; assumption|].
      intros E W I z w. apply (d_e_same E W I). }
  split.
  { intros a b c. rewrite !se1. simpl. split.
    - intros [[Sc [Sa Sb]] H]. split; (split; [tauto|]);
        intros E W I z w Hc; destruct (H E W I z w Hc); assumption.
    - intros [[[Sc Sa] H1] [[_ Sb] H2]]. split; [tauto|].
      intros E W I z w Hc; split; [apply H1 | apply H2]; exact Hc. }
  split.
  { intros a b c. rewrite !se1. simpl. split.
    - intros [[[Sa Sb] Sc] H]. split; (split; [tauto|]);
        intros E W I z w Hx; apply H; [left | right]; exact Hx.
    - intros [[[Sa Sc] H1] [[Sb _] H2]]. split; [tauto|].
      intros E W I z w [Hx | Hx]; [apply H1 | apply H2]; exact Hx. }
  split.
  { intros a b c. rewrite !se1. simpl. split.
    - intros [[[Sc Sa] Sb] H]. split; [tauto|].
      intros E W I z w Hc Ha. apply H. split; assumption.
    - intros [[Sc [Sa Sb]] H]. split; [tauto|].
      intros E W I z w [Hc Ha]. exact (H E W I z w Hc Ha). }
  split.
  { intros a b c. rewrite se1, se2. simpl. split.
    - intros [[Sa [Sb Sc]] H]. split; [tauto|].
      intros E W I z w [Ha Hb]. exact (H E W I z w Ha Hb).
    - intros [[[Sa Sb] Sc] H]. split; [tauto|].
      intros E W I z w Ha Hb. apply H. split; assumption. }
  intros em a Ha. apply se1. split; [split; exact Ha|].
  intros E W I z w. simpl. destruct (em (r I a z w)); tauto.
Qed.

(* ---------------- section 7: a family of models ---------------- *)
(* Propositional terms with two demonstratives, evaluated by the Strong
   Kleene tables; o1 and o2 are what the demonstratives determine. *)
Inductive dn : Type :=
| DThis1 | DThis2 | DNot (p : dn) | DAnd (p q : dn) | DOr (p q : dn)
| DIf (p q : dn) | DTrue (p : dn) | DFalse (p : dn) | DDen (p : dn).

Definition k_and (a b : option bool) : option bool :=
  match a, b with
  | Some false, _ => Some false
  | _, Some false => Some false
  | Some true, Some true => Some true
  | _, _ => None
  end.
Definition k_or (a b : option bool) : option bool :=
  match a, b with
  | Some true, _ => Some true
  | _, Some true => Some true
  | Some false, Some false => Some false
  | _, _ => None
  end.
Definition k_if (a b : option bool) : option bool :=
  match a, b with
  | Some false, _ => Some true
  | _, Some true => Some true
  | Some true, Some false => Some false
  | _, _ => None
  end.

Fixpoint dval (o1 o2 : option bool) (p : dn) : option bool :=
  match p with
  | DThis1 => o1
  | DThis2 => o2
  | DNot p => option_map negb (dval o1 o2 p)
  | DAnd p q => k_and (dval o1 o2 p) (dval o1 o2 q)
  | DOr p q => k_or (dval o1 o2 p) (dval o1 o2 q)
  | DIf p q => k_if (dval o1 o2 p) (dval o1 o2 q)
  | DTrue p => dval o1 o2 p
  | DFalse p => option_map negb (dval o1 o2 p)
  | DDen p => Some (match dval o1 o2 p with Some _ => true | None => false end)
  end.

Definition evalM (o1 o2 : option bool) (ant : dn -> dn -> Prop) : cmodel unit :=
  mk_cmodel unit dn DNot DAnd DOr DIf DTrue DFalse DDen ant
    (fun p t => exists b, dval o1 o2 p = Some b /\ forall i, t i <-> b = true).

Section EvalM.
Variables (o1 o2 : option bool) (ant : dn -> dn -> Prop).
Let M := evalM o1 o2 ant.

Lemma const_false : forall b : bool, (forall i : unit, False <-> b = true) -> b = false.
Proof. intros [|] H; [exfalso; apply (H tt); reflexivity | reflexivity]. Qed.
Lemma const_true : forall b : bool, (forall i : unit, True <-> b = true) -> b = true.
Proof. intros b H; apply (H tt); exact Logic.I. Qed.

Lemma ev14 : post14 M.
Proof.
  intros p t t' [b [Hb H]] [b' [Hb' H']] i. simpl in *.
  rewrite Hb in Hb'. injection Hb' as <-. rewrite H, H'. reflexivity.
Qed.

Lemma ev16 : post16 M.
Proof.
  repeat split.
  - intros p t [b [Hb H]]. exists (negb b). simpl. rewrite Hb. split; [reflexivity|].
    intro i. rewrite H. destruct b; simpl; intuition congruence.
  - intros p q t u [b [Hb H]] [c [Hc H']]. exists (b && c). simpl. rewrite Hb, Hc.
    split; [destruct b, c; reflexivity|].
    intro i. rewrite H, H'. destruct b, c; simpl; intuition congruence.
  - intros p q t u [b [Hb H]] [c [Hc H']]. exists (b || c). simpl. rewrite Hb, Hc.
    split; [destruct b, c; reflexivity|].
    intro i. rewrite H, H'. destruct b, c; simpl; intuition congruence.
  - intros p q t u [b [Hb H]] [c [Hc H']]. exists (implb b c). simpl. rewrite Hb, Hc.
    split; [destruct b, c; reflexivity|].
    intro i. rewrite H, H'. destruct b, c; simpl; intuition congruence.
Qed.

Lemma ev29 : post29 M.
Proof.
  repeat split.
  - intros p q [b [Hb H]]. apply const_false in H; subst b.
    exists false. simpl. rewrite Hb. split; [reflexivity | intuition congruence].
  - intros p q [b [Hb H]]. apply const_false in H; subst b.
    exists false. simpl. rewrite Hb.
    split; [destruct (dval o1 o2 p) as [[|]|]; reflexivity | intuition congruence].
  - intros p q [b [Hb H]]. apply const_true in H; subst b.
    exists true. simpl. rewrite Hb. split; [reflexivity | intuition].
  - intros p q [b [Hb H]]. apply const_true in H; subst b.
    exists true. simpl. rewrite Hb.
    split; [destruct (dval o1 o2 p) as [[|]|]; reflexivity | intuition].
  - intros p q [b [Hb H]]. apply const_false in H; subst b.
    exists true. simpl. rewrite Hb. split; [reflexivity | intuition].
  - intros p q [b [Hb H]]. apply const_true in H; subst b.
    exists true. simpl. rewrite Hb.
    split; [destruct (dval o1 o2 p) as [[|]|]; reflexivity | intuition].
Qed.

Lemma ev33 : post33 M.
Proof.
  split.
  - intros p t [b [Hb H]]. exists b. simpl. split; assumption.
  - intros p t [b [Hb H]]. exists (negb b). simpl. rewrite Hb. split; [reflexivity|].
    intro i. rewrite H. destruct b; simpl; intuition congruence.
Qed.

Lemma ev_den : post_denotes M.
Proof.
  split.
  - intros p [t [b [Hb _]]]. exists true. simpl in *. rewrite Hb.
    split; [reflexivity | intuition].
  - intros p Hn. simpl in *. destruct (dval o1 o2 p) as [b|] eqn:Hp.
    + exfalso. apply Hn. exists (fun _ => b = true), b.
      split; [reflexivity | intro; reflexivity].
    + exists false. split; [reflexivity | intuition congruence].
Qed.

Lemma ev34 :
  (forall q p, ant q p -> forall b, dval o1 o2 p = Some b -> dval o1 o2 q = Some b) ->
  post34 M.
Proof.
  intros Hc q p t Ha [b [Hb H]]. exists b. split; [exact (Hc q p Ha b Hb) | exact H].
Qed.

End EvalM.

(* ---------------- Statement 6 ---------------- *)
Lemma liar : forall (W : Type) (M : cmodel W), inhabited W ->
  post14 M -> post33 M -> post34 M ->
  forall this, c_ant M this (c_false M this) ->
  ~ exists t, c_d M (c_false M this) t.
Proof.
  intros W M [w] H14 [_ H33b] H34 this Ha [t Ht].
  pose proof (H33b _ _ (H34 _ _ _ Ha Ht)) as H'.
  pose proof (H14 _ _ _ Ht H' w) as K. simpl in K. tauto.
Qed.

Definition tt_ant (q p : dn) : Prop := q = DThis1 /\ p = DTrue DThis1.

Lemma tt_model : forall o : option bool,
  let M := evalM o None tt_ant in
  post14 M /\ post16 M /\ post29 M /\ post33 M /\ post34 M /\
  c_ant M DThis1 (c_true M DThis1).
Proof.
  intros o M.
  split; [apply ev14|]. split; [apply ev16|]. split; [apply ev29|].
  split; [apply ev33|].
  split; [|split; reflexivity].
  apply ev34. intros q p [-> ->] b Hb. exact Hb.
Qed.

Theorem circular : circular_statement.
Proof.
  split.
  { intros W M H14 [H33a _] H34 that p t Ha Hp.
    assert (K : c_d M (c_true M that) t) by (apply H33a; exact (H34 _ _ _ Ha Hp)).
    split; [exact K | intros t' Ht'; exact (H14 _ _ _ K Ht')]. }
  split; [exact liar|].
  split.
  { exists (mk_cmodel Empty_set unit (fun x => x) (fun x _ => x) (fun x _ => x)
              (fun x _ => x) (fun x => x) (fun x => x) (fun x => x)
              (fun _ _ => True) (fun _ _ => True)), tt.
    split; [intros p t t' _ _ i; destruct i|].
    split; [split; intros; exact Logic.I|].
    split; [intros q p t _ _; exact Logic.I|].
    split; exact Logic.I. }
  split.
  { intros W M [w] H14 [H33a H33b] H34 that0 that1 A0 A1 [t Ht].
    pose proof (H34 _ _ _ A1 Ht) as H1.
    pose proof (H33b _ _ H1) as H2.
    pose proof (H34 _ _ _ A0 H2) as H3.
    pose proof (H33a _ _ H3) as H4.
    pose proof (H14 _ _ _ Ht H4 w) as K. simpl in K. tauto. }
  split.
  { exists (evalM (Some true) None tt_ant), DThis1.
    destruct (tt_model (Some true)) as [A [B0 [C0 [D0 [E0 F]]]]].
    repeat (split; [assumption|]).
    exists true. simpl. split; [reflexivity | intuition]. }
  split.
  { exists (evalM (Some false) None tt_ant), DThis1.
    destruct (tt_model (Some false)) as [A [B0 [C0 [D0 [E0 F]]]]].
    repeat (split; [assumption|]).
    exists false. simpl. split; [reflexivity | intuition congruence]. }
  exists (evalM None None tt_ant), DThis1.
  destruct (tt_model None) as [A [B0 [C0 [D0 [E0 F]]]]].
  repeat (split; [assumption|]).
  intros [t [b [Hb _]]]. simpl in Hb. discriminate Hb.
Qed.

(* ---------------- Statement 7 ---------------- *)
Definition den_ant (q p : dn) : Prop :=
  (q = DThis2 /\ p = DFalse DThis2) \/
  (q = DThis1 /\ p = DIf (DDen DThis1) (DFalse DThis2)).

Theorem denotes : denotes_statement.
Proof.
  split.
  { intros W M this1 this2 L [_ [_ [_ [_ [H29e _]]]]] [_ Hd0] Hn.
    exists (fun _ => True). apply H29e. apply Hd0. exact Hn. }
  split.
  { intros W M this1 this2 L Hw H14 [_ [_ [_ [_ [H29e _]]]]] H33 H34 [Hd1 Hd0]
           A2 A1 C1 C2.
    pose proof (liar W M Hw H14 H33 H34 this2 A2) as NoLiar.
    destruct Hw as [w].
    assert (N1 : ~ exists t, c_d M this1 t).
    { intros [t Ht]. destruct (C2 t (C1 t Ht)) as [K | [t1 [K1 K2]]].
      - exact (NoLiar K).
      - pose proof (Hd1 this1 (ex_intro _ t Ht)) as K3.
        apply (K2 w). apply (H14 _ _ _ K1 K3 w). exact Logic.I. }
    apply N1. exists (fun _ => True). apply (H34 _ _ _ A1).
    apply H29e. apply Hd0. exact N1. }
  exists (evalM (Some true) None den_ant), DThis1, DThis2. intro L.
  split; [apply ev14|]. split; [apply ev16|]. split; [apply ev29|].
  split; [apply ev33|].
  split.
  { apply ev34. intros q p [[-> ->] | [-> ->]] b Hb; simpl in Hb; discriminate Hb. }
  split; [apply ev_den|].
  split; [left; split; reflexivity|].
  split; [right; split; reflexivity|].
  split.
  { intros t [b [Hb _]]. simpl in Hb. discriminate Hb. }
  split.
  { exists (fun _ => True), true. simpl. split; [reflexivity | intuition]. }
  intros [t [b [Hb _]]]. simpl in Hb. discriminate Hb.
Qed.

(* ---------------- Statement 8 ---------------- *)
Lemma det_char : forall (E W : Type) (I : interp E W) t p,
  determines I t p <->
  scoped 0 t /\ forall z i, r I t z i <-> PTQ.extension W p i.
Proof.
  intros E W I t p; split.
  - intros [R [DR H]]. split; [exact (D_scoped _ _ _ _ _ _ _ DR)|].
    intros z i. rewrite <- (D_r _ _ _ _ _ _ _ DR z i). apply H.
  - intros [Hs H]. exists (val E W I t). split; [apply total; exact Hs|].
    intros z i. rewrite val_r. apply H.
Qed.

Definition Ibox : interp unit bool :=
  mk_interp unit bool (fun _ => tt) (fun _ _ w => w = true)
    (fun _ _ _ _ => True) (fun i j => i = j) (fun _ _ _ _ => True).

Definition Iflat : interp unit bool :=
  mk_interp unit bool (fun _ => tt) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ => True) (fun _ _ _ _ => True).

Lemma flat : forall (t : lf) z i j, r Iflat t z i <-> r Iflat t z j.
Proof.
  intros t; tm_ind t; intros z i j; simpl; try reflexivity.
  - rewrite (IHa z i j); reflexivity.
  - rewrite (IHa z i j), (IHb z i j); reflexivity.
  - rewrite (IHa z i j), (IHb z i j); reflexivity.
  - rewrite (IHa z i j), (IHb z i j); reflexivity.
  - setoid_rewrite (fun z => IHN z i j); setoid_rewrite (fun z => IHB z i j);
      reflexivity.
  - setoid_rewrite (fun z => IHN z i j); setoid_rewrite (fun z => IHB z i j);
      reflexivity.
  - setoid_rewrite (fun z => IHN z i j); setoid_rewrite (fun z => IHB z i j);
      reflexivity.
  - apply IHB.
Qed.

Theorem ptq_bridge : ptq_bridge_statement.
Proof.
  split.
  { intros E W I n N B0 R H. inversion H; subst.
    eexists _, _. split; [eassumption|]. split; [eassumption|].
    intros z i. unfold PTQ.d_every. reflexivity. }
  split.
  { intros E W I n N B0 R H. inversion H; subst.
    eexists _, _. split; [eassumption|]. split; [eassumption|].
    intros z i. unfold PTQ.d_a. reflexivity. }
  split.
  { intros E W I n N B0 R H. inversion H; subst.
    eexists _, _. split; [eassumption|]. split; [eassumption|].
    intros z i. unfold PTQ.d_no. reflexivity. }
  split.
  { intros E W I n m B0 R H. inversion H; subst.
    eexists. split; [eassumption|].
    intros z i. unfold PTQ.star. split.
    - intros [x [-> K]]. exact K.
    - intros K. eexists. split; [reflexivity | exact K]. }
  split.
  { intros E W I Hacc n a R H. inversion H; subst.
    eexists. split; [eassumption|].
    intros z i. unfold PTQ.box. split.
    - intros K j. apply K. apply Hacc.
    - intros K j _. apply K. }
  split.
  { eexists unit, bool, Ibox, (Nm mary (P1 walk 0)), _, _, (fun _ => tt), true.
    split; [apply D_nec; apply D_nm; apply D_p1; lia|].
    split; [apply D_nm; apply D_p1; lia|].
    split.
    - simpl. intros j <-. exists tt. split; reflexivity.
    - unfold PTQ.box. simpl. intros K. destruct (K false) as [x [_ Hx]].
      discriminate Hx. }
  split.
  { intros E W I mn wm wk lv. split; [|split]; apply det_char.
    - split; [simpl; lia|]. intros z i. simpl. reflexivity.
    - split; [unfold t_surface; simpl; lia|]. intros z i. simpl. reflexivity.
    - split; [unfold t_inverse; simpl; lia|]. intros z i. simpl. reflexivity. }
  split.
  { split.
    - apply se1. split; [unfold t_inverse, t_surface; simpl; lia|].
      intros E W I z w H.
      exact (PTQ.inverse_entails_surface E (fun x => v_p1 I man x w)
               (fun x => v_p1 I woman x w) (fun x y => v_p2 I love x y w) H).
    - intro H. apply se1 in H. destruct H as [_ H].
      destruct PTQ.readings_distinct as [love2 [H1 H2]].
      specialize (H bool unit
        (mk_interp bool unit (fun _ => true) (fun _ _ _ => True)
           (fun _ x y _ => love2 x y) (fun _ _ => True) (fun _ _ _ _ => True))
        (fun _ => true) tt).
      simpl in H. apply H2.
      destruct H as [y [_ Hy]].
      + intros x _. destruct (H1 x) as [y Hy]. exists y.
        split; [exact Logic.I | exact Hy].
      + exists y. intro x. apply Hy. exact Logic.I. }
  split.
  { split; [exact d_ne_e|]. intros E W I p.
    destruct d_e_scoped as [Sd Se]. rewrite !det_char.
    split; intros [_ H]; (split; [assumption|]); intros z i;
      rewrite <- (H z i); [symmetry|]; apply (d_e_same E W I). }
  exists unit, bool, Iflat, (fun i : bool => i = true).
  intros t Ht. apply det_char in Ht. destruct Ht as [_ H].
  pose proof (H (fun _ => tt) true) as Kt.
  pose proof (H (fun _ => tt) false) as Kf.
  unfold PTQ.extension in Kt, Kf.
  rewrite (flat t (fun _ => tt) true false) in Kt.
  assert (X : false = true) by (apply Kf, Kt; reflexivity).
  discriminate X.
Qed.

Print Assumptions program_correct.
Print Assumptions printed_program.
Print Assumptions hyperintensional.
Print Assumptions attitudes.
Print Assumptions entailment.
Print Assumptions circular.
Print Assumptions denotes.
Print Assumptions ptq_bridge.
