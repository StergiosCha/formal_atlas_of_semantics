(* ComparisonProofs.v -- proofs of the statements in ComparisonSpec.v. *)

From Coq Require Import QArith Qround Lqa Lia List Bool Arith NArith Setoid.
Import ListNotations.
Require Import Scale_Structure.
From BECK Require Import ComparisonSpec.
Open Scope Q_scope.

(* ---------------- Maxima ---------------- *)

Lemma is_max_le : forall (P : Q -> Prop) h m,
  (forall d, P d <-> d <= h) -> (is_max P m <-> m == h).
Proof.
  intros P h m HP. split.
  - intros [H1 H2]. apply HP in H1. assert (h <= m) by (apply H2, HP; lra). lra.
  - intros E. split; [apply HP; lra | intros d Hd; apply HP in Hd; lra].
Qed.

Lemma exceeds_compat : forall r m m' s s', m == m' -> s == s' ->
  (exceeds r m s <-> exceeds r m' s').
Proof. intros [k|] m m' s s' E1 E2; simpl; split; intros; lra. Qed.

Lemma ex_max1 : forall (P : Q -> Prop) h r s, (forall d, P d <-> d <= h) ->
  ((exists m, is_max P m /\ exceeds r m s) <-> exceeds r h s).
Proof.
  intros P h r s HP. split.
  - intros (m & H1 & H2). apply (is_max_le P h m HP) in H1.
    now apply (exceeds_compat r m h s s H1 (Qeq_refl s)).
  - intros H. exists h. split; [now apply (is_max_le P h h HP)|exact H].
Qed.

Lemma ex_max2 : forall (P R : Q -> Prop) h k r,
  (forall d, P d <-> d <= h) -> (forall d, R d <-> d <= k) ->
  ((exists m1 m2, is_max P m1 /\ is_max R m2 /\ exceeds r m2 m1) <-> exceeds r k h).
Proof.
  intros P R h k r HP HR. split.
  - intros (m1 & m2 & H1 & H2 & H3).
    apply (is_max_le P h m1 HP) in H1. apply (is_max_le R k m2 HR) in H2.
    now apply (exceeds_compat r m2 k m1 h H2 H1).
  - intros H. exists h, k. repeat split; try (now apply HP; lra); try (now apply HR; lra);
      try (intros d Hd; apply HP in Hd; exact Hd); try (intros d Hd; apply HR in Hd; exact Hd).
    exact H.
Qed.

Lemma den_Lex : forall M w g r a x c,
  den M w g (Lex r a x c) <-> exceeds r (meas M a w x) (std_of M w a c).
Proof. intros. simpl. apply ex_max1. intros; reflexivity. Qed.
Lemma den_ErC : forall M w g r a b x y,
  den M w g (ErC r (At b v0 y) (At a v0 x)) <-> exceeds r (meas M a w x) (meas M b w y).
Proof. intros. simpl. apply ex_max2; intros; reflexivity. Qed.
Lemma den_ErD : forall M w g r a x q,
  den M w g (ErD r q (At a v0 x)) <-> exceeds r (meas M a w x) q.
Proof. intros. simpl. apply ex_max1. intros; reflexivity. Qed.

(* ---------------- Statement 1 ---------------- *)

(* A licensed LF with a degree variable has a gradable predicate. *)
Lemma occ_dsp : forall s f sg n, lic s sg f -> occ n f = true -> dsp s = true.
Proof.
  intros s; induction f; simpl; intros sg n L O; try discriminate; eauto.
  - destruct t; [exact (proj1 L) | discriminate].
  - destruct L. apply orb_true_iff in O as [O|O]; eauto.
  - destruct L as (_ & O1 & _ & a & L1 & _). eauto.
  - destruct L as (_ & O1 & a & L1). eauto.
  - destruct L as (_ & _ & O1 & a & L1). eauto.
Qed.

(* Without degree abstraction, a plain LF has no degree argument at all. *)
Lemma lic_normal : forall s f sg,
  dap s = true \/ (forall n, occ n f = false) -> no_ref f ->
  (lic s sg f <-> lic (normal s) sg f).
Proof.
  intros [p a d]; unfold normal; simpl.
  destruct p; simpl.
  2:{ intros f sg _ _. revert sg.
      induction f; intros sg; simpl; try tauto.
      - destruct t; simpl; intuition discriminate.
      - apply IHf.
      - rewrite IHf1, IHf2. tauto.
      - apply IHf.
      - split; intros (_ & O & _ & b & L & _); exfalso;
          apply occ_dsp with (2 := O) in L; discriminate L.
      - split; intros (_ & O & b & L); exfalso;
          apply occ_dsp with (2 := O) in L; discriminate L.
      - split; intros (_ & _ & O & b & L); exfalso;
          apply occ_dsp with (2 := O) in L; discriminate L. }
  destruct a; simpl; [reflexivity|].
  intros f sg [E|H]; [discriminate E|]. revert sg.
  induction f; intros sg N; simpl in *; try tauto.
  - destruct t; [|tauto]. specialize (H n). rewrite Nat.eqb_refl in H. discriminate.
  - now apply IHf.
  - destruct N as [N1 N2]. rewrite IHf1, IHf2; try tauto;
      intros n; specialize (H n); apply orb_false_iff in H; tauto.
  - now apply IHf.
  - split; intros [K _]; discriminate K.
  - split; intros [K _]; discriminate K.
  - split; intros [K _]; discriminate K.
Qed.

Lemma licensed_normal : forall s e, plain e -> (licensed s e <-> licensed (normal s) e).
Proof.
  intros s [f|f] [N C]; simpl.
  - split; intros [sg L]; exists sg; [apply lic_normal in L | apply lic_normal]; auto.
  - split.
    + intros (A & D & O & sg & L). pose proof (occ_dsp _ _ _ _ L O) as P.
      rewrite A, D, P. repeat split; auto. exists sg. apply lic_normal in L; auto.
    + intros (A & D & O & sg & L).
      apply andb_true_iff in A as [P A]. rewrite P, A in D. simpl in D.
      repeat split; auto. exists sg. apply lic_normal; auto.
Qed.

Theorem dependency : dependency_statement.
Proof.
  split; [|split].
  - intros [[] [] []]; unfold admissible, normal; simpl; intuition congruence.
  - intros s s'. split.
    + intros H.
      pose proof (H (Decl (Lex None Tall 0%nat (OfDeg 0)))) as H1.
      pose proof (H (Decl (ErD None 0 (At Tall v0 0%nat)))) as H2.
      pose proof (H (Decl (Exactly 0 (At Tall v0 0%nat)))) as H3.
      clear H. unfold licensed, plain in *. simpl in H1, H2, H3.
      assert (L1 : forall t, dsp t = true -> exists sg : nat -> adj, dsp t = true)
        by (intros t E; exists (fun _ => Tall); exact E).
      assert (L2 : forall t, dsp t = true -> dap t = true ->
        exists sg : nat -> adj, dap t = true /\ true = true /\
          exists a, dsp t = true /\ (degpp t = true \/ a = Tall))
        by (intros t E1 E2; exists (fun _ => Tall); eauto 8).
      assert (L3 : forall t, dsp t = true -> dap t = true -> degpp t = true ->
        exists sg : nat -> adj, dap t = true /\ degpp t = true /\ true = true /\
          exists a, dsp t = true /\ (degpp t = true \/ a = Tall))
        by (intros t E1 E2 E3; exists (fun _ => Tall); eauto 9).
      specialize (H1 (conj I (fun _ => eq_refl))).
      specialize (H2 (conj I (fun _ => eq_refl))).
      specialize (H3 (conj I (fun _ => eq_refl))).
      pose proof (L1 s); pose proof (L1 s'); pose proof (L2 s); pose proof (L2 s');
      pose proof (L3 s); pose proof (L3 s'). clear L1 L2 L3.
      destruct s as [[] [] []], s' as [[] [] []]; unfold normal; simpl in *;
        try reflexivity; exfalso; firstorder discriminate.
    + intros E e P. rewrite (licensed_normal s e P), (licensed_normal s' e P), E. reflexivity.
  - intros q x. split.
    + exists (fun _ => Tall). simpl. auto.
    + intros [[] [] []] [A1 A2] D [sg [L1 L2]]; simpl in *; try discriminate.
      now specialize (A2 eq_refl).
Qed.

(* ---------------- Statement 2 ---------------- *)

Theorem clusters : clusters_statement.
Proof.
  split.
  - intros s c. unfold available. split.
    + intros (e & I1 & L).
      destruct c; simpl in I1; repeat destruct I1 as [<-|I1]; try contradiction;
        simpl in L; destruct s as [[] [] []]; simpl in *; try reflexivity; exfalso;
        firstorder (try discriminate); congruence.
    + intros E. destruct s as [[] [] []]; destruct c; simpl in E; try discriminate E;
        try (eexists; split; [right; left; reflexivity|];
             exists (fun _ => Tall); reflexivity);
        (eexists; split; [left; reflexivity|]);
        first [ exists (fun _ => Tall)
              | split; [reflexivity|split; [reflexivity|split; [reflexivity|]]];
                exists (fun _ => Tall) ];
        cbn [lic];
        first [ solve [repeat split; auto]
              | solve [repeat (split; [reflexivity|]);
                       first [ exists Expensive; solve [cbn; repeat split; auto]
                             | exists Long; solve [cbn; repeat split; auto]
                             | exists Tall; solve [cbn; repeat split; auto] ]] ].
  - intros c [<-|[<-|[]]]; simpl; do 2 eexists; (split; [reflexivity|]); intros M w g.
    + rewrite den_ErC, den_Lex. reflexivity.
    + rewrite den_ErD, den_Lex. reflexivity.
Qed.

(* ---------------- Statement 3 ---------------- *)

Theorem comparative_bridge : comparative_bridge_statement.
Proof.
  intros M w g. split; [|split; [|split]].
  - intros a x y. rewrite den_ErC, den_Lex. split; reflexivity.
  - intros a b x y. rewrite den_ErC. reflexivity.
  - intros a x q. rewrite den_ErD. reflexivity.
  - intros std x. split; [|split].
    + intros [Lc H]. unfold pos, AP_rel in H.
      assert (K : std < std).
      { apply (H (fun _ => std)). intros d Hd.
        destruct (Qlt_le_dec std d) as [Hlt|Hle]; [|exact Hle].
        exfalso.
        assert (d <= (std + d) * (1 # 2)).
        { apply (proj2 (H (fun _ => (std + d) * (1 # 2)))); [lra | exact Hd]. }
        lra. }
      lra.
    + unfold AP_rel, pos. intros m H d Hd. lra.
    + exists (fun _ => std). unfold AP_rel, pos. split; [intros d Hd; exact Hd | intros K; lra].
Qed.

(* ---------------- Statement 4 ---------------- *)

Lemma unreached_up : forall X s (boys : X -> Prop) m d e,
  unreached s boys m d -> in_scale s e -> d <= e -> unreached s boys m e.
Proof. intros X s boys m d e [H1 H2] He L. split; [exact He|]. intros x B K. apply (H2 x B). lra. Qed.

Theorem negative_island : negative_island_statement.
Proof.
  split; [|split].
  - intros X boys m [d [H1 H2]].
    assert (d + 1 <= d) by (apply H2; intros x B K; apply (H1 x B); lra). lra.
  - intros X s boys m Hin. split.
    + intros [d [H1 H2]].
      assert (Top : forall e, in_scale s e -> e <= d).
      { intros e He. destruct (Qlt_le_dec d e) as [L|L]; [|exact L].
        apply H2. apply (unreached_up X s boys m d e H1 He). lra. }
      split.
      * apply (proj2 (endpoints s)). exists d. split; [exact (proj1 H1) | exact Top].
      * intros x B E. unfold AP_max in E. destruct H1 as [Hd H1]. apply (H1 x B).
        rewrite E. destruct s; simpl in Hd; lra.
    + intros [U H]. exists 1. split; [split|].
      * destruct s; simpl in *; try discriminate U; lra.
      * intros x B K. apply (H x B). unfold AP_max. specialize (Hin x B).
        destruct s; simpl in *; lra.
      * intros e [He _]. destruct s; simpl in *; lra.
  - intros X s boys m y Hy (d & [H1 H2] & L).
    assert (m y <= d) by (apply H2, (unreached_up X s boys m d (m y) H1 Hy); lra). lra.
Qed.

(* ---------------- Statement 5 ---------------- *)

Lemma den_narrow : forall k q M w g, den M w g (narrow k q) <->
  forall w', acc M w' -> meas M Long w' paper == q + k.
Proof.
  intros. unfold narrow. split; intros H w' A.
  - specialize (H w' A). apply den_ErD in H. exact H.
  - apply den_ErD. exact (H w' A).
Qed.

Lemma den_wide : forall k q M w g, den M w g (wide k q) <->
  is_max (fun d => forall w', acc M w' -> d <= meas M Long w' paper) (q + k).
Proof.
  intros. unfold wide. simpl. split.
  - intros (m & [H1 H2] & E). split.
    + intros w' A. rewrite <- E. exact (H1 w' A).
    + intros d Hd. rewrite <- E. exact (H2 d Hd).
  - intros H. exists (q + k). split; [exact H | reflexivity].
Qed.

(* Removing permitted worlds keeps negation-free, abstraction-free LFs true. *)
Lemma fewer_worlds : forall s, dap s = false -> forall W (ac ac' : W -> Prop) ct ms,
  (forall w, ac' w -> ac w) ->
  forall f sg w g, lic s sg f -> neg_free f ->
  den (Model W ac ct ms) w g f -> den (Model W ac' ct ms) w g f.
Proof.
  intros s D W ac ac' ct ms Sub.
  induction f; intros sg w g L N H; simpl in L, N; try contradiction;
    try (pose proof (proj1 L); congruence).
  - exact H.
  - destruct c; exact H.
  - exact H.
  - destruct H as [H1 H2], L as [L1 L2], N as [N1 N2].
    split; [exact (IHf1 sg w g L1 N1 H1) | exact (IHf2 sg w g L2 N2 H2)].
  - intros w' A. exact (IHf sg w' g L N (H w' (Sub w' A))).
Qed.

Lemma no_context_coherent : forall W ac ms, coherent (Model W ac (fun _ _ _ => False) ms).
Proof. intros W ac ms a w x y H. destruct H. Qed.

Theorem scope : scope_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros w g. split.
    + apply den_wide. split.
      * intros [] _; simpl; lra.
      * intros d Hd. specialize (Hd Sit1 I). simpl in Hd. lra.
    + intros H. rewrite den_narrow in H. specialize (H Sit2 I). simpl in H. lra.
  - intros k q M w g. rewrite den_narrow, den_wide. split.
    + intros [w0 A0] H. split.
      * intros w' A. specialize (H w' A). lra.
      * intros d Hd. specialize (H w0 A0). specialize (Hd w0 A0). simpl in Hd. lra.
    + intros No0. split.
      * intros w' A. destruct (No0 w' A).
      * intros [_ H]. assert (q + k + 1 <= q + k) by (apply H; intros w' A; destruct (No0 w' A)).
        lra.
  - intros s sg f k q D L N E.
    set (ms := fun (_ : adj) (b : bool) (_ : name) => if b then q + k else q + k + 1).
    set (ct := fun (_ : adj) (_ : bool) (_ : name) => False).
    assert (H1 : den (Model bool (fun _ => True) ct ms) true (fun _ => 0) f).
    { apply (E _ (no_context_coherent bool _ ms)). apply den_wide. split.
      - intros [] _; simpl; lra.
      - intros d Hd. exact (Hd true I). }
    apply (fewer_worlds s D bool _ (fun b => b = false) ct ms (fun _ _ => I) f sg _ _ L N) in H1.
    apply (E _ (no_context_coherent bool _ ms)) in H1. apply den_wide in H1.
    destruct H1 as [_ H1]. simpl in H1.
    assert (q + k + 1 <= q + k); [|lra].
    apply H1. intros b Eb. subst b. unfold ms. lra.
  - intros k q M w g. split; [|split].
    + simpl. tauto.
    + intros [H1 H2]. apply den_wide.
      assert (G : forall w', acc M w' -> q + k <= meas M Long w' paper).
      { intros w' A. destruct (Qlt_le_dec (meas M Long w' paper) (q + k)) as [C|C]; [|exact C].
        exfalso. apply (H1 w' A). split; intros K; apply (proj1 (den_Lex _ _ g _ _ _ _)) in K; simpl in K; lra. }
      split; [exact G|]. intros d Hd.
      destruct (Qlt_le_dec (q + k) d) as [C|C]; [|exact C].
      exfalso. apply H2. intros w' A K. apply (proj1 (den_Lex _ _ g _ _ _ _)) in K. simpl in K.
      specialize (Hd w' A). lra.
    + intros (w0 & A0 & Min) H. apply den_wide in H. destruct H as [H1 H2].
      assert (E : meas M Long w0 paper == q + k).
      { pose proof (H1 w0 A0). pose proof (H2 _ Min). simpl in *. lra. }
      split.
      * intros w' A [K1 K2]. specialize (H1 w' A). simpl in H1.
        destruct (Qlt_le_dec (q + k) (meas M Long w' paper)) as [C|C].
        -- apply K1, (proj2 (den_Lex _ _ g _ _ _ _)). exact C.
        -- apply K2, (proj2 (den_Lex _ _ g _ _ _ _)). simpl. lra.
      * intros K. apply (K w0 A0), (proj2 (den_Lex _ _ g _ _ _ _)). exact E.
  - exists (Model nat (fun _ => True) (fun _ _ _ => False)
              (fun _ n _ => 15 + (1 # Pos.of_succ_nat n))), 0%nat, (fun _ => 0).
    split.
    + apply den_wide. split.
      * intros n _. simpl. assert (0 < 1 # Pos.of_succ_nat n) by reflexivity. lra.
      * intros d Hd. destruct (Qlt_le_dec (10 + 5) d) as [C|C]; [|exact C]. exfalso.
        destruct (d - 15) as [a b] eqn:Ed.
        assert (P : 0 < a # b) by (rewrite <- Ed; lra).
        specialize (Hd (Pos.to_nat b) I). simpl in Hd.
        assert (R : a # b <= 1 # Pos.of_succ_nat (Pos.to_nat b)) by (rewrite <- Ed; lra).
        unfold Qlt in P. unfold Qle in R. simpl in P, R.
        rewrite Zpos_P_of_succ_nat in R. rewrite positive_nat_Z in R. nia.
    + intros n _. simpl. assert (0 < 1 # Pos.of_succ_nat n) by reflexivity. intros K. lra.
Qed.

(* ---------------- Statement 6 ---------------- *)

Lemma measure_blind : forall s, dsp s = false -> forall W ac ct ms ms' f sg w g,
  lic s sg f -> (den (Model W ac ct ms) w g f <-> den (Model W ac ct ms') w g f).
Proof.
  intros s D W ac ct ms ms'.
  induction f; intros sg w g L; simpl in L.
  - reflexivity.
  - congruence.
  - destruct t; destruct L as [L _]; congruence.
  - simpl. rewrite (IHf sg w g L). reflexivity.
  - destruct L as [L1 L2]. simpl. rewrite (IHf1 sg w g L1), (IHf2 sg w g L2). reflexivity.
  - simpl. split; intros H w' A; [rewrite <- (IHf sg w' g L) | rewrite (IHf sg w' g L)]; auto.
  - exfalso. destruct L as (_ & O & _ & a & L & _). pose proof (occ_dsp _ _ _ _ L O). congruence.
  - exfalso. destruct L as (_ & O & a & L). pose proof (occ_dsp _ _ _ _ L O). congruence.
  - exfalso. destruct L as (_ & _ & O & a & L). pose proof (occ_dsp _ _ _ _ L O). congruence.
Qed.

(* A condition that two measure functions decide differently is out of reach. *)
Lemma blind_no_express : forall s sg f (C : forall M : model, World M -> Prop)
  (ms ms' : adj -> unit -> name -> Q),
  dsp s = false -> lic s sg f ->
  let M m := Model unit (fun _ => True) (fun _ _ _ => False) m in
  C (M ms) tt -> ~ C (M ms') tt -> ~ expresses f C.
Proof.
  intros s sg f C ms ms' D L M H N E. apply N.
  apply (E (M ms') (no_context_coherent unit _ ms') tt (fun _ => 0)).
  apply (measure_blind s D unit _ _ ms ms' f sg tt _ L).
  apply (E (M ms) (no_context_coherent unit _ ms) tt (fun _ => 0)). exact H.
Qed.

Definition at_x (x : name) (q : Q) : adj -> unit -> name -> Q :=
  fun _ _ z => if Nat.eqb z x then q else 0.

Theorem no_degrees : no_degrees_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros s sg f D L W ac ct ms ms' w g. exact (measure_blind s D W ac ct ms ms' f sg w g L).
  - intros s sg f a x y q D L Nxy.
    assert (Ey : Nat.eqb y x = false) by (apply Nat.eqb_neq; congruence).
    repeat split.
    + apply (blind_no_express s sg f _ (at_x x 1) (at_x x 0) D L);
        unfold more, at_x; simpl; rewrite Nat.eqb_refl, Ey; [lra | intros K; lra].
    + apply (blind_no_express s sg f _ (at_x x (q + 1)) (at_x x q) D L);
        unfold AP_rel, at_x; simpl; rewrite Nat.eqb_refl; [lra | intros K; lra].
    + apply (blind_no_express s sg f _ (at_x x q) (at_x x (q + 1)) D L);
        unfold at_x; simpl; rewrite Nat.eqb_refl, Ey; [lra | intros K; lra].
    + apply (blind_no_express s sg f _ (at_x x q) (at_x x (q + 1)) D L);
        unfold at_x; simpl; rewrite Nat.eqb_refl; [lra | intros K; lra].
  - intros M w g x y Co St [H1 H2]. unfold more.
    destruct (Qlt_le_dec (meas M Tall w y) (meas M Tall w x)) as [C|C]; [exact C|].
    exfalso. exact (St w y H2 (Co Tall w x y H1 C)).
  - exists (Model unit (fun _ => True) (fun _ _ _ => False) (at_x 0%nat 1)), tt.
    split; [apply no_context_coherent|]. split; [intros w x K; destruct K|].
    split; [unfold more; reflexivity | intros g [K _]; exact K].
  - intros h x y H. unfold more in H.
    exists (Model unit (fun _ => True)
              (fun a _ z => match a with Tall => h y < h z | Short => h z <= h y | _ => False end)
              (fun a _ z => match a with Short => - h z | _ => h z end)), tt.
    split; [|split; [|split]].
    + intros [] w z z' K L; simpl in *; try contradiction; lra.
    + intros w z K1 K2. simpl in *. lra.
    + intros z. reflexivity.
    + intros g. split; simpl; lra.
Qed.

(* ---------------- Statement 7 ---------------- *)

Lemma is_max_shift : forall (P R : Q -> Prop) k m m',
  (forall d d', d' == d + k -> (P d <-> R d')) -> m' == m + k ->
  (is_max P m <-> is_max R m').
Proof.
  intros P R k m m' H E. split; intros [H1 H2]; split.
  - now apply (H m m' E).
  - intros d' Hd. assert (d' - k <= m); [|lra]. apply H2. apply (H (d' - k) d'); [lra|exact Hd].
  - now apply (H m m' E).
  - intros d Hd. assert (d + k <= m'); [|lra]. apply H2. apply (H d (d + k)); [lra|exact Hd].
Qed.

Lemma exceeds_shift : forall r m s m' s' k, m' == m + k -> s' == s + k ->
  (exceeds r m s <-> exceeds r m' s').
Proof. intros [j|] m s m' s' k E1 E2; simpl; split; intros; lra. Qed.

Lemma shift_blind : forall s (c : adj -> Q) M, degpp s = false ->
  forall f sg w g g', lic s sg f -> nameless f ->
  (forall n, g' n == g n + c (sg n)) ->
  (den M w g f <-> den (shift c M) w g' f).
Proof.
  intros s c M D.
  assert (Ext : forall (sg : nat -> adj) (g g' : nat -> Q) a d d',
    (forall n, g' n == g n + c (sg n)) -> d' == d + c a ->
    forall n, push d' g' n == push d g n + c (push a sg n))
    by (intros sg g g' a d d' G E [|n]; simpl; auto).
  induction f; intros sg w g g' L N G; simpl in L, N; try contradiction.
  - reflexivity.
  - destruct c0 as [y|]; [|contradiction]. rewrite !den_Lex. simpl.
    apply exceeds_shift with (k := c a); reflexivity.
  - destruct t as [n|]; [|contradiction]. destruct L as [_ [L|L]]; [congruence|].
    simpl. specialize (G n). rewrite L in G. split; intros; lra.
  - simpl. rewrite (IHf sg w g g' L N G). reflexivity.
  - destruct L as [L1 L2], N as [N1 N2]. simpl.
    rewrite (IHf1 sg w g g' L1 N1 G), (IHf2 sg w g g' L2 N2 G). reflexivity.
  - simpl. split; intros H w' A; [rewrite <- (IHf sg w' g g' L N G) | rewrite (IHf sg w' g g' L N G)];
      exact (H w' A).
  - destruct L as (_ & _ & _ & a & L1 & L2), N as [N1 N2].
    assert (S1 : forall d d', d' == d + c a ->
      (den M w (push d g) f1 <-> den (shift c M) w (push d' g') f1))
      by (intros d d' E; exact (IHf1 (push a sg) w _ _ L1 N1 (Ext sg g g' a d d' G E))).
    assert (S2 : forall d d', d' == d + c a ->
      (den M w (push d g) f2 <-> den (shift c M) w (push d' g') f2))
      by (intros d d' E; exact (IHf2 (push a sg) w _ _ L2 N2 (Ext sg g g' a d d' G E))).
    simpl. split; intros (m1 & m2 & H1 & H2 & H3).
    + exists (m1 + c a), (m2 + c a). split; [|split].
      * exact (proj1 (is_max_shift _ _ (c a) m1 _ S1 (Qeq_refl _)) H1).
      * exact (proj1 (is_max_shift _ _ (c a) m2 _ S2 (Qeq_refl _)) H2).
      * now apply (exceeds_shift r m2 m1 _ _ (c a)).
    + exists (m1 - c a), (m2 - c a). split; [|split].
      * apply (proj2 (is_max_shift _ _ (c a) (m1 - c a) m1 S1 ltac:(lra)) H1).
      * apply (proj2 (is_max_shift _ _ (c a) (m2 - c a) m2 S2 ltac:(lra)) H2).
      * apply (exceeds_shift r _ _ m2 m1 (c a)); [lra | lra | exact H3].
Qed.

Definition adj_eq_dec : forall a b : adj, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Theorem subcomparative : subcomparative_statement.
Proof.
  split; [|split].
  - intros s sg f c M w g g' D L N G. exact (shift_blind s c M D f sg w g g' L N G).
  - intros s sg f a b x y D L N Nab E.
    set (ms := fun (e : adj) (_ : unit) (_ : name) => if adj_eq_dec e a then 1 else 0).
    set (M := Model unit (fun _ => True) (fun _ _ _ => False) ms).
    set (c := fun e : adj => if adj_eq_dec e b then 2 else 0).
    assert (H : den M tt (fun _ => 0) f).
    { apply (E M (no_context_coherent unit _ ms)). simpl. unfold ms.
      destruct (adj_eq_dec a a); [|contradiction]. destruct (adj_eq_dec b a); [congruence|lra]. }
    apply (shift_blind s c M D f sg tt _ (fun n => 0 + c (sg n)) L N (fun n => Qeq_refl _)) in H.
    apply (E (shift c M)) in H; [|intros e w z z' K; destruct K].
    simpl in H. unfold ms, c in H.
    destruct (adj_eq_dec a a); [|contradiction]. destruct (adj_eq_dec b a); [congruence|].
    destruct (adj_eq_dec b b); [|contradiction]. destruct (adj_eq_dec a b); [congruence|]. lra.
  - intros s sg a x q r M w g D. split; [exact D|]. rewrite den_Lex. simpl. split.
    + intros H. exists (meas M a w x). split; [|exact H].
      apply (is_max_le _ (meas M a w x)); intros; reflexivity.
    + intros (m & H & E).
      apply (is_max_le _ (meas M a w x)) in H; [lra | intros; reflexivity].
Qed.

(* ---------------- Statement 8 ---------------- *)

Definition predicted (v : value) (b : bool) : bool :=
  match v with Yes => b | No => negb b | NA => true end.

Lemma fits_bool : forall jp s l, fits jp s l <->
  forallb (fun c => predicted (fact jp l c) (parameter_of c (normal s)))
    [DiffC; CompDeg; Scope; NegIs; DegQ; MP; SubC] = true.
Proof.
  intros jp s l.
  assert (A : forall c, match fact jp l c with
                        | Yes => available s c | No => ~ available s c | NA => True end <->
                        predicted (fact jp l c) (parameter_of c (normal s)) = true).
  { intros c. pose proof (proj1 clusters s c) as H.
    destruct (fact jp l c); simpl; rewrite ?H; [reflexivity | | tauto].
    destruct (parameter_of c (normal s)); simpl; intuition discriminate. }
  unfold fits. rewrite forallb_forall. split.
  - intros H c _. apply A, H.
  - intros H c. apply A, H. destruct c; simpl; tauto.
Qed.

Theorem table : table_statement.
Proof.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros []; split; simpl; auto; discriminate.
  - intros [[] [] []] [H1 H2]; simpl in *;
      try (specialize (H1 eq_refl); discriminate); try (specialize (H2 eq_refl); discriminate).
    + now exists English.
    + now exists Russian.
    + now exists Chinese.
    + now exists Motu.
  - intros jp l [p a d] J [H1 H2]. rewrite fits_bool. simpl in H1, H2.
    destruct jp; [|congruence|]; destruct p, a, d;
      try (specialize (H1 eq_refl); discriminate); try (specialize (H2 eq_refl); discriminate);
      destruct l; vm_compute; split; intros K; try reflexivity; discriminate K.
  - intros l [p a d] J [H1 H2]. rewrite fits_bool. simpl in H1, H2.
    destruct p, a, d;
      try (specialize (H1 eq_refl); discriminate); try (specialize (H2 eq_refl); discriminate);
      destruct l; try congruence; vm_compute; split; intros K; try reflexivity; discriminate K.
  - intros [[] [] []]; rewrite fits_bool; vm_compute; discriminate.
  - intros jp []; simpl; intuition discriminate.
  - repeat split; reflexivity.
  - split; vm_compute; reflexivity.
Qed.

Print Assumptions dependency.
Print Assumptions clusters.
Print Assumptions comparative_bridge.
Print Assumptions negative_island.
Print Assumptions scope.
Print Assumptions no_degrees.
Print Assumptions subcomparative.
Print Assumptions table.
