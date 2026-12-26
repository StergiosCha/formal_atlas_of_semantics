(* ModalsProofs.v -- proofs of the statements in ModalsSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Require Horn1984.
Require GQ_Properties.
Require Counterfactuals.
From DEAL Require Import ModalsSpec.

(* splits conjunctions only, not equivalences or defined notions *)
Ltac conjs := repeat match goal with |- _ /\ _ => split end.

(* ---------------- Statement 1 ---------------- *)
Lemma can_spec : forall W (E : list W) R phi w,
  can E R phi w = true <-> exists v, In v E /\ R w v = true /\ phi v = true.
Proof. intros. apply GQ.some_spec. Qed.

Lemma must_spec : forall W (E : list W) R phi w,
  must E R phi w = true <-> forall v, In v E -> R w v = true -> phi v = true.
Proof. intros. apply GQ.every_spec. Qed.

Lemma can_dual : forall W (E : list W) R phi w,
  can E R phi w = negb (must E R (GQ.compl phi) w).
Proof.
  intros. unfold can, must, GQ.some, GQ.every, GQ.compl.
  induction E as [| a t IH]; simpl; [reflexivity |].
  rewrite IH, negb_andb. destruct (R w a), (phi a); reflexivity.
Qed.

Lemma must_dual : forall W (E : list W) R phi w,
  must E R phi w = negb (can E R (GQ.compl phi) w).
Proof.
  intros. unfold can, must, GQ.some, GQ.every, GQ.compl.
  induction E as [| a t IH]; simpl; [reflexivity |].
  rewrite IH, negb_orb. destruct (R w a), (phi a); reflexivity.
Qed.

Theorem modal_square : modal_square_statement.
Proof.
  intros W E R w. conjs.
  - intros phi. apply can_spec.
  - intros phi. apply must_spec.
  - intros phi. apply can_dual.
  - intros phi. exact (must_dual W E R phi w).
  - split.
    + intros K. destruct (proj1 (can_spec W E R (fun _ => true) w)) as [v [H1 [H2 _]]].
      * apply (K (fun _ => true)). apply must_spec. reflexivity.
      * exists v. exact (conj H1 H2).
    + intros [v [H1 H2]] phi K. apply can_spec. exists v.
      pose proof (proj1 (must_spec W E R phi w) K v H1 H2). auto.
Qed.

(* ---------------- Statement 2 ---------------- *)
Lemma not_stronger_self : forall S (D : list S) p, ~ stronger D p p.
Proof. intros S D p [_ N]. apply N, GQ.sub_refl. Qed.

Lemma alone : forall S (D : list S) p x,
  strengthened D [p] p x <-> p x = true.
Proof.
  intros S D p x. split; [intros [K _]; exact K |].
  intros K. split; [exact K |]. intros q [<- | []] N.
  exfalso; exact (not_stronger_self S D p N).
Qed.

(* the implicature with one strictly stronger mate, in any list of the two *)
Lemma with_mate : forall S (D : list S) p q alts x,
  In q alts -> (forall r, In r alts -> r = p \/ r = q) -> stronger D q p ->
  (strengthened D alts p x <-> H.q_content (p x = true) (q x = true)).
Proof.
  intros S D p q alts x Hq Hall N. split.
  - intros [_ K]. exact (K q Hq N).
  - intros K. split; [exact (proj1 K) |]. intros r Hr Nr.
    destruct (Hall r Hr) as [-> | ->];
      [exfalso; exact (not_stronger_self S D p Nr) | exact K].
Qed.

(* no implicature when the mate is not strictly stronger *)
Lemma without_stronger : forall S (D : list S) p q alts x,
  (forall r, In r alts -> r = p \/ r = q) -> ~ stronger D q p ->
  (strengthened D alts p x <-> p x = true).
Proof.
  intros S D p q alts x Hall N. split; [intros [K _]; exact K |].
  intros K. split; [exact K |]. intros r Hr Nr.
  destruct (Hall r Hr) as [-> | ->];
    [exfalso; exact (not_stronger_self S D p Nr) | exfalso; exact (N Nr)].
Qed.

Lemma pair1 : forall S (p q r : S), In r [p; q] -> r = p \/ r = q.
Proof. intros S p q r [<- | [<- | []]]; auto. Qed.
Lemma pair2 : forall S (p q r : S), In r [p; q] -> r = q \/ r = p.
Proof. intros S p q r [<- | [<- | []]]; auto. Qed.

(* boolean inclusion, for the concrete models *)
Definition subb {S : Type} (D : list S) (p q : S -> bool) : bool :=
  forallb (fun x => implb (p x) (q x)) D.
Lemma subb_spec : forall S (D : list S) p q, subb D p q = true <-> GQ.sub D p q.
Proof. intros. exact (GQ.every_spec D p q). Qed.
Lemma stronger_b : forall S (D : list S) q p,
  subb D q p = true -> subb D p q = false -> stronger D q p.
Proof.
  intros S D q p H1 H2. split; [apply subb_spec; exact H1 |].
  intros K. apply subb_spec in K. congruence.
Qed.

Theorem scale_bridge : scale_bridge_statement.
Proof.
  split.
  - intros S D w s x. conjs.
    + intros N. apply with_mate; [right; left; reflexivity | apply pair1 | exact N].
    + apply alone.
    + intros N Hx.
      rewrite (alone S D w x),
        (with_mate S D w s [w; s] x (or_intror (or_introl eq_refl)) (pair1 _ w s) N).
      unfold H.q_content. split.
      * intros [Hw K]. destruct (s x); [reflexivity |].
        exfalso. apply K. split; [exact Hw | discriminate].
      * intros Hs. split; [exact (proj1 N x Hx Hs) | intros [_ K]; exact (K Hs)].
  - assert (N1 : stronger rates all_passed some_passed)
      by (apply stronger_b; vm_compute; reflexivity).
    assert (N2 : stronger rates not_some not_all)
      by (apply stronger_b; vm_compute; reflexivity).
    pose proof (fun x => with_mate _ rates some_passed all_passed [some_passed; all_passed] x
      (or_intror (or_introl eq_refl)) (pair1 _ _ _) N1) as M1.
    pose proof (fun x => with_mate _ rates not_all not_some [not_all; not_some] x
      (or_intror (or_introl eq_refl)) (pair1 _ _ _) N2) as M2.
    conjs.
    + exact N1.
    + apply alone; vm_compute; reflexivity.
    + apply alone; vm_compute; reflexivity.
    + apply M1. split; vm_compute; [reflexivity | discriminate].
    + intros K. apply M1 in K. apply (proj2 K). vm_compute; reflexivity.
    + intros k Hk. unfold rates in Hk. simpl in Hk.
      repeat (destruct Hk as [<- | Hk];
        [split; intros K; first [reflexivity | vm_compute in K; discriminate K] |]).
      destruct Hk.
    + apply alone; vm_compute; reflexivity.
    + apply alone; vm_compute; reflexivity.
    + apply M2. split; vm_compute; [reflexivity | discriminate].
    + intros K. apply M2 in K. apply (proj2 K). vm_compute; reflexivity.
Qed.

(* ---------------- Statement 3 ---------------- *)
Lemma UE_sub : forall A B (DA : list A) (DB : list B) C w s,
  GQ.sub DA s w -> UE DA DB C -> GQ.sub DB (C s) (C w).
Proof. intros A B DA DB C w s Hs HU b Hb K. exact (HU b Hb s w Hs K). Qed.

Lemma DE_sub : forall A B (DA : list A) (DB : list B) C w s,
  GQ.sub DA s w -> DE DA DB C -> GQ.sub DB (C w) (C s).
Proof. intros A B DA DB C w s Hs HD b Hb K. exact (HD b Hb w s Hs K). Qed.

Theorem table1 : table1_statement.
Proof.
  intros A B DA DB C w s Hs. split.
  - intros HU. pose proof (UE_sub A B DA DB C w s Hs HU) as I.
    split; [exact I |]. intros b Hb. conjs.
    + apply alone.
    + apply (without_stronger B DB (C s) (C w)); [apply pair2 |].
      intros [_ N]. exact (N I).
    + intros N. apply with_mate;
        [right; left; reflexivity | apply pair1 | exact (conj I N)].
    + intros J. apply (without_stronger B DB (C w) (C s)); [apply pair1 |].
      intros [_ N]. exact (N J).
  - intros HD. pose proof (DE_sub A B DA DB C w s Hs HD) as I.
    split; [exact I |]. intros b Hb. conjs.
    + apply alone.
    + apply (without_stronger B DB (C w) (C s)); [apply pair1 |].
      intros [_ N]. exact (N I).
    + intros N. apply with_mate;
        [left; reflexivity | apply pair2 | exact (conj I N)].
    + intros J. apply (without_stronger B DB (C s) (C w)); [apply pair2 |].
      intros [_ N]. exact (N J).
Qed.

(* ---------------- Statement 4 ---------------- *)
Lemma reading1 : forall B (p : B -> bool) b, some_reading [p] b <-> p b = true.
Proof.
  intros B p b. split.
  - intros [r [[<- | []] K]]. exact K.
  - intros K. exists p. split; [left; reflexivity | exact K].
Qed.

Lemma reading2 : forall B (p q : B -> bool) b,
  some_reading [p; q] b <-> p b = true \/ q b = true.
Proof.
  intros B p q b. split.
  - intros [r [[<- | [<- | []]] K]]; auto.
  - intros [K | K]; [exists p | exists q]; simpl; auto.
Qed.

Theorem ambiguity_test : ambiguity_test_statement.
Proof.
  intros A B DA DB C w s Hs. split.
  - intros HU b Hb. pose proof (UE_sub A B DA DB C w s Hs HU b Hb) as I.
    rewrite reading1, reading2. tauto.
  - intros HD b Hb. pose proof (DE_sub A B DA DB C w s Hs HD b Hb) as I.
    rewrite reading1, reading2. rewrite <- (not_true_iff_false (C w b)). tauto.
Qed.

(* ---------------- Statement 5 ---------------- *)
Lemma strict_spec : forall W (h : list W) p q,
  CF.strict W h p q = true <-> GQ.sub h p q.
Proof. intros. exact (GQ.every_spec h p q). Qed.

(* decide flexible_at on a concrete model *)
Lemma flexible_b : forall A B (DB : list B) (C : frame A B) w s b,
  C w b = true -> C s b = true ->
  subb DB (C s) (C w) = true -> subb DB (C w) (C s) = false ->
  flexible_at DB C w s b.
Proof.
  intros A B DB C w s b Hw Hs H1 H2.
  split; [exact Hs |]. split; [apply alone; exact Hw |].
  intros K. apply (with_mate B DB (C w) (C s)) in K;
    [exact (proj2 K Hs) | right; left; reflexivity | apply pair1 |].
  apply stronger_b; assumption.
Qed.

Theorem upward : upward_statement.
Proof.
  unfold upward_statement.
  conjs.
  - intros A D n DB t _ X Y HXY K.
    destruct (GQ.monotonicity_profile D) as [_ [_ [_ [M _]]]].
    exact (proj2 (M n) X Y t HXY K).
  - intros W D ant DB Hinc h Hh X Y HXY K. unfold then_ in *.
    rewrite strict_spec in *. intros x Hx Ha.
    exact (HXY x (Hinc h Hh x Hx) (K x Hx Ha)).
  - apply flexible_b; vm_compute; reflexivity.
  - apply flexible_b; vm_compute; reflexivity.
  - apply flexible_b; vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

(* ---------------- Statement 6 ---------------- *)
Lemma rigid_b : forall A B (C : frame A B) w s b,
  C w b = false -> C s b = true -> rigid_at C w s b.
Proof.
  intros A B C w s b Hw Hs. unfold rigid_at. rewrite reading1, reading2, Hw.
  split; [exact Hs |]. split; [discriminate | right; exact Hs].
Qed.

Theorem downward : downward_statement.
Proof.
  unfold downward_statement.
  assert (E1 : CF.would nat worlds distance 2 may0 (fun w => w =? 1) = true)
    by (vm_compute; reflexivity).
  assert (E2 : CF.would nat worlds distance 2 need0 (fun w => w =? 1) = false)
    by (vm_compute; reflexivity).
  conjs.
  - intros A D x Hx X Y HYX K. pose proof (HYX x Hx) as I.
    destruct (X x), (Y x); simpl in *; auto; discriminate (I eq_refl).
  - intros A D DB t _ X Y HYX K. exact (GQ.every_anti_persistent D Y X t HYX K).
  - intros W D con DB Hinc h Hh X Y HYX K. unfold if_ in *.
    rewrite strict_spec in *. intros x Hx Ha.
    exact (K x Hx (HYX x (Hinc h Hh x Hx) Ha)).
  - apply rigid_b; vm_compute; reflexivity.
  - apply rigid_b; vm_compute; reflexivity.
  - apply rigid_b; vm_compute; reflexivity.
  - exact E1.
  - exact E2.
  - intros K.
    assert (I : GQ.sub worlds need0 may0) by (apply subb_spec; vm_compute; reflexivity).
    pose proof (K 2 (or_introl eq_refl) may0 need0 I E1) as F.
    simpl in F. rewrite E2 in F. discriminate F.
Qed.

(* ---------------- Statement 7 ---------------- *)
Theorem domain_restriction : domain_restriction_statement.
Proof.
  unfold domain_restriction_statement.
  conjs.
  - intros W E S1 S2 phi H12 K. exact (GQ.every_anti_persistent E S1 S2 phi H12 K).
  - intros W E R phi w. split; split.
    + intros [S [[HS [v [Hv Sv]]] K]]. rewrite GQ.every_spec in K.
      apply can_spec. exists v.
      split; [exact Hv |]. split; [exact (HS v Hv Sv) | exact (K v Hv Sv)].
    + intros K. apply can_spec in K. destruct K as [v [Hv [Rv Pv]]].
      exists (fun u => R w u && phi u). split; [split |].
      * intros u _ Hu. apply andb_true_iff in Hu. exact (proj1 Hu).
      * exists v. rewrite Rv, Pv. split; [exact Hv | reflexivity].
      * apply GQ.every_spec. intros u _ Hu. apply andb_true_iff in Hu. exact (proj2 Hu).
    + intros [S [[HS _] K]]. destruct (must E R phi w) eqn:M; [| reflexivity].
      unfold must in M. rewrite (GQ.every_anti_persistent E S (R w) phi HS M) in K.
      discriminate K.
    + intros K. exists (R w). split; [split; [apply GQ.sub_refl |] | exact K].
      rewrite must_dual in K. apply negb_false_iff, can_spec in K.
      destruct K as [v [Hv [Rv _]]]. exists v. auto.
  - exists (acc 1). split; [split; [apply GQ.sub_refl |] | vm_compute; reflexivity].
    exists 0. split; [left |]; reflexivity.
  - vm_compute; reflexivity.
  - exists (fun _ => false). split; [intros x _ F; discriminate F |].
    split; vm_compute; reflexivity.
Qed.

(* ---------------- Statement 8 ---------------- *)
(* World 0 sees itself; world 1 sees itself and 2; world 2 sees itself.
   Every atom is true at 0 and 1 and false at 2. *)
Definition R8 (w v : nat) : bool := (w =? v) || ((w =? 1) && (v =? 2)).
Definition V8 (_ : nat) (w : nat) : bool := negb (w =? 2).

Lemma can8 : forall g,
  can worlds R8 g 0 = g 0 /\ can worlds R8 g 1 = g 1 || g 2 /\
  can worlds R8 g 2 = g 2.
Proof.
  intros g. unfold can, GQ.some, worlds, R8. simpl.
  rewrite !orb_false_r. auto.
Qed.

(* negation-free sentences: same at 0 and 1, and true there if true at 2 *)
Lemma neg_free8 : forall f, neg_free f = true ->
  eval worlds R8 V8 f 0 = eval worlds R8 V8 f 1 /\
  (eval worlds R8 V8 f 2 = true -> eval worlds R8 V8 f 1 = true).
Proof.
  induction f as [n | g IH | g IHg h IHh | g IHg h IHh | g IH];
    cbn [neg_free eval]; intros N.
  - split; [reflexivity | reflexivity].
  - discriminate N.
  - apply andb_true_iff in N. destruct N as [N1 N2].
    destruct (IHg N1) as [A1 A2], (IHh N2) as [B1 B2]. rewrite A1, B1.
    split; [reflexivity |]. rewrite !andb_true_iff. tauto.
  - apply andb_true_iff in N. destruct N as [N1 N2].
    destruct (IHg N1) as [A1 A2], (IHh N2) as [B1 B2]. rewrite A1, B1.
    split; [reflexivity |]. rewrite !orb_true_iff. tauto.
  - destruct (IH N) as [A1 A2].
    destruct (can8 (eval worlds R8 V8 g)) as [C0 [C1 C2]].
    rewrite C0, C1, C2, A1.
    destruct (eval worlds R8 V8 g 1), (eval worlds R8 V8 g 2); simpl;
      auto; discriminate (A2 eq_refl).
Qed.

Lemma neg_above8 : forall f, neg_above f = true ->
  eval worlds R8 V8 f 0 = eval worlds R8 V8 f 1.
Proof.
  induction f as [n | g IH | g IHg h IHh | g IHg h IHh | g IH];
    cbn [neg_above]; intros N.
  - reflexivity.
  - cbn [eval]. rewrite (IH N). reflexivity.
  - apply andb_true_iff in N. destruct N as [N1 N2]. cbn [eval].
    rewrite (IHg N1), (IHh N2). reflexivity.
  - apply andb_true_iff in N. destruct N as [N1 N2]. cbn [eval].
    rewrite (IHg N1), (IHh N2). reflexivity.
  - exact (proj1 (neg_free8 (Can g) N)).
Qed.

Lemma refl8 : forall v, R8 v v = true.
Proof. intros v. unfold R8. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma trans8 : forall u v x, R8 u v = true -> R8 v x = true -> R8 u x = true.
Proof.
  unfold R8. intros u v x.
  rewrite !orb_true_iff, !andb_true_iff, !Nat.eqb_eq. lia.
Qed.

Theorem negation_scope : negation_scope_statement.
Proof.
  unfold negation_scope_statement.
  conjs.
  - intros W E R V w. symmetry. exact (must_dual W E R (V 0) w).
  - exists nat, worlds, R8, V8, 0, 1.
    split; [exact refl8 |]. split; [exact trans8 |].
    split; [simpl; auto |]. split; [simpl; auto |].
    split; [exact neg_above8 |]. split; vm_compute; reflexivity.
  - intros f N. pose proof (neg_above8 f N) as Q.
    split; intros K;
      rewrite (K nat worlds R8 V8 0 refl8 (or_introl eq_refl)),
              (K nat worlds R8 V8 1 refl8 (or_intror (or_introl eq_refl))) in Q;
      vm_compute in Q; discriminate Q.
Qed.

Print Assumptions modal_square.
Print Assumptions scale_bridge.
Print Assumptions table1.
Print Assumptions ambiguity_test.
Print Assumptions upward.
Print Assumptions downward.
Print Assumptions domain_restriction.
Print Assumptions negation_scope.
