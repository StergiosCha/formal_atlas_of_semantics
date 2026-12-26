(* LewisProofs.v -- proofs of the statements in LewisSpec.v. *)

From Coq Require Import List Arith Bool Eqdep_dec.
Import ListNotations.
From Lewis Require Import LewisSpec.
From MontagueProof Require BooleanFinite.

(* ---------- categories have decidable equality ---------- *)

Lemma cat_dec : forall c d : cat, {c = d} + {c <> d}
with cats_dec : forall a b : cats, {a = b} + {a <> b}.
Proof.
  - decide equality.
  - decide equality.
Defined.

Lemma pair_inj {P : cat -> Type} {c} {x y : P c} :
  existT P c x = existT P c y -> x = y.
Proof. apply inj_pair2_eq_dec, cat_dec. Qed.

Lemma pairs_inj {P : cats -> Type} {a} {x y : P a} :
  existT P a x = existT P a y -> x = y.
Proof. apply inj_pair2_eq_dec, cats_dec. Qed.

(* ---------- statement 1 ---------- *)

Section Projection.
Context {F : frame}.

Lemma wf_node_inv (l : label F) h ts : wf (Node l h ts) ->
  exists c a (f : intn F (cDer c a)) xs,
    l = existT _ c (apply a f xs) /\ wf h /\
    root h = existT _ (cDer c a) f /\ wfs ts a xs.
Proof. intro H; inversion H; subst; do 4 eexists; eauto. Qed.

Lemma wfs_one_inv (t : mtree F) a xs : wfs (mone t) a xs ->
  exists c (x : intn F c),
    existT (args F) a xs = existT (args F) (One c) x /\ wf t /\ root t = existT _ c x.
Proof.
  intro H.
  refine (match H in wfs ts a xs return
    match ts with
    | mone t => exists c (x : intn F c),
        existT (args F) a xs = existT (args F) (One c) x /\ wf t /\ root t = existT _ c x
    | mmore _ _ => True end with
  | wfs_one t c x W R => _ | wfs_more _ _ _ _ _ _ _ _ _ => I end).
  exists c, x; auto.
Qed.

Lemma wfs_more_inv (t : mtree F) ts a xs : wfs (mmore t ts) a xs ->
  exists c b (x : intn F c) (ys : args F b),
    existT (args F) a xs = existT (args F) (More c b) (x, ys) /\
    wf t /\ root t = existT _ c x /\ wfs ts b ys.
Proof.
  intro H.
  refine (match H in wfs ts a xs return
    match ts with
    | mmore t ts => exists c b (x : intn F c) (ys : args F b),
        existT (args F) a xs = existT (args F) (More c b) (x, ys) /\
        wf t /\ root t = existT _ c x /\ wfs ts b ys
    | mone _ => True end with
  | wfs_one _ _ _ _ _ => I | wfs_more t ts c a x xs W R Ws => _ end).
  exists c, a, x, xs; auto.
Qed.

Lemma wfs_det (ts : mtrees F) : forall a xs b ys,
  wfs ts a xs -> wfs ts b ys -> existT (args F) a xs = existT (args F) b ys.
Proof.
  induction ts as [t | t ts IH]; intros a xs b ys H H'.
  - apply wfs_one_inv in H as (c & x & -> & _ & R).
    apply wfs_one_inv in H' as (c' & x' & -> & _ & R').
    rewrite R in R'. pose proof (f_equal (@projT1 _ _) R') as E; cbn in E; subst c'.
    apply pair_inj in R'; subst; reflexivity.
  - apply wfs_more_inv in H as (c & e & x & zs & -> & _ & R & Ws).
    apply wfs_more_inv in H' as (c' & e' & x' & zs' & -> & _ & R' & Ws').
    rewrite R in R'. pose proof (f_equal (@projT1 _ _) R') as E; cbn in E; subst c'.
    apply pair_inj in R'; subst.
    pose proof (IH _ _ _ _ Ws Ws') as Q.
    pose proof (f_equal (@projT1 _ _) Q) as E; cbn in E; subst e'.
    apply pairs_inj in Q; subst; reflexivity.
Qed.

Fixpoint shape_inj (m : mtree F) : forall m',
  wf m -> wf m' -> shape_of m = shape_of m' -> m = m'
with shapes_inj (ts : mtrees F) : forall ts' a xs b ys,
  wfs ts a xs -> wfs ts' b ys -> shapes_of ts = shapes_of ts' -> ts = ts'.
Proof.
  - destruct m as [l | l h ts]; intros [l' | l' h' ts'] H H' E; cbn in E;
      try discriminate E.
    + congruence.
    + injection E as Eh Ets.
      apply wf_node_inv in H as (c & a & f & xs & -> & Wh & Rh & Ws).
      apply wf_node_inv in H' as (c' & a' & f' & xs' & -> & Wh' & Rh' & Ws').
      pose proof (shape_inj h h' Wh Wh' Eh); subst h'.
      pose proof (shapes_inj ts ts' _ _ _ _ Ws Ws' Ets); subst ts'.
      rewrite Rh in Rh'.
      pose proof (f_equal (@projT1 _ _) Rh') as Q; cbn in Q; injection Q as Qc Qa; subst c' a'.
      apply (@pair_inj (intn F)) in Rh'; subst f'.
      pose proof (wfs_det _ _ _ _ _ Ws Ws') as Q. apply pairs_inj in Q; subst; reflexivity.
  - destruct ts as [t | t ts]; intros [t' | t' ts'] a xs b ys H H' E; cbn in E;
      try discriminate E.
    + injection E as E.
      apply wfs_one_inv in H as (c & x & _ & Wt & _).
      apply wfs_one_inv in H' as (c' & x' & _ & Wt' & _).
      f_equal; exact (shape_inj t t' Wt Wt' E).
    + injection E as E Es.
      apply wfs_more_inv in H as (c & e & x & zs & _ & Wt & _ & Ws).
      apply wfs_more_inv in H' as (c' & e' & x' & zs' & _ & Wt' & _ & Ws').
      f_equal; [exact (shape_inj t t' Wt Wt' E) | exact (shapes_inj ts ts' _ _ _ _ Ws Ws' Es)].
Qed.

Scheme derives_mut := Induction for derives Sort Prop
with derivess_mut := Induction for derivess Sort Prop.

Lemma derives_has_meaning (s : shape F) c : derives s c ->
  exists m, wf m /\ shape_of m = s /\ exists x, root m = existT _ c x.
Proof.
  intro H.
  apply (derives_mut F
    (fun s c _ => exists m, wf m /\ shape_of m = s /\ exists x, root m = existT _ c x)
    (fun ss a _ => exists ts xs, wfs ts a xs /\ shapes_of ts = ss)) with (1 := fun c x =>
      ex_intro _ (Leaf (existT _ c x)) (conj (wf_leaf _) (conj eq_refl (ex_intro _ x eq_refl)))).
  - intros c0 a h ts _ (m & W & E & f & R) _ (ts' & xs & Ws & Es).
    exists (Node (existT _ c0 (apply a f xs)) m ts'). split; [| split].
    + econstructor; eauto.
    + cbn; congruence.
    + eexists; reflexivity.
  - intros t c0 _ (m & W & E & x & R). exists (mone m), x. split; [constructor; auto | cbn; congruence].
  - intros t ts c0 a _ (m & W & E & x & R) _ (ts' & xs & Ws & Es).
    exists (mmore m ts'), (x, xs). split; [constructor; auto | cbn; congruence].
  - exact H.
Qed.

Fixpoint meaning_derives (m : mtree F) : wf m -> derives (shape_of m) (projT1 (root m))
with meanings_derive (ts : mtrees F) : forall a xs, wfs ts a xs -> derivess (shapes_of ts) a.
Proof.
  - destruct m as [[c x] | l h ts]; intro H; cbn.
    + constructor.
    + apply wf_node_inv in H as (c & a & f & xs & -> & Wh & Rh & Ws). cbn.
      apply der_node with a.
      * pose proof (meaning_derives h Wh) as D. rewrite Rh in D. exact D.
      * exact (meanings_derive ts a xs Ws).
  - destruct ts as [t | t ts]; intros a xs H; cbn.
    + apply wfs_one_inv in H as (c & x & Q & Wt & R).
      apply (f_equal (@projT1 _ _)) in Q; cbn in Q; subst a.
      pose proof (meaning_derives t Wt) as D. rewrite R in D. constructor; exact D.
    + apply wfs_more_inv in H as (c & e & x & zs & Q & Wt & R & Ws).
      apply (f_equal (@projT1 _ _)) in Q; cbn in Q; subst a.
      pose proof (meaning_derives t Wt) as D. rewrite R in D.
      constructor; [exact D | exact (meanings_derive ts e zs Ws)].
Qed.
End Projection.

(* Trees built with the typed notation are meanings. *)
Lemma good_lex {F c} (x : intn F c) : good (lex c x).
Proof. split; [constructor | reflexivity]. Qed.
Lemma good_app1 {F c d} (f : typed F (c // d)) x : good f -> good x -> good (app1 f x).
Proof.
  intros [W R] [W' R']; split; [| reflexivity].
  apply (@wf_node F c (One d) (int f) (mng f) (mone (mng x)) (int x)); auto.
  constructor; auto.
Qed.
Lemma good_app2 {F c d e} (f : typed F (cDer c (More d (One e)))) x y :
  good f -> good x -> good y -> good (app2 f x y).
Proof.
  intros [W R] [W1 R1] [W2 R2]; split; [| reflexivity].
  apply (@wf_node F c (More d (One e)) (int f) (mng f)
           (mmore (mng x) (mone (mng y))) (int x, int y)); auto.
  apply (@wfs_more F _ _ d (One e) (int x) (int y)); auto. constructor; auto.
Qed.
Lemma some_inj {A} {x y : A} : Some x = Some y -> x = y.
Proof. congruence. Qed.
Ltac good := repeat first [apply good_app1 | apply good_app2 | apply good_lex | assumption].

Theorem projection : projection_statement.
Proof.
  split; [| split].
  - intros F m m'. apply shape_inj.
  - intros F s c; split.
    + intro H. destruct (derives_has_meaning _ _ H) as (m & W & E & x & R).
      exists m; rewrite R; auto.
    + intros (m & W & <- & <-). apply meaning_derives; exact W.
  - set (F := total unit unit).
    set (f := lex (F := F) (cS // cN) (fun _ _ => True)).
    set (x := lex (F := F) cN (fun _ => tt)).
    set (m := mng (app1 f x)).
    set (m' := Node (F := F) (existT (intn F) cS (fun _ => False)) (mng f) (mone (mng x))).
    assert (W : wf m) by (apply (good_app1 f x); apply good_lex).
    assert (N : m <> m').
    { intro E. apply (f_equal root) in E. cbn in E. apply (@pair_inj (intn F)) in E.
      apply (f_equal (fun p : unit -> Prop => p tt)) in E. cbn in E.
      rewrite <- E; exact I. }
    exists F, m, m'. repeat split; auto.
    intro W'. exact (N (shape_inj m m' W W' eq_refl)).
Qed.

(* ---------- statement 2 ---------- *)

Lemma set_term_same {K} (i : index K) n d : assignment (set_term i n d) n = d.
Proof. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma set_term_other {K} (i : index K) n m d : m <> n ->
  assignment (set_term i n d) m = assignment i m.
Proof. intro H; cbn. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma binder_carnapian {K} n (s : intn (LF K) cS) :
  carnapian (binder n s) (fun i d => s (set_term i n d)).
Proof. intros x i; reflexivity. Qed.

(* A small set of coordinates for the examples. *)
Definition K2 : coords :=
  {| World := bool; Time := unit; Place := unit; Discourse := unit; Thing := bool |}.
Definition ix (w s : bool) (g : nat -> bool) : index K2 :=
  {| world := (w : World K2); time := (tt : Time K2); place := (tt : Place K2);
     speaker := (s : Thing K2); audience := fun _ => True; indicated := fun _ => False;
     discourse := (tt : Discourse K2); assignment := g |}.

Theorem binders : binders_statement.
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - intros I E V P P' H H' i d.
    rewrite <- (H (fun _ => d) i). exact (H' (fun _ => d) i).
  - intros K n s. eexists. apply binder_carnapian.
  - intros K n V P H.
    assert (E : forall x i, binder n (V (var n)) x i <-> P (set_term i n (x i)) (x i)).
    { intros x i. unfold binder. rewrite (H (var n) (set_term i n (x i))).
      unfold var. rewrite set_term_same. reflexivity. }
    split.
    + intros Q i d. rewrite <- (E (fun _ => d) i), (Q (fun _ => d) i). apply (H (fun _ => d) i).
    + intros Q x i. rewrite (E x i), (Q i (x i)). symmetry. apply H.
  - split.
    + intros K n V N Q. apply N. exists (fun i d => V (var n) (set_term i n d)).
      intros x i. rewrite <- (Q x i). exact (binder_carnapian n (V (var n)) x i).
    + exists K2, (fun x (_ : index K2) => x (ix true true (fun _ => true)) = true).
      intros [P H]. set (i := ix false true (fun _ => true)).
      pose proof (proj1 (H (fun _ => true) i) eq_refl) as T.
      pose proof (proj2 (H (fun j => negb (world (K := K2) j)) i) T) as B.
      discriminate B.
  - intro n. exists K2, (fun x (i : index K2) => x i = assignment i n). split.
    + exists (fun i d => d = assignment i n). intros x i; reflexivity.
    + intro Q. set (i := ix true true (fun _ => true)).
      assert (T : false = true); [| discriminate T].
      apply (proj1 (Q (fun _ => false) i)). reflexivity.
  - intros K n; split.
    + intros B HB s i d U [P H]. destruct (H (fun _ => Some d) i) as (p & Q & _).
      rewrite (HB s (fun _ => Some d) i d eq_refl), U in Q. discriminate Q.
    + exists (fun s x i => match x i with
                | Some d => s (set_term i n d) | None => Some False end).
      split.
      * intros s x i d Q; cbn; rewrite Q; reflexivity.
      * intros s T.
        exists (fun i d => match s (set_term i n d) with Some p => p | None => False end).
        intros x i. destruct (x i) as [d |].
        -- destruct (s (set_term i n d)) as [p |] eqn:Q.
           ++ exists p; split; [reflexivity |]. split.
              ** intro Hp; exists d; rewrite Q; auto.
              ** intros (e & Qe & He). injection Qe as <-. rewrite Q in He; exact He.
           ++ destruct (T _ Q).
        -- exists False; split; [reflexivity |]. split; [tauto |].
           intros (e & Qe & _); discriminate Qe.
Qed.

(* ---------- statement 3 ---------- *)

Lemma some_ext {I E} (V : intn (total I E) (cS // cN)) P c i : carnapian V P ->
  (lx_some c V i <-> P.d_a E (c i) (P i)).
Proof.
  intro H; split.
  - intros (x & Hc & Hv). exists (x i). split; [exact Hc | apply H; exact Hv].
  - intros (d & Hc & Hp). exists (fun _ => d). split; [exact Hc | apply H; exact Hp].
Qed.
Lemma every_ext {I E} (V : intn (total I E) (cS // cN)) P c i : carnapian V P ->
  (lx_every c V i <-> P.d_every E (c i) (P i)).
Proof.
  intro H; split.
  - intros Q d Hc. apply (H (fun _ => d) i). apply Q; exact Hc.
  - intros Q x Hc. apply H. apply Q; exact Hc.
Qed.

Theorem ptq_bridge : ptq_bridge_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros I E V P H c p i. split; [| split; [| split]].
    + apply some_ext; exact H.
    + apply every_ext; exact H.
    + apply (H p i).
    + rewrite (some_ext V P c i H). split; intros (d & Hc & Hp); exists d;
        (split; [exact Hc | apply (H (fun _ => d) i); exact Hp]).
  - split.
    + intros I E V c i; split.
      * intros (x & Hc & Hv). exists (x i). split; [exact Hc | exists x; auto].
      * intros (d & Hc & x & <- & Hv). exists x; auto.
    + set (V := (fun x _ => x true <> x false) : intn (total bool bool) (cS // cN)).
      exists bool, bool, V, (fun _ _ => True), true.
      assert (Ws : lx_some (fun _ _ => True) V true).
      { exists (fun i => i). split; [exact I | discriminate]. }
      assert (T : ~ lx_some_thing (fun _ _ => True) V true).
      { intros (d & _ & Hd). apply Hd; reflexivity. }
      split; [| split; [exact Ws | exact T]].
      intros [P H]. apply T.
      apply (some_ext V P _ true H) in Ws. destruct Ws as (d & Hc & Hp).
      exists d; split; [exact Hc | apply (H (fun _ => d) true); exact Hp].
  - intros I E P. exists (fun x i => P i (x i)). intros x i; reflexivity.
  - intros K boy girl R x y Hb Hg HR N i. split.
    + unfold P.emlaw_surface.
      change (lx_every boy (binder x (fun j => lx_some girl
        (binder y (fun k => R k (assignment k x) (assignment k y))) j)) i <->
        P.d_every (Thing K) (boy i) (fun a => P.d_a (Thing K) (girl i) (fun b => R i a b))).
      rewrite (every_ext _ _ boy i (binder_carnapian _ _)).
      assert (Q : forall a, lx_some girl (binder y (fun k => R k (assignment k x) (assignment k y)))
                    (set_term i x a) <-> P.d_a (Thing K) (girl i) (fun b => R i a b)).
      { intro a. rewrite (some_ext _ _ girl _ (binder_carnapian _ _)).
        assert (Z : forall b, R (set_term (set_term i x a) y b)
                      (assignment (set_term (set_term i x a) y b) x)
                      (assignment (set_term (set_term i x a) y b) y) <-> R i a b).
        { intro b. rewrite set_term_same, (set_term_other _ y x b N), set_term_same.
          exact (iff_trans (HR (set_term i x a) y b a b) (HR i x a a b)). }
        split; intros (b & Hc & Hp); exists b; split;
          first [apply (Hg i x a b); exact Hc | apply Z; exact Hp]. }
      split; intros H a Ha; apply Q; apply H; exact Ha.
    + unfold P.emlaw_inverse.
      change (lx_some girl (binder x (fun j => lx_every boy
        (fun s k => R k (s k) (assignment k x)) j)) i <->
        P.d_a (Thing K) (girl i) (fun b => P.d_every (Thing K) (boy i) (fun a => R i a b))).
      rewrite (some_ext _ _ girl i (binder_carnapian _ _)).
      assert (Q : forall b, lx_every boy (fun s k => R k (s k) (assignment k x)) (set_term i x b)
                    <-> P.d_every (Thing K) (boy i) (fun a => R i a b)).
      { intro b. rewrite (every_ext _ (fun k a => R k a (assignment k x)) boy _
                            (fun s k => iff_refl _)).
        rewrite set_term_same.
        split; intros H a Ha.
        - apply (HR i x b a b). apply H. apply Hb; exact Ha.
        - apply HR. apply H. apply (Hb i x b a); exact Ha. }
      split; intros (b & Hc & Hp); exists b; (split; [exact Hc | apply Q; exact Hp]).
  - exists K2, (fun _ _ => True), (fun _ _ => True), (fun _ a b => a = b),
      (ix true true (fun _ => true)).
    split; [| split; [| split; [| split]]].
    + intros i n d e; tauto.
    + intros i n d e; tauto.
    + intros i n d e e'; tauto.
    + intros x _. exists (var 0). split; [exact I |]. cbn. reflexivity.
    + intros (x & _ & H).
      pose proof (H (fun _ => true) I) as T. pose proof (H (fun _ => false) I) as G.
      cbn in T, G. rewrite <- T in G. discriminate G.
Qed.

(* ---------- statement 4 ---------- *)

Lemma var_distinct {K} : inhabited (index K) -> (exists a b : Thing K, a <> b) ->
  forall m n, @var K m = var n -> m = n.
Proof.
  intros [i] (a & b & N) m n E.
  destruct (Nat.eq_dec m n) as [| D]; [assumption | exfalso; apply N].
  set (j := set_term (set_term i m a) n b).
  apply (f_equal (fun v => v j)) in E. unfold var, j in E.
  rewrite set_term_same, (set_term_other _ n m b D), set_term_same in E. exact E.
Qed.

Theorem finite_lexicon : finite_lexicon_statement.
Proof.
  split; [| split].
  - intros K; apply var_distinct.
  - intros K H m n i; apply H.
  - intros K a b N dec AE.
    set (next := (fun x i => x (with_assignment i (fun m => assignment i (S m))))
                 : intn (LF K) (cN // cN)).
    set (bind := (fun x s y i => s (with_assignment i (fun m =>
                    if dec (x (with_assignment i (fun k => if Nat.eqb k m then b else a)))
                    then y i else assignment i m)))
                 : intn (LF K) (((cS // cN) // cS) // cN)).
    assert (Hn : forall n, next (var n) = var (S n)) by reflexivity.
    assert (Hb : forall n s x i, bind (var n) s x i = binder n s x i).
    { intros n s x i. unfold bind, binder, set_term, var. f_equal. f_equal.
      apply AE. intro m. cbn. destruct (Nat.eqb_spec n m) as [-> | D].
      - rewrite Nat.eqb_refl. destruct (dec b) as [_ | Q]; [reflexivity | destruct (Q eq_refl)].
      - destruct (dec a) as [Q | _]; [destruct (N Q) |].
        destruct (Nat.eqb_spec m n) as [-> | _]; [destruct (D eq_refl) | reflexivity]. }
    exists next, bind. split; [exact Hn | split; [exact Hb |]].
    intro n.
    assert (G : exists v : typed (LF K) cN, good v /\ int v = var n /\
      generated_by (fun l => l = existT _ cN (var 0) \/ l = existT _ _ next \/
                             l = existT _ _ bind) (mng v)).
    { induction n as [| n (v & Gv & Iv & Sv)].
      - exists (lex cN (var 0)). split; [apply good_lex | split; [reflexivity |]].
        intros l [<- | []]; auto.
      - exists (app1 (lex (cN // cN) next) v). split; [good | split].
        + change (next (int v) = var (S n)). rewrite Iv. apply Hn.
        + intros l [<- | H]; [auto | exact (Sv l H)]. }
    destruct G as (v & Gv & Iv & Sv).
    exists v, (app1 (lex (((cS // cN) // cS) // cN) bind) v).
    split; [exact Gv | split; [good | split; [exact Iv | split]]].
    + intros s x i. change (bind (int v) s x i = binder n s x i). rewrite Iv. apply Hb.
    + split; [exact Sv |]. intros l [<- | H]; [auto | exact (Sv l H)].
Qed.

(* ---------- statement 5 ---------- *)

Theorem finer : finer_statement.
Proof.
  split; [| split].
  - intros I E p q Hp Hq (i & N). split; [unfold taut; good | split; [unfold taut; good | split]].
    + intro j. cbn. split; intros _; [apply Hq | apply Hp].
    + intro Q. injection Q as Q1 Q2. apply N.
      apply (@pair_inj (intn (total I E)) cS) in Q2; rewrite Q2; reflexivity.
  - intros I E p Hp. split; [unfold dneg; good | split].
    + intro i. change (~ ~ p i <-> p i). destruct (Hp i); tauto.
    + intro Q. discriminate Q.
  - intros K R porky HR m n. split; [unfold loves_self; good | split].
    + assert (Z : forall k i, int (loves_self R porky k) i <-> R i (porky i) (porky i)).
      { intros k i. change (R (set_term i k (porky i)) (assignment (set_term i k (porky i)) k)
          (assignment (set_term i k (porky i)) k) <-> R i (porky i) (porky i)).
        rewrite set_term_same. apply HR. }
      intro i. rewrite (Z m i), (Z n i). reflexivity.
    + intros HI HE N Q. apply N. apply (var_distinct HI HE).
      apply (f_equal (fun t => nth_error (leaves t) 2)) in Q.
      apply some_inj in Q. exact (@pair_inj (intn (LF K)) cN _ _ Q).
Qed.

(* ---------- statement 6 ---------- *)

Lemma all_are_good {I E} (a : intn (total I E) cC) b :
  good b -> good (all_are a b).
Proof. intro H. unfold all_are. good. Qed.

(* A meaning with the nodes of 'All As are Bs', both nouns simple. *)
Lemma s_true_simple {I E} (w : intn (total I E) cC) :
  s_true logical (mng (all_are w (lex cC w))).
Proof.
  intros m' W ((K & C) & Fx).
  assert (E1 := Fx 0 _ (or_introl eq_refl) eq_refl).
  assert (E3 := Fx 2 _ (or_intror eq_refl) eq_refl).
  assert (E13 := C 1 3 _ eq_refl eq_refl).
  clear C Fx.
  destruct m' as [l | l h ts]; [discriminate K |].
  destruct h as [| lh h1 ts1]; [discriminate K |].
  destruct h1 as [l1 |]; [| discriminate K].
  destruct ts1 as [t1 | t1 ts1]; [| discriminate K].
  destruct t1 as [l2 |]; [| discriminate K].
  destruct ts as [t | t ts]; [| discriminate K].
  destruct t as [| lt h2 ts2]; [discriminate K |].
  destruct h2 as [l3 |]; [| discriminate K].
  destruct ts2 as [t2 | t2 ts2]; [| discriminate K].
  destruct t2 as [l4 |]; [| discriminate K].
  cbn in K, E1, E3, E13.
  injection E1 as ->. injection E3 as ->. injection E13 as <-.
  apply (f_equal (fun k => match k with
    | KN _ (KN _ _ (kone (KL c))) _ => c | _ => cS end)) in K. cbn in K.
  destruct l2 as [c b]; cbn in K; subst c.
  pose proof (all_are_good (I := I) (E := E) b (lex cC b) (good_lex _)) as [G _].
  rewrite (shape_inj _ _ W G eq_refl).
  eexists; split; [reflexivity |]. intros i x Hx. exact Hx.
Qed.

Lemma s_false_compound {I E} (i0 : I) (e0 : E) (sq rect : intn (total I E) cC)
  (equi : intn (total I E) (cC // cC)) :
  ~ s_true logical (mng (all_are sq (app1 (lex _ equi) (lex cC rect)))).
Proof.
  intro H.
  set (full := (fun _ _ => True) : intn (total I E) cC).
  set (none := (fun _ _ _ => False) : intn (total I E) (cC // cC)).
  assert (G : good (all_are full (app1 (lex _ none) (lex cC full))))
    by (apply all_are_good; good).
  destruct (H _ (proj1 G)) as (p & R & T).
  - split; [split; [reflexivity |] |].
    + intros j k l Hj Hk.
      (destruct j as [| [| [| [| [| j]]]]]; [| | | | | destruct j; discriminate Hj]);
      (destruct k as [| [| [| [| [| k]]]]]; [| | | | | destruct k; discriminate Hk]);
      try reflexivity; cbn in Hj, Hk; exfalso;
      rewrite <- Hj in Hk; injection Hk as Hk;
      try discriminate Hk; apply (f_equal (@projT1 _ _)) in Hk; discriminate Hk.
    + intros k l [-> | ->] Hk;
      (destruct k as [| [| [| [| [| k]]]]]; [| | | | | destruct k; discriminate Hk]);
      try exact Hk; exfalso; cbn in Hk; injection Hk as Hk;
      try discriminate Hk; apply (f_equal (@projT1 _ _)) in Hk; discriminate Hk.
  - rewrite (proj2 G) in R. apply (@pair_inj (intn (total I E)) cS) in R. subst p.
    exact (T i0 (fun _ => e0) Logic.I).
Qed.

Theorem logical_truth : logical_truth_statement.
Proof.
  split; [| split].
  - intros I E w. apply s_true_simple.
  - intros I E i0 e0 sq rect equi H m.
    assert (G : good (all_are sq (app1 (lex _ equi) (lex cC rect))))
      by (apply all_are_good; good).
    split; [exact (proj1 G) | split].
    + eexists; split; [exact (proj2 G) |]. intros i x Hx. apply (H i (x i)); exact Hx.
    + apply s_false_compound; assumption.
  - intros I E i0 e0 w c. split; [reflexivity | split].
    + apply s_true_simple.
    + apply (s_false_compound i0 e0).
Qed.

(* ---------- statement 7 ---------- *)

Lemma good_perf {K} (v : intn (LF K) cPerf) you r : good r -> good (perf v you r).
Proof. intro H; unfold perf, cPerf in *; good. Qed.

Theorem performatives : performatives_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros K R you r G. split; [apply good_perf; exact G | intro i; reflexivity].
  - exists K2, (fun i _ _ _ => world (K := K2) i = true), (fun _ => true),
      (fun c i d => c i d /\ world (K := K2) i = false),
      (ix true true (fun _ => true)), (ix false true (fun _ => true)).
    cbn zeta. split; [unfold you_late; good |].
    split; [reflexivity | split; [| split]].
    + intros [_ H]; discriminate H.
    + intro H; discriminate H.
    + split; [exact I | reflexivity].
  - intros K R you r i H N Q. apply N. apply (Q i). exact H.
  - split.
    + intros K v you r; split; reflexivity.
    + intros K v v' you you' r r' [_ G] [_ G'] Q.
      pose proof (f_equal (fun m => at_node m [1; 1]) Q) as Q1.
      pose proof (f_equal (fun m => at_node m [1; 3]) Q) as Q2.
      apply some_inj in Q1. apply some_inj in Q2. split.
      * apply (f_equal root) in Q1. exact (@pair_inj (intn (LF K)) cPerf _ _ Q1).
      * change (mng r = mng r') in Q2. rewrite Q2, G' in G.
        symmetry. exact (@pair_inj (intn (LF K)) cS _ _ G).
  - set (i0 := ix true true (fun _ => true)).
    exists K2, (fun _ => true). split.
    + exists (fun _ _ _ _ => False), (fun _ s _ i => ~ s i), (lex (F := LF K2) cS (fun _ => True)).
      split; [apply good_lex | split].
      * intro i. cbn. tauto.
      * intro Q.
        apply (f_equal (fun v : intn (LF K2) cPerf =>
                 v (fun _ => true) (fun _ => False) (fun _ => true) i0)) in Q.
        cbn in Q. rewrite Q. tauto.
    + exists (fun _ _ _ _ => False), (lex (F := LF K2) cS (fun _ => True)), (lex (F := LF K2) cS (fun _ => False)).
      split; [apply good_lex | split; [apply good_lex | split]].
      * intro i. cbn. tauto.
      * intro Q. apply (Q i0). exact I.
Qed.

(* ---------- statement 8 ---------- *)

Section Bridge.
Context {W E : Type} (Q : TM.WorldQuantifiers E W) (HE : inhabited E) (HW : inhabited W).
Let ev {a} (t : IL.itm (sym W E) [] a) rho w :=
  IT.ieval (fun _ k => k) (self_model Q HE HW) t rho w.

Lemma cast_app {A A' B B' : Type} (p : A = A') (q : B = B') f x :
  cast (arr_eq p q) f (cast p x) = cast q (f x).
Proof. destruct p, q; reflexivity. Qed.

Fixpoint tree_il (m : mtree (boolean W E)) : forall c x,
  wf m -> root m = existT _ c x ->
  exists t, ilterm m (tr c) t /\ forall rho w, ev t rho w = cast (same W E c) x
with trees_il (ts : mtrees (boolean W E)) : forall a xs,
  wfs ts a xs ->
  forall R b (q : R = TM.wdomain E W (IL.world_type b)) (f : funs (boolean W E) a R) tf,
  (forall rho w, ev tf rho w = cast (same_args W E a R b q) f) ->
  exists t, ilterms ts (tr_args a b) tf b t /\ forall rho w, ev t rho w = cast q (apply a f xs).
Proof.
  - destruct m as [l | l h ts]; intros c x H R; cbn in R; subst l.
    + eexists; split; [apply il_leaf | reflexivity].
    + apply wf_node_inv in H as (c' & a & f & xs & Eq & Wh & Rh & Ws).
      pose proof (f_equal (@projT1 _ _) Eq) as Ec; cbn in Ec; subst c'.
      apply (@pair_inj (intn (boolean W E))) in Eq; subst x.
      destruct (tree_il h _ _ Wh Rh) as (tf & If & Vf).
      destruct (trees_il ts a xs Ws _ (tr c) (same W E c) f tf Vf) as (t & It & Vt).
      exists t; split; [exact (il_node _ _ _ _ _ _ _ If It) | exact Vt].
  - destruct ts as [t | t ts]; intros a xs H R b q f tf Vf.
    + apply wfs_one_inv in H as (c & x & Eq & Wt & Rt).
      pose proof (f_equal (@projT1 _ _) Eq) as Ec; cbn in Ec; subst a.
      apply (@pairs_inj (args (boolean W E))) in Eq; subst xs.
      destruct (tree_il t _ _ Wt Rt) as (u & Iu & Vu).
      exists (IL.IApp tf u); split; [exact (il_one _ _ _ _ _ Iu) |].
      intros rho w. change (ev tf rho w (ev u rho w) = cast q (f x)).
      rewrite Vf, Vu. apply cast_app.
    + apply wfs_more_inv in H as (c & e & x & zs & Eq & Wt & Rt & Ws).
      pose proof (f_equal (@projT1 _ _) Eq) as Ec; cbn in Ec; subst a.
      apply (@pairs_inj (args (boolean W E))) in Eq; subst xs.
      destruct (tree_il t _ _ Wt Rt) as (u & Iu & Vu).
      destruct (trees_il ts e zs Ws R b q (f x) (IL.IApp tf u)) as (v & Iv & Vv).
      { intros rho w. change (ev tf rho w (ev u rho w) = cast (same_args W E e R b q) (f x)).
        rewrite Vf, Vu. apply cast_app. }
      exists v; split; [exact (il_more _ _ _ _ _ _ _ _ Iu Iv) | exact Vv].
Qed.
End Bridge.

Theorem il_bridge : il_bridge_statement.
Proof.
  split; [| split; [| split]].
  - intros W E Q HE HW m c x. apply tree_il.
  - split; [discriminate | split; [reflexivity |]].
    set (F := boolean bool bool).
    set (n := lex (F := F) cN (fun _ => true)).
    set (p := lex (F := F) cS (fun _ => true)).
    set (f := lex (F := F) (cDer cS (More cN (One cS))) (fun _ _ _ => true)).
    set (g := lex (F := F) ((cS // cS) // cN) (fun _ _ _ => true)).
    exists bool, bool, (mng (app2 f n p)), (mng (app1 (app1 g n) p)).
    eexists. split; [apply (good_app2 f n p); apply good_lex |].
    split; [apply (good_app1 (app1 g n) p); [apply good_app1 |]; apply good_lex |].
    split; [discriminate | split].
    + eapply il_node; [apply il_leaf |].
      eapply il_more; [apply il_leaf |]. eapply il_one; apply il_leaf.
    + eapply il_node; [eapply il_node; [exact (il_leaf ((cS // cS) // cN) (fun _ _ _ => true)) |] |].
      * eapply il_one; exact (il_leaf cN (fun _ => true)).
      * eapply il_one; exact (il_leaf cS (fun _ => true)).
  - intro c. destruct c as [| | | c [d | d a]]; cbn; repeat split; try discriminate.
    + destruct d as [| | | d [e | e a]]; discriminate.
    + destruct d as [| | | d [e | e b]]; discriminate.
  - intro FE. constructor. apply (TM.world_finite_quantifiers FE);
      exact MontagueProof.BooleanFinite.finite_bool.
Qed.

Print Assumptions projection.
Print Assumptions binders.
Print Assumptions ptq_bridge.
Print Assumptions finite_lexicon.
Print Assumptions finer.
Print Assumptions logical_truth.
Print Assumptions performatives.
Print Assumptions il_bridge.
