(* ScalarProofs.v -- proofs of the eight statements of ScalarSpec.v.
   No axioms, no admissions; Coq standard library and the two pinned
   Atlas files only. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Require GQ_Properties.
Require Horn1984.
Require Import Scalar.ScalarSpec.

(* ------------------------------------------------------------------ *)
(* Auxiliary facts about entailment and S.                             *)
(* ------------------------------------------------------------------ *)

Section Aux.
Context {I : Type}.
Variable dom : list I.

Lemma le_refl : forall a (x : @den I a), le dom a x x.
Proof.
  induction a as [|a IHa b IHb]; intro x; cbn.
  - intros i _ H; exact H.
  - intro y; apply IHb.
Qed.

Lemma le_trans : forall a (x y z : @den I a),
  le dom a x y -> le dom a y z -> le dom a x z.
Proof.
  induction a as [|a IHa b IHb]; intros x y z; cbn.
  - intros H1 H2 i Hi H; apply H2, H1; assumption.
  - intros H1 H2 u; eapply IHb; [apply H1 | apply H2].
Qed.

Lemma conj_le_l : forall a (x y : @den I a), le dom a (conj a x y) x.
Proof.
  induction a as [|a IHa b IHb]; intros x y; cbn.
  - intros i _ H; unfold GQ.inter in H.
    apply andb_true_iff in H; tauto.
  - intro u; apply IHb.
Qed.

Lemma eqset_refl : forall p : I -> bool, GQ.eqset dom p p.
Proof. intros p i _; reflexivity. Qed.
Lemma eqset_sym : forall p q : I -> bool, GQ.eqset dom p q -> GQ.eqset dom q p.
Proof. intros p q H i Hi; symmetry; apply H; exact Hi. Qed.
Lemma eqset_trans : forall p q r : I -> bool,
  GQ.eqset dom p q -> GQ.eqset dom q r -> GQ.eqset dom p r.
Proof. intros p q r H1 H2 i Hi; rewrite (H1 i Hi); apply H2; exact Hi. Qed.
Lemma eqset_sub1 : forall p q : I -> bool, GQ.eqset dom p q -> GQ.sub dom p q.
Proof. intros p q H i Hi K; rewrite <- (H i Hi); exact K. Qed.
Lemma eqset_sub2 : forall p q : I -> bool, GQ.eqset dom p q -> GQ.sub dom q p.
Proof. intros p q H i Hi K; rewrite (H i Hi); exact K. Qed.
Lemma sub_eqset : forall p q : I -> bool,
  GQ.sub dom p q -> GQ.sub dom q p -> GQ.eqset dom p q.
Proof.
  intros p q H1 H2 i Hi. specialize (H1 i Hi); specialize (H2 i Hi).
  destruct (p i), (q i); auto; symmetry; auto.
Qed.
Lemma eqset_inter : forall p p' q q' : I -> bool,
  GQ.eqset dom p p' -> GQ.eqset dom q q' ->
  GQ.eqset dom (GQ.inter p q) (GQ.inter p' q').
Proof. intros; apply GQ.inter_ext; assumption. Qed.
Lemma eqset_compl : forall p p' : I -> bool,
  GQ.eqset dom p p' -> GQ.eqset dom (GQ.compl p) (GQ.compl p').
Proof. intros p p' H i Hi; unfold GQ.compl; rewrite (H i Hi); reflexivity. Qed.
Lemma eqset_top : forall p : I -> bool,
  GQ.eqset dom (GQ.inter p (GQ.compl GQ.empty)) p.
Proof. intros p i _; unfold GQ.inter, GQ.compl, GQ.empty; cbn; apply andb_true_r. Qed.
Lemma eqset_idem : forall x s s' : I -> bool, GQ.eqset dom s s' ->
  GQ.eqset dom (GQ.inter (GQ.inter x (GQ.compl s)) (GQ.compl s'))
               (GQ.inter x (GQ.compl s)).
Proof.
  intros x s s' H i Hi; unfold GQ.inter, GQ.compl; rewrite (H i Hi).
  destruct (x i), (s' i); reflexivity.
Qed.

Lemma compl_DE : DE dom T T (@GQ.compl I).
Proof. intros x y H; cbn in *; apply GQ.compl_sub; exact H. Qed.
Lemma compl_reflect : forall p q : I -> bool,
  GQ.sub dom (GQ.compl p) (GQ.compl q) -> GQ.sub dom q p.
Proof.
  intros p q H i Hi K. specialize (H i Hi). unfold GQ.compl in H.
  destruct (p i); [reflexivity|]. rewrite K in H. cbn in H. auto.
Qed.

(* Two weakest stronger alternatives are equivalent; S is unique up to
   equivalence. *)
Lemma ws_unique : forall a tgt A (s s' : @den I a),
  weakest_stronger dom a tgt A s -> weakest_stronger dom a tgt A s' ->
  eqv dom a s s'.
Proof.
  intros a tgt A s s' [H1 [H2 H3]] [K1 [K2 K3]]; split; auto.
Qed.
Lemma isS_ws : forall a tgt A (s0 s : @den I a),
  weakest_stronger dom a tgt A s0 -> isS dom a tgt A s -> eqv dom a s s0.
Proof.
  intros a tgt A s0 s H [K|[K _]]; [eapply ws_unique; eassumption|].
  exfalso; exact (K s0 H).
Qed.
Lemma isS_none : forall a tgt A (s : @den I a),
  (forall s', In s' A -> ~ sle dom a s' tgt) -> isS dom a tgt A s -> s = bot a.
Proof.
  intros a tgt A s H [[K1 [K2 _]]|[_ K]]; [exfalso; exact (H s K1 K2) | exact K].
Qed.
Lemma isS_none_intro : forall a tgt (A : list (@den I a)),
  (forall s', In s' A -> ~ sle dom a s' tgt) -> isS dom a tgt A (bot a).
Proof.
  intros a tgt A H; right; split; [|reflexivity].
  intros s' [K1 [K2 _]]; exact (H s' K1 K2).
Qed.
Lemma isS_unique : forall tgt A (s s' : I -> bool),
  isS dom T tgt A s -> isS dom T tgt A s' -> GQ.eqset dom s s'.
Proof.
  intros tgt A s s' [H|[H1 H2]] K.
  - destruct (isS_ws _ _ _ _ _ H K) as [E1 E2]. apply sub_eqset; assumption.
  - destruct K as [K|[_ K2]]; [exfalso; exact (H1 s' K)|].
    subst; apply eqset_refl.
Qed.

(* Alternative sets with two members. *)
Lemma ws_two : forall a (tgt b : @den I a),
  sle dom a b tgt -> weakest_stronger dom a tgt [tgt; b] b.
Proof.
  intros a tgt b Hs; split; [right; left; reflexivity|]. split; [exact Hs|].
  intros s' [E|[E|[]]] K; subst.
  - destruct K as [K1 K2]; contradiction.
  - apply le_refl.
Qed.
Lemma isS_two : forall a (tgt b s : @den I a),
  isS dom a tgt [tgt; b] s ->
  (sle dom a b tgt /\ s = b) \/ (~ sle dom a b tgt /\ s = bot a).
Proof.
  intros a tgt b s [[H1 [H2 _]]|[H1 H2]].
  - destruct H1 as [E|[E|[]]]; subst.
    + destruct H2; contradiction.
    + left; split; [exact H2 | reflexivity].
  - right; split; [|exact H2]. intro K. exact (H1 b (ws_two _ _ _ K)).
Qed.
Lemma isS_two_none : forall a (tgt b : @den I a),
  ~ sle dom a b tgt -> isS dom a tgt [tgt; b] (bot a).
Proof.
  intros a tgt b H; apply isS_none_intro. intros s' [E|[E|[]]]; subst.
  - intros [K1 K2]; contradiction.
  - exact H.
Qed.

(* ---- inversion of the strong-meaning relation ---- *)

Definition base {a : ty} (e : @expr I a) : den a -> Prop :=
  match e in expr a return den a -> Prop with
  | Lex a v ms => fun x => x = v
  | @App _ a b f g => fun x =>
      (~ DE dom a b (plain f) /\
       exists fv gv, strong dom f fv /\ strong dom g gv /\ x = fv gv) \/
      (DE dom a b (plain f) /\
       exists fv s, strong dom f fv /\
         isS dom b (plain f (plain g)) (map (plain f) (alt g)) s /\
         x = conj b (fv (plain g)) (neg b s))
  end.

Inductive krs (e : @expr I T) : (I -> bool) -> (I -> bool) -> Prop :=
| krs0 : forall x, krs e x x
| krsS : forall x y s, krs e x y -> isS dom T (plain e) (alt e) s ->
    krs e x (GQ.inter y (GQ.compl s)).

Definition inv (a : ty) : @expr I a -> den a -> Prop :=
  match a return expr a -> den a -> Prop with
  | T => fun e v => exists x, base e x /\ krs e x v
  | Fn a b => fun e v => base e v
  end.

Lemma base_inv : forall a (e : @expr I a) v, base e v -> inv a e v.
Proof.
  intros a e v H; destruct a; cbn; [exists v; split; [exact H | constructor] | exact H].
Qed.

Lemma strong_inv : forall a (e : @expr I a) v, strong dom e v -> inv a e v.
Proof.
  intros a e v H; induction H.
  - apply base_inv; reflexivity.
  - cbn in *. destruct IHstrong as [x0 [B K]]. exists x0; split; [exact B|].
    apply krsS; assumption.
  - apply base_inv; left; split; [assumption|]. exists fv, gv; auto.
  - apply base_inv; right; split; [assumption|]. exists fv, s; auto.
Qed.

Lemma krs_cases : forall (e : @expr I T) x v, krs e x v ->
  GQ.eqset dom v x \/
  exists s, isS dom T (plain e) (alt e) s /\
            GQ.eqset dom v (GQ.inter x (GQ.compl s)).
Proof.
  intros e x v H; induction H.
  - left; apply eqset_refl.
  - right. destruct IHkrs as [E|[s0 [S0 E]]].
    + exists s; split; [assumption|].
      apply eqset_inter; [exact E | apply eqset_refl].
    + exists s0; split; [assumption|].
      eapply eqset_trans;
        [apply eqset_inter; [exact E | apply eqset_refl]|].
      apply eqset_idem. eapply isS_unique; eassumption.
Qed.

(* Strong meanings of a type-t expression: a base value, possibly with
   one application of Krifka's rule, up to equivalence. *)
Lemma strong_T : forall (e : @expr I T) v, strong dom e v ->
  exists x, base e x /\
    (GQ.eqset dom v x \/
     exists s, isS dom T (plain e) (alt e) s /\
               GQ.eqset dom v (GQ.inter x (GQ.compl s))).
Proof.
  intros e v H. destruct (strong_inv _ _ _ H) as [x [B K]].
  exists x; split; [exact B | apply krs_cases; exact K].
Qed.

Lemma strong_Fn : forall a b (e : @expr I (Fn a b)) v, strong dom e v -> base e v.
Proof. intros a b e v H; exact (strong_inv _ _ _ H). Qed.

Lemma strong_lex_Fn : forall a b (f : @den I (Fn a b)) ms v,
  strong dom (Lex (Fn a b) f ms) v -> v = f.
Proof. intros a b f ms v H; exact (strong_Fn _ _ _ _ H). Qed.

(* A non-scalar type-t lexical item has only its plain meaning. *)
Lemma strong_lex_plain : forall (p v : I -> bool),
  strong dom (Lex T p []) v -> GQ.eqset dom v p.
Proof.
  intros p v H. destruct (strong_T _ _ H) as [x [B [E|[s [S E]]]]]; cbn in B; subst.
  - exact E.
  - cbn in S. assert (s = bot T) as ->.
    { eapply isS_none; [|exact S]. intros s' [<-|[]] [K1 K2]; contradiction. }
    eapply eqset_trans; [exact E | apply eqset_top].
Qed.

(* The removal lemma: Statement 2 (i). *)
Lemma removal : forall (a : ty) (fe : @expr I (Fn a T)) (g : @expr I a) (v : I -> bool),
  DE dom a T (plain fe) -> strong dom (App fe g) v ->
  exists fv s, strong dom fe fv /\
    isS dom T (plain fe (plain g)) (map (plain fe) (alt g)) s /\
    (GQ.eqset dom v (GQ.inter (fv (plain g)) (GQ.compl s)) \/
     exists s', isS dom T (plain fe (plain g)) (alt (App fe g)) s' /\
       GQ.eqset dom v
         (GQ.inter (GQ.inter (fv (plain g)) (GQ.compl s)) (GQ.compl s'))).
Proof.
  intros a fe g v D H.
  destruct (strong_T _ _ H) as [x [B K]]. cbn in B.
  destruct B as [[ND _]|[_ [fv [s [Hf [Hs ->]]]]]]; [contradiction|].
  exists fv, s; split; [exact Hf|]. split; [exact Hs|]. exact K.
Qed.

(* Under a DE function without scale mates, the root alternatives are
   the recomputed ones, so Krifka's rule at the root adds nothing. *)
Lemma removal_lex : forall (a : ty) (f : @den I a -> I -> bool) (g : @expr I a)
    (v : I -> bool),
  DE dom a T f -> strong dom (App (Lex (Fn a T) f []) g) v ->
  exists s, isS dom T (f (plain g)) (map f (alt g)) s /\
    GQ.eqset dom v (GQ.inter (f (plain g)) (GQ.compl s)).
Proof.
  intros a f g v D H.
  destruct (removal a (Lex (Fn a T) f []) g v D H) as [fv [s [Hf [Hs K]]]].
  apply strong_lex_Fn in Hf; subst fv. cbn in Hs.
  exists s; split; [exact Hs|].
  destruct K as [E|[s' [Hs' E]]]; [exact E|].
  cbn in Hs'. eapply eqset_trans; [exact E|].
  apply eqset_idem. eapply isS_unique; eassumption.
Qed.

Lemma lex_sa2 : forall (a : ty) (f : @den I a -> I -> bool) (g : @expr I a) s,
  DE dom a T f -> isS dom T (f (plain g)) (map f (alt g)) s ->
  strong dom (App (Lex (Fn a T) f []) g) (GQ.inter (f (plain g)) (GQ.compl s)).
Proof.
  intros a f g s D Hs.
  exact (sSA2 dom a T (Lex (Fn a T) f []) g f s D (sB dom (Fn a T) f []) Hs).
Qed.

End Aux.

(* Decision of inclusion on concrete models, through the Atlas "every". *)
Ltac sub_c := cbn [le]; apply GQ.every_spec; vm_compute; reflexivity.
Ltac nsub_c :=
  let H := fresh in
  intro H; cbn [le] in H; apply GQ.every_spec in H; vm_compute in H; discriminate H.
Ltac eqset_c := apply sub_eqset; sub_c.
Ltac neqset_c :=
  let H := fresh in
  intro H;
  first [ (let K := fresh in
           assert (K := eqset_sub1 _ _ _ H);
           apply GQ.every_spec in K; vm_compute in K; discriminate K)
        | (let K := fresh in
           assert (K := eqset_sub2 _ _ _ H);
           apply GQ.every_spec in K; vm_compute in K; discriminate K) ].
(* Refuting DE by a pair x <= y (and, for a two-place function, a
   second argument r). *)
Ltac nDE1 x y :=
  let H := fresh in
  intro H; specialize (H x y);
  match type of H with ?P -> _ =>
    let K := fresh in assert (K : P) by sub_c; specialize (H K) end;
  cbn [le] in H; apply GQ.every_spec in H; vm_compute in H; discriminate H.
Ltac nDE2 x y r :=
  let H := fresh in
  intro H; specialize (H x y);
  match type of H with ?P -> _ =>
    let K := fresh in assert (K : P) by sub_c; specialize (H K r) end;
  cbn [le] in H; apply GQ.every_spec in H; vm_compute in H; discriminate H.

Definition topp {I : Type} : I -> bool := fun _ => true.
Definition botp {I : Type} : I -> bool := fun _ => false.

(* ------------------------------------------------------------------ *)
(* Statement 1.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma strong_le_plain : forall (I : Type) (dom : list I) (a : ty)
    (e : @expr I a) (v : den a),
  strong dom e v -> monotone_tree dom e -> le dom a v (plain e).
Proof.
  intros I dom a e v H; induction H; intro M.
  - apply le_refl.
  - eapply le_trans; [apply conj_le_l | apply IHstrong; exact M].
  - cbn in M. destruct M as [[D|U] [Mf Mg]]; [contradiction|].
    cbn [plain]. eapply le_trans.
    + exact (IHstrong1 Mf gv).
    + apply U. apply IHstrong2; exact Mg.
  - cbn in M. destruct M as [_ [Mf _]].
    cbn [plain]. eapply le_trans; [apply conj_le_l|].
    exact (IHstrong Mf (plain g)).
Qed.

Lemma orv_nDE_A : ~ DE domA T (Fn T T) (@orv I2).
Proof. nDE2 (@botp I2) (@topp I2) (@botp I2). Qed.

Lemma s95_strong : strong domA s95 strong95.
Proof.
  unfold s95, strong95.
  assert (V : strong domA (App (App OR (Lex T smokeA [])) (Lex T drinkA []))
                (GQ.inter (orv smokeA drinkA) (GQ.compl (GQ.inter smokeA drinkA)))).
  { apply (sKR domA (App (App OR (Lex T smokeA [])) (Lex T drinkA []))
             (orv smokeA drinkA) (GQ.inter smokeA drinkA)).
    - apply (sSA1 domA T T (App OR (Lex T smokeA [])) (Lex T drinkA [])
               (orv smokeA) drinkA).
      + cbn [plain OR]. nDE1 (@botp I2) (@topp I2).
      + apply (sSA1 domA T (Fn T T) OR (Lex T smokeA []) orv smokeA).
        * exact orv_nDE_A.
        * apply sB.
        * apply sB.
      + apply sB.
    - left. apply ws_two. split; [sub_c | nsub_c]. }
  apply (sSA1 domA T T (App EX2 (Lex T allp [])) _
           (liftD (GQ.exactly EA 2) allp) _).
  - cbn [plain EX2]. nDE1 (@botp I2) (tab [(0,0);(1,0);(0,1);(1,1);(0,2);(1,2)]).
  - apply (sSA1 domA T (Fn T T) EX2 (Lex T allp []) (liftD (GQ.exactly EA 2)) allp).
    + cbn [plain EX2].
      nDE2 (@botp I2) (@topp I2) (tab [(0,0);(1,0);(0,1);(1,1);(0,2);(1,2)]).
    + apply sB.
    + apply sB.
  - exact V.
Qed.

Theorem strength_condition : strength_condition_statement.
Proof.
  split; [|split].
  - intros I dom a e v M H. apply strong_le_plain; assumption.
  - intros I dom a b f g gv M H.
    assert (L := strong_le_plain I dom a g gv H M).
    split; intro K; apply K; exact L.
  - split; [exact s95_strong|]. split; [|split].
    + cbn [plain s95]. nsub_c.
    + cbn [plain s95]. nsub_c.
    + cbn. intros [[D|U] _].
      * revert D. nDE1 (@botp I2) (tab [(0,0);(1,0);(0,1);(1,1);(0,2);(1,2)]).
      * specialize (U (tab [(0,0);(1,0);(0,1);(1,1);(0,2);(1,2)]) (@topp I2)).
        assert (K : le domA T (tab [(0,0);(1,0);(0,1);(1,1);(0,2);(1,2)]) (@topp I2))
          by sub_c.
        specialize (U K). cbn [le] in U. apply GQ.every_spec in U.
        vm_compute in U. discriminate U.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 2.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem de_recalibration : de_recalibration_statement.
Proof.
  intros I dom. split; [|split].
  - exact (removal dom).
  - intros f1 f2 w s D1 D2 Hs F1 F2 weak strg.
    assert (Hle : le dom T s w) by exact (proj1 Hs).
    split; [apply sB|].
    split.
    { apply (sKR dom weak w s); [apply sB|]. left; apply ws_two; exact Hs. }
    assert (N1 : ~ sle dom T (f1 s) (f1 w)).
    { intros [_ K]; apply K. apply D1; exact Hle. }
    split.
    { eexists. apply lex_sa2; [exact D1|]. apply isS_two_none. exact N1. }
    split.
    { intros v H. destruct (removal_lex dom T f1 weak v D1 H) as [s0 [S0 E]].
      destruct (isS_two _ _ _ _ _ S0) as [[K _]|[_ ->]]; [contradiction|].
      eapply eqset_trans; [exact E | apply eqset_top]. }
    split.
    + intro Hstrict.
      assert (W : sle dom T (f1 w) (f1 s)) by (split; [apply D1; exact Hle | exact Hstrict]).
      split.
      { eexists. apply lex_sa2; [exact D1|]. left; apply ws_two; exact W. }
      intros v H. destruct (removal_lex dom T f1 strg v D1 H) as [s0 [S0 E]].
      destruct (isS_two _ _ _ _ _ S0) as [[_ ->]|[K _]]; [exact E | contradiction].
    + intro Hstrict.
      assert (W : sle dom T (f1 (f2 s)) (f1 (f2 w))).
      { split; [apply D1, D2; exact Hle | exact Hstrict]. }
      split.
      { eexists. apply lex_sa2; [exact D1|]. left.
        exact (ws_two dom T (f1 (f2 w)) (f1 (f2 s)) W). }
      intros v H.
      destruct (removal_lex dom T f1 (App F2 weak) v D1 H) as [s0 [S0 E]].
      destruct (isS_two dom T (f1 (f2 w)) (f1 (f2 s)) s0 S0) as [[_ ->]|[K _]];
        [exact E | contradiction].
  - split; [apply compl_DE|]. intros w s Hs.
    assert (A1 : ~ le dom T (GQ.compl s) (GQ.compl w)).
    { intro K. apply (proj2 Hs). apply compl_reflect; exact K. }
    assert (A2 : ~ le dom T (GQ.compl (GQ.compl w)) (GQ.compl (GQ.compl s))).
    { intro K. apply (proj2 Hs). apply compl_reflect, compl_reflect; exact K. }
    split; [exact A1|]. split; [exact A2|]. split.
    + intros v H.
      destruct (removal_lex dom T GQ.compl (Lex T s [w]) v (compl_DE dom) H)
        as [s0 [S0 E]].
      destruct (isS_two dom T (GQ.compl s) (GQ.compl w) s0 S0) as [[_ ->]|[K _]].
      * eapply eqset_trans; [exact E|]. intros i _.
        unfold GQ.inter, GQ.compl. rewrite negb_involutive. reflexivity.
      * exfalso; apply K. split; [apply compl_DE; exact (proj1 Hs) | exact A1].
    + intros v H.
      destruct (removal_lex dom T GQ.compl (App NOT (Lex T w [s])) v (compl_DE dom) H)
        as [s0 [S0 E]].
      destruct (isS_two dom T (GQ.compl (GQ.compl w)) (GQ.compl (GQ.compl s)) s0 S0)
        as [[_ ->]|[K _]].
      * eapply eqset_trans; [exact E|]. intros i _. cbn [plain NOT].
        unfold GQ.inter, GQ.compl. rewrite !negb_involutive. reflexivity.
      * exfalso; apply K. split; [|exact A2].
        apply compl_DE, compl_DE. exact (proj1 Hs).
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 3.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma nonempty_in : forall (A : Type) (l : list A), l <> [] -> exists x, In x l.
Proof. intros A [|x l] H; [contradiction | exists x; left; reflexivity]. Qed.

Section Lift.
Context {U W : Type}.
Variables (E : list U) (Ws : list W) (d : @GQ.determiner U).
Local Notation dom := (list_prod E Ws).

Lemma dom_in : forall x w, In (x, w) dom -> In x E /\ In w Ws.
Proof. intros x w H; apply in_prod_iff in H; exact H. Qed.

Lemma slice : forall (p q : U * W -> bool) w, In w Ws -> GQ.sub dom p q ->
  GQ.sub E (fun x => p (x, w)) (fun x => q (x, w)).
Proof. intros p q w Hw H x Hx K. apply (H (x, w)); [apply in_prod; assumption | exact K]. Qed.

Lemma lift_up : GQ.MonUp E d -> forall R, UE dom T T (liftD d R).
Proof.
  intros H R p q Hpq [x w] Hi K. destruct (dom_in x w Hi) as [_ Hw].
  unfold liftD in *; cbn [snd] in *.
  eapply H; [|exact K]. apply slice; assumption.
Qed.
Lemma lift_down : GQ.MonDown E d -> forall R, DE dom T T (liftD d R).
Proof.
  intros H R p q Hpq [x w] Hi K. destruct (dom_in x w Hi) as [_ Hw].
  unfold liftD in *; cbn [snd] in *.
  eapply H; [|exact K]. apply slice; assumption.
Qed.
Lemma lift_pers : GQ.Persistent E d -> UE dom T (Fn T T) (liftD d).
Proof.
  intros H p q Hpq r [x w] Hi K. destruct (dom_in x w Hi) as [_ Hw].
  unfold liftD in *; cbn [snd] in *.
  eapply H; [|exact K]. apply slice; assumption.
Qed.
Lemma lift_anti : GQ.AntiPersistent E d -> DE dom T (Fn T T) (liftD d).
Proof.
  intros H p q Hpq r [x w] Hi K. destruct (dom_in x w Hi) as [_ Hw].
  unfold liftD in *; cbn [snd] in *.
  eapply H; [|exact K]. apply slice; assumption.
Qed.

Lemma slice_eq : forall (p q : U * W -> bool) w, In w Ws -> GQ.eqset dom p q ->
  GQ.eqset E (fun x => p (x, w)) (fun x => q (x, w)).
Proof. intros p q w Hw H x Hx. apply (H (x, w)). apply in_prod; assumption. Qed.

Lemma lift_ext : GQ.ExtD E d -> forall R R' p q : U * W -> bool,
  GQ.eqset dom R R' -> GQ.eqset dom p q ->
  GQ.eqset dom (liftD d R p) (liftD d R' q).
Proof.
  intros H R R' p q HR Hp [x w] Hi. destruct (dom_in x w Hi) as [_ Hw].
  unfold liftD; cbn [snd]. apply H; apply slice_eq; assumption.
Qed.

Lemma fst_sub : forall A B : U -> bool, GQ.sub E A B ->
  GQ.sub dom (fun i => A (fst i)) (fun i => B (fst i)).
Proof. intros A B H [x w] Hi K. destruct (dom_in x w Hi) as [Hx _]. exact (H x Hx K). Qed.

Lemma unlift_up : E <> [] -> Ws <> [] ->
  (forall R, UE dom T T (liftD d R)) -> GQ.MonUp E d.
Proof.
  intros HE HW H A X Y Hs K.
  destruct (nonempty_in _ E HE) as [u0 Hu0].
  destruct (nonempty_in _ Ws HW) as [w0 Hw0].
  assert (Hi : In (u0, w0) dom) by (apply in_prod; assumption).
  exact (H (fun i => A (fst i)) (fun i => X (fst i)) (fun i => Y (fst i))
           (fst_sub X Y Hs) (u0, w0) Hi K).
Qed.
Lemma unlift_down : E <> [] -> Ws <> [] ->
  (forall R, DE dom T T (liftD d R)) -> GQ.MonDown E d.
Proof.
  intros HE HW H A X Y Hs K.
  destruct (nonempty_in _ E HE) as [u0 Hu0].
  destruct (nonempty_in _ Ws HW) as [w0 Hw0].
  assert (Hi : In (u0, w0) dom) by (apply in_prod; assumption).
  exact (H (fun i => A (fst i)) (fun i => Y (fst i)) (fun i => X (fst i))
           (fst_sub Y X Hs) (u0, w0) Hi K).
Qed.
Lemma unlift_pers : E <> [] -> Ws <> [] ->
  UE dom T (Fn T T) (liftD d) -> GQ.Persistent E d.
Proof.
  intros HE HW H A B X Hs K.
  destruct (nonempty_in _ E HE) as [u0 Hu0].
  destruct (nonempty_in _ Ws HW) as [w0 Hw0].
  assert (Hi : In (u0, w0) dom) by (apply in_prod; assumption).
  exact (H (fun i => A (fst i)) (fun i => B (fst i)) (fst_sub A B Hs)
           (fun i => X (fst i)) (u0, w0) Hi K).
Qed.
Lemma unlift_anti : E <> [] -> Ws <> [] ->
  DE dom T (Fn T T) (liftD d) -> GQ.AntiPersistent E d.
Proof.
  intros HE HW H A B X Hs K.
  destruct (nonempty_in _ E HE) as [u0 Hu0].
  destruct (nonempty_in _ Ws HW) as [w0 Hw0].
  assert (Hi : In (u0, w0) dom) by (apply in_prod; assumption).
  exact (H (fun i => A (fst i)) (fun i => B (fst i)) (fst_sub A B Hs)
           (fun i => X (fst i)) (u0, w0) Hi K).
Qed.
End Lift.

Theorem determiner_bridge : determiner_bridge_statement.
Proof.
  split; [|split; [|split]].
  - intros U W E Ws d HE HW dom. repeat split.
    + apply lift_up.
    + apply unlift_up; assumption.
    + apply lift_down.
    + apply unlift_down; assumption.
    + apply lift_pers.
    + apply unlift_pers; assumption.
    + apply lift_anti.
    + apply unlift_anti; assumption.
  - intros U W E Ws dom.
    destruct (GQ.monotonicity_profile E) as [[Eu Ea] [[Su Sp] [[Nd Na] _]]].
    repeat split.
    + apply lift_anti; exact Ea.
    + apply lift_up; exact Eu.
    + apply lift_anti; exact Na.
    + apply lift_down; exact Nd.
    + apply lift_pers; exact Sp.
    + apply lift_up; exact Su.
  - intros W Ws HW dom.
    assert (HE : GQ.E5 <> []) by discriminate.
    destruct GQ.exactly_two_not_monotone as [N1 N2]. split; intro H.
    + apply N1. apply (unlift_up GQ.E5 Ws _ HE HW H).
    + apply N2. apply (unlift_down GQ.E5 Ws _ HE HW H).
  - intros U W E Ws R w s dom Hs Hstrict NO1.
    assert (D : DE dom T T (liftD (GQ.no E) R)).
    { apply lift_down. apply GQ.monotonicity_profile. }
    destruct (de_recalibration (U * W)%type dom) as [_ [P _]].
    destruct (P (liftD (GQ.no E) R) (liftD (GQ.no E) R) w s D D Hs)
      as [_ [_ [_ [Pw [Ps _]]]]].
    destruct (Ps Hstrict) as [Ex All].
    split; [exact Ex|]. split.
    + intros v H. eapply eqset_trans; [exact (All v H)|].
      intros i _. unfold GQ.inter, GQ.compl, liftD, GQ.no.
      rewrite negb_involutive. reflexivity.
    + exact Pw.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 5.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma s95_alt :
  alt s95 = [liftD (GQ.exactly EA 2) allp (orv smokeA drinkA);
             liftD (GQ.exactly EA 2) allp (GQ.inter smokeA drinkA)].
Proof. reflexivity. Qed.

Theorem local_global : local_global_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros I dom acc w s e loc glb K.
    split.
    { intros Hs ND.
      apply (sSA1 dom T T (Lex (Fn T T) (bel acc) []) (Lex T w [s])
               (bel acc) (GQ.inter w (GQ.compl s))); [exact ND | apply sB|].
      apply (sKR dom (Lex T w [s]) w s); [apply sB|].
      left; apply ws_two; exact Hs. }
    split.
    { intro Hs. exists (bel acc s). split; [|reflexivity].
      left. exact (ws_two dom T (bel acc w) (bel acc s) Hs). }
    split.
    { intro i. unfold loc, bel, K, H.knows, H.q_content.
      rewrite forallb_forall. split; intros Hh j Hj; specialize (Hh j Hj);
        unfold GQ.inter, GQ.compl in *.
      - apply andb_true_iff in Hh. destruct Hh as [A B]. split; [exact A|].
        intro C; rewrite C in B; discriminate.
      - destruct Hh as [A B]. rewrite A.
        destruct (s j); [exfalso; apply B; reflexivity | reflexivity]. }
    split.
    { intro i. unfold glb, GQ.inter, GQ.compl, bel, K, H.knows, H.q_content.
      rewrite andb_true_iff, negb_true_iff, forallb_forall. split.
      - intros [A B]. split; [exact A|]. intro C.
        assert (F : forallb s (acc i) = true) by (apply forallb_forall; exact C).
        congruence.
      - intros [A B]. split; [exact A|].
        destruct (forallb s (acc i)) eqn:F; [|reflexivity].
        exfalso; apply B. apply forallb_forall; exact F. }
    split.
    { intros i Hne L. unfold loc, glb, bel, GQ.inter, GQ.compl in *.
      rewrite forallb_forall in L. apply andb_true_iff; split.
      - apply forallb_forall. intros j Hj. specialize (L j Hj).
        apply andb_true_iff in L; tauto.
      - apply negb_true_iff. destruct (acc i) as [|j0 l]; [contradiction|].
        destruct (forallb s (j0 :: l)) eqn:F; [|reflexivity].
        rewrite forallb_forall in F.
        specialize (F j0 (or_introl eq_refl)).
        specialize (L j0 (or_introl eq_refl)).
        rewrite F in L. rewrite andb_false_r in L. discriminate. }
    { intros i G C. unfold loc, glb, bel, GQ.inter, GQ.compl in *.
      apply andb_true_iff in G. destruct G as [G1 G2].
      apply negb_true_iff in G2. rewrite forallb_forall in G1.
      assert (NK : ~ H.knows I (fun j => In j (acc i)) (fun j => s j = true)).
      { intro Kn. assert (F : forallb s (acc i) = true)
          by (apply forallb_forall; exact Kn). congruence. }
      apply forallb_forall. intros j Hj. rewrite (G1 j Hj).
      assert (Ns := H.negative_truth_needs_strengthening I
                      (fun j => In j (acc i)) (fun j => s j = true) j Hj C NK).
      cbn beta in Ns.
      destruct (s j); [exfalso; apply Ns; reflexivity | reflexivity]. }
  - cbv zeta. vm_compute. repeat split.
  - intros I dom m w s e loc Hs. split; [|split].
    + intros ND1 ND2. unfold e, loc.
      apply (sSA1 dom T T (App (Lex (Fn T (Fn T T)) orv []) (Lex T m []))
               (Lex T w [s]) (orv m) (GQ.inter w (GQ.compl s))).
      * exact ND2.
      * apply (sSA1 dom T (Fn T T) (Lex (Fn T (Fn T T)) orv []) (Lex T m []) orv m);
          [exact ND1 | apply sB | apply sB].
      * apply (sKR dom (Lex T w [s]) w s); [apply sB|].
        left; apply ws_two; exact Hs.
    + intros v [s0 [S0 ->]].
      destruct (isS_two dom T (orv m w) (orv m s) s0 S0) as [[_ ->]|[_ ->]].
      * right. intros i Hi Hv. unfold e in Hv. cbn in Hv.
        unfold GQ.inter, GQ.compl, orv in *.
        destruct (m i); cbn in *; [discriminate | reflexivity].
      * left. apply eqset_top.
    + intros i j Hi Hj Mi Mj Sj v [s0 [S0 ->]] E.
      assert (Wj : w j = true) by (exact (proj1 Hs j Hj Sj)).
      destruct (isS_two dom T (orv m w) (orv m s) s0 S0) as [[_ ->]|[_ ->]].
      * specialize (E i Hi). unfold e, loc in E. cbn in E.
        unfold GQ.inter, GQ.compl, orv in E. rewrite Mi in E. cbn in E. discriminate.
      * specialize (E j Hj). unfold e, loc in E. cbn in E.
        unfold GQ.inter, GQ.compl, GQ.empty, orv in E.
        rewrite Mj, Wj, Sj in E. cbn in E. discriminate.
  - split.
    + intros v [s0 [S0 ->]]. rewrite s95_alt in S0.
      destruct (isS_two domA T _ _ s0 S0) as [[[K _] _]|[_ ->]].
      * exfalso; revert K. nsub_c.
      * apply eqset_top.
    + neqset_c.
  - intros I dom a f g D e. split.
    + intros v H. destruct (removal_lex dom a f g v D H) as [s [S E]].
      exists (GQ.inter (f (plain g)) (GQ.compl s)). split; [|exact E].
      exists s. split; [exact S | reflexivity].
    + intros v' [s [S ->]]. apply lex_sa2; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 6.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma q_content_iff : forall (I : Type) (w s : I -> bool) (i : I),
  GQ.inter w (GQ.compl s) i = true <-> H.q_content (w i = true) (s i = true).
Proof.
  intros I w s i. unfold GQ.inter, GQ.compl, H.q_content.
  rewrite andb_true_iff, negb_true_iff. split; intros [A B]; split; auto.
  - intro C; congruence.
  - destruct (s i); [exfalso; apply B; reflexivity | reflexivity].
Qed.

Lemma num_sub : forall dom m n, n <= m -> GQ.sub dom (num m) (num n).
Proof.
  intros dom m n L c _ Hc. unfold num in *.
  apply Nat.leb_le in Hc; apply Nat.leb_le; lia.
Qed.
Lemma nnum_sub : forall dom m n, m <= n ->
  GQ.sub dom (GQ.compl (num m)) (GQ.compl (num n)).
Proof.
  intros dom m n L c _ Hc. unfold GQ.compl, num in *.
  apply negb_true_iff in Hc. apply negb_true_iff.
  apply Nat.leb_gt in Hc; apply Nat.leb_gt; lia.
Qed.

(* Under negation the weakest stronger alternative to "not n+1" on the
   full scale is "not n". *)
Lemma ws_not_num : forall N n, S n <= N ->
  weakest_stronger (seq 0 (S N)) T (GQ.compl (num (S n)))
    (map GQ.compl (num (S n) :: map num (seq 0 (S N)))) (GQ.compl (num n)).
Proof.
  intros N n L. split; [|split].
  - right. apply in_map, in_map. apply in_seq. lia.
  - split; [apply nnum_sub; lia|].
    intro K. assert (Hn : In n (seq 0 (S N))) by (apply in_seq; lia).
    assert (F : GQ.compl (num (S n)) n = true)
      by (unfold GQ.compl, num; apply negb_true_iff, Nat.leb_gt; lia).
    specialize (K n Hn F). unfold GQ.compl, num in K.
    apply negb_true_iff, Nat.leb_gt in K. lia.
  - intros s' Hin [K1 K2].
    assert (Hm : exists m, s' = GQ.compl (num m)).
    { destruct Hin as [<-|Hin]; [exists (S n); reflexivity|].
      apply in_map_iff in Hin. destruct Hin as [q [<- Hq]].
      apply in_map_iff in Hq. destruct Hq as [m [<- _]]. exists m; reflexivity. }
    destruct Hm as [m ->]. destruct (le_lt_dec m n) as [Lm|Lm].
    + apply nnum_sub; exact Lm.
    + exfalso; apply K2. apply nnum_sub; lia.
Qed.

Theorem horn_scales : horn_scales_statement.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - intros n c. unfold num, H.Numerals.lower. apply Nat.leb_le.
  - intros I dom w s Hs. split.
    + intros v Hv. destruct (strong_T dom _ _ Hv) as [x [B [E|[s0 [S0 E]]]]];
        cbn in B; subst x.
      * left; exact E.
      * right. destruct (isS_two dom T w s s0 S0) as [[_ ->]|[K _]]; [|contradiction].
        intros i Hi. rewrite (E i Hi). apply q_content_iff.
    + exists (GQ.inter w (GQ.compl s)). split.
      * apply (sKR dom (Lex T w [s]) w s); [apply sB|].
        left; apply ws_two; exact Hs.
      * intro i; apply q_content_iff.
  - intros N n Hn dom. exists (GQ.inter (num n) (GQ.compl (num (S n)))). split.
    + apply (sKR dom (numeral 0 (S N) n) (num n) (num (S n))); [apply sB|].
      left. split; [|split].
      * right. apply in_map. apply in_seq. lia.
      * split; [apply num_sub; lia|].
        intro K. assert (Hi : In n dom) by (apply in_seq; lia).
        assert (F : num n n = true) by (unfold num; apply Nat.leb_refl).
        specialize (K n Hi F). unfold num in K. apply Nat.leb_le in K. lia.
      * intros s' Hin [K1 K2].
        assert (Hm : exists m, s' = num m).
        { destruct Hin as [<-|Hin]; [exists n; reflexivity|].
          apply in_map_iff in Hin. destruct Hin as [m [<- _]]. exists m; reflexivity. }
        destruct Hm as [m ->]. destruct (le_lt_dec m n) as [Lm|Lm].
        -- exfalso; apply K2. apply num_sub; exact Lm.
        -- apply num_sub; lia.
    + intros c Hc. rewrite q_content_iff.
      unfold H.q_content, H.Numerals.q_reading, H.Numerals.lower, num.
      rewrite !Nat.leb_le. tauto.
  - intros N n Hn dom.
    assert (W := ws_not_num N n Hn). split.
    + exists (GQ.inter (GQ.compl (num (S n))) (GQ.compl (GQ.compl (num n)))).
      apply (lex_sa2 dom T GQ.compl (numeral 0 (S N) (S n)) (GQ.compl (num n))
               (compl_DE dom)).
      left. exact W.
    + intros v Hv c Hc.
      destruct (removal_lex dom T GQ.compl (numeral 0 (S N) (S n)) v (compl_DE dom) Hv)
        as [s0 [S0 E]].
      destruct (isS_ws dom T _ _ _ s0 W S0) as [E1 E2].
      rewrite (E c Hc). unfold GQ.inter.
      rewrite (eqset_compl dom _ _ (sub_eqset dom _ _ E1 E2) c Hc).
      unfold GQ.compl, H.Numerals.q_reading, H.Numerals.lower. cbn [plain numeral].
      unfold num. rewrite negb_involutive, andb_true_iff, negb_true_iff.
      rewrite Nat.leb_gt, Nat.leb_le. lia.
  - intros N n k Hn dom v Hv c Hc.
    destruct (removal_lex dom T GQ.compl (numeral (S n) k (S n)) v (compl_DE dom) Hv)
      as [s0 [S0 E]].
    assert (s0 = bot T) as ->.
    { eapply isS_none; [|exact S0]. intros s' Hin [K1 K2].
      assert (Hm : exists m, S n <= m /\ s' = GQ.compl (num m)).
      { destruct Hin as [<-|Hin]; [exists (S n); split; [lia | reflexivity]|].
        apply in_map_iff in Hin. destruct Hin as [q [<- Hq]].
        apply in_map_iff in Hq. destruct Hq as [m [<- Hm]].
        apply in_seq in Hm. exists m; split; [lia | reflexivity]. }
      destruct Hm as [m [Lm ->]]. apply K2. apply nnum_sub; exact Lm. }
    rewrite (E c Hc). cbn [plain numeral bot].
    unfold GQ.inter, GQ.compl, GQ.empty, H.Numerals.lower, num.
    cbn [negb]. rewrite andb_true_r, negb_true_iff, Nat.leb_gt. lia.
  - intros N n Hn dom v Hv.
    assert (Hc : In (S (S n)) dom) by (apply in_seq; lia).
    destruct (removal_lex dom T GQ.compl (numeral 0 (S N) (S n)) v (compl_DE dom) Hv)
      as [s0 [S0 E]].
    split.
    + rewrite (E _ Hc). cbn [plain numeral]. unfold GQ.inter, GQ.compl, num.
      replace (S n <=? S (S n)) with true by (symmetry; apply Nat.leb_le; lia).
      reflexivity.
    + unfold H.Numerals.q_reading, H.Numerals.lower. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 7.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma widen_sub : forall (U W : Type) (Ws : list W) (D D' : list U)
    (P Q : W -> U -> bool),
  incl D D' -> GQ.sub Ws (someD D P Q) (someD D' P Q).
Proof.
  intros U W Ws D D' P Q Hi w _ K. unfold someD in *.
  apply GQ.some_spec in K. destruct K as [x [Hx [A B]]].
  apply GQ.some_spec. exists x; split; [apply Hi; exact Hx | auto].
Qed.

Theorem npi : npi_statement.
Proof.
  split; [|split].
  - intros U W Ws Delta D P Q C Hw.
    assert (L1 : forall g, In g Delta -> GQ.sub Ws (someD D P Q) (someD (g D) P Q)).
    { intros g Hg. apply widen_sub. apply Hw; exact Hg. }
    assert (L4 : (exists g, In g Delta /\ g D = D) -> licensed Ws Delta D C P Q).
    { intros [g [Hg Eg]] w Hin K. unfold closure in K.
      rewrite forallb_forall in K. specialize (K g Hg). rewrite Eg in K. exact K. }
    split; [exact L1|]. split; [|split; [|split]].
    + intros DEC Hne. destruct Delta as [|g0 Dl]; [contradiction|].
      intros w Hin K. unfold closure in K. cbn [forallb] in K.
      apply andb_true_iff in K. destruct K as [K _].
      exact (DEC _ _ (L1 g0 (or_introl eq_refl)) w Hin K).
    + intros UEC w Hin K. unfold closure. apply forallb_forall.
      intros g Hg. exact (UEC _ _ (L1 g Hg) w Hin K).
    + exact L4.
    + intros Hne Hall. apply sub_eqset.
      * destruct Delta as [|g0 Dl]; [contradiction|].
        apply L4. exists g0; split; [left; reflexivity|].
        apply Hall; left; reflexivity.
      * intros w Hin K. unfold closure. apply forallb_forall.
        intros g Hg. rewrite (Hall g Hg). exact K.
  - cbv zeta. unfold licensed. split; [nsub_c|]. split; [sub_c|].
    split; [nsub_c | sub_c].
  - cbv zeta.
    split.
    { refine (sSA2 domD T T NOT _ GQ.compl (GQ.compl (SOMEd allp (hasD DD)))
                (compl_DE domD) (sB domD (Fn T T) GQ.compl []) _).
      left.
      refine (ws_two domD T (GQ.compl (EVERYd allp (hasD DD)))
                (GQ.compl (SOMEd allp (hasD DD))) _).
      split; [sub_c | nsub_c]. }
    split; [eqset_c|]. split; [sub_c|]. split; [nsub_c|].
    exists (GQ.inter (GQ.compl (SOMEd allp (hasD DD))) (GQ.compl GQ.empty)).
    split; [|split; [eqset_c | sub_c]].
    refine (sSA2 domD T T NOT _ GQ.compl GQ.empty
              (compl_DE domD) (sB domD (Fn T T) GQ.compl []) _).
    refine (isS_two_none domD T (GQ.compl (SOMEd allp (hasD DD)))
              (GQ.compl (EVERYd allp (hasD DD))) _).
    intros [K _]; revert K. nsub_c.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 8 (model B).                                              *)
(* ------------------------------------------------------------------ *)

Lemma orv_ext : forall (I : Type) (dom : list I) (p p' q q' : I -> bool),
  GQ.eqset dom p p' -> GQ.eqset dom q q' -> GQ.eqset dom (orv p q) (orv p' q').
Proof.
  intros I dom p p' q q' H1 H2 i Hi. unfold orv.
  rewrite (H1 i Hi), (H2 i Hi). reflexivity.
Qed.

Lemma orv_nDE_B : ~ DE domB T (Fn T T) (@orv I2).
Proof. nDE2 (@botp I2) (@topp I2) (@botp I2). Qed.
Lemma orfirst_nDE_B : ~ DE domB T T (orv firstB).
Proof. nDE1 (@botp I2) (@topp I2). Qed.
Lemma vpB_alt : alt vpB = [orB; GQ.inter firstB secondB].
Proof. reflexivity. Qed.
Lemma vpB_sle : sle domB T (GQ.inter firstB secondB) orB.
Proof. split; [sub_c | nsub_c]. Qed.

Lemma vpB_or : strong domB vpB orB.
Proof.
  apply (sSA1 domB T T (App OR (Lex T firstB [])) (Lex T secondB [])
           (orv firstB) secondB).
  - exact orfirst_nDE_B.
  - apply (sSA1 domB T (Fn T T) OR (Lex T firstB []) orv firstB);
      [exact orv_nDE_B | apply sB | apply sB].
  - apply sB.
Qed.
Lemma vpB_xor : strong domB vpB xorB.
Proof.
  apply (sKR domB vpB orB (GQ.inter firstB secondB)); [exact vpB_or|].
  left. rewrite vpB_alt. apply ws_two. exact vpB_sle.
Qed.

Lemma vpB_cases : forall v, strong domB vpB v ->
  GQ.eqset domB v orB \/ GQ.eqset domB v xorB.
Proof.
  intros v Hv. destruct (strong_T domB _ _ Hv) as [x [B K]].
  assert (X : GQ.eqset domB x orB).
  { cbn in B. destruct B as [[_ [fv [gv [Hf [Hg ->]]]]]|[D _]];
      [|exfalso; exact (orfirst_nDE_B D)].
    apply strong_lex_plain in Hg.
    apply strong_Fn in Hf. cbn in Hf.
    destruct Hf as [[_ [fv0 [gv0 [Hf0 [Hg0 ->]]]]]|[D _]];
      [|exfalso; exact (orv_nDE_B D)].
    apply strong_lex_Fn in Hf0; subst fv0. apply strong_lex_plain in Hg0.
    apply orv_ext; assumption. }
  destruct K as [E|[s [S E]]].
  - left. eapply eqset_trans; eassumption.
  - right. rewrite vpB_alt in S.
    destruct (isS_two domB T orB (GQ.inter firstB secondB) s S) as [[_ ->]|[K _]];
      [|exfalso; exact (K vpB_sle)].
    eapply eqset_trans; [exact E|].
    apply eqset_inter; [exact X | apply eqset_refl].
Qed.

Lemma someone_nDE_B : ~ DE domB T T (liftD (GQ.some EB) allp).
Proof. nDE1 (@botp I2) (@topp I2). Qed.

Theorem strong_meaning_sets : strong_meaning_sets_statement.
Proof.
  cbv zeta.
  set (someone := Lex (Fn T T) (liftD (GQ.some EB) allp) [liftD (GQ.every EB) allp]).
  set (e := App someone vpB).
  set (ev := liftD (GQ.every EB) allp orB).
  set (v1 := liftD (GQ.some EB) allp orB).
  set (v2 := liftD (GQ.some EB) allp xorB).
  assert (Ealt : alt e = [v1; ev]) by reflexivity.
  assert (Esle : sle domB T ev v1) by (split; [sub_c | nsub_c]).
  assert (S1 : strong domB e v1).
  { apply (sSA1 domB T T someone vpB (liftD (GQ.some EB) allp) orB);
      [exact someone_nDE_B | apply sB | exact vpB_or]. }
  assert (S2 : strong domB e v2).
  { apply (sSA1 domB T T someone vpB (liftD (GQ.some EB) allp) xorB);
      [exact someone_nDE_B | apply sB | exact vpB_xor]. }
  assert (WS : isS domB T (plain e) (alt e) ev).
  { left. rewrite Ealt. apply ws_two. exact Esle. }
  split; [|split; [|split; [|split]]].
  - split; [exact vpB_or|]. split; [exact vpB_xor | exact vpB_cases].
  - split; [exact S1|]. split; [exact S2|]. split.
    + exact (sKR domB e v1 ev S1 WS).
    + exact (sKR domB e v2 ev S2 WS).
  - repeat split; neqset_c.
  - intros v Hv. destruct (strong_T domB _ _ Hv) as [x [B K]].
    assert (X : GQ.eqset domB x v1 \/ GQ.eqset domB x v2).
    { cbn in B. destruct B as [[_ [fv [gv [Hf [Hg ->]]]]]|[D _]];
        [|exfalso; exact (someone_nDE_B D)].
      apply strong_lex_Fn in Hf; subst fv.
      destruct (vpB_cases gv Hg) as [G|G]; [left | right];
        apply (lift_ext EB [0;1;2;3] (GQ.some EB) (GQ.some_ext EB));
        (apply eqset_refl || exact G). }
    destruct K as [E|[s [S E]]].
    + destruct X as [X|X]; [left | right; left]; eapply eqset_trans; eassumption.
    + destruct (isS_two domB T v1 ev s S) as [[_ ->]|[K _]];
        [|exfalso; exact (K Esle)].
      destruct X as [X|X]; [right; right; left | right; right; right];
        (eapply eqset_trans; [exact E|]);
        (apply eqset_inter; [exact X | apply eqset_refl]).
  - repeat split; sub_c.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 4 (models B and C).                                       *)
(* ------------------------------------------------------------------ *)

Lemma every_DE_B : DE domB T (Fn T T) (liftD (GQ.every EB)).
Proof. apply (lift_anti EB [0;1;2;3]). apply GQ.monotonicity_profile. Qed.
Lemma everyor_nDE_B : ~ DE domB T T (liftD (GQ.every EB) orB).
Proof. nDE1 (@botp I2) (@topp I2). Qed.
Lemma every_and_or_B :
  ~ sle domB (Fn T T) (liftD (GQ.every EB) (GQ.inter firstB secondB))
                      (liftD (GQ.every EB) orB).
Proof.
  intros [K _]. specialize (K (GQ.inter firstB secondB)). revert K. nsub_c.
Qed.

Lemma no_DE1_C : DE domC T (Fn T T) NOc.
Proof. apply (lift_anti EC [0;1;2;3]). apply GQ.monotonicity_profile. Qed.
Lemma no_DE2_C : forall R, DE domC T T (NOc R).
Proof. apply (lift_down EC [0;1;2;3]). apply GQ.monotonicity_profile. Qed.

Theorem quantifier_examples : quantifier_examples_statement.
Proof.
  split; [|split].
  - cbv zeta. split.
    + apply (sSA1 domB T T
               (Lex (Fn T T) (liftD (GQ.every EB) allp) [liftD (GQ.some EB) allp])
               vpB (liftD (GQ.every EB) allp) xorB).
      * cbn [plain]. nDE1 (@botp I2) (@topp I2).
      * apply sB.
      * exact vpB_xor.
    + split; [sub_c | nsub_c].
  - cbv zeta.
    set (EVERY := Lex (Fn T (Fn T T)) (liftD (GQ.every EB)) []).
    set (e := App (App EVERY vpB) (Lex T creditB [])).
    set (fvE := conj (Fn T T) (liftD (GQ.every EB) orB) (neg (Fn T T) (bot (Fn T T)))).
    assert (SF : strong domB (App EVERY vpB) fvE).
    { refine (sSA2 domB T (Fn T T) EVERY vpB (liftD (GQ.every EB)) (bot (Fn T T))
                every_DE_B (sB domB _ _ []) _).
      rewrite vpB_alt. exact (isS_two_none domB (Fn T T) _ _ every_and_or_B). }
    assert (FE : forall gv, GQ.eqset domB gv creditB ->
                 GQ.eqset domB (fvE gv) (plain e)).
    { intros gv G. eapply eqset_trans; [apply eqset_top|].
      apply (lift_ext EB [0;1;2;3] (GQ.every EB) (GQ.every_ext EB));
        [apply eqset_refl | exact G]. }
    split; [|split].
    + exists (fvE creditB).
      refine (sSA1 domB T T (App EVERY vpB) (Lex T creditB []) fvE creditB
                everyor_nDE_B SF (sB domB T creditB [])).
    + intros v Hv. destruct (strong_T domB _ _ Hv) as [x [B K]].
      assert (X : GQ.eqset domB x (plain e)).
      { cbn in B. destruct B as [[_ [fv [gv [Hf [Hg ->]]]]]|[D _]];
          [|exfalso; exact (everyor_nDE_B D)].
        apply strong_lex_plain in Hg.
        apply strong_Fn in Hf. cbn in Hf.
        destruct Hf as [[ND _]|[_ [fv0 [s [Hf0 [S ->]]]]]];
          [exfalso; exact (ND every_DE_B)|].
        apply strong_lex_Fn in Hf0; subst fv0.
        change (map (liftD (GQ.every EB)) (alt vpB))
          with [liftD (GQ.every EB) orB;
                liftD (GQ.every EB) (GQ.inter firstB secondB)] in S.
        destruct (isS_two domB (Fn T T) _ _ s S) as [[K' _]|[_ ->]];
          [exfalso; exact (every_and_or_B K')|].
        exact (FE gv Hg). }
      destruct K as [E|[s [S E]]]; [eapply eqset_trans; eassumption|].
      change (alt e) with [liftD (GQ.every EB) orB creditB;
                           liftD (GQ.every EB) (GQ.inter firstB secondB) creditB] in S.
      destruct (isS_two domB T _ _ s S) as [[[_ K'] _]|[_ ->]].
      * exfalso; apply K'. sub_c.
      * eapply eqset_trans; [exact E|].
        eapply eqset_trans; [apply eqset_top | exact X].
    + neqset_c.
  - cbv zeta.
    set (both := GQ.inter smokeC drinkC). set (either := orv smokeC drinkC).
    set (R := App (App AND (Lex T smokeC [])) (Lex T drinkC [])).
    set (NOlex := Lex (Fn T (Fn T T)) NOc []).
    set (fvN := conj (Fn T T) (NOc both) (neg (Fn T T) (NOc either))).
    assert (SF : strong domC (App NOlex R) fvN).
    { refine (sSA2 domC T (Fn T T) NOlex R NOc (NOc either)
                no_DE1_C (sB domC _ _ []) _).
      left. refine (ws_two domC (Fn T T) (NOc both) (NOc either) _). split.
      - apply no_DE1_C. unfold both, either. sub_c.
      - intro K. specialize (K (@topp I2)). revert K. unfold both, either. nsub_c. }
    split; [|split].
    + refine (sSA2 domC T T (App NOlex R) (Lex T a60 [a59; a61]) fvN (NOc both a59)
                (no_DE2_C both) SF _).
      left. split; [right; left; reflexivity|]. split.
      * unfold both. split; [sub_c | nsub_c].
      * intros s' [<-|[<-|[<-|[]]]] [K1 K2].
        -- contradiction.
        -- apply le_refl.
        -- exfalso; revert K1. unfold both. nsub_c.
    + unfold both, either. eqset_c.
    + unfold both, either. split; [sub_c | nsub_c].
Qed.

(* ------------------------------------------------------------------ *)
(* Hypothesis checks (not statements): the side conditions of the      *)
(* general statements can be met.                                      *)
(* ------------------------------------------------------------------ *)

(* Statement 1 (a): a tree with a DE function satisfies monotone_tree. *)
Example monotone_tree_instance : forall (I : Type) (dom : list I) (w s : I -> bool),
  monotone_tree dom (App NOT (Lex T w [s])).
Proof. intros I dom w s. cbn. split; [left; apply compl_DE | split; exact Logic.I]. Qed.

(* Statement 3 (iv), in model C: R = smokes and drinks, scale <59, 60>. *)
Example bridge_iv_instance :
  let R := GQ.inter smokeC drinkC in
  sle domC T a60 a59 /\
  ~ le domC T (liftD (GQ.no EC) R a60) (liftD (GQ.no EC) R a59).
Proof. cbv zeta. split; [split; [sub_c | nsub_c] | nsub_c]. Qed.

(* Statement 5 (a) and (c): a belief model and a disjunction model. *)
Example local_global_instance :
  let dom := [0;1;2;3] in
  let acc := fun i : nat => match i with 0 => [1;2] | _ => [] end in
  let w := fun _ : nat => true in
  let s := Nat.eqb 1 in
  let m := Nat.eqb 0 in
  sle dom T s w /\ ~ DE dom T T (bel acc) /\
  sle dom T (bel acc s) (bel acc w) /\
  ~ DE dom T (Fn T T) (@orv nat) /\ ~ DE dom T T (orv m) /\
  m 0 = true /\ m 1 = false /\ s 1 = true.
Proof.
  cbv zeta. split; [split; [sub_c | nsub_c]|].
  split; [nDE1 (@botp nat) (@topp nat)|].
  split; [split; [sub_c | nsub_c]|].
  split; [nDE2 (@botp nat) (@topp nat) (@botp nat)|].
  split; [nDE1 (@botp nat) (@topp nat)|].
  repeat split.
Qed.

Print Assumptions strength_condition.
Print Assumptions de_recalibration.
Print Assumptions determiner_bridge.
Print Assumptions quantifier_examples.
Print Assumptions local_global.
Print Assumptions horn_scales.
Print Assumptions npi.
Print Assumptions strong_meaning_sets.
