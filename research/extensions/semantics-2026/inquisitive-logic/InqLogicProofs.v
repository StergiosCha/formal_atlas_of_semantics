(* InqLogicProofs.v -- proofs of the statements in InqLogicSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import List Bool.
Import ListNotations.
Require Import InqB.
From INQL Require Import InqLogicSpec.

Ltac inl := first [left; reflexivity | right; inl].
Ltac hyp := apply nd_hyp; first [inl | (simpl; tauto)].

(* ================================================================== *)
(* Natural deduction: weakening, cut, finite disjunction/conjunction.  *)
(* ================================================================== *)

Section Toolkit.
Context {Atom : Type}.
Variable ax : form Atom -> Prop.

Lemma nd_weak : forall G f, nd ax G f -> forall G', incl G G' -> nd ax G' f.
Proof.
  intros G f H; induction H; intros G' HI.
  - apply nd_ax; assumption.
  - apply nd_hyp; apply HI; assumption.
  - apply nd_botE; auto.
  - apply nd_andI; auto.
  - eapply nd_andE1; eauto.
  - eapply nd_andE2; eauto.
  - apply nd_orI1; auto.
  - apply nd_orI2; auto.
  - eapply nd_orE; [apply IHnd1; assumption | apply IHnd2 | apply IHnd3];
      (intros x [Hx | Hx]; [left; exact Hx | right; apply HI; exact Hx]).
  - apply nd_impI; apply IHnd.
    intros x [Hx | Hx]; [left; exact Hx | right; apply HI; exact Hx].
  - eapply nd_impE; eauto.
Qed.

Lemma nd_cut : forall G a b, nd ax G a -> nd ax (a :: G) b -> nd ax G b.
Proof.
  intros G a b Ha Hb. eapply nd_impE; [apply nd_impI; exact Hb | exact Ha].
Qed.

Lemma bigor_cons2 : forall (a b : form Atom) l,
  bigor (a :: b :: l) = FOr a (bigor (b :: l)).
Proof. reflexivity. Qed.

Lemma bigand_cons2 : forall (a b : form Atom) l,
  bigand (a :: b :: l) = FAnd a (bigand (b :: l)).
Proof. reflexivity. Qed.

Lemma bigor_intro : forall l G x,
  In x l -> nd ax G x -> nd ax G (bigor l).
Proof.
  induction l as [|a l IH]; intros G x Hin H; [destruct Hin |].
  destruct l as [|b l].
  - destruct Hin as [-> | []]. exact H.
  - rewrite bigor_cons2. destruct Hin as [-> | Hin].
    + apply nd_orI1; exact H.
    + apply nd_orI2; exact (IH G x Hin H).
Qed.

Lemma bigor_elim : forall l G h,
  nd ax G (bigor l) -> (forall x, In x l -> nd ax (x :: G) h) -> nd ax G h.
Proof.
  induction l as [|a l IH]; intros G h H K.
  - apply nd_botE; exact H.
  - destruct l as [|b l].
    + eapply nd_cut; [exact H | apply K; left; reflexivity].
    + rewrite bigor_cons2 in H.
      eapply nd_orE; [exact H | apply K; left; reflexivity |].
      apply IH; [hyp |]. intros x Hx.
      eapply nd_weak; [exact (K x (or_intror Hx)) |].
      intros z Hz; simpl in Hz; simpl; tauto.
Qed.

Lemma bigand_intro : forall l G,
  (forall x, In x l -> nd ax G x) -> nd ax G (bigand l).
Proof.
  induction l as [|a l IH]; intros G K.
  - apply nd_impI; hyp.
  - destruct l as [|b l].
    + apply K; left; reflexivity.
    + rewrite bigand_cons2. apply nd_andI; [apply K; left; reflexivity |].
      apply IH; intros x Hx; apply K; right; exact Hx.
Qed.

Lemma bigand_elim : forall l G x,
  nd ax G (bigand l) -> In x l -> nd ax G x.
Proof.
  induction l as [|a l IH]; intros G x H Hin; [destruct Hin |].
  destruct l as [|b l].
  - destruct Hin as [-> | []]. exact H.
  - rewrite bigand_cons2 in H. destruct Hin as [-> | Hin].
    + eapply nd_andE1; exact H.
    + apply IH; [eapply nd_andE2; exact H | exact Hin].
Qed.

(* Disjunctions of negations. *)
Lemma D_intro : forall l G x,
  In x l -> nd ax G (Neg x) -> nd ax G (bigor (map (fun y => Neg y) l)).
Proof.
  intros l G x Hin H. apply bigor_intro with (Neg x); [| exact H].
  exact (in_map (fun y => Neg y) l x Hin).
Qed.

Lemma D_elim : forall l G h,
  nd ax G (bigor (map (fun y => Neg y) l)) ->
  (forall x, In x l -> nd ax (Neg x :: G) h) -> nd ax G h.
Proof.
  intros l G h H K. eapply bigor_elim; [exact H |].
  intros z Hz. apply in_map_iff in Hz. destruct Hz as [x [<- Hx]].
  apply K; exact Hx.
Qed.

(* Soundness over any set of valid axioms. *)
Lemma nd_sound_gen :
  (forall f, ax f -> valid f) ->
  forall G f, nd ax G f ->
  forall (M : model Atom) (s : state (Wm M)),
    (forall g, In g G -> support (Vm M) s g) -> support (Vm M) s f.
Proof.
  intros Hax G f H M. induction H; intros s HG.
  - apply Hax; assumption.
  - apply HG; assumption.
  - apply empty_state. specialize (IHnd s HG).
    rewrite support_bot in IHnd. exact IHnd.
  - rewrite support_and. split; auto.
  - specialize (IHnd s HG). rewrite support_and in IHnd. tauto.
  - specialize (IHnd s HG). rewrite support_and in IHnd. tauto.
  - rewrite support_or; left; auto.
  - rewrite support_or; right; auto.
  - specialize (IHnd1 s HG). rewrite support_or in IHnd1.
    destruct IHnd1 as [K | K].
    + apply IHnd2. intros x [<- | Hx]; auto.
    + apply IHnd3. intros x [<- | Hx]; auto.
  - rewrite support_imp. intros t Hts Hf. apply IHnd.
    intros x [<- | Hx]; [exact Hf |].
    apply (persistence (Vm M) x s t); auto.
  - eapply mp_closed; eauto.
Qed.

End Toolkit.

Ltac wk H :=
  eapply nd_weak;
  [exact H | let z := fresh "z" in let Hz := fresh "Hz" in
             intros z Hz; simpl in Hz |- *; tauto].

Lemma nd_ax_mono : forall (Atom : Type) (ax ax' : form Atom -> Prop),
  (forall f, ax f -> nd ax' [] f) ->
  forall G f, nd ax G f -> nd ax' G f.
Proof.
  intros Atom ax ax' Hax G f H; induction H.
  - eapply nd_weak; [apply Hax; assumption | intros z []].
  - apply nd_hyp; assumption.
  - apply nd_botE; auto.
  - apply nd_andI; auto.
  - eapply nd_andE1; eauto.
  - eapply nd_andE2; eauto.
  - apply nd_orI1; auto.
  - apply nd_orI2; auto.
  - eapply nd_orE; eauto.
  - apply nd_impI; auto.
  - eapply nd_impE; eauto.
Qed.

(* ================================================================== *)
(* Statement 1                                                         *)
(* ================================================================== *)

Lemma inv_gen : forall (Atom W1 W2 : Type)
    (V1 : W1 -> Atom -> bool) (V2 : W2 -> Atom -> bool)
    (P : Atom -> Prop) (f : form Atom),
  (forall p, In p (atoms f) -> P p) ->
  forall (s : state W1) (t : state W2),
    (forall w, s w -> exists v, t v /\ forall p, P p -> V1 w p = V2 v p) ->
    (forall v, t v -> exists w, s w /\ forall p, P p -> V1 w p = V2 v p) ->
    (support V1 s f <-> support V2 t f).
Proof.
  intros Atom W1 W2 V1 V2 P f.
  induction f as [p | | g IHg h IHh | g IHg h IHh | g IHg h IHh];
    intros HP s t A B.
  - rewrite (support_atom V1), (support_atom V2). split; intros H.
    + intros v Hv. destruct (B v Hv) as [w [Hw E]].
      rewrite <- (E p (HP p (or_introl eq_refl))). apply H; exact Hw.
    + intros w Hw. destruct (A w Hw) as [v [Hv E]].
      rewrite (E p (HP p (or_introl eq_refl))). apply H; exact Hv.
  - rewrite (support_bot V1), (support_bot V2). split; intros H x Hx.
    + destruct (B x Hx) as [w [Hw _]]. exact (H w Hw).
    + destruct (A x Hx) as [v [Hv _]]. exact (H v Hv).
  - rewrite (support_and V1), (support_and V2).
    rewrite (IHg (fun p Hp => HP p (in_or_app _ _ _ (or_introl Hp))) s t A B).
    rewrite (IHh (fun p Hp => HP p (in_or_app _ _ _ (or_intror Hp))) s t A B).
    tauto.
  - rewrite (support_or V1), (support_or V2).
    rewrite (IHg (fun p Hp => HP p (in_or_app _ _ _ (or_introl Hp))) s t A B).
    rewrite (IHh (fun p Hp => HP p (in_or_app _ _ _ (or_intror Hp))) s t A B).
    tauto.
  - assert (HPg : forall p, In p (atoms g) -> P p)
      by (intros p Hp; apply HP; simpl; apply in_or_app; left; exact Hp).
    assert (HPh : forall p, In p (atoms h) -> P p)
      by (intros p Hp; apply HP; simpl; apply in_or_app; right; exact Hp).
    rewrite (support_imp V1), (support_imp V2). split; intros H.
    + intros t' Ht' Hg.
      set (s' := fun w => s w /\
                   exists v, t' v /\ forall p, P p -> V1 w p = V2 v p).
      assert (A' : forall w, s' w ->
                 exists v, t' v /\ forall p, P p -> V1 w p = V2 v p)
        by (intros w [_ K]; exact K).
      assert (B' : forall v, t' v ->
                 exists w, s' w /\ forall p, P p -> V1 w p = V2 v p).
      { intros v Hv. destruct (B v (Ht' v Hv)) as [w [Hw E]].
        exists w. split; [| exact E].
        split; [exact Hw | exists v; split; assumption]. }
      apply (IHh HPh s' t' A' B'). apply H.
      * intros w [Hw _]; exact Hw.
      * apply (IHg HPg s' t' A' B'). exact Hg.
    + intros s' Hs' Hg.
      set (t' := fun v => t v /\
                   exists w, s' w /\ forall p, P p -> V1 w p = V2 v p).
      assert (B' : forall v, t' v ->
                 exists w, s' w /\ forall p, P p -> V1 w p = V2 v p)
        by (intros v [_ K]; exact K).
      assert (A' : forall w, s' w ->
                 exists v, t' v /\ forall p, P p -> V1 w p = V2 v p).
      { intros w Hw. destruct (A w (Hs' w Hw)) as [v [Hv E]].
        exists v. split; [| exact E].
        split; [exact Hv | exists w; split; assumption]. }
      apply (IHh HPh s' t' A' B'). apply H.
      * intros v [Hv _]; exact Hv.
      * apply (IHg HPg s' t' A' B'). exact Hg.
Qed.

(* The image of a state of any model in the model of all valuations. *)
Definition img {Atom : Type} (M : model Atom) (s : state (Wm M))
    : state (canonW Atom) :=
  fun v => exists w, s w /\ forall p, v p = Vm M w p.

Lemma img_support : forall (Atom : Type) (M : model Atom)
    (s : state (Wm M)) (f : form Atom),
  support (Vm M) s f <-> support (canonV Atom) (img M s) f.
Proof.
  intros Atom M s f.
  apply (inv_gen Atom (Wm M) (canonW Atom) (Vm M) (canonV Atom)
           (fun _ => True) f (fun _ _ => I)).
  - intros w Hw. exists (fun p => Vm M w p). split.
    + exists w. split; [exact Hw | reflexivity].
    + reflexivity.
  - intros v [w [Hw E]]. exists w. split; [exact Hw |].
    intros p _. unfold canonV. symmetry. apply E.
Qed.

Lemma valid_canon : forall (Atom : Type) (f : form Atom),
  valid f <-> valid_in (canonV Atom) f.
Proof.
  intros Atom f. split.
  - intros H s. exact (H (canon Atom) s).
  - intros H M s. apply img_support. apply H.
Qed.

Theorem support_canonical : support_canonical_statement.
Proof.
  repeat apply conj.
  - intros Atom s p g h.
    refine (conj _ (conj _ (conj _ (conj _ _)))); exact (iff_refl _).
  - intros Atom M N f s t [A B].
    exact (inv_gen Atom (Wm M) (Wm N) (Vm M) (Vm N)
             (fun p => In p (atoms f)) f (fun _ H => H) s t A B).
  - exact valid_canon.
  - intros Atom Theta f. split.
    + intros H. exact (H (canon Atom)).
    + intros H M s HT. apply img_support. apply H.
      intros g Hg. apply img_support. exact (HT g Hg).
  - exists (mkModel unit (fun _ _ => true)). split.
    + intros s. rewrite support_or. left.
      unfold Counter.p. rewrite support_atom. intros w _. reflexivity.
    + exact Counter.LEM_not_valid.
Qed.

(* ================================================================== *)
(* Statement 2                                                         *)
(* ================================================================== *)

(* Classical translation into letters, conjunction and negation. *)
Fixpoint tr {Atom : Type} (p0 : Atom) (f : form Atom) : form Atom :=
  match f with
  | FAtom p  => FAtom p
  | FBot     => FAnd (FAtom p0) (Neg (FAtom p0))
  | FAnd g h => FAnd (tr p0 g) (tr p0 h)
  | FOr  g h => Neg (FAnd (Neg (tr p0 g)) (Neg (tr p0 h)))
  | FImp g h => Neg (FAnd (tr p0 g) (Neg (tr p0 h)))
  end.

Lemma tr_negconj : forall (Atom : Type) (p0 : Atom) (f : form Atom),
  negconj (tr p0 f).
Proof.
  intros Atom p0 f; induction f; simpl;
    repeat (first [apply nc_neg | apply nc_and | apply nc_atom]); assumption.
Qed.

Lemma tr_ctruth : forall (Atom W : Type) (V : W -> Atom -> bool) (p0 : Atom)
    (w : W) (f : form Atom),
  ctruth V w (tr p0 f) = ctruth V w f.
Proof.
  intros Atom W V p0 w f; induction f; simpl.
  - reflexivity.
  - destruct (V w p0); reflexivity.
  - rewrite IHf1, IHf2; reflexivity.
  - rewrite IHf1, IHf2. destruct (ctruth V w f1), (ctruth V w f2); reflexivity.
  - rewrite IHf1, IHf2. destruct (ctruth V w f1), (ctruth V w f2); reflexivity.
Qed.

Lemma negconj_orfree : forall (Atom : Type) (g : form Atom),
  negconj g -> orfree Atom g.
Proof.
  intros Atom g H; induction H.
  - apply of_atom.
  - apply of_and; assumption.
  - apply of_imp; [assumption | apply of_bot].
Qed.

Theorem assertions : assertions_statement.
Proof.
  repeat apply conj.
  - intros W Atom V f. split.
    + intros Ha S HS.
      apply (proj1 (assertion_iff_tc V f) Ha).
      intros w [s [Hs Hw]].
      exact (proj1 (proj1 (assertion_iff_tc V f) Ha s) (HS s Hs) w Hw).
    + intros H. apply assertion_iff_support_truthset.
      apply (support_seq V f (fun w => exists s,
               (fun s => exists v, ctruth V v f = true /\ s = single v) s
               /\ s w)).
      * intros w. unfold truthset. split.
        -- intros [s [[v [Hv ->]] Hw]]. unfold single in Hw. subst w. exact Hv.
        -- intros Hw. exists (single w). split; [| reflexivity].
           exists w. split; [exact Hw | reflexivity].
      * apply H. intros s [v [Hv ->]]. apply singleton_collapse. exact Hv.
  - intros W Atom V p0 f. split.
    + intros Ha. exists (tr p0 f). split; [apply tr_negconj |].
      intros s.
      pose proof (proj1 (assertion_iff_tc V f) Ha s) as E1.
      pose proof (orfree_tc V (tr p0 f)
                    (negconj_orfree Atom _ (tr_negconj Atom p0 f)) s) as E2.
      unfold sem. rewrite E1, E2. split; intros K w Hw.
      * rewrite tr_ctruth. exact (K w Hw).
      * rewrite <- (tr_ctruth Atom W V p0). exact (K w Hw).
    + intros [g [Hg E]]. apply assertion_iff_support_truthset.
      apply (proj2 (E (truthset V f))).
      apply (orfree_tc V g (negconj_orfree Atom g Hg)).
      intros w Hw. apply singleton_collapse.
      apply (proj1 (E (single w))). apply singleton_collapse. exact Hw.
  - intros W V. split.
    + exact (proj1 (proj2 (noninq_sufficient V))).
    + intros g H. induction H; try assumption. destruct p.
Qed.

(* ================================================================== *)
(* Statement 4                                                         *)
(* ================================================================== *)

Lemma valid_or : forall (Atom : Type) (f g : form Atom),
  valid (FOr f g) -> valid f \/ valid g.
Proof.
  intros Atom f g H.
  destruct (disjunction_property_in (canonV Atom) f g
              (proj1 (valid_canon Atom (FOr f g)) H)) as [K | K];
    [left | right]; apply valid_canon; exact K.
Qed.

Lemma valid_bigor : forall (Atom : Type) (l : list (form Atom)),
  valid (bigor l) -> exists x, In x l /\ valid x.
Proof.
  intros Atom l; induction l as [|a l IH]; intros H.
  - exfalso. exact (H (mkModel unit (fun _ _ => true)) (fun _ => True) tt I).
  - destruct l as [|b l].
    + exists a. split; [left; reflexivity | exact H].
    + rewrite bigor_cons2 in H. destruct (valid_or Atom _ _ H) as [K | K].
      * exists a. split; [left; reflexivity | exact K].
      * destruct (IH K) as [x [Hx Hv]]. exists x. split; [right; exact Hx | exact Hv].
Qed.

Theorem disjunction_property : disjunction_property_statement.
Proof.
  repeat apply conj.
  - exact valid_or.
  - exact valid_bigor.
  - intros M s H. apply H. reflexivity.
  - intros H.
    assert (K : support Counter.V4 (fun w : Counter.W4 => snd w = true)
                  Counter.p).
    { apply (H Counter.M4). intros g ->. rewrite support_or. right.
      unfold Counter.q. rewrite support_atom. intros w Hw. exact Hw. }
    unfold Counter.p in K. rewrite support_atom in K.
    discriminate (K (false, true) eq_refl).
  - intros H.
    assert (K : support Counter.V4 (fun w : Counter.W4 => fst w = true)
                  Counter.q).
    { apply (H Counter.M4). intros g ->. rewrite support_or. left.
      unfold Counter.p. rewrite support_atom. intros w Hw. exact Hw. }
    unfold Counter.q in K. rewrite support_atom in K.
    discriminate (K (true, false) eq_refl).
Qed.

(* ================================================================== *)
(* Statement 5                                                         *)
(* ================================================================== *)

(* KP gives the rule form of ND_k. *)
Lemma KP_ndk : forall (Atom : Type) (ax : form Atom -> Prop),
  (forall f, KPax f -> nd ax [] f) ->
  forall (a : form Atom) ys, ys <> [] -> forall G,
    nd ax G (FImp (Neg a) (bigor (map (fun y => Neg y) ys))) ->
    nd ax G (bigor (map (fun y => FImp (Neg a) (Neg y)) ys)).
Proof.
  intros Atom ax Hax a ys; induction ys as [|y ys IH]; intros Hne G H;
    [congruence |].
  destruct ys as [|y' ys].
  - exact H.
  - cbn [map] in H. rewrite bigor_cons2 in H.
    cbn [map]. rewrite bigor_cons2.
    apply nd_orE with (FImp (Neg a) (Neg y))
                      (FImp (Neg a) (bigor (Neg y' :: map (fun y => Neg y) ys))).
    + eapply nd_impE; [| exact H].
      eapply nd_weak; [apply Hax; apply kp_ax | intros z []].
    + apply nd_orI1; hyp.
    + apply nd_orI2. apply IH; [discriminate | hyp].
Qed.

Lemma NDax_KP : forall (Atom : Type) (f : form Atom),
  NDax f -> nd KPax [] f.
Proof.
  intros Atom f [a ys Hne]. apply nd_impI.
  apply (KP_ndk Atom KPax (fun f H => nd_ax KPax [] f H) a ys Hne). hyp.
Qed.

Lemma KPn_valid : forall (Atom : Type) (f : form Atom), KPn f -> valid f.
Proof.
  intros Atom f [[a g h] | [p]].
  - intros M s. apply KP_valid.
  - apply atomic_DNE_valid.
Qed.

Lemma KPax_valid : forall (Atom : Type) (f : form Atom), KPax f -> valid f.
Proof. intros Atom f H. apply KPn_valid. left; exact H. Qed.

Lemma NDn_valid : forall (Atom : Type) (f : form Atom), NDn f -> valid f.
Proof.
  intros Atom f [H | [p]].
  - intros M s.
    apply (nd_sound_gen KPax (KPax_valid Atom) [] f (NDax_KP Atom f H) M s).
    intros g [].
  - apply atomic_DNE_valid.
Qed.

(* The Atlas's Hilbert system: identity and the deduction theorem. *)
Lemma d_id : forall (Atom : Type) (Th : form Atom -> Prop) (f : form Atom),
  deriv Th (FImp f f).
Proof.
  intros Atom Th f.
  apply d_mp with (FImp f (FImp f f)); [| apply d_ax; apply ax1].
  apply d_mp with (FImp f (FImp (FImp f f) f)); [| apply d_ax; apply ax1].
  apply d_ax. apply ax2.
Qed.

Lemma d_ded : forall (Atom : Type) (G : list (form Atom)) (f g : form Atom),
  deriv (fun x => In x (f :: G)) g -> deriv (fun x => In x G) (FImp f g).
Proof.
  intros Atom G f g H. induction H as [x Hx | x Hx | x y H1 IH1 H2 IH2].
  - destruct Hx as [<- | Hx].
    + apply d_id.
    + apply d_mp with x; [apply d_ax; apply ax1 | apply d_hyp; exact Hx].
  - apply d_mp with x; [apply d_ax; apply ax1 | apply d_ax; exact Hx].
  - apply d_mp with (FImp f x); [| exact IH2].
    apply d_mp with (FImp f (FImp x y)); [| exact IH1].
    apply d_ax. apply ax2.
Qed.

Lemma axiom_nd : forall (Atom : Type) (f0 : form Atom),
  axiom f0 -> nd KPn [] f0.
Proof.
  intros Atom f0 H.
  destruct H as [f g | f g h | f g | f g | f g h | f g | f g | f g | f
                | f g h | p].
  - apply nd_impI, nd_impI; hyp.
  - apply nd_impI, nd_impI, nd_impI.
    apply nd_impE with g; [apply nd_impE with f; hyp | apply nd_impE with f; hyp].
  - apply nd_impI, nd_orI1; hyp.
  - apply nd_impI, nd_orI2; hyp.
  - apply nd_impI, nd_impI, nd_impI.
    apply nd_orE with f g; [hyp | apply nd_impE with f; hyp
                           | apply nd_impE with g; hyp].
  - apply nd_impI. apply nd_andE1 with g; hyp.
  - apply nd_impI. apply nd_andE2 with f; hyp.
  - apply nd_impI, nd_impI, nd_andI; hyp.
  - apply nd_impI, nd_botE; hyp.
  - apply nd_ax; left; apply kp_ax.
  - apply nd_ax; right; apply dn_ax.
Qed.

Lemma nd_deriv_iff : forall (Atom : Type) (G : list (form Atom))
    (f : form Atom),
  nd KPn G f <-> deriv (fun g => In g G) f.
Proof.
  intros Atom G f; split.
  - intros H; induction H.
    + apply d_ax. destruct H as [[a g h] | [p]];
        [apply ax_KP | apply ax_DNatom].
    + apply d_hyp; assumption.
    + apply d_mp with FBot; [apply d_ax; apply ax9 | exact IHnd].
    + apply d_mp with g; [| exact IHnd2].
      apply d_mp with f; [apply d_ax; apply ax8 | exact IHnd1].
    + apply d_mp with (FAnd f g); [apply d_ax; apply ax6 | exact IHnd].
    + apply d_mp with (FAnd f g); [apply d_ax; apply ax7 | exact IHnd].
    + apply d_mp with f; [apply d_ax; apply ax3 | exact IHnd].
    + apply d_mp with g; [apply d_ax; apply ax4 | exact IHnd].
    + apply d_mp with (FOr f g); [| exact IHnd1].
      apply d_mp with (FImp g h); [| apply d_ded; exact IHnd3].
      apply d_mp with (FImp f h); [| apply d_ded; exact IHnd2].
      apply d_ax. apply ax5.
    + apply d_ded; exact IHnd.
    + apply d_mp with f; [exact IHnd1 | exact IHnd2].
  - intros H; induction H as [x Hx | x Hx | x y H1 IH1 H2 IH2].
    + apply nd_hyp; exact Hx.
    + eapply nd_weak; [apply axiom_nd; exact Hx | intros z []].
    + apply nd_impE with x; assumption.
Qed.

Theorem nd_sound : nd_sound_statement.
Proof.
  refine (conj _ (conj _ (conj _ _))).
  - exact nd_deriv_iff.
  - intros Atom ax Hax G f H M s HG.
    exact (nd_sound_gen ax Hax G f H M s HG).
  - intros Atom f. split; [apply KPn_valid | apply NDn_valid].
  - exact NDax_KP.
Qed.

(* ================================================================== *)
(* Statement 3: the disjunctive negative translation                   *)
(* ================================================================== *)

Lemma choices_spec : forall (A B : Type) (xs : list A) (ys : list B) c,
  In c (choices xs ys) ->
  forall x, In x xs -> exists y, In y ys /\ In (x, y) c.
Proof.
  intros A B xs ys; induction xs as [|x0 xs IH]; intros c Hc x Hx;
    [destruct Hx |].
  simpl in Hc. apply in_flat_map in Hc. destruct Hc as [y0 [Hy0 Hc]].
  apply in_map_iff in Hc. destruct Hc as [c0 [<- Hc0]].
  destruct Hx as [<- | Hx].
  - exists y0. split; [exact Hy0 | left; reflexivity].
  - destruct (IH c0 Hc0 x Hx) as [y [Hy Hxy]].
    exists y. split; [exact Hy | right; exact Hxy].
Qed.

Lemma choices_inh : forall (A B : Type) (xs : list A) (ys : list B) y,
  In y ys -> exists c, In c (choices xs ys).
Proof.
  intros A B xs ys y Hy; induction xs as [|x xs [c Hc]]; simpl.
  - exists []. left; reflexivity.
  - exists ((x, y) :: c). apply in_flat_map. exists y.
    split; [exact Hy | apply in_map; exact Hc].
Qed.

Lemma dnl_inh : forall (Atom : Type) (f : form Atom),
  exists x, In x (dnl f).
Proof.
  intros Atom f;
    induction f as [p | | g [x Hx] h [y Hy] | g [x Hx] h _ | g _ h [y Hy]];
    simpl.
  - eexists; left; reflexivity.
  - eexists; left; reflexivity.
  - exists (FOr x y).
    apply (in_map (fun xy => FOr (fst xy) (snd xy)) _ (x, y)).
    apply in_prod; assumption.
  - exists x. apply in_or_app; left; exact Hx.
  - destruct (choices_inh _ _ (dnl g) (dnl h) y Hy) as [c Hc].
    eexists. apply in_map. exact Hc.
Qed.

Lemma dnl_ne : forall (Atom : Type) (f : form Atom), dnl f <> [].
Proof.
  intros Atom f E. destruct (dnl_inh Atom f) as [x Hx].
  rewrite E in Hx. exact Hx.
Qed.

Lemma disj_neg_D : forall (Atom : Type) (l : list (form Atom)),
  l <> [] -> disj_neg (bigor (map (fun x => Neg x) l)).
Proof.
  intros Atom l; induction l as [|a l IH]; intros Hne; [congruence |].
  destruct l as [|b l].
  - apply dn_neg.
  - cbn [map]. rewrite bigor_cons2. apply dn_or; [apply dn_neg |].
    apply IH. discriminate.
Qed.

Section DNT.
Context {Atom : Type}.
Variable ax : form Atom -> Prop.
Hypothesis Hax : forall f, NDn f -> nd ax [] f.

Notation Dj l := (bigor (map (fun y => Neg y) l)).
Notation Fc c := (bigand (map (fun xy => FImp (snd xy) (fst xy)) c)).

Lemma D_app1 : forall (xs ys : list (form Atom)) G,
  nd ax G (Dj (xs ++ ys)) -> nd ax G (FOr (Dj xs) (Dj ys)).
Proof.
  intros xs ys G H. apply (D_elim ax _ _ _ H). intros x Hx.
  apply in_app_or in Hx. destruct Hx as [Hx | Hx].
  - apply nd_orI1. apply (D_intro ax xs _ x Hx). hyp.
  - apply nd_orI2. apply (D_intro ax ys _ x Hx). hyp.
Qed.

Lemma D_app2 : forall (xs ys : list (form Atom)) G,
  nd ax G (FOr (Dj xs) (Dj ys)) -> nd ax G (Dj (xs ++ ys)).
Proof.
  intros xs ys G H. apply nd_orE with (Dj xs) (Dj ys); [exact H | |].
  - apply (D_elim ax xs _ _); [hyp |]. intros x Hx.
    apply (D_intro ax _ _ x); [apply in_or_app; left; exact Hx | hyp].
  - apply (D_elim ax ys _ _); [hyp |]. intros x Hx.
    apply (D_intro ax _ _ x); [apply in_or_app; right; exact Hx | hyp].
Qed.

Lemma D_prod1 : forall (xs ys : list (form Atom)) G,
  nd ax G (FAnd (Dj xs) (Dj ys)) ->
  nd ax G (Dj (map (fun xy => FOr (fst xy) (snd xy)) (list_prod xs ys))).
Proof.
  intros xs ys G H.
  apply (D_elim ax xs G _ (nd_andE1 _ _ _ _ H)). intros x Hx.
  apply (D_elim ax ys _ _).
  { apply nd_andE2 with (Dj xs). wk H. }
  intros y Hy.
  apply (D_intro ax _ _ (FOr x y)).
  - apply (in_map (fun xy => FOr (fst xy) (snd xy)) _ (x, y)).
    apply in_prod; assumption.
  - apply nd_impI.
    apply nd_orE with x y; [hyp | apply nd_impE with x; hyp
                           | apply nd_impE with y; hyp].
Qed.

Lemma D_prod2 : forall (xs ys : list (form Atom)) G,
  nd ax G (Dj (map (fun xy => FOr (fst xy) (snd xy)) (list_prod xs ys))) ->
  nd ax G (FAnd (Dj xs) (Dj ys)).
Proof.
  intros xs ys G H. apply nd_andI.
  - apply (D_elim ax _ _ _ H). intros z Hz.
    apply in_map_iff in Hz. destruct Hz as [[x y] [<- Hxy]].
    apply in_prod_iff in Hxy. destruct Hxy as [Hx Hy].
    apply (D_intro ax xs _ x Hx). apply nd_impI.
    apply nd_impE with (FOr x y); [hyp | apply nd_orI1; hyp].
  - apply (D_elim ax _ _ _ H). intros z Hz.
    apply in_map_iff in Hz. destruct Hz as [[x y] [<- Hxy]].
    apply in_prod_iff in Hxy. destruct Hxy as [Hx Hy].
    apply (D_intro ax ys _ y Hy). apply nd_impI.
    apply nd_impE with (FOr x y); [hyp | apply nd_orI2; hyp].
Qed.

(* From the normal form of an implication back to the implication:
   intuitionistic. *)
Lemma D_imp2 : forall (xs ys : list (form Atom)) G,
  nd ax G (Dj (map (fun c => Neg (Fc c)) (choices xs ys))) ->
  nd ax G (FImp (Dj xs) (Dj ys)).
Proof.
  intros xs ys G H. apply (D_elim ax _ _ _ H). intros z Hz.
  apply in_map_iff in Hz. destruct Hz as [c [<- Hc]].
  apply nd_impI. apply (D_elim ax xs _ _); [hyp |]. intros x Hx.
  destruct (choices_spec _ _ xs ys c Hc x Hx) as [y [Hy Hxy]].
  apply (D_intro ax ys _ y Hy). apply nd_impI.
  apply nd_impE with (Neg (Fc c)); [hyp |].
  apply nd_impI. apply nd_impE with x; [hyp |].
  apply nd_impE with y; [| hyp].
  apply (bigand_elim ax (map (fun xy => FImp (snd xy) (fst xy)) c));
    [hyp |].
  exact (in_map (fun xy => FImp (snd xy) (fst xy)) c (x, y) Hxy).
Qed.

(* The rule form of ND_k: the one place where the extra axiom is used. *)
Lemma ndk : forall (a : form Atom) ys G, ys <> [] ->
  nd ax G (FImp (Neg a) (Dj ys)) ->
  nd ax G (bigor (map (fun y => FImp (Neg a) (Neg y)) ys)).
Proof.
  intros a ys G Hne H. eapply nd_impE; [| exact H].
  eapply nd_weak; [apply Hax; left; apply ndk_ax; exact Hne | intros z []].
Qed.

(* From an implication between disjunctions of negations to its normal
   form: Def 3.13(5) and the step discussed on p. 17. *)
Lemma D_imp1 : forall (xs ys : list (form Atom)), ys <> [] -> forall G,
  (forall x, In x xs -> nd ax G (FImp (Neg x) (Dj ys))) ->
  nd ax G (bigor (map (fun c => Neg (Neg (Fc c))) (choices xs ys))).
Proof.
  intros xs ys Hne. induction xs as [|x xs IH]; intros G H.
  - simpl. apply nd_impI.
    apply nd_impE with (FImp FBot FBot); [hyp | apply nd_impI; hyp].
  - apply (bigor_elim ax _ _ _ (ndk x ys G Hne (H x (or_introl eq_refl)))).
    intros z Hz. apply in_map_iff in Hz. destruct Hz as [y [<- Hy]].
    assert (K : nd ax (FImp (Neg x) (Neg y) :: G)
                  (bigor (map (fun c => Neg (Neg (Fc c))) (choices xs ys)))).
    { apply IH. intros x' Hx'. wk (H x' (or_intror Hx')). }
    apply (bigor_elim ax _ _ _ K). intros z Hz.
    apply in_map_iff in Hz. destruct Hz as [c [<- Hc]].
    apply (bigor_intro ax _ _ (Neg (Neg (Fc ((x, y) :: c))))).
    + apply (in_map (fun c => Neg (Neg (Fc c))) _ ((x, y) :: c)).
      simpl. apply in_flat_map. exists y.
      split; [exact Hy | apply in_map; exact Hc].
    + apply nd_impI. apply nd_impE with (Neg (Fc c)); [hyp |].
      apply nd_impI.
      assert (A : forall G',
                 incl [Fc c; Neg (Fc ((x, y) :: c))] G' ->
                 nd ax G' (Neg (FImp y x))).
      { intros G' HI. apply nd_impI.
        apply nd_impE with (Fc ((x, y) :: c)).
        - apply nd_hyp. right. apply HI. right; left; reflexivity.
        - apply (bigand_intro ax
                   (FImp y x :: map (fun xy => FImp (snd xy) (fst xy)) c)).
          intros z [<- | Hz]; [hyp |].
          apply (bigand_elim ax (map (fun xy => FImp (snd xy) (fst xy)) c));
            [| exact Hz].
          apply nd_hyp. right. apply HI. left; reflexivity. }
      apply nd_impE with (FImp y x).
      * apply A. intros z [<- | [<- | []]]; inl.
      * apply nd_impI. apply nd_botE. apply nd_impE with y; [| hyp].
        apply nd_impE with (Neg x); [hyp |].
        apply nd_impI. apply nd_impE with (FImp y x).
        -- apply A. intros z [<- | [<- | []]]; inl.
        -- apply nd_impI; hyp.
Qed.

(* Prop 3.33, p. 18. *)
Lemma dnt_nd : forall (f : form Atom) G,
  (nd ax G f -> nd ax G (dnt f)) /\ (nd ax G (dnt f) -> nd ax G f).
Proof.
  induction f as [p | | g IHg h IHh | g IHg h IHh | g IHg h IHh]; intros G.
  - split; intros H.
    + change (nd ax G (Neg (Neg (FAtom p)))). apply nd_impI.
      apply nd_impE with (FAtom p); [hyp | wk H].
    + change (nd ax G (Neg (Neg (FAtom p)))) in H.
      apply nd_impE with (Bang (FAtom p)); [| exact H].
      eapply nd_weak; [apply Hax; right; apply dn_ax | intros z []].
  - split; intros H.
    + apply nd_botE; exact H.
    + change (nd ax G (Neg (Neg FBot))) in H.
      apply nd_impE with (Neg FBot); [exact H | apply nd_impI; hyp].
  - split; intros H.
    + unfold dnt; simpl dnl. apply D_prod1. apply nd_andI.
      * apply (proj1 (IHg _)). apply nd_andE1 with h; exact H.
      * apply (proj1 (IHh _)). apply nd_andE2 with g; exact H.
    + unfold dnt in H; simpl dnl in H. apply D_prod2 in H. apply nd_andI.
      * apply (proj2 (IHg _)). apply nd_andE1 with (dnt h); exact H.
      * apply (proj2 (IHh _)). apply nd_andE2 with (dnt g); exact H.
  - split; intros H.
    + unfold dnt; simpl dnl. apply D_app2.
      apply nd_orE with g h; [exact H | |].
      * apply nd_orI1. apply (proj1 (IHg _)). hyp.
      * apply nd_orI2. apply (proj1 (IHh _)). hyp.
    + unfold dnt in H; simpl dnl in H. apply D_app1 in H.
      apply nd_orE with (dnt g) (dnt h); [exact H | |].
      * apply nd_orI1. apply (proj2 (IHg _)). hyp.
      * apply nd_orI2. apply (proj2 (IHh _)). hyp.
  - split; intros H.
    + unfold dnt; simpl dnl. rewrite map_map.
      apply D_imp1; [apply dnl_ne |].
      intros x Hx. apply nd_impI. apply (proj1 (IHh _)).
      apply nd_impE with g; [wk H |]. apply (proj2 (IHg _)).
      apply (D_intro ax _ _ x Hx). hyp.
    + unfold dnt in H; simpl dnl in H. apply D_imp2 in H.
      apply nd_impI. apply (proj2 (IHh _)).
      apply nd_impE with (dnt g); [wk H |]. apply (proj1 (IHg _)). hyp.
Qed.

End DNT.

Lemma dnt_sem : forall (Atom : Type) (f : form Atom) (M : model Atom)
    (s : state (Wm M)),
  support (Vm M) s f <-> support (Vm M) s (dnt f).
Proof.
  intros Atom f M s.
  pose proof (dnt_nd NDn (fun g Hg => nd_ax NDn [] g Hg) f [f]) as K1.
  pose proof (dnt_nd NDn (fun g Hg => nd_ax NDn [] g Hg) f [dnt f]) as K2.
  split; intros H.
  - apply (nd_sound_gen NDn (NDn_valid Atom) [f] (dnt f)
             (proj1 K1 (nd_hyp NDn [f] f (or_introl eq_refl))) M s).
    intros g [<- | []]. exact H.
  - apply (nd_sound_gen NDn (NDn_valid Atom) [dnt f] f
             (proj2 K2 (nd_hyp NDn [dnt f] (dnt f) (or_introl eq_refl))) M s).
    intros g [<- | []]. exact H.
Qed.

Theorem dnt_normal_form : dnt_normal_form_statement.
Proof.
  split.
  - intros Atom f. split.
    + apply disj_neg_D. apply dnl_ne.
    + apply dnt_sem.
  - intros Atom p q. repeat apply conj; reflexivity.
Qed.

(* ================================================================== *)
(* Statement 6: completeness                                           *)
(* ================================================================== *)

(* From the literals of a valuation, intuitionistic logic derives each
   formula or its negation, according to its truth value. *)
Section Kalmar.
Context {Atom W : Type}.
Variable ax : form Atom -> Prop.
Variable V : W -> Atom -> bool.
Variable w : W.

Definition lit (p : Atom) : form Atom :=
  if V w p then FAtom p else Neg (FAtom p).

Lemma kalmar : forall (f : form Atom) G,
  (forall p, In p (atoms f) -> nd ax G (lit p)) ->
  nd ax G (if ctruth V w f then f else Neg f).
Proof.
  induction f as [p | | g IHg h IHh | g IHg h IHh | g IHg h IHh];
    intros G H.
  - apply (H p). left; reflexivity.
  - simpl. apply nd_impI; hyp.
  - pose proof (IHg G (fun p Hp => H p (in_or_app _ _ _ (or_introl Hp)))) as Kg.
    pose proof (IHh G (fun p Hp => H p (in_or_app _ _ _ (or_intror Hp)))) as Kh.
    revert Kg Kh. simpl.
    destruct (ctruth V w g), (ctruth V w h); simpl; intros Kg Kh.
    + apply nd_andI; assumption.
    + apply nd_impI. apply nd_impE with h; [wk Kh | apply nd_andE2 with g; hyp].
    + apply nd_impI. apply nd_impE with g; [wk Kg | apply nd_andE1 with h; hyp].
    + apply nd_impI. apply nd_impE with g; [wk Kg | apply nd_andE1 with h; hyp].
  - pose proof (IHg G (fun p Hp => H p (in_or_app _ _ _ (or_introl Hp)))) as Kg.
    pose proof (IHh G (fun p Hp => H p (in_or_app _ _ _ (or_intror Hp)))) as Kh.
    revert Kg Kh. simpl.
    destruct (ctruth V w g), (ctruth V w h); simpl; intros Kg Kh.
    + apply nd_orI1; assumption.
    + apply nd_orI1; assumption.
    + apply nd_orI2; assumption.
    + apply nd_impI.
      apply nd_orE with g h; [hyp | apply nd_impE with g; [wk Kg | hyp]
                             | apply nd_impE with h; [wk Kh | hyp]].
  - pose proof (IHg G (fun p Hp => H p (in_or_app _ _ _ (or_introl Hp)))) as Kg.
    pose proof (IHh G (fun p Hp => H p (in_or_app _ _ _ (or_intror Hp)))) as Kh.
    revert Kg Kh. simpl.
    destruct (ctruth V w g), (ctruth V w h); simpl; intros Kg Kh.
    + apply nd_impI. wk Kh.
    + apply nd_impI. apply nd_impE with h; [wk Kh |].
      apply nd_impE with g; [hyp | wk Kg].
    + apply nd_impI. wk Kh.
    + apply nd_impI. apply nd_botE. apply nd_impE with g; [wk Kg | hyp].
Qed.

End Kalmar.

Section Complete.
Context {Atom : Type}.
Variable dec : forall a b : Atom, {a = b} + {a <> b}.
Variable ax : form Atom -> Prop.

Definition upd (v : Atom -> bool) (p : Atom) (b : bool) : Atom -> bool :=
  fun q => if dec p q then b else v q.

(* The literals are removed one letter at a time; this works because the
   conclusion is a negation. *)
Lemma elim_lits : forall (f : form Atom) (l : list Atom),
  (forall v : Atom -> bool,
     nd ax (map (lit (canonV Atom) v) l) (Neg f)) ->
  nd ax [] (Neg f).
Proof.
  intros f l; induction l as [|p l IH]; intros H.
  - exact (H (fun _ => true)).
  - apply IH. intros v.
    assert (K : forall b : bool,
               nd ax ((if b then FAtom p else Neg (FAtom p))
                        :: map (lit (canonV Atom) v) l) (Neg f)).
    { intros b. eapply nd_weak; [exact (H (upd v p b)) |].
      intros z Hz. destruct Hz as [<- | Hz].
      - left. unfold lit, canonV, upd.
        destruct (dec p p) as [_ | N]; [reflexivity | destruct (N eq_refl)].
      - apply in_map_iff in Hz. destruct Hz as [q [<- Hq]].
        unfold lit at 1. unfold canonV, upd.
        destruct (dec p q) as [E | N].
        + left. subst q. reflexivity.
        + right. exact (in_map (lit (canonV Atom) v) l q Hq). }
    apply nd_impI. apply nd_impE with (Neg (FAtom p)).
    + apply nd_impI. apply nd_impE with f; [wk (K false) | hyp].
    + apply nd_impI. apply nd_impE with f; [wk (K true) | hyp].
Qed.

(* Intuitionistic logic derives every negation that is a classical
   tautology (p. 17, citing Chagrov and Zakharyaschev p. 47). *)
Lemma glivenko_neg : forall f : form Atom,
  (forall v : Atom -> bool, ctruth (canonV Atom) v f = false) ->
  nd ax [] (Neg f).
Proof.
  intros f H. apply (elim_lits f (atoms f)). intros v.
  pose proof (kalmar ax (canonV Atom) v f
                (map (lit (canonV Atom) v) (atoms f))) as K.
  rewrite (H v) in K. apply K.
  intros p Hp. apply nd_hyp.
  exact (in_map (lit (canonV Atom) v) (atoms f) p Hp).
Qed.

Hypothesis Hax : forall f, NDn f -> nd ax [] f.

(* The argument of Thm 3.32, p. 17. *)
Lemma weak_complete : forall f : form Atom, valid f -> nd ax [] f.
Proof.
  intros f Hv.
  apply (proj2 (dnt_nd ax Hax f [])).
  assert (Hd : valid (dnt f)).
  { intros M s. apply (proj1 (dnt_sem Atom f M s)). apply Hv. }
  unfold dnt in Hd |- *.
  destruct (valid_bigor Atom _ Hd) as [z [Hz Hzv]].
  apply in_map_iff in Hz. destruct Hz as [x [<- Hx]].
  apply (D_intro ax _ _ x Hx).
  apply glivenko_neg. intros v.
  pose proof (valid_classical (canonV Atom) (Neg x)
                (proj1 (valid_canon Atom _) Hzv) v) as C.
  simpl in C. destruct (ctruth (canonV Atom) v x);
    [discriminate C | reflexivity].
Qed.

Lemma strong_complete : forall (G : list (form Atom)) (f : form Atom),
  ent (fun g => In g G) f -> nd ax G f.
Proof.
  intros G; induction G as [|g G IH]; intros f H.
  - apply weak_complete. intros M s. apply (H M s). intros x [].
  - apply nd_impE with g; [| hyp].
    eapply nd_weak; [apply (IH (FImp g f)) | intros z Hz; right; exact Hz].
    intros M s HG. rewrite support_imp. intros t Hts Hg. apply (H M t).
    intros x [<- | Hx]; [exact Hg |].
    apply (persistence (Vm M) x s t); auto.
Qed.

End Complete.

Theorem completeness : completeness_statement.
Proof.
  intros Atom dec.
  assert (HK : forall f : form Atom, NDn f -> nd KPn [] f).
  { intros f [H | H]; [| apply nd_ax; right; exact H].
    apply (nd_ax_mono Atom KPax KPn);
      [intros g Hg; apply nd_ax; left; exact Hg | apply NDax_KP; exact H]. }
  refine (conj _ (conj _ (conj _ _))).
  - intros ax Hax. exact (strong_complete dec ax Hax).
  - intros G f; split.
    + apply (strong_complete dec NDn). intros g Hg; apply nd_ax; exact Hg.
    + intros H M s HG. exact (nd_sound_gen NDn (NDn_valid Atom) G f H M s HG).
  - intros G f; split.
    + apply (strong_complete dec KPn HK).
    + intros H M s HG. exact (nd_sound_gen KPn (KPn_valid Atom) G f H M s HG).
  - intros G f; split.
    + intros H. apply nd_deriv_iff. apply (strong_complete dec KPn HK). exact H.
    + apply soundness.
Qed.

(* ================================================================== *)
(* Statement 7: substitution and the negative variant                  *)
(* ================================================================== *)

Lemma nd_sub : forall (Atom : Type) (ax ax' : form Atom -> Prop)
    (sg : Atom -> form Atom),
  (forall f, ax f -> nd ax' [] (sub sg f)) ->
  forall G f, nd ax G f -> nd ax' (map (sub sg) G) (sub sg f).
Proof.
  intros Atom ax ax' sg Hax G f H; induction H; simpl.
  - eapply nd_weak; [apply Hax; assumption | intros z []].
  - apply nd_hyp. apply in_map; assumption.
  - apply nd_botE; exact IHnd.
  - apply nd_andI; assumption.
  - apply nd_andE1 with (sub sg g); exact IHnd.
  - apply nd_andE2 with (sub sg f); exact IHnd.
  - apply nd_orI1; assumption.
  - apply nd_orI2; assumption.
  - apply nd_orE with (sub sg f) (sub sg g);
      [exact IHnd1 | exact IHnd2 | exact IHnd3].
  - apply nd_impI; exact IHnd.
  - apply nd_impE with (sub sg f); [exact IHnd1 | exact IHnd2].
Qed.

Lemma KPax_sub : forall (Atom : Type) (sg : Atom -> form Atom)
    (f : form Atom),
  KPax f -> nd KPax [] (sub sg f).
Proof. intros Atom sg f [a g h]. simpl. apply nd_ax. apply kp_ax. Qed.

Lemma nn_equiv : forall (Atom : Type) (f : form Atom) G,
  (nd KPn G (negvar (negvar f)) -> nd KPn G f) /\
  (nd KPn G f -> nd KPn G (negvar (negvar f))).
Proof.
  intros Atom f;
    induction f as [p | | g IHg h IHh | g IHg h IHh | g IHg h IHh];
    intros G; unfold negvar in *; simpl.
  - split; intros H.
    + apply nd_impE with (Bang (FAtom p));
        [apply nd_ax; right; apply dn_ax | exact H].
    + apply nd_impI. apply nd_impE with (FAtom p); [hyp | wk H].
  - split; intros H; exact H.
  - split; intros H; apply nd_andI.
    + apply (proj1 (IHg _)). eapply nd_andE1; exact H.
    + apply (proj1 (IHh _)). eapply nd_andE2; exact H.
    + apply (proj2 (IHg _)). eapply nd_andE1; exact H.
    + apply (proj2 (IHh _)). eapply nd_andE2; exact H.
  - split; intros H; (eapply nd_orE; [exact H | |]).
    + apply nd_orI1. apply (proj1 (IHg _)). hyp.
    + apply nd_orI2. apply (proj1 (IHh _)). hyp.
    + apply nd_orI1. apply (proj2 (IHg _)). hyp.
    + apply nd_orI2. apply (proj2 (IHh _)). hyp.
  - split; intros H; apply nd_impI.
    + apply (proj1 (IHh _)). eapply nd_impE; [wk H |].
      apply (proj2 (IHg _)). hyp.
    + apply (proj2 (IHh _)). eapply nd_impE; [wk H |].
      apply (proj1 (IHg _)). hyp.
Qed.

Lemma negvar_iff : forall (Atom : Type) (f : form Atom),
  nd KPn [] f <-> nd KPax [] (negvar f).
Proof.
  intros Atom f; split; intros H.
  - assert (A : forall g : form Atom, KPn g ->
               nd KPax [] (sub (fun p => Neg (FAtom p)) g)).
    { intros g [[a b c] | [p]]; simpl.
      - apply nd_ax. apply kp_ax.
      - apply nd_impI, nd_impI.
        apply nd_impE with (Bang (FAtom p)); [hyp |].
        apply nd_impI. apply nd_impE with (FAtom p); hyp. }
    exact (nd_sub Atom KPn KPax (fun p => Neg (FAtom p)) A [] f H).
  - apply (proj1 (nn_equiv Atom f [])).
    apply (nd_ax_mono Atom KPax KPn);
      [intros g Hg; apply nd_ax; left; exact Hg |].
    exact (nd_sub Atom KPax KPax (fun p => Neg (FAtom p))
             (KPax_sub Atom _) [] (negvar f) H).
Qed.

Lemma subst_sub : forall (p : bool) (g f : form bool),
  subst p g f = sub (fun q => if Bool.eqb p q then g else FAtom q) f.
Proof.
  intros p g f; induction f; simpl; congruence.
Qed.

Lemma KP_not_DN : ~ nd KPax [] (FImp (Bang Counter.p) Counter.p).
Proof.
  intros H. apply (proj2 Counter.no_uniform_substitution).
  rewrite subst_sub. intros M s.
  apply (nd_sound_gen KPax (KPax_valid bool) [] _
           (nd_sub bool KPax KPax _ (KPax_sub bool _) [] _ H) M s).
  intros g [].
Qed.

Theorem negative_variant : negative_variant_statement.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - intros Atom sg G f H.
    exact (nd_sub Atom KPax KPax sg (KPax_sub Atom sg) G f H).
  - exact negvar_iff.
  - intros Atom sg f H M s.
    apply (nd_sound_gen KPax (KPax_valid Atom) [] _
             (nd_sub Atom KPax KPax sg (KPax_sub Atom sg) [] f H) M s).
    intros g [].
  - exact subst_sub.
  - apply nd_ax; right; apply dn_ax.
  - intros H. apply (proj2 Counter.no_uniform_substitution). intros M s.
    apply (nd_sound_gen KPn (KPn_valid bool) [] _ H M s). intros g [].
  - exact KP_not_DN.
Qed.

(* ================================================================== *)
(* Statement 8: the translation into intuitionistic logic              *)
(* ================================================================== *)

Lemma IPL_valid : forall (Atom : Type) (f : form Atom), IPL f -> valid f.
Proof. intros Atom f []. Qed.

Lemma IPL_sound : forall (Atom : Type) (f : form Atom),
  nd IPL [] f -> valid f.
Proof.
  intros Atom f H M s.
  apply (nd_sound_gen IPL (IPL_valid Atom) [] f H M s). intros g [].
Qed.

Section Translation.
Context {Atom : Type}.
Variable dec : forall a b : Atom, {a = b} + {a <> b}.

Lemma neg_valid_false : forall f : form Atom,
  valid (Neg f) -> forall v : Atom -> bool, ctruth (canonV Atom) v f = false.
Proof.
  intros f H v.
  pose proof (valid_classical (canonV Atom) (Neg f)
                (proj1 (valid_canon Atom _) H) v) as C.
  simpl in C. destruct (ctruth (canonV Atom) v f);
    [discriminate C | reflexivity].
Qed.

Lemma disj_neg_IPL : forall f : form Atom,
  disj_neg f -> (valid f <-> nd IPL [] f).
Proof.
  intros f Hd; split; [| apply IPL_sound].
  induction Hd as [f | f g Hf IHf Hg IHg]; intros Hv.
  - apply (glivenko_neg dec IPL). apply neg_valid_false. exact Hv.
  - destruct (valid_or Atom f g Hv) as [K | K].
    + apply nd_orI1. apply IHf. exact K.
    + apply nd_orI2. apply IHg. exact K.
Qed.

Lemma dnt_IPL : forall f : form Atom, valid f <-> nd IPL [] (dnt f).
Proof.
  intros f.
  assert (E : valid f <-> valid (dnt f)).
  { split; intros H M s; [apply (proj1 (dnt_sem Atom f M s))
                         | apply (proj2 (dnt_sem Atom f M s))]; apply H. }
  rewrite E. apply disj_neg_IPL. apply disj_neg_D. apply dnl_ne.
Qed.

End Translation.

Theorem dnt_translation : dnt_translation_statement.
Proof.
  split.
  - intros Atom dec. refine (conj _ (conj _ _)).
    + intros f. split.
      * apply (glivenko_neg dec IPL).
      * intros H. apply neg_valid_false. apply IPL_sound. exact H.
    + apply (disj_neg_IPL dec).
    + apply (dnt_IPL dec).
  - refine (conj _ (conj _ _)).
    + exact (proj1 Counter.no_uniform_substitution).
    + intros H. apply KP_not_DN.
      apply (nd_ax_mono bool IPL KPax); [intros g [] | exact H].
    + apply (dnt_IPL Bool.bool_dec).
      exact (proj1 Counter.no_uniform_substitution).
Qed.

Print Assumptions support_canonical.
Print Assumptions assertions.
Print Assumptions dnt_normal_form.
Print Assumptions disjunction_property.
Print Assumptions nd_sound.
Print Assumptions completeness.
Print Assumptions negative_variant.
Print Assumptions dnt_translation.
