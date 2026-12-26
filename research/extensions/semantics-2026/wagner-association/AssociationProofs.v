(* AssociationProofs.v -- proofs of the statements of AssociationSpec.v. *)

From Coq Require Import List Bool.
Import ListNotations.
Require Import WAGNER.AssociationSpec.

(* The assertion part of statement 1; no presupposition is used. *)
Lemma asr_scope : forall (F W : Type) (C : F -> Prop) (f : F) (p q : F -> W -> Prop),
  below q p ->
  (forall a, C a -> entails (p f) (p a) -> entails (q f) (q a)) ->
  entails (only_asr C f p) (only_asr C f q).
Proof.
  intros F W C f p q Hb Hc w H a Ca Ha.
  apply Hc; [exact Ca |]. apply (H a Ca). apply Hb. exact Ha.
Qed.

Theorem scope_sde : scope_sde_statement.
Proof.
  intros F W C f p q Hb.
  assert (K : (forall a, C a -> entails (p f) (p a) -> entails (q f) (q a)) ->
   strawson (onlyH C f p) (onlyH C f q) /\ strawson (onlyE C f p) (onlyE C f q)).
  { intro Hc. split; intros w _ _ H; exact (asr_scope F W C f p q Hb Hc w H). }
  split; [exact K |]. intro Hi. apply K. intros a Ca He.
  rewrite (Hi a Ca He). intros w Hw. exact Hw.
Qed.

Theorem kale_inference : kale_inference_statement.
Proof.
  assert (B : below (ate kale) (ate vegetable)).
  { intros x w (y & Hy & Hw). exists y. split; [| exact Hw].
    unfold kale in Hy. subst y. discriminate. }
  split; [exact B |]. split; [| split].
  - intro H.
    (* John ate spinach and nothing else was eaten *)
    destruct (H (fun x y => match x, y with John, Spinach => true | _, _ => false end))
      as [(y & Hy & Hw) _].
    + split.
      * exists Spinach. split; [discriminate | reflexivity].
      * intros [|] _ (y & Hy & Hw); [intros v Hv; exact Hv | destruct y; discriminate Hw].
    + unfold kale in Hy. subst y. discriminate Hw.
  - intro C. apply (scope_sde person eatW C John (ate vegetable) (ate kale) B).
    intros [|] _ He; [reflexivity |].
    destruct (He (fun x y => match x with John => true | Mary => false end))
      as (y & Hy & Hw); [| discriminate Hw].
    exists Kale. split; [discriminate | reflexivity].
  - intro H.
    assert (K := H (fun _ _ => true)).
    assert (A : only_asr all John (ate kale) (fun _ _ => true)).
    { apply K.
      - exists Kale. split; [discriminate | reflexivity].
      - exists Kale. split; reflexivity.
      - intros a Ha _ v Hv. unfold one in Ha. subst a. exact Hv. }
    destruct (A Mary I (ex_intro _ Kale (conj eq_refl eq_refl))
                (fun x y => match x with John => true | Mary => false end))
      as (y & Hy & Hw); [| discriminate Hw].
    exists Kale. split; reflexivity.
Qed.

Theorem scope_condition_needed : scope_condition_needed_statement.
Proof.
  (* they lifted it together, and John also alone *)
  set (w := fun x : indiv => match x with J | JM => true | _ => false end).
  assert (P : only_asr all JM took_part w).
  { intros a _ Ha v Hv. destruct a; cbn in *.
    - exact (proj1 Hv).
    - exact (proj2 Hv).
    - exact Hv.
    - discriminate Ha. }
  assert (N : ~ only_asr all JM lifted w).
  { intro H.
    assert (X := H J I eq_refl (fun x => match x with JM => true | _ => false end) eq_refl).
    discriminate X. }
  assert (Pw : took_part JM w) by (split; left + right; reflexivity).
  split; [| split].
  - intros [ | | | ] v Hv; unfold lifted in Hv; cbn; auto.
  - intro H. apply N. exact (H w Pw eq_refl P).
  - intro H. apply N. exact (H w (ex_intro _ JM Pw) (ex_intro _ JM eq_refl) P).
Qed.

Lemma dp_mono : forall (E W : Type) (V : E -> W -> Prop) (N N' : E -> Prop),
  (forall x, N' x -> N x) -> entails (dp V N') (dp V N).
Proof. intros E W V N N' H w (x & Hx & Hv). exists x. auto. Qed.

Theorem restrictor_fixed_C : restrictor_fixed_C_statement.
Proof.
  assert (K : forall (F W : Type) (C : F -> Prop) (f f' : F) (p : F -> W -> Prop),
     entails (p f') (p f) -> entails (only_asr C f p) (only_asr C f' p)).
  { intros F W C f f' p He w H a Ca Ha v Hv. exact (H a Ca Ha v (He v Hv)). }
  split; [exact K |].
  intros E W V C N N' HN.
  split; intros w _ _ H; exact (K _ _ C N N' (dp V) (dp_mono E W V N N' HN) w H).
Qed.

Lemma one_asr : forall (F W : Type) (f : F) (p : F -> W -> Prop) w, only_asr (one f) f p w.
Proof. intros F W f p w a Ha _ v Hv. unfold one in Ha. subst a. exact Hv. Qed.

Lemma restrictor_exact : forall (F W : Type) (p : F -> W -> Prop) (f f' : F),
  entails (p f') (p f) ->
  (restrictor_sde onlyH p f f' <->
   forall a w, p f' w -> p a w -> entails (p f') (p a)) /\
  (restrictor_sde onlyE p f f' <-> forall a w, p a w -> entails (p f') (p a)).
Proof.
  intros F W p f f' He. split; split.
  - intros H a w Hf Ha.
    exact (H (one f) (two f' a) eq_refl (or_introl eq_refl) w (He w Hf) Hf
             (one_asr F W f p w) a (or_intror eq_refl) Ha).
  - intros H C C' _ _ w _ Hf _ a _ Ha. exact (H a w Hf Ha).
  - intros H a w Ha.
    exact (H (one f) (two f' a) eq_refl (or_introl eq_refl) w
             (ex_intro _ a Ha) (ex_intro _ a Ha)
             (one_asr F W f p w) a (or_intror eq_refl) Ha).
  - intros H C C' _ _ w _ _ _ a _ Ha. exact (H a w Ha).
Qed.

Theorem restrictor_not_sde : restrictor_not_sde_statement.
Proof.
  split; [exact restrictor_exact | split].
  - (* both students ate kale, the professor did not *)
    set (w := fun x : eater => match x with Prof => false | _ => true end).
    exists w.
    assert (Pw : dp ate_kale students w) by (exists Ling; split; [discriminate | reflexivity]).
    assert (A : only_asr (two students professors) students (dp ate_kale) w).
    { intros a [Ha | Ha] Hw; subst a; [intros v Hv; exact Hv |].
      destruct Hw as (x & Hx & Hw). unfold professors in Hx. subst x. discriminate Hw. }
    split; [exact (conj Pw A) |]. split; [split; [eexists; exact Pw | exact A] |].
    split; [exists Ling; split; reflexivity |].
    intro H.
    destruct (H phil_students (or_intror eq_refl) (ex_intro _ Phil (conj eq_refl eq_refl))
                (fun x => match x with Ling => true | _ => false end)
                (ex_intro _ Ling (conj eq_refl eq_refl))) as (x & Hx & Hw).
    unfold phil_students in Hx. subst x. discriminate Hw.
  - (* everybody from Twin Earth met Particle Man, nobody from Earth *)
    set (w := fun x : planet * sex => match fst x with TwinEarth => true | Earth => false end).
    exists w.
    assert (Pw : dp met_pm (inh all TwinEarth) w).
    { exists (TwinEarth, Female). repeat split. }
    assert (A : only_asr (two (inh all TwinEarth) (inh all Earth))
                         (inh all TwinEarth) (dp met_pm) w).
    { intros a [Ha | Ha] Hw; subst a; [intros v Hv; exact Hv |].
      destruct Hw as ([pl s] & [Hx _] & Hw). cbn in Hx. subst pl. discriminate Hw. }
    split; [exact (conj Pw A) |]. split; [split; [eexists; exact Pw | exact A] |].
    split; [exists (TwinEarth, Female); repeat split |].
    intro H.
    destruct (H (inh male TwinEarth) (or_intror eq_refl)
                (ex_intro _ (TwinEarth, Male) (conj (conj eq_refl eq_refl) eq_refl))
                (fun x => match snd x with Female => true | Male => false end)
                (ex_intro _ (TwinEarth, Female) (conj (conj eq_refl eq_refl) eq_refl)))
      as ([pl s] & [_ Hx] & Hw).
    cbn in Hx. unfold male in Hx. subst s. discriminate Hw.
Qed.

(* What the Atlas monad computes for the alternatives of G n [f]F. *)
Lemma focus_C_spec : forall (N F R : Type) (Alt : F -> F -> Prop) (G : N -> F -> R) n f r,
  focus_C Alt G n f r <-> exists x, Alt f x /\ r = G n x.
Proof.
  intros N F R Alt G n f r. unfold focus_C.
  rewrite (proj2 (FA.focus_application F R (FA.feta (G n)) (FA.Fmark Alt f)) r).
  unfold FA.feta, FA.Fmark. cbn [fst snd]. split.
  - intros (g & x & Hg & Hx & Hr). subst g. exists x. auto.
  - intros (x & Hx & Hr). exists (G n), x. auto.
Qed.

Lemma moved_asr : forall (N F R W : Type) (Alt : F -> F -> Prop) (G : N -> F -> R)
    (p : R -> W -> Prop) n f w,
  only_asr (focus_C Alt G n f) (G n f) p w <->
  only_asr (Alt f) f (fun x => p (G n x)) w.
Proof.
  intros. split.
  - intros H x Hx Hw. apply (H (G n x)); [| exact Hw].
    apply focus_C_spec. exists x. auto.
  - intros H r Hr Hw. apply focus_C_spec in Hr. destruct Hr as (x & Hx & Hr).
    subst r. exact (H x Hx Hw).
Qed.

Lemma in_situ_sde : forall (N F R W : Type) (Alt : F -> F -> Prop) (G : N -> F -> R)
          (p : R -> W -> Prop) (n n' : N) (f : F),
     (forall x, entails (p (G n' x)) (p (G n x))) ->
     (forall x, Alt f x -> entails (p (G n f)) (p (G n x)) ->
                entails (p (G n' f)) (p (G n' x))) ->
     strawson (in_situ onlyH Alt G p n f) (in_situ onlyH Alt G p n' f).
Proof.
  intros N F R W Alt G p n n' f Hb Hc.
  exact (proj1 (proj1 (scope_sde F W (Alt f) f (fun x => p (G n x))
                         (fun x => p (G n' x)) Hb) Hc)).
Qed.

Theorem in_situ_vs_movement : in_situ_vs_movement_statement.
Proof.
  split; [| split; [| split; [exact in_situ_sde | split; split]]].
  - intros N F R W Alt G p n f. split; [| split].
    + intro w. split; [reflexivity | apply moved_asr].
    + intro w. apply moved_asr.
    + intros w (x & Hx). exists (G n x). exact Hx.
  - intro H.
    destruct (H (fun _ _ => false) (ex_intro _ (fun _ => True) I)) as (n & y & _ & Hw).
    discriminate Hw.
  - intro Alt. apply in_situ_sde.
    + intro x. apply dp_mono. intros [pl s] [H _]. split; [exact H | exact I].
    + intros [|] _ He; [intros v Hv; exact Hv |].
      destruct (He (fun x => match fst x with TwinEarth => true | Earth => false end)
                  (ex_intro _ (TwinEarth, Female) (conj (conj eq_refl I) eq_refl)))
        as ([pl s] & [Hx _] & Hw).
      cbn in Hx. subst pl. discriminate Hw.
  - intro H.
    assert (He : entails (dp met_pm (inh female TwinEarth)) (dp met_pm (inh all TwinEarth))).
    { apply dp_mono. intros [pl s] [Hx _]. split; [exact Hx | exact I]. }
    destruct (proj1 (proj1 (restrictor_exact _ _ _ _ _ He)) H
                (inh male TwinEarth) (fun _ => true)
                (ex_intro _ (TwinEarth, Female) (conj (conj eq_refl eq_refl) eq_refl))
                (ex_intro _ (TwinEarth, Male) (conj (conj eq_refl eq_refl) eq_refl))
                (fun x => match snd x with Female => true | Male => false end)
                (ex_intro _ (TwinEarth, Female) (conj (conj eq_refl eq_refl) eq_refl)))
      as ([pl s] & [_ Hx] & Hw).
    cbn in Hx. unfold male in Hx. subst s. discriminate Hw.
  - intro Alt. apply in_situ_sde.
    + intros v w (y & Hy & Hw). exists y. split; [| exact Hw].
      unfold kale in Hy. subst y. discriminate.
    + intros [|] _ He; [intros v Hv; exact Hv |].
      destruct (He (fun v _ => match v with Cut => true | Wash => false end))
        as (y & _ & Hw); [| discriminate Hw].
      exists Kale. split; [discriminate | reflexivity].
  - intro H.
    assert (He : entails (john_x (vp kale Cut)) (john_x (vp vegetable Cut))).
    { intros w (y & Hy & Hw). exists y. split; [| exact Hw].
      unfold kale in Hy. subst y. discriminate. }
    (* the alternative VP: "cut spinach" *)
    destruct (proj1 (proj1 (restrictor_exact _ _ _ _ _ He)) H
                (vp (fun y => y = Spinach) Cut) (fun _ _ => true)
                (ex_intro _ Kale (conj eq_refl eq_refl))
                (ex_intro _ Spinach (conj eq_refl eq_refl))
                (fun _ y => match y with Kale => true | _ => false end)
                (ex_intro _ Kale (conj eq_refl eq_refl))) as (y & Hy & Hw).
    subst y. discriminate Hw.
Qed.

Theorem focus_bridge : focus_bridge_statement.
Proof.
  assert (K : forall (E W : Type) (Alt : E -> E -> Prop) (V : E -> FA.Pr E W) (f s : E),
     (forall w, FA.only (focused_vp Alt V f) s w ->
                true_at (onlyH (Alt f) f (fun y => V y s)) w) /\
     ((forall y, Alt f y -> entails (V f s) (V y s) -> FA.peq (V y) (V f)) ->
      forall w, true_at (onlyH (Alt f) f (fun y => V y s)) w ->
                FA.only (focused_vp Alt V f) s w)).
  { intros E W Alt V f s.
    unfold focused_vp, FA.only, FA.flower, FA.fbind, FA.Fmark, FA.feta. cbn [fst snd].
    split.
    - intros w [H1 H2]. split; [exact H1 |]. intros y Hy Hw v Hv.
      apply (H2 (V y) (ex_intro _ y (conj Hy eq_refl)) Hw). exact Hv.
    - intros Hi w [H1 H2]. split; [exact H1 |]. intros Q (y & Hy & HQ) HQw. subst Q.
      apply Hi; [exact Hy |]. exact (H2 y Hy HQw). }
  split; [exact K |]. split.
  - exists (fun s x => match x with Sue => false | _ => true end). split.
    + split; [split; reflexivity |]. intros [ | | | ] _ Hw v Hv; cbn in *.
      * exact (proj1 Hv).
      * exact (proj2 Hv).
      * exact Hv.
      * discriminate Hw.
    + intros [_ H].
      assert (P := H (met J) (ex_intro _ J (conj I eq_refl)) eq_refl).
      destruct (proj1 (P Sue (fun s x => match x with J => true | _ => false end)) eq_refl)
        as [_ X]. discriminate X.
  - cbv zeta.
    assert (Hi : forall y, FA.IntroModel.Alt FA.IntroModel.sue y ->
        entails (FA.IntroModel.intro FA.IntroModel.bill FA.IntroModel.sue FA.IntroModel.john)
                (FA.IntroModel.intro FA.IntroModel.bill y FA.IntroModel.john) ->
        FA.peq (FA.IntroModel.intro FA.IntroModel.bill y)
               (FA.IntroModel.intro FA.IntroModel.bill FA.IntroModel.sue)).
    { intros y _ He. destruct (He FA.IntroModel.w1 (conj eq_refl eq_refl)) as [_ X].
      destruct y; try discriminate X. intros x v. apply iff_refl. }
    split; [exact Hi | split].
    + apply (proj2 (K _ _ _ _ _ _) Hi). split; [split; reflexivity |].
      intros y _ [_ X]. destruct y; try discriminate X. intros v Hv. exact Hv.
    + intro H. apply (proj1 (K _ _ _ _ _ _)) in H. destruct H as [_ H].
      destruct (H FA.IntroModel.mary I (conj eq_refl eq_refl) FA.IntroModel.w1
                  (conj eq_refl eq_refl)) as [_ X].
      discriminate X.
Qed.

Theorem gq_bridge : gq_bridge_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros U E A (x0 & Hx0 & Ha0) X. split; [| reflexivity].
    unfold GQ.only. rewrite GQ.every_spec. split.
    + intros H x Hx HX. destruct (A x) eqn:e; [reflexivity |]. exfalso.
      assert (K : someP E (GQ.compl A) A).
      { apply (H (GQ.compl A) (or_intror eq_refl)).
        - apply GQ.some_spec. exists x. unfold GQ.compl. rewrite e. auto.
        - apply GQ.some_spec. exists x0. auto. }
      apply GQ.some_spec in K. destruct K as (y & _ & Hc & Hy).
      unfold GQ.compl in Hc. rewrite Hy in Hc. discriminate Hc.
    + intros H a [Ha | Ha] Hw; subst a; [intros v Hv; exact Hv |].
      apply GQ.some_spec in Hw. destruct Hw as (y & Hy & Hc & HX).
      unfold GQ.compl in Hc. rewrite (H y Hy HX) in Hc. discriminate Hc.
  - intros U E. split.
    + intros A X Y HYX H. exact (GQ.every_anti_persistent E Y X A HYX H).
    + intros A B X HAB H. exact (GQ.every_mon_up E X A B HAB H).
  - exists (GQ.mk [0]), GQ.man, (GQ.mk [0; 1]).
    split; [apply GQ.every_spec; reflexivity | repeat split].
  - intro H.
    assert (S : GQ.sub GQ.E5 GQ.empty GQ.man) by (apply GQ.every_spec; reflexivity).
    assert (K := H GQ.man GQ.man GQ.empty S eq_refl). discriminate K.
  - split; [| reflexivity]. intros a _ _ v Hv.
    apply GQ.some_spec in Hv. destruct Hv as (y & _ & Hc & _). discriminate Hc.
Qed.

Print Assumptions scope_sde.
Print Assumptions kale_inference.
Print Assumptions scope_condition_needed.
Print Assumptions restrictor_fixed_C.
Print Assumptions restrictor_not_sde.
Print Assumptions in_situ_vs_movement.
Print Assumptions focus_bridge.
Print Assumptions gq_bridge.
