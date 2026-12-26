(* DmgProofs.v -- proofs of the seven statements of DmgSpec.v.
   The eighth statement, the bridge to the Atlas DPL core, is stated and
   proved in DmgBridge.v. *)

From Coq Require Import List Arith.
Import ListNotations.
From MontagueProof Require Import ILSyntax.
Require montague.PTQ.
From DMG Require Import DmgSpec.

(* ------------------------------------------------------------------ *)
(* The smallest frame: one discourse marker; a state is its value.     *)
(* ------------------------------------------------------------------ *)

Definition F1 (D : Type) : frame D unit.
Proof.
  refine {| St := D; sval := fun _ s => s; supd := fun _ _ x => x;
            dm_dec := fun d d' => left _ |}.
  - destruct d, d'; reflexivity.
  - intros s s' H; exact (H tt).
  - reflexivity.
  - intros s d d' x H; destruct d, d'; exfalso; apply H; reflexivity.
Defined.

Ltac ops :=
  unfold static, mono, imps, ors, Ads, impd, either, nots, notd, ord,
         dseq, Ed, Add, upa, dn, deq in *.

Ltac frag :=
  unfold s_a, s_every, s_no, s_he, s_john, s_every_who, s_donkey,
         s_every_tv_a, fa, relcl, det_a, det_every, det_no, he, john,
         cn, iv, tv in *;
  ops; cbv beta in *.

(* ------------------------------------------------------------------ *)
(* Statement 1.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma supd_unique : forall (D DM : Type) (F : frame D DM) (s s' : St F)
                           (d : DM) (x : D),
  sval F d s' = x ->
  (forall d', d' <> d -> sval F d' s' = sval F d' s) ->
  s' = supd F s d x.
Proof.
  intros D DM F s s' d x Hx Ho. apply (distinct F). intro d0.
  destruct (dm_dec F d0 d) as [e | n].
  - subst d0. rewrite supd_same. exact Hx.
  - rewrite (supd_other F s d d0 x n). apply Ho. exact n.
Qed.

Lemma supd_id : forall (D DM : Type) (F : frame D DM) (s : St F) (d : DM),
  supd F s d (sval F d s) = s.
Proof.
  intros. symmetry. apply supd_unique; [reflexivity | intros; reflexivity].
Qed.

Section FO.
Context {D DM Pr C : Type} (F : frame D DM)
        (IP : Pr -> list D -> Prop) (IC : C -> D).

Lemma tice_indep : forall (t : tm DM C) g s s',
  tice t -> tden F IC g s t = tden F IC g s' t.
Proof. intros t g s s' H; destruct t; simpl in *; [reflexivity | contradiction | reflexivity]. Qed.

Lemma ice_indep : forall (phi : fm DM Pr C),
  ice phi -> forall g pi s s', fden F IP IC phi g pi s <-> fden F IP IC phi g pi s'.
Proof.
  induction phi; simpl; intros Hi g pi s s'.
  - assert (E : map (tden F IC g s) ts = map (tden F IC g s') ts).
    { apply map_ext_in. intros t Ht. apply tice_indep. apply Hi. exact Ht. }
    rewrite E. reflexivity.
  - destruct Hi as [H1 H2].
    rewrite (tice_indep t g s s' H1), (tice_indep u g s s' H2). reflexivity.
  - rewrite (IHphi Hi g pi s s'). reflexivity.
  - destruct Hi as [H1 H2].
    rewrite (IHphi1 H1 g pi s s'), (IHphi2 H2 g pi s s'). reflexivity.
  - destruct Hi as [H1 H2].
    rewrite (IHphi1 H1 g pi s s'), (IHphi2 H2 g pi s s'). reflexivity.
  - destruct Hi as [H1 H2].
    rewrite (IHphi1 H1 g pi s s'), (IHphi2 H2 g pi s s'). reflexivity.
  - split; intros [a Ha]; exists a; apply (IHphi Hi (gupd g x a) pi s s'); exact Ha.
  - split; intros Ha a; apply (IHphi Hi (gupd g x a) pi s s'); apply Ha.
  - contradiction.
  - contradiction.
Qed.

Lemma tsub_den : forall (alpha : tm DM C) (d : DM) (t : tm DM C) g s,
  tden F IC g s (tsub F alpha d t) =
  tden F IC g (supd F s d (tden F IC g s alpha)) t.
Proof.
  intros alpha d t g s. destruct t as [x | d0 | c]; simpl.
  - reflexivity.
  - destruct (dm_dec F d0 d) as [e | n].
    + subst d0. rewrite supd_same. reflexivity.
    + simpl. rewrite (supd_other F s d d0 _ n). reflexivity.
  - reflexivity.
Qed.

Lemma tden_gupd : forall (alpha : tm DM C) g s x a,
  alpha <> tvar x -> tden F IC (gupd g x a) s alpha = tden F IC g s alpha.
Proof.
  intros alpha g s x a H. destruct alpha as [y | d0 | c]; simpl; try reflexivity.
  unfold gupd. destruct (Nat.eq_dec y x) as [e | n]; [subst; congruence | reflexivity].
Qed.

Lemma push_den : forall (alpha : tm DM C) (d : DM) (phi : fm DM Pr C),
  (forall x, alpha = tvar x -> ~ In x (bv phi)) ->
  forall g pi s,
    fden F IP IC (push F alpha d phi) g pi s <->
    fden F IP IC phi g pi (supd F s d (tden F IC g s alpha)).
Proof.
  intros alpha d. induction phi; simpl; intros Hc g pi s.
  - rewrite map_map.
    assert (E : map (fun t => tden F IC g s (tsub F alpha d t)) ts =
                map (tden F IC g (supd F s d (tden F IC g s alpha))) ts).
    { apply map_ext. intro t. apply tsub_den. }
    rewrite E. reflexivity.
  - rewrite !tsub_den. reflexivity.
  - rewrite (IHphi Hc g pi s). reflexivity.
  - rewrite (IHphi1 (fun x e H => Hc x e (in_or_app _ _ _ (or_introl H))) g pi s),
            (IHphi2 (fun x e H => Hc x e (in_or_app _ _ _ (or_intror H))) g pi s).
    reflexivity.
  - rewrite (IHphi1 (fun x e H => Hc x e (in_or_app _ _ _ (or_introl H))) g pi s),
            (IHphi2 (fun x e H => Hc x e (in_or_app _ _ _ (or_intror H))) g pi s).
    reflexivity.
  - rewrite (IHphi1 (fun x e H => Hc x e (in_or_app _ _ _ (or_introl H))) g pi s),
            (IHphi2 (fun x e H => Hc x e (in_or_app _ _ _ (or_intror H))) g pi s).
    reflexivity.
  - assert (Hn : alpha <> tvar x) by (intro e; apply (Hc x e); left; reflexivity).
    assert (Hc' : forall y, alpha = tvar y -> ~ In y (bv phi))
      by (intros y e H; apply (Hc y e); right; exact H).
    split; intros [a Ha]; exists a.
    + apply (IHphi Hc') in Ha. rewrite (tden_gupd alpha g s x a Hn) in Ha. exact Ha.
    + apply (IHphi Hc'). rewrite (tden_gupd alpha g s x a Hn). exact Ha.
  - assert (Hn : alpha <> tvar x) by (intro e; apply (Hc x e); left; reflexivity).
    assert (Hc' : forall y, alpha = tvar y -> ~ In y (bv phi))
      by (intros y e H; apply (Hc y e); right; exact H).
    split; intros Ha a.
    + specialize (Ha a). apply (IHphi Hc') in Ha.
      rewrite (tden_gupd alpha g s x a Hn) in Ha. exact Ha.
    + apply (IHphi Hc'). rewrite (tden_gupd alpha g s x a Hn). apply Ha.
  - reflexivity.
  - reflexivity.
Qed.

Lemma bv_push : forall (alpha : tm DM C) (d : DM) (phi : fm DM Pr C),
  bv (push F alpha d phi) = bv phi.
Proof. intros alpha d; induction phi; simpl; congruence. Qed.

Lemma bv_resolve : forall phi : fm DM Pr C, bv (resolve F phi) = bv phi.
Proof. induction phi; simpl; rewrite ?bv_push; congruence. Qed.

Lemma resolve_den : forall phi : fm DM Pr C,
  ok phi ->
  forall g pi s, fden F IP IC (resolve F phi) g pi s <-> fden F IP IC phi g pi s.
Proof.
  induction phi; simpl; intros Ho g pi s; try reflexivity.
  - rewrite (IHphi Ho g pi s). reflexivity.
  - destruct Ho as [H1 H2]. rewrite (IHphi1 H1 g pi s), (IHphi2 H2 g pi s). reflexivity.
  - destruct Ho as [H1 H2]. rewrite (IHphi1 H1 g pi s), (IHphi2 H2 g pi s). reflexivity.
  - destruct Ho as [H1 H2]. rewrite (IHphi1 H1 g pi s), (IHphi2 H2 g pi s). reflexivity.
  - split; intros [a Ha]; exists a; apply (IHphi Ho (gupd g x a) pi s); exact Ha.
  - split; intros Ha a; apply (IHphi Ho (gupd g x a) pi s); apply Ha.
  - destruct Ho as [Hc Ho].
    rewrite push_den.
    + apply IHphi. exact Ho.
    + intros x e. rewrite bv_resolve. apply Hc. exact e.
Qed.

Lemma stranded_push : forall (alpha : tm DM C) (d : DM) (phi : fm DM Pr C),
  stranded phi -> stranded (push F alpha d phi).
Proof.
  intros alpha d; induction phi; simpl; intros H; try exact I; try tauto.
Qed.

Lemma stranded_resolve : forall phi : fm DM Pr C, stranded (resolve F phi).
Proof.
  induction phi; simpl; try exact I; try tauto.
  apply stranded_push. exact IHphi.
Qed.

End FO.

Theorem switcher_laws : switcher_laws_statement.
Proof.
  unfold switcher_laws_statement.
  split; [exact supd_unique |].
  split.
  { intros D DM Pr C F IP IC phi H alpha d g pi s. simpl.
    apply (ice_indep F IP IC phi H). }
  split.
  { intros D DM Pr C F IP IC phi H. split.
    - apply stranded_resolve.
    - apply (resolve_den F IP IC phi H). }
  split.
  { intros D DM Pr C F man walk d. simpl.
    destruct (dm_dec F d d) as [e | n]; [reflexivity | congruence]. }
  split.
  { intros D DM Pr C F farmer donkey own beat d1 d2 Hne. simpl.
    destruct (dm_dec F d1 d2) as [e | n]; [congruence |].
    destruct (dm_dec F d2 d2) as [e | n2]; [| congruence].
    simpl.
    destruct (dm_dec F d1 d1) as [e1 | n1]; [| congruence].
    destruct (dm_dec F d2 d1) as [e2 | n3]; [congruence |].
    reflexivity. }
  split.
  { intros D DM Pr C F IP IC alpha d g s. simpl. split.
    - intro H.
      assert (K := H (fun _ t => sval F d t = tden F IC g s alpha)).
      simpl in K. symmetry. apply K. apply supd_same.
    - intros H pi. rewrite H. rewrite supd_id. reflexivity. }
  split.
  { exists bool, unit, (F1 bool), true, tt, false. simpl. discriminate. }
  exists bool, unit, (F1 bool), (fun _ _ => True), (fun _ => true),
    (fnot (feq (tvar 0) (tdm tt))), tt, (fun _ => true), (fun _ _ => True), true.
  simpl. intros [H _].
  destruct H as [a Ha].
  - exists false. unfold gupd. simpl. discriminate.
  - apply Ha. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 2.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem arrows : arrows_statement.
Proof.
  unfold arrows_statement.
  split; [intros D DM F phi s; ops; tauto |].
  split.
  { intros D DM F phi d x. cbv zeta. split.
    - intro s. ops. tauto.
    - intros s p. ops. tauto. }
  split.
  { exists bool, unit, (F1 bool), (fun _ => True), tt, true.
    intro H. ops. simpl in H.
    destruct (H false (fun t => t = true)) as [_ H2].
    destruct (H2 (conj I eq_refl)) as [_ E]. discriminate E. }
  split.
  { intros D DM F phi psi. split; intros s p; ops; tauto. }
  split.
  { intros D DM F [s0]. split; split.
    - intros Hf A nnA.
      specialize (Hf (fun _ => True) (fun _ => A) s0 (fun _ => True)).
      ops. tauto.
    - intros dne phi psi s p. ops. pose proof (dne (psi s)). tauto.
    - intros Hf A nnA.
      specialize (Hf (fun _ => A) (fun _ => False) s0 (fun _ => True)).
      ops. tauto.
    - intros dne phi psi s p. ops. pose proof (dne (phi s \/ psi s)). tauto. }
  intros D DM F Phi H. split.
  - intros s p. ops. pose proof (H s). tauto.
  - intro s. ops. pose proof (H s). tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 3.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma fact8 : forall (D DM : Type) (F : frame D DM) (Phi Psi : dprop F) (d : DM),
  deq F (imps F (Ed F d Phi) Psi) (Ads F d (imps F Phi Psi)).
Proof.
  intros D DM F Phi Psi d s p. ops. split; intros [H Hp]; split; try exact Hp.
  - intros [x [Hx _]]. apply Hx. split; [| exact I].
    intro HPhi. apply H. exists x. exact HPhi.
  - intros [x HPhi]. apply H. exists x. split; [| exact I].
    intros [Hn _]. exact (Hn HPhi).
Qed.

Theorem binding : binding_statement.
Proof.
  unfold binding_statement. split; [| split].
  - intros D DM F Phi Psi Ups d.
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split; [apply fact8 |].
    intro s. ops. tauto.
  - intros dne D DM F Phi d s. ops. intros [H _]. apply dne. tauto.
  - exists bool, unit, (F1 bool), tt, (fun _ => True), (fun x => x = true).
    cbv zeta. split; [| split].
    + intro H. ops. simpl in H.
      destruct (H false (fun _ => True)) as [H1 _].
      destruct H1 as [E _]; [exists true; tauto | discriminate E].
    + intro H. ops. simpl in H.
      destruct (H false (fun _ => True)) as [_ H2].
      destruct H2 as [_ [E _]]; [split; [exists true; tauto | exact I] | discriminate E].
    + intro H. ops. simpl in H.
      destruct (H true (fun t => t = false)) as [H1 _].
      destruct H1 as [_ E]; [| discriminate E].
      exists false. split; [| reflexivity]. intros [E _]. discriminate E.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 4.                                                        *)
(* ------------------------------------------------------------------ *)

Section DIL1.
Context {D DM : Type} (F : frame D DM).

Lemma static_nots : forall Phi : dprop F, static F (nots F Phi).
Proof. intros Phi s p. ops. tauto. Qed.

Lemma upa_gen : forall (phi : St F -> Prop) s (p : St F -> Prop),
  upa F phi s p <-> exists s', upa F phi s (fun t => t = s') /\ p s'.
Proof.
  intros phi s p. unfold upa. split.
  - intros [a b]. exists s. tauto.
  - intros [s' [[a e] b]]. subst s'. tauto.
Qed.

Lemma fact11 : forall (Phi : dil1 F) s (p : St F -> Prop),
  den1 Phi s p <-> exists s', den1 Phi s (fun t => t = s') /\ p s'.
Proof.
  induction Phi; intros s p.
  - simpl. apply upa_gen.
  - simpl. unfold nots. apply upa_gen.
  - simpl. unfold Ed. split.
    + intros [x Hx]. apply IHPhi in Hx. destruct Hx as [s' [H1 H2]].
      exists s'. split; [exists x; exact H1 | exact H2].
    + intros [s' [[x H1] H2]]. exists x. apply IHPhi. exists s'. tauto.
  - simpl. unfold Ads, nots. apply upa_gen.
  - simpl. unfold dseq. split.
    + intro H. apply IHPhi1 in H. destruct H as [t [H1 H2]].
      apply IHPhi2 in H2. destruct H2 as [s' [H2 H3]].
      exists s'. split; [| exact H3]. apply IHPhi1. exists t. tauto.
    + intros [s' [H H3]]. apply IHPhi1 in H. destruct H as [t [H1 H2]].
      apply IHPhi1. exists t. split; [exact H1 |]. apply IHPhi2. exists s'. tauto.
  - simpl. unfold imps, nots. apply upa_gen.
  - simpl. unfold ors, nots. apply upa_gen.
Qed.

Lemma fact10 : forall Phi : dil1 F, mono F (den1 Phi).
Proof.
  intros Phi s p q Hpq H. apply fact11 in H. destruct H as [s' [H1 H2]].
  apply fact11. exists s'. split; [exact H1 | apply Hpq; exact H2].
Qed.

End DIL1.

Theorem static_ops : static_ops_statement.
Proof.
  unfold static_ops_statement. split.
  - intros D DM F. split; [| split; [| split; [| split]]].
    + intros Phi Psi d. unfold imps, ors, Ads.
      split; [| split; [| split]]; apply static_nots.
    + intros Phi Psi H s p. unfold dseq.
      exact (H s (fun s' => Psi s' p)).
    + intro Phi. split; [apply fact10 | split].
      * apply fact11.
      * intros s H. apply fact11 in H. destruct H as [s' [_ []]].
    + intros Phi Psi s H. unfold dn, dseq in *.
      apply (fact10 F Phi s (fun s' => Psi s' (fun _ => True)) (fun _ => True));
        [intros; exact I | exact H].
    + intros Phi Psi. split.
      * intros H s p Hp. unfold dseq, upa, dn. apply fact11 in Hp.
        destruct Hp as [s' [H1 H2]]. apply fact11. exists s'. split; [exact H1 |].
        split; [| exact H2]. destruct (H s s' H1) as [q Hq].
        apply (fact10 F Psi s' q (fun _ => True)); [intros; exact I | exact Hq].
      * intros H s s' Hg. specialize (H s (fun t => t = s') Hg).
        unfold dseq, upa, dn in H. apply fact11 in H.
        destruct H as [t [_ [Ht e]]]. subst t. exists (fun _ => True). exact Ht.
  - exists bool, unit, (F1 bool), tt, (fun _ => True). split.
    + intro H. ops. simpl in H.
      destruct (H false (fun t => t = true)) as [H1 _].
      destruct H1 as [_ E]; [exists true; tauto | discriminate E].
    + intro H. ops. simpl in H.
      destruct (H false (fun t => t = true)) as [H1 _].
      destruct H1 as [_ E]; [exists true; tauto | discriminate E].
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 5.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma ex_a {D DM : Type} (F : frame D DM) (man walk : D -> Prop) (d1 : DM) :
  deq F (s_a F man walk d1)
    (fun s p => exists x, man x /\ walk x /\ p (supd F s d1 x)).
Proof.
  intros s p. frag. split; intros [x H]; exists x; rewrite ?supd_same in *; tauto.
Qed.

Lemma ex_a_dn {D DM : Type} (F : frame D DM) (man walk : D -> Prop) (d1 : DM) :
  forall s, dn F (s_a F man walk d1) s <-> exists x, man x /\ walk x.
Proof.
  intro s. unfold dn. rewrite (ex_a F man walk d1 s (fun _ => True)).
  split; intros [x H]; exists x; tauto.
Qed.

Lemma ex_seq {D DM : Type} (F : frame D DM) (man walk talk : D -> Prop) (d1 : DM) :
  deq F (dseq F (s_a F man walk d1) (s_he F talk d1))
    (fun s q => exists x, man x /\ walk x /\ talk x /\ q (supd F s d1 x)).
Proof.
  intros s p. frag. split; intros [x H]; exists x; rewrite ?supd_same in *; tauto.
Qed.

Lemma ex_if {D DM : Type} (F : frame D DM) (man walk talk : D -> Prop) (d1 : DM) :
  deq F (imps F (s_a F man walk d1) (s_he F talk d1))
    (fun s p => ~ (exists x, man x /\ walk x /\ ~ talk x) /\ p s).
Proof.
  intros s p. frag. split; intros [H Hp]; (split; [| exact Hp]);
    intros [x Hx]; apply H; exists x; rewrite ?supd_same in *; tauto.
Qed.

Lemma ex_if_all {D DM : Type} (F : frame D DM) (man walk talk : D -> Prop) (d1 : DM) :
  (forall x, ~ ~ talk x -> talk x) ->
  deq F (imps F (s_a F man walk d1) (s_he F talk d1))
    (fun s p => (forall x, man x /\ walk x -> talk x) /\ p s).
Proof.
  intros stab s p. rewrite (ex_if F man walk talk d1 s p).
  split; intros [H Hp]; (split; [| exact Hp]).
  - intros x Hx. apply stab. intro n. apply H. exists x. tauto.
  - intros [x [Hm [Hw Hn]]]. apply Hn. apply H. tauto.
Qed.

Lemma ex_37 {D DM : Type} (F : frame D DM) (man walk talk wave : D -> Prop) (d1 : DM) :
  deq F (dseq F (imps F (s_a F man walk d1) (s_he F talk d1)) (s_he F wave d1))
    (fun s p => ~ (exists x, man x /\ walk x /\ ~ talk x) /\
                wave (sval F d1 s) /\ p s).
Proof.
  intros s p. unfold dseq at 1.
  rewrite (ex_if F man walk talk d1 s (fun s' => s_he F wave d1 s' p)). frag. tauto.
Qed.

Lemma ex_every_who {D DM : Type} (F : frame D DM) (man walk talk : D -> Prop) (d1 : DM) :
  deq F (s_every_who F man walk talk d1)
        (imps F (s_a F man walk d1) (s_he F talk d1)).
Proof.
  intros s p. rewrite (ex_if F man walk talk d1 s p). frag.
  split; intros [H Hp]; (split; [| exact Hp]).
  - intros [x Hx]. apply H. exists x. rewrite ?supd_same. tauto.
  - intros [x [Hx _]]. rewrite ?supd_same in Hx. apply Hx. split; [| exact I].
    intro K. apply H. exists x. tauto.
Qed.

Lemma ex_donkey {D DM : Type} (F : frame D DM) (farmer donkey : D -> Prop)
      (own beat : D -> D -> Prop) (d1 d2 : DM) :
  d1 <> d2 ->
  deq F (s_donkey F farmer donkey own beat d1 d2)
    (fun s p => ~ (exists x y, farmer x /\ donkey y /\ own y x /\ ~ beat y x) /\ p s).
Proof.
  intros Hne s p. frag.
  split; intros [H Hp]; (split; [| exact Hp]).
  - intros [x [y Hxy]]. apply H. exists x. split; [| exact I].
    intros [K _]. apply K. rewrite ?supd_same. split; [tauto |].
    exists y. rewrite ?supd_same. rewrite (supd_other F _ d2 d1 y Hne).
    rewrite ?supd_same. tauto.
  - intros [x [Hx _]]. apply Hx. split; [| exact I].
    rewrite ?supd_same. intros [Hf [y Hy]].
    rewrite ?supd_same in Hy. rewrite (supd_other F _ d2 d1 y Hne) in Hy.
    rewrite ?supd_same in Hy.
    apply H. exists x, y. tauto.
Qed.

Lemma ex_donkey_all {D DM : Type} (F : frame D DM) (farmer donkey : D -> Prop)
      (own beat : D -> D -> Prop) (d1 d2 : DM) :
  d1 <> d2 ->
  (forall x y, ~ ~ beat y x -> beat y x) ->
  deq F (s_donkey F farmer donkey own beat d1 d2)
    (fun s p => (forall x y, farmer x /\ donkey y /\ own y x -> beat y x) /\ p s).
Proof.
  intros Hne stab s p. rewrite (ex_donkey F farmer donkey own beat d1 d2 Hne s p).
  split; intros [H Hp]; (split; [| exact Hp]).
  - intros x y Hxy. apply stab. intro n. apply H. exists x, y. tauto.
  - intros [x [y [Hf [Hd [Ho Hn]]]]]. apply Hn. apply H. tauto.
Qed.

Theorem examples : examples_statement.
Proof.
  unfold examples_statement. split.
  - intros D DM F man walk talk wave farmer donkey own beat d1 d2. cbv zeta.
    split; [apply ex_a |].
    split; [apply ex_a_dn |].
    split; [apply ex_seq |].
    split; [apply ex_if |].
    split; [apply ex_if_all |].
    split; [apply ex_37 |].
    split; [apply ex_every_who |].
    split; [apply ex_donkey | apply ex_donkey_all].
  - exists bool, unit, (F1 bool), (fun x => x = true), (fun y => y = false),
      (fun y x => y = false /\ x = true), (fun y x => y = x), tt.
    split.
    + intros x y H. destruct x, y; try reflexivity; exfalso; apply H; discriminate.
    + intro H. destruct (H true (fun _ => True)) as [H1 _].
      assert (K : (forall x y : bool, x = true /\ y = false /\ (y = false /\ x = true) -> y = x) /\ True).
      { apply H1. frag. simpl. split; [| exact I].
        intros [x [Hx _]]. apply Hx. split; [| exact I].
        intros [_ [y [_ [_ [Hb _]]]]]. apply Hb. split; [reflexivity | exact I]. }
      destruct K as [K _]. specialize (K true false). discriminate K. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 6.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem ptq_bridge : ptq_bridge_statement.
Proof.
  unfold ptq_bridge_statement. split; [| split].
  - intros D DM F man woman walk love j d1 d2 s.
    unfold P.a_man_walks, P.d_no, P.john_walks, P.every_man_walks,
           P.emlaw_surface, P.star, P.d_a, P.d_every.
    split; [| split; [| split; [| split]]].
    + apply ex_a_dn.
    + frag. split.
      * intros [H _] [x [Hm Hw]]. apply H. exists x. split; [| exact I].
        intros [K _]. apply K. rewrite ?supd_same. tauto.
      * intro H. split; [| exact I]. intros [x [Hx _]]. apply Hx.
        split; [| exact I]. rewrite ?supd_same. intros [Hm [Hn _]].
        apply Hn. split; [| exact I]. intros [Hw _]. apply H. exists x. tauto.
    + frag. rewrite supd_same. tauto.
    + intro stab. frag. split.
      * intros [H _] x Hm. apply stab. intro n. apply H. exists x.
        split; [| exact I]. intros [K _]. apply K. rewrite ?supd_same. tauto.
      * intro H. split; [| exact I]. intros [x [Hx _]]. apply Hx.
        split; [| exact I]. rewrite ?supd_same. intros [Hm [Hn _]].
        apply Hn. split; [| exact I]. apply H. exact Hm.
    + intro stab. frag. split.
      * intros [H _] x Hm. apply stab. intro n. apply H. exists x.
        split; [| exact I]. intros [K _]. apply K. rewrite ?supd_same.
        split; [exact Hm |]. split; [| exact I].
        intros [y Hy]. rewrite ?supd_same in Hy. apply n. exists y. tauto.
      * intro H. split; [| exact I]. intros [x [Hx _]]. apply Hx.
        split; [| exact I]. rewrite ?supd_same. intros [Hm [Hn _]].
        apply Hn. destruct (H x Hm) as [y [Hw Hl]]. exists y.
        rewrite ?supd_same. tauto.
  - exists bool, unit, (F1 bool), (fun _ => True), (fun _ => True),
      (fun x => x = true), tt.
    cbv zeta.
    unfold P.a_man_walks, P.d_a.
    split; [| split].
    + intro s. apply ex_a_dn.
    + intro s. unfold upa at 1, dn at 1.
      rewrite (ex_a_dn (F1 bool) (fun _ : bool => True) (fun _ : bool => True) tt s).
      split; [intros [H _]; exact H | intro H; split; [exact H | exact I]].
    + exists false. split.
      * frag. simpl. exists true. tauto.
      * frag. simpl. intros [_ [E _]]. discriminate E.
  - exists bool, (fun _ => True), (fun _ => True), (fun _ => True), (fun x y => x = y).
    unfold P.emlaw_surface, P.emlaw_inverse, P.d_a, P.d_every.
    split; [| split; [| split]].
    + intros x _. exact I.
    + intros x _. exists x. split; [exact I | reflexivity].
    + intros x _. exists x. split; [exact I | reflexivity].
    + intros [y [_ H]]. pose proof (H true I) as E1. pose proof (H false I) as E2.
      rewrite <- E1 in E2. discriminate E2.
Qed.

(* ------------------------------------------------------------------ *)
(* Statement 7.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem extended_dynamics : extended_dynamics_statement.
Proof.
  unfold extended_dynamics_statement.
  split; [| split; [| split; [| split]]].
  - intros D DM F Phi Psi Ups d.
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split; [intros s p; ops; tauto |].
    split.
    { intros s p. ops. split.
      - intros H x Hx. apply H. exists x. exact Hx.
      - intros H [x Hx]. exact (H x Hx). }
    split; [intros s p; ops; tauto |].
    intros s p. ops. intros [H Hp]. split; [| exact Hp].
    intros [x [Hx _]]. apply Hx. apply H.
  - intros dne D DM F Phi d. split; [| split].
    + intros s p. ops. split.
      * intros [H Hp]. split; [| exact Hp].
        intros [x [Hx _]]. apply Hx. apply H.
      * intros [H Hp]. split; [| exact Hp].
        intro x. apply dne. intro n. apply H. exists x. tauto.
    + intros s p. ops. split; [apply dne | tauto].
    + intros s p. ops. split.
      * intros [x Hx] H. exact (Hx (H x)).
      * intro H. apply dne. intro n. apply H. intro x. apply dne.
        intro n2. apply n. exists x. exact n2.
  - intros D DM F [s0] H A nnA.
    specialize (H (fun _ _ => A) s0 (fun _ => True)). ops. tauto.
  - exists bool, unit, (F1 bool), tt. split.
    + intros s p q Hpq H x. ops. simpl in *. destruct (H x) as [_ Hx].
      split; [exact I | apply Hpq; exact Hx].
    + intros [R H]. ops. simpl in H.
      destruct (H true (fun _ => True)) as [H1 _].
      destruct H1 as [s' [Hr _]]; [intro x; tauto |].
      destruct (H true (fun t => t = s')) as [_ H2].
      assert (K : forall x : bool, True /\ x = s') by (apply H2; exists s'; tauto).
      destruct (K true) as [_ e1]. destruct (K false) as [_ e2].
      rewrite <- e1 in e2. discriminate e2.
  - exists bool, unit, (F1 bool), (A1 (fun _ => True)), (A1 (fun _ => False)), true.
    simpl. ops. tauto.
Qed.

Print Assumptions switcher_laws.
Print Assumptions arrows.
Print Assumptions binding.
Print Assumptions static_ops.
Print Assumptions examples.
Print Assumptions ptq_bridge.
Print Assumptions extended_dynamics.
