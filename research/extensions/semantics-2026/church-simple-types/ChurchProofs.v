(* ChurchProofs.v -- proofs of the eight statements of ChurchSpec.v.
   Source: A. Church (1940), JSL 5(2), pp. 56-68. *)

From Coq Require Import List Arith Lia Bool Eqdep_dec Setoid Morphisms FinFun
  Relations.
Import ListNotations.
From MontagueProof Require Models BooleanFinite BooleanModels.
From MontagueProof Require Import Ty2Syntax Ty2Models.
From Church Require Import ChurchSpec.

(* ================= Statement 1: unique reading ===================== *)

Lemma ty_inj : forall (P : ty -> Type) a (x y : P a),
  existT P a x = existT P a y -> x = y.
Proof. intros P a x y H. exact (inj_pair2_eq_dec ty ty_eq_dec P a x y H). Qed.

Lemma dec_refl : forall a, ty_eq_dec a a = left eq_refl.
Proof.
  intro a. destruct (ty_eq_dec a a) as [e | n]; [| contradiction].
  f_equal. apply UIP_dec, ty_eq_dec.
Qed.

Lemma spell_head : forall a (M : tm a) r t, spell M ++ r <> sLam :: t.
Proof. intros a M r t; destruct M; cbn; discriminate. Qed.

Lemma spell_inj : forall a (M : tm a) b (M' : tm b) r r',
  spell M ++ r = spell M' ++ r' -> existT tm a M = existT tm b M' /\ r = r'.
Proof.
  intros a M; induction M; intros b' M' r r' H; destruct M'; cbn in H;
    try discriminate;
    try (injection H; intros; subst; split; reflexivity).
  - injection H; intros K <- <-. rewrite <- !app_assoc in K.
    destruct (IHM _ _ _ _ K) as [E R]. injection R as R.
    inversion E; subst. apply ty_inj in E; subst. split; reflexivity.
  - injection H; intros K. rewrite <- !app_assoc in K.
    exfalso; symmetry in K; exact (spell_head _ _ _ _ K).
  - injection H; intros K. rewrite <- !app_assoc in K.
    exfalso; exact (spell_head _ _ _ _ K).
  - injection H; intros K. rewrite <- !app_assoc in K.
    destruct (IHM1 _ _ _ _ K) as [E1 R1].
    destruct (IHM2 _ _ _ _ R1) as [E2 R2]. injection R2 as R2.
    pose proof (f_equal (@projT1 _ _) E1) as T; cbn in T.
    injection T as Ta Tb; subst.
    apply ty_inj in E1; apply ty_inj in E2; subst. split; reflexivity.
Qed.

Lemma wf_spell : forall a (M : tm a), wf (spell M) a.
Proof. induction M; cbn; econstructor; eassumption. Qed.

Lemma wf_tree : forall s a, wf s a -> exists M : tm a, spell M = s.
Proof.
  induction 1.
  - exists cN; reflexivity.
  - exists cA; reflexivity.
  - exists (cPi a); reflexivity.
  - exists (cI a); reflexivity.
  - exists (V x a); reflexivity.
  - destruct IHwf as [M <-]. exists (L x b M); reflexivity.
  - destruct IHwf1 as [F <-], IHwf2 as [A <-]. exists (Ap F A); reflexivity.
Qed.

Theorem unique_reading : unique_reading_statement.
Proof.
  split; [| split; [exact wf_spell | split; [| reflexivity]]].
  - intros s a b Ha Hb.
    destruct (wf_tree _ _ Ha) as [M EM], (wf_tree _ _ Hb) as [M' EM'].
    destruct (spell_inj _ M _ M' [] []) as [E _]; [congruence |].
    exact (f_equal (@projT1 _ _) E).
  - intros s a H. destruct (wf_tree _ _ H) as [M EM]. exists M.
    split; [exact EM |]. intros M' EM'.
    destruct (spell_inj _ M' _ M [] []) as [E _]; [congruence |].
    exact (ty_inj _ _ _ _ E).
Qed.

(* ================= Statement 2: soundness ========================== *)

Definition same (x y : nat) (b c : ty) : Prop := x = y /\ b = c.
Lemma same_dec : forall x y b c, {same x y b c} + {~ same x y b c}.
Proof.
  intros. unfold same. destruct (Nat.eq_dec x y), (ty_eq_dec b c); tauto.
Qed.

Lemma upd_same : forall M (rho : cenv M) x b v, upd rho x b v x b = v.
Proof. intros; unfold upd. rewrite Nat.eqb_refl, dec_refl. reflexivity. Qed.
Lemma upd_other : forall M (rho : cenv M) x b v y c,
  ~ same x y b c -> upd rho x b v y c = rho y c.
Proof.
  intros M rho x b v y c H; unfold upd.
  destruct (Nat.eqb_spec x y); [| reflexivity].
  destruct (ty_eq_dec b c); [| reflexivity]. elim H; split; assumption.
Qed.

Lemma letter_same : forall x y b, letter x y b x b = y.
Proof. intros; unfold letter. rewrite Nat.eqb_refl, dec_refl; reflexivity. Qed.
Lemma letter_other : forall x y b z c, ~ same x z b c -> letter x y b z c = z.
Proof.
  intros x y b z c H; unfold letter.
  destruct (Nat.eqb_spec x z); [| reflexivity].
  destruct (ty_eq_dec b c); [| reflexivity]. elim H; split; assumption.
Qed.

Section Sound.
Hypothesis FE : FunExt.
Variable M : cmodel.

Lemma eval_ext : forall a (A : tm a) (r s : cenv M),
  (forall x b, free x b A -> r x b = s x b) -> eval M A r = eval M A s.
Proof.
  intros a A; induction A; intros r s H; cbn; try reflexivity.
  - apply H; cbn; auto.
  - apply FE; intro v. apply IHA. intros y c F.
    destruct (same_dec x y b c) as [[-> ->] | N].
    + rewrite !upd_same; reflexivity.
    + rewrite !upd_other by exact N. apply H; cbn. split; [| exact F].
      intros [-> ->]; apply N; split; reflexivity.
  - rewrite (IHA1 r s), (IHA2 r s); [reflexivity | |];
      intros; apply H; cbn; auto.
Qed.

Lemma eval_subst : forall a (A : tm a) x b (N : tm b) rho, apart x N A ->
  eval M (subst x N A) rho = eval M A (upd rho x b (eval M N rho)).
Proof.
  intros a A; induction A; intros y c N rho H; cbn; try reflexivity.
  - unfold upd. destruct (Nat.eqb y x); [| reflexivity].
    destruct (ty_eq_dec c a) as [e | n]; [| reflexivity].
    destruct e; reflexivity.
  - apply FE; intro v.
    destruct (H x b) as [H1 H2]; [cbn; auto |].
    rewrite IHA by (intros z d B; apply H; cbn; auto).
    rewrite (eval_ext _ N (upd rho x b v) rho).
    + apply eval_ext. intros z d _.
      destruct (same_dec x z b d) as [[-> ->] | N1].
      * rewrite upd_same. rewrite upd_other.
        -- rewrite upd_same; reflexivity.
        -- intros [-> ->]; apply H1; split; reflexivity.
      * rewrite (upd_other _ _ x b v z d N1).
        destruct (same_dec y z c d) as [[-> ->] | N2].
        -- rewrite !upd_same; reflexivity.
        -- rewrite !upd_other by assumption; reflexivity.
    + intros z d F. apply upd_other. intros [-> ->]; exact (H2 F).
  - rewrite IHA1, IHA2; [reflexivity | |];
      intros z d B; apply H; cbn; auto.
Qed.

Lemma eval_reletter : forall a (A : tm a) x y b (r s : cenv M),
  ~ free y b A -> ~ bound y b A ->
  (forall z c, free z c A -> s z c = r (letter x y b z c) c) ->
  eval M (reletter x y b A) r = eval M A s.
Proof.
  intros a A; induction A; intros u w d r s Hf Hb H; cbn; try reflexivity.
  - symmetry; apply H; cbn; auto.
  - cbn in Hf, Hb. apply FE; intro v. apply IHA.
    + intro F; apply Hf; split; [| exact F].
      intro K; apply Hb; left; exact K.
    + intro B; apply Hb; right; exact B.
    + intros z c F. destruct (same_dec x z b c) as [[-> ->] | N].
      * rewrite !upd_same; reflexivity.
      * rewrite (upd_other _ s) by exact N. rewrite upd_other.
        -- apply H; cbn. split; [| exact F].
           intros [-> ->]; apply N; split; reflexivity.
        -- intros [E Et]; subst c. apply N; split; [| reflexivity].
           unfold letter in E. destruct (ty_eq_dec d b) as [Et | Nt].
           ++ destruct (Nat.eqb_spec u x) as [Ex | Nx],
                       (Nat.eqb_spec u z) as [Ez | Nz].
              ** congruence.
              ** exfalso; apply Hf. rewrite E, Et. split; [| exact F].
                 intros [E' _]; apply N; split; congruence.
              ** exfalso; apply Hb; left; split; congruence.
              ** exact E.
           ++ destruct (Nat.eqb u x), (Nat.eqb u z); exact E.
  - cbn in Hf, Hb. rewrite (IHA1 u w d r s), (IHA2 u w d r s);
      try reflexivity; try tauto; intros; apply H; cbn; auto.
Qed.

Lemma conv1_sound : forall a (A B : tm a), conv1 A B ->
  forall rho, eval M A rho = eval M B rho.
Proof.
  induction 1; intro rho; cbn.
  - symmetry. apply eval_reletter; try assumption.
    intros z c F. rewrite letter_other; [reflexivity |].
    intros [-> ->]; contradiction.
  - symmetry; apply eval_subst; assumption.
  - apply eval_subst; assumption.
  - apply FE; intro v; apply IHconv1.
  - rewrite IHconv1; reflexivity.
  - rewrite IHconv1; reflexivity.
Qed.

Lemma holds_imp : forall A B rho,
  holds M (eval M (imp A B) rho) -> holds M (eval M A rho) ->
  holds M (eval M B rho).
Proof.
  intros A B rho H HA. cbn in H. apply mA_spec in H.
  destruct H as [H | H]; [| exact H]. apply mN_spec in H; contradiction.
Qed.

Lemma proves_sound : forall Ax G B, (forall n, Ax n -> validates M n) ->
  proves Ax G B -> forall rho,
  (forall A, In A G -> holds M (eval M A rho)) -> holds M (eval M B rho).
Proof.
  intros Ax G B HAx H; induction H; intros rho HG.
  - apply HG; assumption.
  - exact (HAx n H A H0 rho).
  - rewrite <- (conv1_sound _ _ _ H0). apply IHproves; exact HG.
  - cbn. specialize (IHproves (upd rho x a (eval M A rho))). cbn in IHproves.
    rewrite upd_same in IHproves. rewrite (eval_ext _ F _ rho) in IHproves.
    + apply IHproves. intros C HC. rewrite (eval_ext _ C _ rho).
      * apply HG; exact HC.
      * intros z c Fr; apply upd_other. intros [-> ->]; exact (H C HC Fr).
    + intros z c Fr; apply upd_other. intros [-> ->]; exact (H0 Fr).
  - exact (holds_imp _ _ _ (IHproves1 rho HG) (IHproves2 rho HG)).
  - cbn. apply mPi_spec. intro v.
    specialize (IHproves (upd rho x a v)). cbn in IHproves.
    rewrite upd_same in IHproves. rewrite (eval_ext _ F _ rho) in IHproves.
    + apply IHproves. intros C HC. rewrite (eval_ext _ C _ rho).
      * apply HG; exact HC.
      * intros z c Fr; apply upd_other. intros [-> ->]; exact (H C HC Fr).
    + intros z c Fr; apply upd_other. intros [-> ->]; exact (H0 Fr).
Qed.
End Sound.

Fixpoint pt (a : ty) : D bool Prop a :=
  match a with Ti => true | To => True | Tf a b => fun _ => pt a end.

Theorem rules_sound : rules_sound_statement.
Proof.
  split; [| split].
  - intros FE M a A B H rho. exact (conv1_sound FE M a A B H rho).
  - intros FE M Ax G B HAx H rho HG. exact (proves_sound FE M Ax G B HAx H rho HG).
  - exists (prop_model bool (fun a _ => pt a)), (fun _ a => pt a). cbv zeta. split.
    + intro H. destruct (H _y Ti) as [_ K]; [cbn; auto |].
      apply K; cbn; auto.
    + intro H. apply (f_equal (fun f => f false)) in H.
      vm_compute in H. discriminate.
Qed.

(* ================= Statement 3: the axioms in models =============== *)

Fixpoint tsize (a : ty) : nat :=
  match a with Tf a b => S (tsize a + tsize b) | _ => 0 end.
Lemma ty_ne : forall a b, tsize a <> tsize b -> a <> b.
Proof. intros a b H E; subst; auto. Qed.
Ltac apart_tac :=
  first [ assumption
        | intros [? ?]; congruence
        | let K := fresh in intros [_ K]; apply (f_equal tsize) in K; cbn in K; lia ].
Ltac ups := repeat first [ rewrite upd_same | rewrite upd_other by apart_tac ].

Ltac evc := cbn [eval]; unfold upd; cbn [Nat.eqb]; rewrite !dec_refl; reflexivity.

Section Validity.
Variable M : cmodel.

Definition q a (u v : dom M a) : O M :=
  mPi M (Tf To a) (fun f => mA M (mN M (f u)) (f v)).

Lemma ev_eq : forall a (A B : tm a) rho,
  eval M (eqo A B) rho = q a (eval M A rho) (eval M B rho).
Proof. intros. unfold eqo, Q, fora, imp, orr, neg. evc. Qed.
Lemma ev_zero : forall a rho, eval M (zero a) rho = num M a 0.
Proof. intros. unfold zero. evc. Qed.
Lemma ev_suc : forall a (A : tm (prime a)) rho,
  eval M (suc A) rho = fun f x => f (eval M A rho f x).
Proof.
  intros. unfold suc, Su. evc.
Qed.
Lemma suc_num : forall a k, (fun f x => f (num M a k f x)) = num M a (S k).
Proof. reflexivity. Qed.

Lemma h_neg : forall A rho, holds M (eval M (neg A) rho) <-> ~ holds M (eval M A rho).
Proof. intros; apply mN_spec. Qed.
Lemma h_or : forall A B rho, holds M (eval M (orr A B) rho) <->
  holds M (eval M A rho) \/ holds M (eval M B rho).
Proof. intros; apply mA_spec. Qed.
Lemma h_all : forall x a A rho, holds M (eval M (fora x a A) rho) <->
  forall v, holds M (eval M A (upd rho x a v)).
Proof. intros; apply mPi_spec. Qed.
Lemma h_ex : forall x a A rho, holds M (eval M (exi x a A) rho) <->
  ~ forall v, ~ holds M (eval M A (upd rho x a v)).
Proof.
  intros. unfold exi. rewrite h_neg, h_all. split; intros H K; apply H; intro v.
  - apply h_neg, K.
  - apply h_neg, K.
Qed.

Hypothesis Dec : decided M.

Lemma h_imp : forall A B rho, holds M (eval M (imp A B) rho) <->
  (holds M (eval M A rho) -> holds M (eval M B rho)).
Proof.
  intros. unfold imp. rewrite h_or, h_neg.
  destruct (Dec (eval M A rho)); tauto.
Qed.
Lemma h_and : forall A B rho, holds M (eval M (andd A B) rho) <->
  holds M (eval M A rho) /\ holds M (eval M B rho).
Proof.
  intros. unfold andd. rewrite h_neg, h_or, !h_neg.
  destruct (Dec (eval M A rho)), (Dec (eval M B rho)); tauto.
Qed.
Lemma q_spec : forall a u v, holds M (q a u v) <->
  forall f : dom M a -> O M, holds M (f u) -> holds M (f v).
Proof.
  intros. unfold q. rewrite mPi_spec. split; intros H f; specialize (H f).
  - rewrite mA_spec, mN_spec in H. tauto.
  - rewrite mA_spec, mN_spec. destruct (Dec (f u)); tauto.
Qed.
Lemma q_refl : forall a u v, u = v -> holds M (q a u v).
Proof. intros a u v ->. apply q_spec; auto. Qed.
Lemma q_eq : separates M -> forall a u v, holds M (q a u v) <-> u = v.
Proof.
  intros Sep a u v; split; [| apply q_refl]. rewrite q_spec; intro H.
  destruct (Sep a u) as [f Hf]. symmetry. apply Hf, H, Hf. reflexivity.
Qed.

Lemma h_N : forall a (A : tm (prime a)) rho,
  holds M (eval M (isN A) rho) <->
  forall f : dom M (prime a) -> O M, holds M (f (num M a 0)) ->
    (forall x, holds M (f x) -> holds M (f (fun g z => g (x g z)))) ->
    holds M (f (eval M A rho)).
Proof.
  intros a A rho. unfold isN, NN. cbn [eval].
  match goal with |- holds M (eval M (fora ?x ?t ?B) ?r) <-> _ =>
    rewrite (h_all x t B r) end.
  assert (P : forall f, holds M (eval M
     (imp (Ap (V 5 (Tf To (prime a))) (zero a))
      (imp (fora 23 (prime a)
              (imp (Ap (V 5 (Tf To (prime a))) (V 23 (prime a)))
                   (Ap (V 5 (Tf To (prime a))) (suc (V 23 (prime a))))))
           (Ap (V 5 (Tf To (prime a))) (V 13 (prime a)))))
      (upd (upd rho 13 (prime a) (eval M A rho)) 5 (Tf To (prime a)) f)) <->
    (holds M (f (num M a 0)) ->
    (forall x, holds M (f x) -> holds M (f (fun g z => g (x g z)))) ->
    holds M (f (eval M A rho)))).
  { intro f. set (r := upd (upd rho 13 (prime a) (eval M A rho)) 5
      (Tf To (prime a)) f).
    assert (E : forall v, holds M (eval M (imp
        (Ap (V 5 (Tf To (prime a))) (V 23 (prime a)))
        (Ap (V 5 (Tf To (prime a))) (suc (V 23 (prime a)))))
        (upd r 23 (prime a) v)) <->
      (holds M (f v) -> holds M (f (fun g z => g (v g z))))).
    { intro v. rewrite h_imp.
      change (eval M (Ap (V 5 (Tf To (prime a))) (suc (V 23 (prime a))))
        (upd r 23 (prime a) v)) with
        (upd r 23 (prime a) v 5 (Tf To (prime a))
          (eval M (suc (V 23 (prime a))) (upd r 23 (prime a) v))).
      rewrite ev_suc. cbn [eval]. unfold r; ups. reflexivity. }
    rewrite !h_imp, h_all.
    change (eval M (Ap (V 5 (Tf To (prime a))) (zero a)) r) with
      (r 5 (Tf To (prime a)) (eval M (zero a) r)).
    rewrite ev_zero. cbn [eval].
    assert (E1 : r 5 (Tf To (prime a)) = f) by (unfold r; ups; reflexivity).
    assert (E2 : r 13 (prime a) = eval M A rho) by (unfold r; ups; reflexivity).
    rewrite E1, E2. split; intros H H0 HS; apply H; try exact H0; intro v;
      apply E, HS. }
  split; intros H f; apply P, H.
Qed.

Lemma num_isN : forall a k (f : dom M (prime a) -> O M),
  holds M (f (num M a 0)) ->
  (forall x, holds M (f x) -> holds M (f (fun g z => g (x g z)))) ->
  holds M (f (num M a k)).
Proof. intros a k f H0 HS; induction k; [exact H0 | exact (HS _ IHk)]. Qed.

Lemma val16 : forall n, upto6 n -> validates M n.
Proof.
  intros n Hn A Hv rho; destruct Hv; try contradiction; unfold ax1, ax2, ax3,
    ax4, ax5, ax6; cbv zeta; rewrite ?h_imp, ?h_or; try tauto.
  - cbn [eval]. rewrite mPi_spec. auto.
  - rewrite h_all. cbn [eval]. rewrite mPi_spec. intro H'.
    destruct (Dec (rho p To)) as [K | K]; [left; exact K | right; intro v].
    specialize (H' v). apply h_or in H'. cbn [eval] in H'.
    rewrite upd_same in H'. rewrite !upd_other in H' by apart_tac.
    destruct H'; [contradiction | assumption].
Qed.

Lemma val11 : forall a f x, valid M (ax11 a f x) <->
  forall f x, holds M (f x) -> holds M (f (mI M a f)).
Proof.
  intros a f x. unfold valid, ax11; cbv zeta. split.
  - intros H g v K. pose (inh := fun c => mI M c (fun _ => mPi M To (fun p => p))).
    specialize (H (upd (upd (fun _ c => inh c) x a v) f (Tf To a) g)).
    rewrite h_imp in H. cbn [eval] in H.
    rewrite upd_same, upd_other, upd_same in H by apart_tac. exact (H K).
  - intros H rho. rewrite h_imp. cbn [eval]. apply H.
Qed.

Definition inh (c : ty) : dom M c := mI M c (fun _ => mPi M To (fun p => p)).
Definition r0 : cenv M := fun _ c => inh c.

Section Sep.
Hypothesis Sep : separates M.

Lemma val7 : forall x y, x <> y ->
  (valid M (ax7 x y) <-> ~ forall x y : E M, x = y).
Proof.
  intros x y N. unfold valid, ax7.
  assert (K : forall rho, holds M (eval M
    (exi x Ti (exi y Ti (neqo (V x Ti) (V y Ti)))) rho) <->
    ~ forall x y : E M, x = y).
  { intro rho. rewrite h_ex. split.
    - intros H K; apply H; intros v Hv. apply h_ex in Hv; apply Hv; intros w Hw.
      unfold neqo in Hw. rewrite h_neg, ev_eq in Hw. apply Hw, q_refl, K.
    - intros H K; apply H; intros v w. specialize (K v). rewrite h_ex in K.
      assert (K' : ~ ~ v = w).
      { intro NE; apply K; intro K'; apply (K' w).
        unfold neqo. rewrite h_neg, ev_eq, (q_eq Sep). cbn [eval].
        rewrite upd_same, upd_other, upd_same by apart_tac. exact NE. }
      destruct (Sep Ti v) as [f Hf]. destruct (Dec (f w)) as [F | F].
      + symmetry; apply Hf, F.
      + exfalso; apply K'; intros ->; apply F, Hf; reflexivity. }
  split; intro H; [exact (proj1 (K r0) (H r0)) | intro rho; apply K, H].
Qed.

Lemma val9 : forall a f x y, x <> y -> (valid M (ax9 a f x y) <->
  forall f x, (forall y, holds M (f y) <-> y = x) -> mI M a f = x).
Proof.
  intros a f x y N. unfold valid, ax9; cbv zeta.
  assert (K : forall rho, holds M (eval M (imp (Ap (V f (Tf To a)) (V x a))
    (imp (fora y a (imp (Ap (V f (Tf To a)) (V y a)) (eqo (V x a) (V y a))))
      (Ap (V f (Tf To a)) (Ap (cI a) (V f (Tf To a)))))) rho) <->
    (holds M (rho f (Tf To a) (rho x a)) ->
     (forall v, holds M (rho f (Tf To a) v) -> rho x a = v) ->
     holds M (rho f (Tf To a) (mI M a (rho f (Tf To a)))))).
  { intro rho. rewrite !h_imp, h_all. cbn [eval].
    assert (E : (forall v, holds M (eval M (imp (Ap (V f (Tf To a)) (V y a))
        (eqo (V x a) (V y a))) (upd rho y a v))) <->
      (forall v, holds M (rho f (Tf To a) v) -> rho x a = v)).
    { split; intros H v; specialize (H v).
      - rewrite h_imp, ev_eq, (q_eq Sep) in H. cbn [eval] in H.
        rewrite upd_same, !upd_other in H by apart_tac. exact H.
      - rewrite h_imp, ev_eq, (q_eq Sep). cbn [eval].
        rewrite upd_same, !upd_other by apart_tac. exact H. }
    rewrite E. reflexivity. }
  split.
  - intros H g v Hg.
    specialize (H (upd (upd r0 x a v) f (Tf To a) g)). apply K in H;
      rewrite ?upd_same in *; rewrite ?(upd_other _ _ f) in * by apart_tac;
      rewrite ?upd_same in *.
    + apply Hg, H.
    + apply Hg; reflexivity.
    + intros w Hw. symmetry; apply Hg, Hw.
  - intros H rho. apply K. intros H1 H2. rewrite (H _ (rho x a)); [exact H1 |].
    intro w; split; [intro Hw; symmetry; exact (H2 w Hw) | intros ->; exact H1].
Qed.

Lemma val10 : forall a b f g x, f <> g -> (valid M (ax10 a b f g x) <->
  forall f g : dom M b -> dom M a, (forall x, f x = g x) -> f = g).
Proof.
  intros a b f g x N. unfold valid, ax10; cbv zeta.
  assert (K : forall rho, holds M (eval M (imp (fora x b (eqo
      (Ap (V f (Tf a b)) (V x b)) (Ap (V g (Tf a b)) (V x b))))
      (eqo (V f (Tf a b)) (V g (Tf a b)))) rho) <->
    ((forall v, rho f (Tf a b) v = rho g (Tf a b) v) ->
      rho f (Tf a b) = rho g (Tf a b))).
  { intro rho. rewrite h_imp, h_all, ev_eq, (q_eq Sep). cbn [eval].
    assert (E : (forall v, holds M (eval M (eqo (Ap (V f (Tf a b)) (V x b))
        (Ap (V g (Tf a b)) (V x b))) (upd rho x b v))) <->
      (forall v, rho f (Tf a b) v = rho g (Tf a b) v)).
    { split; intros H v; specialize (H v); rewrite ev_eq, (q_eq Sep) in *;
        cbn [eval] in *; rewrite upd_same, !upd_other in * by apart_tac;
        exact H. }
    rewrite E. reflexivity. }
  split.
  - intros H u v Huv.
    specialize (H (upd (upd r0 f (Tf a b) u) g (Tf a b) v)). apply K in H;
      rewrite ?upd_same in *; rewrite ?(upd_other _ _ g) in * by apart_tac;
      rewrite ?upd_same in *; assumption.
  - intros H rho; apply K, H.
Qed.

Lemma valE : forall p r, p <> r -> (valid M (axE p r) <->
  forall p q, (holds M p <-> holds M q) -> p = q).
Proof.
  intros p r N. unfold valid, axE, iffo; cbv zeta.
  split.
  - intros H u v Huv. specialize (H (upd (upd r0 p To u) r To v)).
    rewrite h_imp, h_and, !h_imp, ev_eq, (q_eq Sep) in H. cbn [eval] in H.
    rewrite upd_same, upd_other, upd_same in H by apart_tac. apply H; tauto.
  - intros H rho. rewrite h_imp, h_and, !h_imp, ev_eq, (q_eq Sep).
    cbn [eval]. intros [? ?]; apply H; tauto.
Qed.

Lemma val26 : forall a x y rho, holds M (eval M (ax26 a x y) rho) <->
  (holds M (eval M (isN (V x (prime a))) rho) ->
   holds M (eval M (isN (V y (prime a))) rho) ->
   (fun f z => f (rho x (prime a) f z)) = (fun f z => f (rho y (prime a) f z)) ->
   rho x (prime a) = rho y (prime a)).
Proof.
  intros. unfold ax26; cbv zeta.
  rewrite !h_imp, !ev_eq, !(q_eq Sep), !ev_suc. reflexivity.
Qed.

Lemma val26_inj : forall a x y, x <> y -> valid M (ax26 a x y) ->
  ~ (forall u v : dom M a, u = v) ->
  forall j k, num M a j = num M a k -> j = k.
Proof.
  intros a x y N H Two.
  assert (St : forall j k, num M a (S j) = num M a (S k) -> num M a j = num M a k).
  { intros j k E.
    pose proof (proj1 (val26 a x y _)
      (H (upd (upd r0 x (prime a) (num M a j)) y (prime a) (num M a k)))) as K.
    rewrite !h_N in K. cbn [eval] in K.
    rewrite upd_same, upd_other, upd_same in K by apart_tac.
    apply K; [apply num_isN | apply num_isN | exact E]. }
  assert (Z : forall d, num M a 0 = num M a (S d) -> False).
  { intros d E. apply Two; intros u v.
    exact (f_equal (fun n : dom M (prime a) => n (fun _ => v) u) E). }
  induction j; intros [| k] E.
  - reflexivity.
  - elim (Z k E).
  - symmetry in E; elim (Z j E).
  - f_equal; apply IHj, St, E.
Qed.
End Sep.
End Validity.

Lemma inf_inj : forall M, (exists (g : E M -> E M) (z : E M),
    (forall x y, g x = g y -> x = y) /\ forall x, g x <> z) ->
  forall j k, num M Ti j = num M Ti k -> j = k.
Proof.
  intros M [g [z [Inj Out]]] j k E.
  apply (f_equal (fun n : dom M (prime Ti) => n g z)) in E.
  unfold num in E. revert k E.
  induction j; intros [| k] E; cbn in E.
  - reflexivity.
  - symmetry in E; elim (Out _ E).
  - elim (Out _ E).
  - f_equal; apply IHj, Inj, E.
Qed.

Lemma pigeon : forall T (F : finite T) (h : nat -> T),
  ~ forall j k, h j = h k -> j = k.
Proof.
  intros T F h Inj.
  assert (ND : NoDup (map h (seq 0 (S (length (BooleanFinite.values F)))))).
  { apply FinFun.Injective_map_NoDup; [exact Inj | apply seq_NoDup]. }
  apply NoDup_incl_length with (l' := BooleanFinite.values F) in ND.
  - rewrite length_map, length_seq in ND. lia.
  - intros t _; apply BooleanFinite.values_complete.
Qed.

Theorem axioms_valid : axioms_valid_statement.
Proof.
  split; [intros; reflexivity |]. intro M.
  split; [| split; [exact (val16 M) | split; [| split; [| split; [| split]]]]].
  - split; [| intros Dec; exact (val16 M Dec A1 I)].
    intros H p. specialize (H _ (v1 0) (upd (r0 M) 0 To p)).
    unfold ax1, imp in H; cbv zeta in H. rewrite !h_or, h_neg, h_or in H.
    cbn [eval] in H. rewrite upd_same in H. tauto.
  - intros Dec a. split.
    + intro H. exact (proj1 (val11 M Dec a 5 23) (H _ (v11 a 5 23))).
    + intros H A HA. inversion HA; subst. apply val11; assumption.
  - intros Dec Sep. split; [| split; [| split]].
    + split.
      * intro H. exact (proj1 (val7 M Dec Sep 23 24 ltac:(lia)) (H _ (v7 23 24 ltac:(lia)))).
      * intros H A HA. inversion HA; subst. apply val7; assumption.
    + intro a. split.
      * intro H. exact (proj1 (val9 M Dec Sep a 5 23 24 ltac:(lia))
                          (H _ (v9 a 5 23 24 ltac:(lia)))).
      * intros H A HA. inversion HA; subst. apply val9; assumption.
    + intros a b. split.
      * intro H. exact (proj1 (val10 M Dec Sep a b 5 6 23 ltac:(lia))
                          (H _ (v10 a b 5 6 23 ltac:(lia)))).
      * intros H A HA. inversion HA; subst. apply val10; assumption.
    + apply valE; [exact Dec | exact Sep | lia].
  - intros Dec Com V7.
    assert (Sep : separates M) by (intros a x; apply (Com a (fun y => y = x))).
    split.
    + intro H. apply (val26_inj M Dec Sep Ti 23 24 ltac:(lia)).
      * exact (H _ (v8 23 24 ltac:(lia))).
      * exact (proj1 (val7 M Dec Sep 23 24 ltac:(lia)) (V7 _ (v7 23 24 ltac:(lia)))).
    + intros Inj A HA rho. inversion HA; subst. apply (val26 M Dec Sep Ti x y rho).
      rewrite !(h_N M Dec). cbn [eval]. intros Hx Hy E.
      destruct (Com (prime Ti) (fun n => exists k, n = num M Ti k)) as [f Hf].
      assert (H0 : holds M (f (num M Ti 0))) by (apply Hf; exists 0; reflexivity).
      assert (HS : forall x, holds M (f x) -> holds M (f (fun g z => g (x g z)))).
      { intros u Hu; apply Hf in Hu; destruct Hu as [k ->]; apply Hf.
        exists (S k); reflexivity. }
      specialize (Hx f H0 HS). specialize (Hy f H0 HS).
      apply Hf in Hx; apply Hf in Hy. destruct Hx as [j Ej], Hy as [k Ek].
      rewrite Ej, Ek in *. change (num M Ti (S j) = num M Ti (S k)) in E.
      apply Inj in E. injection E as ->. reflexivity.
  - apply inf_inj.
  - intros FE F. pose (F1 := BooleanFinite.finite_arrow F F FE).
    exact (pigeon _ (BooleanFinite.finite_arrow F1 F1 FE) (num M Ti)).
Qed.

(* ================= Statement 3: the axioms in models =============== *)
(* ================= Statements 4 and 5: independence ================ *)

(* Finite two-valued models: function extensionality only. *)
Section Fin.
Hypothesis FE : FunExt.
Context {I : Type} (F : finite I).

Fixpoint fd (a : ty) : finite (D I bool a) :=
  match a with
  | Ti => F
  | To => BooleanFinite.finite_bool
  | Tf a b => BooleanFinite.finite_arrow (fd b) (fd a) FE
  end.
Definition fin_sel a (f : D I bool a -> bool) : D I bool a :=
  match find f (BooleanFinite.values (fd a)) with
  | Some x => x | None => BooleanFinite.default_value (fd a) end.
Definition fin_model : cmodel.
Proof.
  refine {| E := I; O := bool; holds := fun b => b = true;
     mN := negb; mA := orb;
     mPi := fun a f => forallb f (BooleanFinite.values (fd a));
     mI := fin_sel |}.
  - intros []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
  - intros; apply BooleanFinite.finite_forall_spec.
Defined.

Lemma bool_decided : forall p : bool, p = true \/ ~ p = true.
Proof. destruct p; [left | right]; congruence. Qed.
Lemma fin_dec : decided fin_model.
Proof. exact bool_decided. Qed.
Lemma fin_sep : separates fin_model.
Proof.
  intros a x. exists (fun y => if BooleanFinite.value_eq (fd a) y x then true else false).
  intro y. cbn. destruct (BooleanFinite.value_eq (fd a) y x); intuition discriminate.
Qed.
Lemma fin_choice : forall a f x, holds fin_model (f x) ->
  holds fin_model (f (mI fin_model a f)).
Proof.
  intros a f x H. cbn in *. unfold fin_sel.
  destruct (find f (BooleanFinite.values (fd a))) as [y |] eqn:E.
  - exact (proj2 (find_some _ _ E)).
  - rewrite (find_none _ _ E x) in H; [discriminate |].
    apply BooleanFinite.values_complete.
Qed.
End Fin.

(* What every model with function extensionality and choice validates. *)
Lemma val_rest : FunExt -> forall M, decided M -> separates M ->
  (forall a f x, holds M (f x) -> holds M (f (mI M a f))) ->
  forall n, n <> A7 -> n <> A8 -> validates M n.
Proof.
  intros FE M Dec Sep Ch n N7 N8. destruct n; try congruence;
    try (apply val16; [exact Dec | exact I]); intros A HA; inversion HA; subst.
  - apply val9; try assumption. intros g v Hg. apply Hg, (Ch a g v), Hg.
    reflexivity.
  - apply val10; try assumption. intros; apply FE; assumption.
  - apply val11; [exact Dec | exact (Ch a)].
Qed.

Lemma val9_at : FunExt -> forall M, decided M -> separates M -> forall a,
  (forall f x, holds M (f x) -> holds M (f (mI M a f))) ->
  validates M (A9 a) /\ validates M (A11 a).
Proof.
  intros FE M Dec Sep a Ch. split; intros A HA; inversion HA; subst.
  - apply val9; try assumption. intros g v Hg. apply Hg, (Ch g v), Hg.
    reflexivity.
  - apply val11; assumption.
Qed.

Lemma indep7 : FunExt -> ~ proves (fun n => n <> A7) [] (ax7 _x _y).
Proof.
  intros FE H. pose (M := fin_model FE BooleanFinite.finite_unit).
  assert (Dec : decided M) by apply fin_dec.
  assert (Sep : separates M) by apply fin_sep.
  assert (All : forall n, n <> A7 -> validates M n).
  { intros n N. assert (n = A8 \/ n <> A8) as [-> | N8]
      by (destruct n; (left; reflexivity) || (right; discriminate)).
    - intros A HA rho; inversion HA; subst. apply (val26 M Dec Sep).
      intros _ _ _. apply FE; intro f; apply FE; intro v.
      destruct (rho x (prime Ti) f v), (rho y (prime Ti) f v). reflexivity.
    - apply val_rest; try assumption. apply fin_choice. }
  assert (V : valid M (ax7 23 24))
    by (intro rho; apply (proves_sound FE M _ _ _ All H); intros ? []).
  apply (val7 M Dec Sep) in V; [| lia]. apply V. intros [] []; reflexivity.
Qed.

Lemma indep8 : FunExt -> ~ proves (fun n => n <> A8) [] (ax8 _x _y).
Proof.
  intros FE H. pose (F := BooleanFinite.finite_bool). pose (M := fin_model FE F).
  assert (Dec : decided M) by apply fin_dec.
  assert (Sep : separates M) by apply fin_sep.
  assert (Two : ~ forall x y : E M, x = y)
    by (intro K; specialize (K true false); discriminate).
  assert (All : forall n, n <> A8 -> validates M n).
  { intros n N. assert (n = A7 \/ n <> A7) as [-> | N7]
      by (destruct n; (left; reflexivity) || (right; discriminate)).
    - intros A HA; inversion HA; subst. apply val7; assumption.
    - apply val_rest; try assumption. apply fin_choice. }
  assert (V : valid M (ax8 23 24))
    by (intro rho; apply (proves_sound FE M _ _ _ All H); intros ? []).
  refine (pigeon _ (fd FE F (prime Ti)) (num M Ti) _).
  apply (val26_inj M Dec Sep Ti 23 24); [lia | exact V | exact Two].
Qed.

(* Full models over any O that has a two-valued truth predicate. *)
Section Full.
Hypothesis FE : FunExt.
Variable dec : forall P : Prop, {P} + {~ P}.
Variable eps : forall A : Type, inhabited A ->
  forall P : A -> Prop, {x : A | (exists y, P y) -> P x}.
Variables (I OO : Type) (t : OO -> bool) (lift : bool -> OO).
Hypothesis t_lift : forall b, t (lift b) = b.
Definition b_of (P : Prop) : bool := if dec P then true else false.
Lemma b_of_spec : forall P, b_of P = true <-> P.
Proof. intro P; unfold b_of; destruct (dec P); intuition discriminate. Qed.

Variable sl : forall a, (D I OO a -> OO) -> D I OO a.
Definition full_model : cmodel.
Proof.
  refine {| E := I; O := OO; holds := fun p => t p = true;
     mN := fun p => lift (negb (t p));
     mA := fun p q => lift (orb (t p) (t q));
     mPi := fun a f => lift (b_of (forall x, t (f x) = true));
     mI := sl |}.
  - intro p; rewrite t_lift; destruct (t p); cbn; intuition discriminate.
  - intros p r; rewrite t_lift; destruct (t p), (t r); cbn; intuition discriminate.
  - intros a f; rewrite t_lift; apply b_of_spec.
Defined.
Lemma full_dec : decided full_model.
Proof. intro p; apply bool_decided. Qed.
Lemma full_com : comprehensive full_model.
Proof.
  intros a P. exists (fun x => lift (b_of (P x))). intro y; cbn.
  rewrite t_lift; apply b_of_spec.
Qed.
Lemma full_sep : separates full_model.
Proof. intros a x; exact (full_com a (fun y => y = x)). Qed.
End Full.

Lemma com_sep : forall M, comprehensive M -> separates M.
Proof. intros M C a x; exact (C a (fun y => y = x)). Qed.

(* Axioms 7 and 8 when the individuals are the natural numbers. *)
Lemma val78 : forall M, decided M -> comprehensive M ->
  (exists (g : E M -> E M) z, (forall x y, g x = g y -> x = y) /\
     forall x, g x <> z) -> validates M A7 /\ validates M A8.
Proof.
  intros M Dec Com Inf. destruct axioms_valid as [_ AV].
  destruct (AV M) as (_ & _ & _ & H7 & H8 & _).
  destruct (H7 Dec (com_sep M Com)) as [H7' _].
  assert (V7 : validates M A7).
  { apply H7'. intro K. destruct Inf as [g [z [_ Out]]]. apply (Out z), K. }
  split; [exact V7 |].
  apply (proj2 (H8 Dec Com V7)), inf_inj, Inf.
Qed.
Lemma nat_inf : exists (g : nat -> nat) z,
  (forall x y, g x = g y -> x = y) /\ forall x, g x <> z.
Proof. exists S, 0. split; [intros; lia | intros; lia]. Qed.

Lemma choice_dec : ClassicalTruth ->
  (forall A : Type, inhabited A ->
     forall P : A -> Prop, {x : A | (exists y, P y) -> P x}) ->
  forall P : Prop, {P} + {~ P}.
Proof.
  intros CL eps P.
  destruct (eps bool (inhabits true)
    (fun b => (b = true /\ P) \/ (b = false /\ ~ P))) as [b Hb].
  assert (H : exists b, (b = true /\ P) \/ (b = false /\ ~ P)).
  { destruct (CL P); [exists true | exists false]; tauto. }
  specialize (Hb H). destruct b; [left | right]; intuition discriminate.
Qed.

Lemma dom_pt : forall I OO, I -> OO -> forall a, D I OO a.
Proof. intros I OO i o a; induction a; cbn; auto. Defined.
Lemma dom_two : forall I OO (i i' : I) (o o' : OO), i <> i' -> o <> o' ->
  forall a, exists u v : D I OO a, u <> v.
Proof.
  intros I OO i i' o o' Hi Ho a; induction a as [| | a IHa b _]; cbn; eauto.
  destruct IHa as [u [v N]]. exists (fun _ => u), (fun _ => v). intro K.
  apply N. exact (f_equal (fun f => f (dom_pt I OO i o b)) K).
Qed.

Section Consistency.
Hypothesis FE : FunExt.
Hypothesis CL : ClassicalTruth.
Variable eps : forall A : Type, inhabited A ->
  forall P : A -> Prop, {x : A | (exists y, P y) -> P x}.
Let dec := choice_dec CL eps.

(* i chooses a witness at every type, or, at the types singled out by bad,
   a counterexample. *)
Definition ch (OO : Type) (o : OO) (t : OO -> bool) (bad : ty -> bool) a
  (f : D nat OO a -> OO) : D nat OO a :=
  proj1_sig (eps _ (inhabits (dom_pt nat OO 0 o a))
    (fun x => t (f x) = negb (bad a))).

Definition std (OO : Type) (o : OO) t lift Ht bad : cmodel :=
  full_model dec nat OO t lift Ht (ch OO o t bad).

Lemma std_rest : forall OO o t lift Ht bad n,
  (forall a, bad a = true -> n <> A9 a /\ n <> A11 a) ->
  validates (std OO o t lift Ht bad) n.
Proof.
  intros OO o t lift Ht bad n Hn. set (M := std OO o t lift Ht bad).
  assert (Dec : decided M) by apply full_dec.
  assert (Com : comprehensive M) by apply full_com.
  assert (Sep : separates M) by exact (com_sep M Com).
  destruct (val78 M Dec Com nat_inf) as [V7 V8].
  assert (Ch : forall a, bad a = false -> forall f x, holds M (f x) ->
    holds M (f (mI M a f))).
  { intros a Ha f x Hx. cbn in *. unfold ch.
    destruct (eps _ _ _) as [y Hy]; cbn. rewrite Ha in Hy.
    apply Hy. exists x; exact Hx. }
  destruct n; try exact V7; try exact V8;
    try (apply val16; [exact Dec | exact I]).
  - destruct (bad a) eqn:E; [destruct (Hn a E); congruence |].
    exact (proj1 (val9_at FE M Dec Sep a (Ch a E))).
  - intros A HA; inversion HA; subst. apply val10; try assumption.
    intros; apply FE; assumption.
  - destruct (bad a) eqn:E; [destruct (Hn a E); congruence |].
    exact (proj2 (val9_at FE M Dec Sep a (Ch a E))).
Qed.

Definition stdb : cmodel :=
  std bool true (fun b => b) (fun b => b) (fun _ => eq_refl) (fun _ => false).
Lemma stdb_all : forall n, every n -> validates stdb n.
Proof. intros n _. apply std_rest. discriminate. Qed.
Lemma every_true : forall B, proves every [] B -> valid stdb B.
Proof. intros B H rho. apply (proves_sound FE stdb _ _ _ stdb_all H). intros ? []. Qed.

Lemma consistent : forall B, ~ (proves every [] B /\ proves every [] (neg B)).
Proof.
  intros B [H1 H2]. pose (r := r0 stdb).
  apply (proj1 (h_neg stdb B r) (every_true _ H2 r)), (every_true _ H1 r).
Qed.

Lemma indep9 : forall a, ~ proves (fun n => n <> A9 a /\ n <> A11 a) []
  (ax9 a _f _x _y).
Proof.
  intros a H.
  pose (bad := fun b => if ty_eq_dec a b then true else false).
  pose (M := std bool true (fun b => b) (fun b => b) (fun _ => eq_refl) bad).
  assert (Dec : decided M) by apply full_dec.
  assert (Sep : separates M) by apply full_sep.
  assert (All : forall n, n <> A9 a /\ n <> A11 a -> validates M n).
  { intros n Hn. apply std_rest. intros b Hb; unfold bad in Hb.
    destruct (ty_eq_dec a b) as [<- |]; [exact Hn | discriminate]. }
  assert (V : valid M (ax9 a 5 23 24))
    by (intro rho; apply (proves_sound FE M _ _ _ All H); intros ? []).
  pose proof (proj1 (val9 M Dec Sep a 5 23 24 ltac:(lia)) V) as V1.
  destruct (dom_two nat bool 0 1 true false ltac:(lia) ltac:(discriminate) a)
    as [u [v N]].
  destruct (Sep a u) as [f Hf]. specialize (V1 f u Hf).
  assert (B : f (mI M a f) = false).
  { cbn. unfold ch. destruct (eps _ _ _) as [y Hy]; cbn.
    assert (Eb : bad a = true) by (unfold bad; rewrite dec_refl; reflexivity).
    rewrite Eb in Hy. apply Hy. exists v.
    destruct (f v) eqn:Ev; [| reflexivity].
    elim N; symmetry; exact (proj1 (Hf v) Ev). }
  rewrite V1 in B. pose proof (proj2 (Hf u) eq_refl) as T. cbn in T.
  rewrite T in B; discriminate.
Qed.

Lemma indepE : ~ proves every [] (axE _p _q).
Proof.
  intro H.
  pose (M := std (bool * bool) (true, true) fst (fun b => (b, true))
               (fun _ => eq_refl) (fun _ => false)).
  assert (Dec : decided M) by apply full_dec.
  assert (Sep : separates M) by apply full_sep.
  assert (All : forall n, every n -> validates M n)
    by (intros n _; apply std_rest; discriminate).
  assert (V : valid M (axE 15 16))
    by (intro rho; apply (proves_sound FE M _ _ _ All H); intros ? []).
  pose proof (proj1 (valE M Dec Sep 15 16 ltac:(lia)) V) as V1.
  assert (K : (true, true) = (true, false)) by (apply V1; cbn; tauto).
  discriminate.
Qed.

Lemma no26 : forall a, only_o a -> ~ proves every [] (ax26 a _x _y).
Proof.
  intros a Ha H. pose proof (every_true _ H) as V.
  assert (Dec : decided stdb) by apply full_dec.
  assert (Sep : separates stdb) by apply full_sep.
  assert (Fin : forall b, only_o b -> inhabited (finite (D nat bool b))).
  { induction b; cbn; intro Hb.
    - contradiction.
    - exact (inhabits BooleanFinite.finite_bool).
    - destruct Hb as [H1 H2]. destruct (IHb1 H1) as [F1], (IHb2 H2) as [F2].
      exact (inhabits (BooleanFinite.finite_arrow F2 F1 FE)). }
  destruct (Fin (prime a)) as [F]; [cbn; tauto |].
  refine (pigeon _ F (num stdb a) _).
  apply (val26_inj stdb Dec Sep a 23 24); [lia | exact V |].
  intro K. destruct (dom_two nat bool 0 1 true false ltac:(lia)
    ltac:(discriminate) a) as [u [v N]]. apply N, K.
Qed.
End Consistency.

Theorem independence : independence_statement.
Proof.
  intro FE. split; [exact (indep7 FE) | split; [exact (indep8 FE) |]].
  intros CL [eps]. split; [| split].
  - exact (consistent FE CL eps).
  - exact (indep9 FE CL eps).
  - exact (indepE FE CL eps).
Qed.

Theorem no_26_at_o : no_26_at_o_statement.
Proof. intros FE CL [eps] a Ha. exact (no26 FE CL eps a Ha). Qed.

(* ================= Statement 3: the axioms in models =============== *)
(* ================= Statement 6: the deduction theorem ============== *)

Notation occ x b M := (free x b M \/ bound x b M).

(* ---- letters ---- *)
Lemma letter_dec : forall x y b z c,
  (same x z b c /\ letter x y b z c = y) \/
  (~ same x z b c /\ letter x y b z c = z).
Proof.
  intros. destruct (same_dec x z b c) as [S | N].
  - left; split; [exact S |]. destruct S as [-> ->]; apply letter_same.
  - right; split; [exact N | apply letter_other; exact N].
Qed.
Ltac lett := repeat match goal with
  | |- context [letter ?x ?y ?b ?z ?c] =>
      let E := fresh "E" in
      destruct (letter_dec x y b z c) as [[[? ?] E] | [? E]]; rewrite E in *; clear E
  | H : context [letter ?x ?y ?b ?z ?c] |- _ =>
      let E := fresh "E" in
      destruct (letter_dec x y b z c) as [[[? ?] E] | [? E]]; rewrite E in *; clear E
  end; unfold same in *; subst.

Lemma rl_back : forall a (M : tm a) x y b, ~ free y b M -> ~ bound y b M ->
  reletter y x b (reletter x y b M) = M.
Proof.
  assert (LL : forall x y b z c, ~ (y = z /\ b = c) ->
    letter y x b (letter x y b z c) c = z).
  { intros x y b z c N. destruct (letter_dec x y b z c) as [[[-> ->] E] | [N' E]];
      rewrite E; [apply letter_same | apply letter_other; exact N]. }
  intros a M; induction M; intros u w d Hf Hb; cbn in *; try reflexivity.
  - rewrite LL; [reflexivity | tauto].
  - rewrite LL by tauto. rewrite IHM; [reflexivity | | tauto].
    intro F; apply Hf; split; [tauto | exact F].
  - rewrite IHM1, IHM2; tauto.
Qed.

Lemma rl_free : forall a (M : tm a) x y b z c, ~ bound y b M ->
  free z c (reletter x y b M) ->
  (z = y /\ c = b /\ free x b M) \/ (free z c M).
Proof.
  intros a M; induction M; intros u w d z c Hb F; cbn in *; try contradiction.
  - destruct F as [F1 F2]. lett; auto.
  - destruct F as [N F].
    destruct (IHM u w d z c ltac:(tauto) F) as [[-> [-> K]] | K].
    + left; split; [reflexivity | split; [reflexivity |]].
      split; [| exact K]. intros [-> ->]. apply N.
      rewrite letter_same; split; reflexivity.
    + destruct (letter_dec u w d x b) as [[[-> ->] E] | [N' E]]; rewrite E in N.
      * destruct (same_dec z x c b) as [[-> ->] | N2].
        -- left. exfalso.
           assert (Ab : forall a (M : tm a), free x b (reletter x w b M) -> x = w).
           { clear. intros a M; induction M; cbn; intro F; try contradiction.
             - destruct F as [F1 F2]. subst b.
               destruct (letter_dec x w a x0 a) as [[_ E] | [N E]];
                 rewrite E in F1; [exact F1 |].
               elim N; split; [exact F1 | reflexivity].
             - apply IHM, F.
             - destruct F; auto. }
           apply N; split; [exact (Ab _ _ F) | reflexivity].
        -- right; split; assumption.
      * right; split; assumption.
  - destruct F as [F | F]; [destruct (IHM1 u w d z c ltac:(tauto) F)
                           | destruct (IHM2 u w d z c ltac:(tauto) F)]; tauto.
Qed.

Lemma rl_bound : forall a (M : tm a) x y b z c,
  bound z c (reletter x y b M) -> (z = y /\ c = b) \/ bound z c M.
Proof.
  intros a M; induction M; intros u w d z c B; cbn in *; try contradiction.
  - destruct B as [[B1 B2] | B].
    + lett; auto.
    + destruct (IHM _ _ _ _ _ B); tauto.
  - destruct B as [B | B]; [destruct (IHM1 _ _ _ _ _ B) | destruct (IHM2 _ _ _ _ _ B)];
      tauto.
Qed.

Lemma rl_gone : forall a (M : tm a) x y b, x <> y ->
  ~ occ x b (reletter x y b M).
Proof.
  intros a M; induction M; intros u w d N; cbn; try tauto.
  - intros [[E1 E2] | []]. lett; tauto.
  - specialize (IHM u w d N). intros [[_ F] | [[E1 E2] | B]]; try tauto.
    lett; tauto.
  - specialize (IHM1 u w d N). specialize (IHM2 u w d N). tauto.
Qed.

Lemma conv1_sym : forall a (A B : tm a), conv1 A B -> conv1 B A.
Proof.
  induction 1; try (constructor; assumption).
  destruct (Nat.eq_dec x y) as [-> | N].
  - pose proof (rl_back a M y y b H0 H1) as E.
    assert (E' : forall a (M : tm a), reletter y y b M = M).
    { clear. intros a M; induction M; cbn; try congruence; lett; congruence. }
    rewrite E'. rewrite <- (E' _ M) at 2. apply c_I; assumption.
  - rewrite <- (rl_back a M x y b H0 H1) at 2.
    pose proof (rl_gone a M x y b N) as G.
    apply c_I; [| tauto | tauto].
    intro F. destruct (rl_free _ _ _ _ _ _ _ H1 F) as [[_ [_ K]] | K]; tauto.
Qed.

(* ---- conversion as an equivalence ---- *)
Definition cv a : relation (tm a) := clos_refl_sym_trans _ (@conv1 a).
Arguments cv {a}.
#[export] Instance cv_equiv a : Equivalence (@cv a).
Proof.
  split; [intro; apply rst_refl | intros x y; apply rst_sym
         | intros x y z; apply rst_trans].
Qed.
#[export] Instance cv_Ap a b : Proper (cv ==> cv ==> cv) (@Ap a b).
Proof.
  intros F F' HF A A' HA. transitivity (Ap F' A).
  - induction HF; [apply rst_step, c_fun; assumption | reflexivity
                  | symmetry; assumption | etransitivity; eassumption].
  - induction HA; [apply rst_step, c_arg; assumption | reflexivity
                  | symmetry; assumption | etransitivity; eassumption].
Qed.
#[export] Instance cv_L x b a : Proper (cv ==> cv) (@L x b a).
Proof.
  intros M M' H. induction H; [apply rst_step, c_lam; assumption | reflexivity
                  | symmetry; assumption | etransitivity; eassumption].
Qed.
Ltac cong := repeat intro; unfold neqo, exi, iffo, andd, imp, isN, suc, down1,
  eqo, fora, orr, neg;
  repeat match goal with H : cv _ _ |- _ => rewrite H; clear H end; reflexivity.
#[export] Instance cv_neg : Proper (cv ==> cv) neg. Proof. cong. Qed.
#[export] Instance cv_orr : Proper (cv ==> cv ==> cv) orr. Proof. cong. Qed.
#[export] Instance cv_imp : Proper (cv ==> cv ==> cv) imp. Proof. cong. Qed.
#[export] Instance cv_andd : Proper (cv ==> cv ==> cv) andd. Proof. cong. Qed.
#[export] Instance cv_fora x a : Proper (cv ==> cv) (fora x a). Proof. cong. Qed.
#[export] Instance cv_exi x a : Proper (cv ==> cv) (exi x a). Proof. cong. Qed.
#[export] Instance cv_eqo a : Proper (cv ==> cv ==> cv) (@eqo a). Proof. cong. Qed.
#[export] Instance cv_neqo a : Proper (cv ==> cv ==> cv) (@neqo a). Proof. cong. Qed.
#[export] Instance cv_suc a : Proper (cv ==> cv) (@suc a). Proof. cong. Qed.
#[export] Instance cv_isN a : Proper (cv ==> cv) (@isN a). Proof. cong. Qed.
#[export] Instance cv_down a : Proper (cv ==> cv) (@down1 a). Proof. cong. Qed.

Lemma pr_cv : forall Ax G A B, cv A B -> proves Ax G A <-> proves Ax G B.
Proof.
  intros Ax G A B H; induction H.
  - split; intro K; eapply p_conv; try eassumption. apply conv1_sym; assumption.
  - reflexivity.
  - symmetry; assumption.
  - etransitivity; eassumption.
Qed.
#[export] Instance pr_proper Ax G : Proper (cv ==> iff) (proves Ax G).
Proof. intros A B H; apply pr_cv, H. Qed.

(* ---- fresh letters ---- *)
Fixpoint mx {a} (M : tm a) : nat :=
  match M with
  | V x _ => x | L x _ M => x + mx M | Ap F A => mx F + mx A | _ => 0 end.
Lemma mx_occ : forall a (M : tm a) x b, occ x b M -> x <= mx M.
Proof.
  intros a M; induction M; intros u d H; cbn in *; try tauto.
  - destruct H as [[-> _] | []]; lia.
  - destruct H as [[_ F] | [[-> _] | B]]; [| lia |];
      [specialize (IHM u d (or_introl F)) | specialize (IHM u d (or_intror B))]; lia.
  - assert (K : occ u d M1 \/ occ u d M2) by tauto.
    destruct K as [K | K]; [apply IHM1 in K | apply IHM2 in K]; lia.
Qed.
Definition mxG (G : list (tm To)) : nat := list_sum (map mx G).
Lemma mxG_occ : forall G C x b, In C G -> free x b C -> x <= mxG G.
Proof.
  intros G C x b H F. assert (K : x <= mx C) by (apply (mx_occ _ C x b); auto).
  unfold mxG. induction G as [| c G IH]; [destruct H |].
  change (x <= mx c + list_sum (map mx G)).
  destruct H as [-> | H]; [lia | specialize (IH H); lia].
Qed.

(* Every formula converts, by Rule I, to one whose bound letters are >= k. *)
Lemma away : forall k a (M : tm a), exists M', cv M M' /\
  (forall x b, bound x b M' -> k <= x) /\
  (forall x b, free x b M' -> free x b M).
Proof.
  intros k a M; induction M.
  1-5: eexists; split; [reflexivity | cbn; split; [tauto | auto]].
  - destruct IHM as [M' [C [B F]]]. set (y := S (k + x + mx M')).
    assert (Hf : ~ free y b (L x b M')).
    { cbn; intros [_ K]. pose proof (mx_occ _ M' y b (or_introl K)). lia. }
    assert (Hb : ~ bound y b (L x b M')).
    { cbn; intros [[K _] | K]; [lia |].
      pose proof (mx_occ _ M' y b (or_intror K)). lia. }
    exists (reletter x y b (L x b M')). split; [| split].
    + rewrite C. apply rst_step, c_I; try assumption. cbn; tauto.
    + intros z c Hz. cbn in Hz. rewrite letter_same in Hz.
      destruct Hz as [[-> _] | Hz]; [lia |].
      destruct (rl_bound _ _ _ _ _ _ _ Hz) as [[-> _] | K]; [lia | exact (B _ _ K)].
    + intros z c Hz. destruct (rl_free _ _ _ _ _ _ _ Hb Hz) as [[_ [_ [K _]]] | [N K]].
      * tauto.
      * split; [exact N | exact (F _ _ K)].
  - destruct IHM1 as [M1' [C1 [B1 F1]]], IHM2 as [M2' [C2 [B2 F2]]].
    exists (Ap M1' M2'). split; [rewrite C1, C2; reflexivity |]. cbn. split.
    + intros x c [K | K]; eauto.
    + intros x c [K | K]; eauto.
Qed.
(* The form used below: k bounds the free letters, bound letters lie above
   k + 9. *)
Lemma split_at : forall k a (M : tm a), mx M < k -> exists M', cv M M' /\
  (forall x b, bound x b M' -> k + 9 <= x) /\
  (forall x b, free x b M' -> x < k) /\
  (forall x b, free x b M' -> free x b M).
Proof.
  intros k a M H. destruct (away (k + 9) a M) as [M' [C [B F]]].
  exists M'; repeat split; auto. intros x b K.
  pose proof (mx_occ _ M x b (or_introl (F _ _ K))). lia.
Qed.

(* ---- substitution ---- *)
Lemma subst_id : forall a (M : tm a) x b (N : tm b), ~ occ x b M ->
  subst x N M = M.
Proof.
  intros a M; induction M; intros u d N H; cbn in *; try reflexivity.
  - destruct (Nat.eqb_spec u x); [| reflexivity].
    destruct (ty_eq_dec d a); [tauto | reflexivity].
  - rewrite IHM; [reflexivity |]. tauto.
  - rewrite IHM1, IHM2; tauto.
Qed.
Lemma subst_self : forall a (M : tm a) x b, subst x (V x b) M = M.
Proof.
  intros a M; induction M; intros u d; cbn; try reflexivity.
  - destruct (Nat.eqb_spec u x) as [Ex |]; [| reflexivity].
    destruct (ty_eq_dec d a) as [e |]; [| reflexivity].
    destruct e; subst; reflexivity.
  - rewrite IHM; reflexivity.
  - rewrite IHM1, IHM2; reflexivity.
Qed.
Lemma subst_V : forall x b (N : tm b), subst x N (V x b) = N.
Proof. intros; cbn. rewrite Nat.eqb_refl, dec_refl. reflexivity. Qed.
Lemma subst_V' : forall x b (N : tm b) y c, x <> y -> subst x N (V y c) = V y c.
Proof. intros; cbn. destruct (Nat.eqb_spec x y); [contradiction | reflexivity]. Qed.

Lemma beta : forall a b x (M : tm a) (N : tm b), apart x N M ->
  cv (Ap (L x b M) N) (subst x N M).
Proof. intros; apply rst_step, c_II; assumption. Qed.

(* Rule IV' (p. 60), for a letter that is not bound in M. *)
Lemma inst : forall Ax G x b (N : tm b) M,
  (forall C, In C G -> ~ free x b C) -> apart x N M ->
  proves Ax G M -> proves Ax G (subst x N M).
Proof.
  intros Ax G x b N M HG Ap1 H. rewrite <- beta by exact Ap1.
  apply (p_IV Ax G b x (L x b M) N HG); [cbn; tauto |].
  rewrite beta; [rewrite subst_self; exact H |].
  intros z c B. destruct (Ap1 z c B) as [K _]. split; [exact K |].
  cbn; exact K.
Qed.

(* Decide goals about letters. *)
Ltac bust := repeat match goal with
  | H : _ \/ _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : False |- _ => destruct H
  | H : free ?x ?b ?A, K : forall x b, free x b ?A -> _ < _ |- _ => apply K in H
  | H : bound ?x ?b ?A, K : forall x b, bound x b ?A -> _ <= _ |- _ => apply K in H
  end.
Ltac fresh_tac := cbn -[Nat.add] in *; intros; unfold not in *; intros; bust;
  subst; first [lia | congruence | tauto].
Ltac apart_t := let z := fresh "z" in let c := fresh "c" in let B := fresh "B" in
  intros z c B; split; [intros [? ?] | intro]; fresh_tac.
(* Carry out a substitution on a formula made of opaque parts. *)
Lemma subst_Ap : forall x b (N : tm b) a c (F : tm (Tf a c)) A,
  subst x N (Ap F A) = Ap (subst x N F) (subst x N A).
Proof. reflexivity. Qed.
Lemma subst_L : forall x b (N : tm b) y c a (M : tm a),
  subst x N (L y c M) = L y c (subst x N M).
Proof. reflexivity. Qed.
Lemma subst_N : forall x b (N : tm b), subst x N cN = cN.
Proof. reflexivity. Qed.
Lemma subst_A : forall x b (N : tm b), subst x N cA = cA.
Proof. reflexivity. Qed.
Lemma subst_P : forall x b (N : tm b) a, subst x N (cPi a) = cPi a.
Proof. reflexivity. Qed.
Lemma subst_I : forall x b (N : tm b) a, subst x N (cI a) = cI a.
Proof. reflexivity. Qed.
Ltac unf := unfold prime, down1, isN, suc, neqo, eqo, exi, fora, iffo, andd, imp, orr, neg.
Ltac sub := unf;
  repeat (first [ rewrite subst_Ap | rewrite subst_L | rewrite subst_N
                | rewrite subst_A | rewrite subst_P | rewrite subst_I
                | rewrite subst_V | rewrite subst_V' by lia
                | rewrite subst_id by fresh_tac ]).

Section Prp.
Variable Ax : axname -> Prop.
Hypothesis H4 : forall n, upto4 n -> Ax n.
Notation "G |- A" := (proves Ax G A) (at level 70).

Lemma mp : forall G A B, G |- imp A B -> G |- A -> G |- B.
Proof. intros; eapply p_V; eassumption. Qed.

(* Substitute A', B', C' for the letters k, k+1, k+2 of an axiom. *)
Lemma gfresh : forall G k j b C, mxG G < k -> k <= j -> In C G -> ~ free j b C.
Proof. intros G k j b C H1 H2 HC F. pose proof (mxG_occ _ _ _ _ HC F). lia. Qed.

Lemma s1 : forall G A, G |- imp (orr A A) A.
Proof.
  intros G A. set (k := S (mxG G + mx A)).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  rewrite CA. generalize (p_ax Ax G _ _ (H4 A1 I) (v1 k)). unfold ax1; cbv zeta.
  intro H. apply (inst Ax G k To A') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub. auto.
Qed.
Lemma s2 : forall G A B, G |- imp A (orr A B).
Proof.
  intros G A B. set (k := S (mxG G + mx A + mx B)).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  destruct (split_at k _ B ltac:(lia)) as [B' [CB [BB [FB _]]]].
  rewrite CA, CB.
  generalize (p_ax Ax G _ _ (H4 A2 I) (v2 k (k+1) ltac:(lia))).
  unfold ax2; cbv zeta. intro H.
  apply (inst Ax G k To A') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub; intro H.
  apply (inst Ax G (k+1) To B') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub. auto.
Qed.
Lemma s3 : forall G A B, G |- imp (orr A B) (orr B A).
Proof.
  intros G A B. set (k := S (mxG G + mx A + mx B)).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  destruct (split_at k _ B ltac:(lia)) as [B' [CB [BB [FB _]]]].
  rewrite CA, CB.
  generalize (p_ax Ax G _ _ (H4 A3 I) (v3 k (k+1) ltac:(lia))).
  unfold ax3; cbv zeta. intro H.
  apply (inst Ax G k To A') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub; intro H.
  apply (inst Ax G (k+1) To B') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub. auto.
Qed.
Lemma s4 : forall G A B C, G |- imp (imp A B) (imp (orr C A) (orr C B)).
Proof.
  intros G A B C. set (k := S (mxG G + mx A + mx B + mx C)).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  destruct (split_at k _ B ltac:(lia)) as [B' [CB [BB [FB _]]]].
  destruct (split_at k _ C ltac:(lia)) as [C' [CC [BC [FC _]]]].
  rewrite CA, CB, CC.
  generalize (p_ax Ax G _ _ (H4 A4 I)
    (v4 k (k+1) (k+2) ltac:(lia) ltac:(lia) ltac:(lia))).
  unfold ax4; cbv zeta. intro H.
  apply (inst Ax G k To A') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub; intro H.
  apply (inst Ax G (k+1) To B') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub; intro H.
  apply (inst Ax G (k+2) To C') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub. auto.
Qed.

(* ---- propositional calculus, p. 62, "assuming the proof as known" ---- *)
Lemma orc : forall G A B, G |- orr A B -> G |- orr B A.
Proof. intros; eapply mp; [apply s3 | assumption]. Qed.
Lemma inl : forall G A B, G |- A -> G |- orr A B.
Proof. intros; eapply mp; [apply s2 | assumption]. Qed.
Lemma inr : forall G A B, G |- B -> G |- orr A B.
Proof. intros; apply orc, inl; assumption. Qed.
Lemma monr : forall G A B C, G |- imp A B -> G |- orr C A -> G |- orr C B.
Proof. intros G A B C H1 H2. exact (mp _ _ _ (mp _ _ _ (s4 G A B C) H1) H2). Qed.
Lemma syl : forall G A B C, G |- imp A B -> G |- imp B C -> G |- imp A C.
Proof. intros G A B C H1 H2; exact (monr G B C (neg A) H2 H1). Qed.
Lemma idi : forall G A, G |- imp A A.
Proof. intros; eapply syl; [apply s2 | apply s1]. Qed.
Lemma kk : forall G A B, G |- B -> G |- imp A B.
Proof. intros; apply inr; assumption. Qed.
Lemma ii1 : forall G A B, G |- imp A (orr A B).
Proof. exact s2. Qed.
Lemma ii2 : forall G A B, G |- imp B (orr A B).
Proof. intros; eapply syl; [apply s2 | apply s3]. Qed.
Lemma cas : forall G A B C, G |- imp A C -> G |- imp B C -> G |- imp (orr A B) C.
Proof.
  intros G A B C H1 H2.
  eapply syl; [exact (mp _ _ _ (s4 G B C A) H2) |].
  eapply syl; [apply s3 |].
  eapply syl; [exact (mp _ _ _ (s4 G A C C) H1) | apply s1].
Qed.
Lemma ss : forall G A B C, G |- imp A (imp B C) -> G |- imp A B -> G |- imp A C.
Proof.
  intros G A B C H1 H2.
  assert (H3 : G |- imp B (imp A C)).
  { refine (mp _ _ _ _ H1). apply cas.
    - eapply syl; [apply ii1 | apply ii2].
    - apply cas; [apply ii1 |].
      eapply syl; [| apply ii2]. apply ii2. }
  pose proof (syl _ _ _ _ H2 H3) as H5.
  refine (mp _ _ _ _ H5). apply cas; [apply ii1 | apply idi].
Qed.

Hypothesis H6 : forall a, Ax (A6 a).

(* G is G z for a body with fresh bound letters; used for IV and VI. *)
Lemma body : forall G A a (F : tm (Tf To a)) (N : tm a), exists K : tm (Tf To a),
  (forall x b, free x b K -> free x b A \/ free x b F) /\
  (forall N' : tm a, mx N' <= mx N -> cv (Ap K N') (orr A (Ap F N'))) /\
  (Ax (A6 a) -> G |- imp (Ap (cPi a) K) (orr A (Ap (cPi a) F))).
Proof.
  intros G A a F N. set (k := S (mxG G + mx A + mx F + mx N)).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA FA']]]].
  destruct (split_at k _ F ltac:(lia)) as [F' [CF [BF [FF FF']]]].
  exists (L (k+2) a (orr A' (Ap F' (V (k+2) a)))). split; [| split].
  - cbn. intros x b [Nx H]. destruct H as [[[] | H] | [H | H]]; auto. tauto.
  - intros N' HN.
    destruct (split_at k _ N' ltac:(lia)) as [N2 [CN [BN [FN _]]]].
    rewrite CN, CA, CF. rewrite beta by apart_t. sub. reflexivity.
  - intro Ha. rewrite CA, CF.
    generalize (p_ax Ax G _ _ Ha (v6 a k (k+1) (k+2) ltac:(lia))).
    unfold ax6; cbv zeta. intro H.
    apply (inst Ax G k To A') in H;
      [| intros; eapply gfresh; eauto; lia | apart_t].
    revert H; sub; intro H.
    apply (inst Ax G (k+1) (Tf To a) F') in H;
      [| intros; eapply gfresh; eauto; lia | apart_t].
    revert H; sub. auto.
Qed.

Theorem deduct : forall G A B, G ++ [A] |- B -> G |- imp A B.
Proof.
  intros G A B H.
  assert (GG : exists G', G' = G ++ [A]) by eauto. destruct GG as [G' E].
  rewrite <- E in H.
  assert (HI : forall C, In C G -> In C G')
    by (intros; subst; apply in_or_app; auto).
  assert (HA : In A G') by (subst; apply in_or_app; cbn; auto).
  induction H.
  - subst. apply in_app_or in H. destruct H as [H | [<- | []]].
    + apply kk, p_ass, H.
    + apply idi.
  - apply kk. eapply p_ax; eassumption.
  - eapply p_conv; [exact IHproves | apply c_arg; assumption].
  - destruct (body G (neg A) a F (Ap (Ap (V x (Tf (Tf a a) a)) (V x a)) A0))
      as [K [KF [KC _]]].
    unfold imp in *. rewrite <- KC by (cbn; lia).
    apply (p_IV Ax G a x K A0).
    + intros C HC; apply H, HI, HC.
    + intro Fr. apply KF in Fr. cbn in Fr.
      destruct Fr as [[[] | Fr] | Fr]; [exact (H _ HA Fr) | exact (H0 Fr)].
    + rewrite KC by (cbn; lia). exact IHproves.
  - eapply ss; eassumption.
  - destruct (body G (neg A) a F (V x a)) as [K [KF [KC K6]]].
    unfold imp in *. eapply mp; [exact (K6 (H6 a)) |].
    apply (p_VI Ax G a x K).
    + intros C HC; apply H, HI, HC.
    + intro Fr. apply KF in Fr. cbn in Fr.
      destruct Fr as [[[] | Fr] | Fr]; [exact (H _ HA Fr) | exact (H0 Fr)].
    + rewrite KC by lia. exact IHproves.
Qed.
End Prp.

Theorem deduction : deduction_statement.
Proof. intros Ax H4 H6 G A B H. exact (deduct Ax H4 H6 G A B H). Qed.

(* ================= Statement 3: the axioms in models =============== *)
(* ================= Statement 7: the derived theorems ============== *)

(* ---- the closed abbreviations with high bound letters ---- *)
Lemma alpha : forall x y b a (M : tm a), ~ bound x b M -> ~ occ y b M ->
  cv (L x b M) (L y b (subst x (V y b) M)).
Proof.
  intros x y b a M Hx Hy.
  assert (E : forall c (N : tm c), ~ bound x b N ->
    reletter x y b N = subst x (V y b) N).
  { clear. intros c N; induction N; cbn; intro H; try reflexivity.
    - unfold letter. destruct (Nat.eqb x x0); [| reflexivity].
      destruct (ty_eq_dec b a) as [e |]; [destruct e; reflexivity | reflexivity].
    - rewrite letter_other by (unfold same; tauto). rewrite IHN by tauto.
      reflexivity.
    - rewrite IHN1, IHN2 by tauto. reflexivity. }
  rewrite <- E by exact Hx.
  assert (R : reletter x y b (L x b M) = L y b (reletter x y b M))
    by (cbn; rewrite letter_same; reflexivity).
  rewrite <- R. destruct (Nat.eq_dec x y) as [-> | N].
  - assert (E' : forall a (M : tm a), reletter y y b M = M).
    { clear. intros a M; induction M; cbn; try congruence; lett; congruence. }
    rewrite E'. reflexivity.
  - apply rst_step, c_I; cbn.
    + intros [K _]; apply K; split; reflexivity.
    + tauto.
    + intros [[K _] | K]; [congruence | tauto].
Qed.

Definition QK k a : tm (Tf (Tf To a) a) :=
  L (k+1) a (L (k+2) a (fora k (Tf To a)
    (imp (Ap (V k (Tf To a)) (V (k+1) a)) (Ap (V k (Tf To a)) (V (k+2) a))))).
Definition ZK k a : tm (prime a) := L k (Tf a a) (L (k+1) a (V (k+1) a)).
Definition SK k a : tm (Tf (prime a) (prime a)) :=
  L (k+2) (prime a) (L k (Tf a a) (L (k+1) a
    (Ap (V k (Tf a a)) (Ap (Ap (V (k+2) (prime a)) (V k (Tf a a))) (V (k+1) a))))).
Definition NK k a : tm (Tf To (prime a)) :=
  L (k+5) (prime a) (fora (k+3) (Tf To (prime a))
    (imp (Ap (V (k+3) (Tf To (prime a))) (ZK k a))
      (imp (fora (k+4) (prime a)
              (imp (Ap (V (k+3) (Tf To (prime a))) (V (k+4) (prime a)))
                   (Ap (V (k+3) (Tf To (prime a)))
                       (Ap (SK k a) (V (k+4) (prime a))))))
           (Ap (V (k+3) (Tf To (prime a))) (V (k+5) (prime a)))))).

Ltac alph y := etransitivity; [apply (alpha _ y); fresh_tac |]; sub.
Lemma cvQ : forall k a, 30 <= k -> cv (Q a) (QK k a).
Proof.
  intros k a Hk. unfold Q, QK. alph (k+1). apply cv_L. alph (k+2). apply cv_L.
  apply cv_Ap; [reflexivity |]. alph k. reflexivity.
Qed.
Lemma cvZ : forall k a, 30 <= k -> cv (zero a) (ZK k a).
Proof.
  intros k a Hk. unfold zero, ZK. alph k. apply cv_L. alph (k+1). reflexivity.
Qed.
Lemma cvS : forall k a, 30 <= k -> cv (Su a) (SK k a).
Proof.
  intros k a Hk. unfold Su, SK. alph (k+2). apply cv_L. alph k. apply cv_L.
  alph (k+1). reflexivity.
Qed.
Lemma cvN : forall k a, 30 <= k -> cv (NN a) (NK k a).
Proof.
  intros k a Hk. unfold NN, NK, suc. rewrite (cvZ k a Hk), (cvS k a Hk).
  unfold ZK, SK.
  alph (k+5). apply cv_L. apply cv_Ap; [reflexivity |]. alph (k+3). apply cv_L.
  apply cv_Ap; [reflexivity |]. apply cv_Ap; [| reflexivity].
  apply cv_Ap; [reflexivity |]. apply cv_Ap; [reflexivity |].
  apply cv_Ap; [reflexivity |]. alph (k+4). reflexivity.
Qed.

(* Prove a conversion: raise the letters of the closed abbreviations, then
   reduce.  Opaque parts must come from split_at k. *)
Ltac hi k := unf;
  repeat first [ rewrite (cvQ k) by lia | rewrite (cvN k) by lia
               | rewrite (cvZ k) by lia | rewrite (cvS k) by lia ];
  unfold QK, NK, ZK, SK; unf.
Ltac red1 := rewrite beta by apart_t; sub.
Ltac cvt k := hi k; repeat red1; reflexivity.
Ltac spl k A := let A' := fresh A "'" in let C := fresh "C" in
  let B := fresh "B" in let F := fresh "F" in
  destruct (split_at k _ A ltac:(cbn [mx] in *; lia)) as [A' [C [B [F _]]]];
  rewrite !C; clear C.

Lemma cv_zero : forall a F Z, cv (Ap (Ap (zero a) F) Z) Z.
Proof.
  intros. set (k := S (30 + mx F + mx Z)). spl k F. spl k Z. cvt k.
Qed.
Lemma cv_S : forall a (A : tm (prime a)) F Z,
  cv (Ap (Ap (suc A) F) Z) (Ap F (Ap (Ap A F) Z)).
Proof.
  intros. set (k := S (30 + mx A + mx F + mx Z)). spl k A. spl k F. spl k Z.
  cvt k.
Qed.
Lemma down_0 : forall a, cv (down1 (zero (prime a))) (zero a).
Proof. intro; apply cv_zero. Qed.
Lemma down_S : forall a (A : tm (prime (prime a))),
  cv (down1 (suc A)) (suc (down1 A)).
Proof. intros; apply cv_S. Qed.

Section Rules.
Variable Ax : axname -> Prop.
Hypothesis H4 : forall n, upto4 n -> Ax n.
Notation "G ||- A" := (proves Ax G A) (at level 70).

Lemma nn1 : forall G A, G ||- imp A (neg (neg A)).
Proof. intros. exact (orc Ax H4 _ _ _ (idi Ax H4 G (neg A))). Qed.
Lemma contra : forall G A B, G ||- imp A B -> G ||- imp (neg B) (neg A).
Proof.
  intros G A B H. apply (orc Ax H4).
  exact (monr Ax H4 G B (neg (neg B)) (neg A) (nn1 G B) H).
Qed.
Lemma nn2 : forall G A, G ||- imp (neg (neg A)) A.
Proof.
  intros. apply (orc Ax H4). eapply (monr Ax H4); [apply nn1 |].
  apply (orc Ax H4), (idi Ax H4).
Qed.
Lemma nin : forall G A B, G ||- imp A B -> G ||- imp A (neg B) -> G ||- neg A.
Proof.
  intros G A B H1 H2. eapply mp; [apply (s1 Ax H4) |].
  exact (syl Ax H4 _ _ _ _ H2 (contra _ _ _ H1)).
Qed.
Lemma efq : forall G A B, G ||- A -> G ||- neg A -> G ||- B.
Proof. intros G A B H1 H2. eapply mp; [apply (inl Ax H4), H2 | exact H1]. Qed.
Lemma and1 : forall G A B, G ||- imp (andd A B) A.
Proof.
  intros. eapply (syl Ax H4); [| apply nn2]. apply contra, (ii1 Ax H4).
Qed.
Lemma and2 : forall G A B, G ||- imp (andd A B) B.
Proof.
  intros. eapply (syl Ax H4); [| apply nn2]. apply contra, (ii2 Ax H4).
Qed.
Lemma andi : forall G C A B, G ||- imp C A -> G ||- imp C B -> G ||- imp C (andd A B).
Proof.
  intros G C A B H1 H2. eapply (syl Ax H4); [apply nn1 |]. apply contra.
  apply (cas Ax H4); apply contra; assumption.
Qed.

(* ---- equality: only 1-4 and Rule VI ---- *)
Lemma eq_cv : forall a (A B : tm a) k, 30 + mx A + mx B < k ->
  cv (eqo A B) (Ap (cPi _) (L k (Tf To a)
    (imp (Ap (V k (Tf To a)) A) (Ap (V k (Tf To a)) B)))).
Proof.
  intros a A B k Hk. spl k A. spl k B. cvt k.
Qed.
Lemma eq_i : forall G a (A B : tm a),
  (forall w, 30 + mxG G + mx A + mx B < w ->
     G ||- imp (Ap (V w (Tf To a)) A) (Ap (V w (Tf To a)) B)) ->
  G ||- eqo A B.
Proof.
  intros G a A B H. set (w := S (30 + mxG G + mx A + mx B)).
  rewrite (eq_cv a A B w) by lia. apply (p_VI Ax G (Tf To a) w).
  - intros C HC. apply (gfresh G w); [lia | lia | exact HC].
  - cbn; tauto.
  - specialize (H w ltac:(lia)). revert H.
    destruct (away (S w) _ A) as [A' [CA [BA FA]]].
    destruct (away (S w) _ B) as [B' [CB [BB FB]]].
    rewrite CA, CB. rewrite beta; [rewrite subst_self; auto |].
    intros z c Hz. cbn in Hz.
    assert (S w <= z).
    { repeat match goal with
        | H : _ \/ _ |- _ => destruct H | H : False |- _ => destruct H end; eauto. }
    split; [intros [? ?]; lia | cbn; intros [? ?]; lia].
Qed.
(* Rule VI', p. 60, for a letter not bound in B; and its converse form. *)
Lemma self_cv : forall x b (B : tm To), ~ bound x b B -> cv (Ap (L x b B) (V x b)) B.
Proof.
  intros x b B H. rewrite beta; [rewrite subst_self; reflexivity |].
  intros z c Hz. split.
  - intros [-> ->]; exact (H Hz).
  - cbn. intros [-> ->]; exact (H Hz).
Qed.
Lemma fora_i : forall G x b B, (forall C, In C G -> ~ free x b C) ->
  ~ bound x b B -> G ||- B -> G ||- fora x b B.
Proof.
  intros G x b B HG Hb H. apply (p_VI Ax G b x); [exact HG | cbn; tauto |].
  rewrite self_cv by exact Hb. exact H.
Qed.
Lemma eq_refl' : forall G a (A : tm a), G ||- eqo A A.
Proof. intros. apply eq_i. intros; apply (idi Ax H4). Qed.
End Rules.

Section Rules6.
Variable Ax : axname -> Prop.
Hypothesis H16 : forall n, upto6 n -> Ax n.
Notation "G ||- A" := (proves Ax G A) (at level 70).
Lemma H4 : forall n, upto4 n -> Ax n.
Proof. intros n H; apply H16; destruct n; cbn in *; tauto. Qed.
Lemma H6 : forall a, Ax (A6 a).
Proof. intro; apply H16; exact I. Qed.
Lemma ded : forall G A B, G ++ [A] ||- B -> G ||- imp A B.
Proof. exact (deduct Ax H4 H6). Qed.

Lemma alle : forall G a (F : tm (Tf To a)) N, G ||- Ap (cPi a) F -> G ||- Ap F N.
Proof.
  intros G a F N H. eapply mp; [| exact H]. clear H.
  set (k := S (mxG G + mx F + mx N)). spl k F. spl k N.
  generalize (p_ax Ax G _ _ (H16 (A5 a) I) (v5 a k (k+1))). unfold ax5; cbv zeta.
  intro H. apply (inst Ax G k (Tf To a) F') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub; intro H.
  apply (inst Ax G (k+1) a N') in H;
    [| intros; eapply gfresh; eauto; lia | apart_t].
  revert H; sub. auto.
Qed.
Lemma alle' : forall G a F N B, G ||- Ap (cPi a) F -> cv (Ap F N) B -> G ||- B.
Proof. intros G a F N B H E. rewrite <- E. apply alle, H. Qed.
(* Generalization on the right of an implication, or alone. *)
Lemma impall : forall G A a x (F : tm (Tf To a)),
  mxG G + mx A + mx F < x -> G ||- imp A (Ap F (V x a)) ->
  G ||- imp A (Ap (cPi a) F).
Proof.
  intros G A a x F Hx H.
  destruct (body Ax G (neg A) a F (V x a)) as [K [KF [KC K6]]].
  unfold imp in *. eapply mp; [exact (K6 (H6 a)) |]. apply (p_VI Ax G a x K).
  - intros C HC; apply (gfresh G x); [lia | lia | exact HC].
  - intro Fr. apply KF in Fr. destruct Fr as [Fr | Fr];
      [pose proof (mx_occ _ _ _ _ (or_introl Fr)) as E; cbn in E; lia
      | pose proof (mx_occ _ _ _ _ (or_introl Fr)); lia].
  - rewrite KC by lia. exact H.
Qed.
Lemma alli : forall G a x (F : tm (Tf To a)), mxG G + mx F < x ->
  G ||- Ap F (V x a) -> G ||- Ap (cPi a) F.
Proof.
  intros G a x F Hx H. apply (p_VI Ax G a x F); [| | exact H].
  - intros C HC; apply (gfresh G x); [lia | lia | exact HC].
  - intro Fr. pose proof (mx_occ _ _ _ _ (or_introl Fr)); lia.
Qed.
Lemma exi_i : forall G x a B N B', cv (Ap (L x a (neg B)) N) (neg B') ->
  G ||- B' -> G ||- exi x a B.
Proof.
  intros G x a B N B' E H. unfold exi.
  apply (nin Ax H4 G _ B'); [apply (kk Ax H4), H |].
  apply ded. eapply alle'; [| exact E]. apply p_ass, in_or_app; cbn; auto.
Qed.
Lemma exi_e : forall G x a B y B' C,
  cv (Ap (L x a (neg B)) (V y a)) (neg B') ->
  mxG G + mx C + mx (L x a (neg B)) < y ->
  G ||- exi x a B -> G ||- imp B' C -> G ||- C.
Proof.
  intros G x a B y B' C E Hy H1 H2.
  assert (K : G ||- imp (neg C) (fora x a (neg B))).
  { apply (impall G (neg C) a y); [cbn in *; lia |]. rewrite E.
    apply (contra Ax H4), H2. }
  eapply mp; [apply (nn2 Ax H4) |]. eapply mp; [| exact H1].
  apply (contra Ax H4), K.
Qed.

(* ---- equality, with 5 ---- *)
Lemma eq_w : forall G a (A B : tm a) F, G ||- eqo A B ->
  G ||- imp (Ap F A) (Ap F B).
Proof.
  intros G a A B F H. set (k := S (30 + mx A + mx B + mx F)).
  rewrite (eq_cv a A B k) in H by lia. eapply alle'; [exact H |].
  spl k A. spl k B. instantiate (1 := F). spl k F. cvt k.
Qed.
Lemma eq_e : forall G a (A B : tm a) F, G ||- eqo A B -> G ||- Ap F A -> G ||- Ap F B.
Proof. intros; eapply mp; [apply eq_w; eassumption | assumption]. Qed.
Lemma eq_sym' : forall G a (A B : tm a), G ||- eqo A B -> G ||- eqo B A.
Proof.
  intros G a A B H. apply (eq_i Ax). intros w Hw. set (k := S w).
  pose (F := fun A' : tm a => L (k+6) a
    (imp (Ap (V w (Tf To a)) (V (k+6) a)) (Ap (V w (Tf To a)) A'))).
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  assert (E : forall N, mx N < k -> cv (Ap (F A') N)
    (imp (Ap (V w (Tf To a)) N) (Ap (V w (Tf To a)) A))).
  { intros N HN. rewrite CA. spl k N. unfold F. cvt k. }
  rewrite <- E by lia. apply (eq_e G a A B _ H). rewrite E by lia.
  apply (idi Ax H4).
Qed.
Lemma eq_trans' : forall G a (A B C : tm a),
  G ||- eqo A B -> G ||- eqo B C -> G ||- eqo A C.
Proof.
  intros G a A B C H1 H2. apply (eq_i Ax). intros w _.
  eapply (syl Ax H4); apply eq_w; eassumption.
Qed.
Lemma eq_arg : forall G a b (F : tm (Tf b a)) (A B : tm a),
  G ||- eqo A B -> G ||- eqo (Ap F A) (Ap F B).
Proof.
  intros G a b F A B H. apply (eq_i Ax). intros w Hw. cbn [mx] in Hw.
  set (k := S w). destruct (split_at k _ F ltac:(lia)) as [F' [CF [BF [FF _]]]].
  pose (K := L (k+6) a (Ap (V w (Tf To b)) (Ap F' (V (k+6) a)))).
  assert (E : forall N, mx N < k -> cv (Ap K N) (Ap (V w (Tf To b)) (Ap F N))).
  { intros N HN. rewrite CF. spl k N. unfold K. cvt k. }
  rewrite <- !E by lia. apply eq_w, H.
Qed.
Lemma eq_fun : forall G a b (F F0 : tm (Tf b a)) (A : tm a),
  G ||- eqo F F0 -> G ||- eqo (Ap F A) (Ap F0 A).
Proof.
  intros G a b F F0 A H. apply (eq_i Ax). intros w Hw. cbn [mx] in Hw.
  set (k := S w). destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  pose (K := L (k+6) (Tf b a) (Ap (V w (Tf To b)) (Ap (V (k+6) (Tf b a)) A'))).
  assert (E : forall N, mx N < k -> cv (Ap K N) (Ap (V w (Tf To b)) (Ap N A))).
  { intros N HN. rewrite CA. spl k N. unfold K. cvt k. }
  rewrite <- !E by lia. apply eq_w, H.
Qed.

(* ---- the numerals ---- *)
Lemma N_cv : forall a (A : tm (prime a)) k, 30 + mx A < k ->
  cv (isN A) (fora (k+3) (Tf To (prime a))
    (imp (Ap (V (k+3) (Tf To (prime a))) (zero a))
      (imp (fora (k+4) (prime a)
              (imp (Ap (V (k+3) (Tf To (prime a))) (V (k+4) (prime a)))
                   (Ap (V (k+3) (Tf To (prime a))) (suc (V (k+4) (prime a))))))
           (Ap (V (k+3) (Tf To (prime a))) A)))).
Proof. intros a A k Hk. spl k A. cvt k. Qed.

(* Induction in the form used below (24 and VIII, p. 64). *)
Lemma Su_closed : forall x b a, ~ free x b (Su a).
Proof. intros x b a; cbn; tauto. Qed.
Lemma NN_closed : forall x b a, ~ free x b (NN a).
Proof. intros x b a; cbn; tauto. Qed.
Lemma N_imp : forall G a (A : tm (prime a)) F y,
  (forall C, In C G -> ~ free y (prime a) C) -> ~ free y (prime a) F ->
  G ||- Ap F (zero a) ->
  G ||- imp (Ap F (V y (prime a))) (Ap F (suc (V y (prime a)))) ->
  G ||- imp (isN A) (Ap F A).
Proof.
  intros G a A F y HG HF H0 HS. set (k := S (30 + mxG G + mx A + mx F + y)).
  assert (Hk : 30 + mx A < k /\ y < k /\ mx F < k) by lia. clearbody k.
  destruct Hk as [Hk1 [Hk2 Hk3]].
  destruct (split_at k _ F ltac:(lia)) as [F' [CF [BF [FF FF']]]].
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  pose (St := L (k+4) (prime a) (imp (Ap F' (V (k+4) (prime a)))
                         (Ap F' (suc (V (k+4) (prime a)))))).
  assert (K1 : G ||- imp (isN A) (imp (Ap F (zero a))
                 (imp (Ap (cPi _) St) (Ap F A)))).
  { apply ded. eapply alle'.
    - apply (proj1 (pr_cv _ _ _ _ (N_cv a A k ltac:(lia)))).
      apply p_ass, in_or_app; cbn; auto.
    - rewrite CA. instantiate (1 := F). rewrite !CF. unfold St. cvt k. }
  assert (K2 : G ||- Ap (cPi _) St).
  { apply (p_VI Ax G _ y); [exact HG | |].
    - unfold St. cbn -[Su]. intros [_ K].
      pose proof (Su_closed y (prime a) a).
      repeat match type of K with
        | _ \/ _ => destruct K as [K | K] | False => destruct K end;
        try contradiction; try lia; exact (HF (FF' _ _ K)).
    - assert (E : cv (Ap St (V y (prime a)))
        (imp (Ap F (V y (prime a))) (Ap F (suc (V y (prime a)))))).
      { rewrite !CF. unfold St. cvt k. }
      rewrite E. exact HS. }
  eapply (ss Ax H4); [eapply (ss Ax H4); [exact K1 |] |]; apply (kk Ax H4);
    assumption.
Qed.

Lemma ss2 : forall G X Y B C, G ||- imp X (imp Y (imp B C)) ->
  G ||- imp X (imp Y B) -> G ||- imp X (imp Y C).
Proof.
  intros G X Y B C H1 H2.
  assert (T : G ||- imp (imp Y (imp B C)) (imp (imp Y B) (imp Y C))).
  { apply ded, ded, ded. set (P := imp Y (imp B C)). set (R := imp Y B).
    assert (Hy : ((G ++ [P]) ++ [R]) ++ [Y] ||- Y)
      by (apply p_ass; rewrite !in_app_iff; cbn; auto).
    apply (mp Ax _ B); apply (mp Ax _ Y); try exact Hy;
      apply p_ass; rewrite !in_app_iff; unfold P, R; cbn; tauto. }
  eapply (ss Ax H4); [| exact H2]. eapply (syl Ax H4); [exact H1 | exact T].
Qed.

(* 22 and 23, p. 64. *)
Lemma N0 : forall G a, G ||- isN (zero a).
Proof.
  intros G a. set (k := S (30 + mxG G + mx (zero a))).
  rewrite (N_cv a (zero a) k) by lia. apply (fora_i Ax).
  - intros C HC; apply (gfresh G (k+3)); [lia | lia | exact HC].
  - intro B. cbn in B. fresh_tac.
  - apply ded, (kk Ax H4), p_ass, in_or_app; cbn; auto.
Qed.
Lemma NS : forall G a (A : tm (prime a)), G ||- isN A -> G ||- isN (suc A).
Proof.
  intros G a A. set (k := S (30 + mxG G + mx (suc A))).
  assert (Hk : 30 + mx (suc A) < k /\ mxG G < k) by lia. clearbody k.
  destruct Hk as [Hk1 Hk2].
  assert (Hk3 : 30 + mx A < k) by (cbn in Hk1; lia).
  rewrite (N_cv a (suc A) k), (N_cv a A k) by assumption.
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  unfold suc at 2. rewrite CA. fold (suc A'). intro H.
  apply (fora_i Ax).
  - intros C HC; apply (gfresh G (k+3)); [lia | lia | exact HC].
  - intro B. cbn in B. fresh_tac.
  - eapply ss2; [| eapply alle'; [exact H | apply self_cv; intro B; cbn in B; fresh_tac]].
    apply (kk Ax H4), ded. eapply alle'.
    + apply p_ass, in_or_app; right; left; reflexivity.
    + instantiate (1 := A'). cvt k.
Qed.
Lemma NSi : forall G a (A : tm (prime a)), G ||- imp (isN A) (isN (suc A)).
Proof. intros. apply ded, NS, p_ass, in_or_app; cbn; auto. Qed.

Lemma N_ind : forall G a (A : tm (prime a)) F y,
  (forall C, In C G -> ~ free y (prime a) C) -> ~ free y (prime a) F ->
  G ||- Ap F (zero a) ->
  G ||- imp (isN (V y (prime a)))
          (imp (Ap F (V y (prime a))) (Ap F (suc (V y (prime a))))) ->
  G ||- imp (isN A) (Ap F A).
Proof.
  intros G a A F y HG HF H0 HS. set (k := S (500 + mx A + mx F + y)).
  assert (Hk : 500 + mx A < k /\ 500 + y < k /\ mx F < k) by lia. clearbody k.
  destruct Hk as [Hk1 [Hk2 Hk3]].
  destruct (split_at k _ F ltac:(lia)) as [F' [CF [BF [FF FF']]]].
  pose (K := L (k+6) (prime a) (andd (isN (V (k+6) (prime a)))
                                     (Ap F' (V (k+6) (prime a))))).
  assert (E : forall N, mx N < k -> cv (Ap K N) (andd (isN N) (Ap F N))).
  { intros N HN. rewrite CF. spl k N. unfold K. cvt k. }
  assert (H : G ||- imp (isN A) (Ap K A)).
  { apply (N_imp G a A K y HG).
    - unfold K. intros [_ Fr]. cbn -[NN] in Fr.
      pose proof (NN_closed y (prime a) a).
      repeat match type of Fr with
        | _ \/ _ => destruct Fr as [Fr | Fr] | False => destruct Fr end;
        try contradiction; try lia; exact (HF (FF' _ _ Fr)).
    - rewrite E by (cbn; lia).
      refine (mp Ax _ _ _ (andi Ax H4 G (isN (zero a)) _ _ _ _) (N0 G a));
        apply (kk Ax H4); [apply N0 | exact H0].
    - rewrite !E by (cbn; lia). apply (andi Ax H4).
      + eapply (syl Ax H4); [apply (and1 Ax H4) | apply NSi].
      + eapply (ss Ax H4); [eapply (syl Ax H4); [apply (and1 Ax H4) | exact HS]
                           | apply (and2 Ax H4)]. }
  rewrite E in H by lia. eapply (syl Ax H4); [exact H | apply (and2 Ax H4)].
Qed.
End Rules6.

(* ================= Statement 3: the axioms in models =============== *)
(* ---- closed abbreviations, and freshness of letters in contexts ---- *)
Lemma Q_closed : forall x b a, ~ free x b (Q a).
Proof. intros x b a; cbn; tauto. Qed.
Lemma zero_closed : forall x b a, ~ free x b (zero a).
Proof. intros x b a; cbn; tauto. Qed.
Ltac closed_tac := repeat match goal with
  | H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H
  | H : False |- _ => destruct H
  | H : free _ _ (Q _) |- _ => destruct (Q_closed _ _ _ H)
  | H : free _ _ (zero _) |- _ => destruct (zero_closed _ _ _ H)
  | H : free _ _ (Su _) |- _ => destruct (Su_closed _ _ _ H)
  | H : free _ _ (NN _) |- _ => destruct (NN_closed _ _ _ H)
  | H : free ?x ?b ?A, K : forall x b, free x b ?A -> _ < _ |- _ => apply K in H
  | H : free _ _ _ |- _ => apply or_introl with (B := bound _ _ _) in H; apply mx_occ in H
  end; try lia; try congruence.
Ltac nofree := let H := fresh "Fr" in intro H; cbn -[Q zero Su NN Nat.add] in H;
  closed_tac.
(* x is not free in any member of the context. *)
Ltac ctx := let C := fresh "C" in let H := fresh "H" in intros C H;
  repeat (apply in_app_or in H; destruct H as [H | H];
          [| destruct H as [<- | []]; nofree]);
  first [ destruct H; fail
        | let F := fresh in intro F; pose proof (mxG_occ _ _ _ _ H F); lia ].
Ltac hyp := apply p_ass; rewrite ?in_app_iff; cbn [In]; tauto.

Ltac setG := match goal with |- proves _ ?G _ => set (Gc := G) end.

Section Rules7.
Variable Ax : axname -> Prop.
Hypothesis H16 : forall n, upto6 n -> Ax n.
Notation "G ||- A" := (proves Ax G A) (at level 70).
Let H4 := H4 Ax H16.
Local Notation ded := (ded Ax H16).

Lemma cnv : forall G A B, cv A B -> G ||- A -> G ||- B.
Proof. intros G A B E H. exact (proj1 (pr_cv _ _ _ _ E) H). Qed.
Lemma exi_imp : forall G x a B y B' C,
  cv (Ap (L x a (neg B)) (V y a)) (neg B') ->
  mxG G + mx C + mx (L x a (neg B)) < y ->
  G ||- imp B' C -> G ||- imp (exi x a B) C.
Proof.
  intros G x a B y B' C E Hy H.
  assert (K : G ||- imp (neg C) (fora x a (neg B))).
  { apply (impall Ax H16 G (neg C) a y); [cbn in *; lia |]. rewrite E.
    apply (contra Ax H4), H. }
  eapply (syl Ax H4); [apply (contra Ax H4), K | apply (nn2 Ax H4)].
Qed.

Lemma cvK : forall a b y z (N : tm b), y <> z ->
  cv (Ap (L y b (V z a)) N) (V z a).
Proof.
  intros a b y z N Hy. rewrite beta by apart_t. sub. reflexivity.
Qed.

(* Two different members, eliminated: 27 in use. *)
Lemma two_use : forall G a C, G ||- th27 a ->
  (forall z t, mxG G + mx C + 500 < z -> z < t ->
     G ||- imp (neqo (V z a) (V t a)) C) -> G ||- C.
Proof.
  intros G a C H27 H. eapply mp; [| exact H27]. unfold th27.
  set (z := S (mxG G + mx C + 500)). set (t := z + z).
  assert (Hz : mxG G + mx C + 500 < z) by lia. assert (Ht : t = z + z) by reflexivity.
  specialize (H z t Hz ltac:(lia)). clearbody t z.
  apply (exi_imp G 23 a _ z (exi 24 a (neqo (V z a) (V 24 a)))).
  - cvt (z + 20).
  - cbn; lia.
  - apply (exi_imp G 24 a _ t (neqo (V z a) (V t a))).
    + cvt (z + 20).
    + cbn; lia.
    + exact H.
Qed.

Section Two.
Hypothesis H7 : Ax A7.

(* 27, p. 65, by recursion on the type. *)
Lemma two : forall a G, G ||- th27 a.
Proof.
  induction a as [| | a IHa b _]; intro G.
  - apply (p_ax Ax G A7); [exact H7 |].
    exact (v7 23 24 ltac:(discriminate)).
  - set (T := imp (V 0 To) (V 0 To)).
    assert (HT : forall G, G ||- T) by (intro; apply (idi Ax H4)).
    apply (exi_i Ax H16 G _ _ _ T (exi 24 To (neqo T (V 24 To)))).
    { unfold T. cvt 40. }
    apply (exi_i Ax H16 G _ _ _ (neg T) (neqo T (neg T))).
    { unfold T. cvt 40. }
    apply (nin Ax H4 G _ T); [apply (kk Ax H4), HT |]. apply ded.
    set (J := L 40 To (V 40 To)).
    assert (E : forall N, cv (Ap J N) N).
    { intro N. unfold J. rewrite beta by apart_t. sub. reflexivity. }
    apply (cnv _ _ _ (E (neg T))). eapply (eq_e Ax H16); [hyp |].
    apply (cnv _ _ _ (symmetry (E T))), HT.
  - apply (two_use G a _ (IHa G)). intros z t Hz Ht.
    set (y := S t). assert (Hy : t < y) by lia. clearbody y.
    apply ded.
    apply (exi_i Ax H16 _ _ _ _ (L y b (V z a))
             (exi 24 (Tf a b) (neqo (L y b (V z a)) (V 24 (Tf a b))))).
    { cvt (y + 1). }
    apply (exi_i Ax H16 _ _ _ _ (L y b (V t a))
             (neqo (L y b (V z a)) (L y b (V t a)))).
    { cvt (y + 1). }
    apply (nin Ax H4 _ _ (eqo (V z a) (V t a))); [| apply (kk Ax H4); hyp].
    apply ded. setG.
    apply (cnv _ (eqo (Ap (L y b (V z a)) (V 0 b)) (Ap (L y b (V t a)) (V 0 b)))).
    { rewrite !cvK by lia. reflexivity. }
    apply (eq_fun Ax H16). unfold Gc; hyp.
Qed.

(* 28, p. 65. *)
Lemma S_ne0 : forall G a (A : tm (prime a)), G ||- neqo (suc A) (zero a).
Proof.
  intros G a A. apply (two_use G a _ (two a G)). intros z t Hz Ht.
  set (y := S t). assert (Hy : t < y) by lia. clearbody y.
  apply ded. apply (nin Ax H4 _ _ (eqo (V z a) (V t a))); [| apply (kk Ax H4); hyp].
  apply ded. set (K := L y a (V z a)).
  assert (E1 : cv (Ap (Ap (suc A) K) (V t a)) (V z a)).
  { rewrite cv_S. unfold K. apply cvK. lia. }
  assert (E2 : cv (Ap (Ap (zero a) K) (V t a)) (V t a)) by apply cv_zero.
  setG. apply (cnv _ _ _ (cv_eqo _ _ _ E1 _ _ E2)).
  apply (eq_fun Ax H16), (eq_fun Ax H16). unfold Gc; hyp.
Qed.
End Two.

(* 29, p. 65. *)
Lemma down_N : forall G a (A : tm (prime (prime a))),
  G ||- imp (isN A) (isN (down1 A)).
Proof.
  intros G a A. set (k := S (500 + mxG G + mx A)).
  assert (Hk : 500 + mxG G + mx A < k) by lia. clearbody k.
  pose (F := L (k+6) (prime (prime a)) (isN (down1 (V (k+6) (prime (prime a)))))).
  assert (E : forall N, mx N < k -> cv (Ap F N) (isN (down1 N))).
  { intros N HN. spl k N. unfold F. cvt k. }
  assert (E' : cv (Ap F (V (k+7) (prime (prime a)))) (isN (down1 (V (k+7) (prime (prime a)))))).
  { unfold F. cvt (k+20). }
  assert (E2 : cv (Ap F (suc (V (k+7) (prime (prime a))))) (isN (down1 (suc (V (k+7) (prime (prime a))))))).
  { unfold F. cvt (k+20). }
  rewrite <- (E A) by lia. apply (N_ind Ax H16 G _ A F (k+7)).
  - ctx.
  - unfold F; nofree.
  - rewrite E by (cbn; lia). rewrite down_0. apply (N0 Ax H16).
  - apply (kk Ax H4). rewrite E', E2, down_S. apply (NSi Ax H16).
Qed.

Section Peano.
Hypothesis H7 : Ax A7.

Definition P26 a := forall G (A B : tm (prime a)),
  G ||- isN A -> G ||- isN B -> G ||- eqo (suc A) (suc B) -> G ||- eqo A B.
Definition inj30 {a} (N B : tm (prime (prime a))) : tm To :=
  imp (eqo (down1 N) (down1 B)) (eqo N B).
Definition P30 a := forall G (A B : tm (prime (prime a))),
  G ||- imp (isN A) (imp (isN B) (inj30 A B)).

(* (2), p. 66. *)
Lemma step2 : forall a, P26 a -> P30 a -> P26 (prime a).
Proof.
  intros a H26 H30 G A B HA HB H.
  eapply mp; [eapply mp; [eapply mp; [apply H30 | exact HA] | exact HB] |].
  apply H26.
  - eapply mp; [apply down_N | exact HA].
  - eapply mp; [apply down_N | exact HB].
  - rewrite <- !down_S. apply (eq_fun Ax H16), (eq_fun Ax H16), H.
Qed.

Lemma inner : forall G a (N B : tm (prime (prime a))) y,
  (forall C, In C G -> ~ free y (prime (prime a)) C) -> ~ free y (prime (prime a)) N ->
  G ||- inj30 N (zero _) ->
  G ||- imp (isN (V y (prime (prime a)))) (imp (inj30 N (V y (prime (prime a)))) (inj30 N (suc (V y (prime (prime a)))))) ->
  G ||- imp (isN B) (inj30 N B).
Proof.
  intros G a N B y HG HN H0 HS.
  set (k := S (500 + mx N + mx B + y)).
  assert (Hk : 500 + mx N + mx B + y < k) by lia. clearbody k.
  destruct (split_at k _ N ltac:(lia)) as [N' [CN [BN [FN FN']]]].
  pose (F := L (k+6) (prime (prime a)) (inj30 N' (V (k+6) (prime (prime a))))).
  assert (E : forall M, mx M < k -> cv (Ap F M) (inj30 N M)).
  { intros M HM. unfold inj30. rewrite CN. spl k M. unfold F, inj30. cvt k. }
  rewrite <- (E B) by lia. apply (N_ind Ax H16 G _ B F y HG).
  - unfold F, inj30. assert (~ free y (prime (prime a)) N')
      by (intro K; exact (HN (FN' _ _ K))).
    intro Fr. cbn -[Q zero Su NN Nat.add] in Fr.
    repeat match goal with K : _ \/ _ |- _ => destruct K | K : _ /\ _ |- _ => destruct K end;
      try contradiction; closed_tac.
  - rewrite E by (cbn; lia). exact H0.
  - rewrite !E by (cbn; lia). exact HS.
Qed.

Definition FO k a : tm (Tf To (prime (prime a))) :=
  L (k+6) (prime (prime a)) (fora (k+7) (prime (prime a)) (imp (isN (V (k+7) (prime (prime a))))
    (inj30 (V (k+6) (prime (prime a))) (V (k+7) (prime (prime a)))))).
Lemma out_i : forall G a k (N : tm (prime (prime a))),
  500 < k -> (forall C, In C G -> ~ free (k+7) (prime (prime a)) C) ->
  mx N < k -> G ||- imp (isN (V (k+7) (prime (prime a)))) (inj30 N (V (k+7) (prime (prime a)))) ->
  G ||- Ap (FO k a) N.
Proof.
  intros G a k N Hk HG HN H.
  destruct (split_at k _ N HN) as [N' [CN [BN [FN _]]]].
  unfold inj30 in H. rewrite CN in H.
  assert (E : cv (Ap (FO k a) N) (fora (k+7) (prime (prime a))
    (imp (isN (V (k+7) (prime (prime a)))) (inj30 N' (V (k+7) (prime (prime a))))))).
  { rewrite CN. unfold FO, inj30. cvt k. }
  rewrite E. apply (fora_i Ax); [exact HG | | exact H].
  intro B. unfold inj30 in B. cbn -[Nat.add] in B. fresh_tac.
Qed.
Lemma split20 : forall k a (M : tm a), mx M < k -> exists M', cv M M' /\
  (forall x b, bound x b M' -> (k+20) + 9 <= x) /\
  (forall x b, free x b M' -> x < k).
Proof.
  intros k a M H. destruct (split_at (k+20) _ M ltac:(lia)) as [M' [C [B [_ F]]]].
  exists M'; repeat split; [exact C | exact B |]. intros x b K.
  pose proof (mx_occ _ _ _ _ (or_introl (F _ _ K))). lia.
Qed.
Lemma out_e : forall G a k (N B : tm (prime (prime a))),
  500 < k -> mx N < k -> (mx B < k \/ B = V (k+8) (prime (prime a))) ->
  G ||- Ap (FO k a) N -> G ||- imp (isN B) (inj30 N B).
Proof.
  intros G a k N B Hk HN HB H.
  destruct (split20 k _ N HN) as [N' [CN [BN FN]]].
  assert (E : cv (Ap (FO k a) N) (fora (k+7) (prime (prime a))
    (imp (isN (V (k+7) (prime (prime a)))) (inj30 N' (V (k+7) (prime (prime a))))))).
  { rewrite CN. unfold FO, inj30. cvt (k+20). }
  rewrite E in H. eapply (alle' Ax H16); [exact H |].
  instantiate (1 := B). unfold inj30. rewrite CN.
  destruct HB as [HB | ->].
  - destruct (split20 k _ B HB) as [B' [CB [BB FB]]]. rewrite CB. cvt (k+20).
  - cvt (k+20).
Qed.

(* (1), pp. 66-67. *)
Lemma step1 : forall a, P26 a -> P30 a.
Proof.
  intros a H26 G A B.
  set (u := 1 + mxG G + mx A + mx B). set (k := 1000 + u).
  assert (Hu : mxG G + mx A + mx B < u) by lia.
  assert (Hk : 900 + u < k) by lia. clearbody k. clearbody u.
  assert (FOcl : forall x b, ~ free x b (FO k a)).
  { intros x b Fr. unfold FO, inj30 in Fr. cbn -[Q zero Su NN Nat.add] in Fr.
    repeat match goal with K : _ \/ _ |- _ => destruct K
      | K : _ /\ _ |- _ => destruct K | K : False |- _ => destruct K end;
      try contradiction; try tauto; closed_tac. }
  assert (H : G ||- imp (isN A) (Ap (FO k a) A)).
  { apply (N_ind Ax H16 G _ A (FO k a) u); [ctx | apply FOcl | |].
    - apply out_i; [lia | ctx | cbn; lia |].
      apply (inner G a (zero _) _ (k+8)); [ctx | nofree | |].
      + apply (kk Ax H4), (eq_refl' Ax H4).
      + apply (kk Ax H4), (kk Ax H4). unfold inj30. rewrite down_0, down_S.
        apply ded.
        eapply (efq Ax H4); [apply (eq_sym' Ax H16); hyp | apply (S_ne0 H7)].
    - apply ded, ded. set (Hyp := Ap (FO k a) (V u (prime (prime a)))).
      assert (Fy : forall x b, free x b Hyp -> x = u).
      { intros x b [Fr | [Fr _]]; [elim (FOcl _ _ Fr) | exact Fr]. }
      assert (C2 : forall v, k <= v ->
        forall C, In C ((G ++ [isN (V u (prime (prime a)))]) ++ [Hyp]) ->
          ~ free v (prime (prime a)) C).
      { intros v Hv C HC Fr. rewrite !in_app_iff in HC.
        destruct HC as [[HC | [<- | []]] | [<- | []]].
        - pose proof (mxG_occ _ _ _ _ HC Fr). lia.
        - revert Fr. nofree.
        - apply Fy in Fr. lia. }
      set (Gm := (G ++ [isN (V u (prime (prime a)))]) ++ [Hyp]) in *.
      apply out_i; [lia | apply C2; lia | cbn; lia |].
      apply (inner Gm a (suc (V u (prime (prime a)))) _ (k+8)); [apply C2; lia | nofree | |].
      + unfold inj30. rewrite down_0, down_S. apply ded.
        eapply (efq Ax H4); [hyp | apply (S_ne0 H7)].
      + unfold inj30 at 2. rewrite !down_S. apply ded, ded, ded.
        set (Gn := ((Gm ++ _) ++ _) ++ _).
        assert (Hv : Gn ||- isN (V (k+8) (prime (prime a)))) by (unfold Gn; hyp).
        assert (Hn : Gn ||- isN (V u (prime (prime a)))) by (unfold Gn, Gm; hyp).
        assert (Hh : Gn ||- Hyp) by (unfold Gn, Gm; hyp).
        apply (eq_arg Ax H16).
        apply (out_e _ a k _ (V (k+8) (prime (prime a)))) in Hh; [| lia | cbn; lia | auto].
        eapply mp; [eapply mp; [exact Hh | exact Hv] |].
        apply H26.
        * eapply mp; [apply down_N | exact Hn].
        * eapply mp; [apply down_N | exact Hv].
        * unfold Gn; hyp. }
  eapply (syl Ax H4); [exact H |]. apply ded.
  apply (out_e _ a k); [lia | lia | left; lia | hyp].
Qed.

(* Axiom 8 with arbitrary terms for its variables. *)
Hypothesis H8 : Ax A8.
Lemma P26_i : P26 Ti.
Proof.
  intros G A B HA HB H.
  eapply mp; [eapply mp; [eapply mp; [| exact HA] | exact HB] | exact H].
  clear HA HB H. set (k := S (500 + mxG G + mx A + mx B)).
  assert (Hk : 500 + mxG G + mx A + mx B < k) by lia. clearbody k.
  pose proof (p_ax Ax G _ _ H8 (v8 (k+6) (k+7) ltac:(lia))) as K.
  revert K. unfold ax8, ax26; cbv zeta.
  destruct (split_at k _ A ltac:(lia)) as [A' [CA [BA [FA _]]]].
  destruct (split_at k _ B ltac:(lia)) as [B' [CB [BB [FB _]]]].
  rewrite CA, CB. hi k. intro K.
  apply (inst Ax G (k+6) _ A') in K;
    [| intros; eapply (gfresh G k); eauto; lia | apart_t].
  revert K; sub; intro K.
  apply (inst Ax G (k+7) _ B') in K;
    [| intros; eapply (gfresh G k); eauto; lia | apart_t].
  revert K; sub. auto.
Qed.

Lemma P26_all : forall k, P26 (Nat.iter k prime Ti).
Proof.
  induction k; [exact P26_i |]. cbn. apply step2; [exact IHk | apply step1, IHk].
Qed.
End Peano.
End Rules7.

(* ================= Statement 3: the axioms in models =============== *)
Lemma th9 : forall a (Ax : axname -> Prop), (forall n, upto4 n -> Ax n) ->
  Ax (A11 a) -> proves Ax [] (ax9 a _f _x _y).
Proof.
  intros a Ax H4 H11. unfold ax9; cbv zeta.
  eapply (syl Ax H4); [exact (p_ax Ax [] _ _ H11 (v11 a 5 23)) | apply (ii2 Ax H4)].
Qed.

Lemma th21' : forall a b (Ax : axname -> Prop), (forall n, upto4 n -> Ax n) ->
  Ax (A10 a b) -> proves Ax [] (th21 a b).
Proof.
  intros a b Ax H4 H10. unfold th21; cbv zeta.
  pose proof (p_ax Ax [] _ _ H10 (v10 a b 5 50 51 ltac:(lia))) as H.
  revert H. unfold ax10; cbv zeta. unfold eqo at 1 2.
  rewrite !(cvQ 60) by lia. intro H.
  apply (inst Ax [] 50 _ (L 23 b (Ap (V 5 (Tf a b)) (V 23 b)))) in H;
    [| intros ? [] | unfold QK; apart_t].
  unfold eqo. rewrite (cvQ 60) by lia.
  eapply mp.
  - revert H. unfold QK. sub. intro H. exact H.
  - assert (K : proves Ax [] (fora 51 b (eqo (Ap (V 5 (Tf a b)) (V 51 b))
                                            (Ap (V 5 (Tf a b)) (V 51 b))))).
    { apply (fora_i Ax); [intros ? [] | intro B; cbn in B; fresh_tac |].
      apply (eq_refl' Ax H4). }
    revert K. unf. rewrite !(cvQ 60) by lia. unfold QK. unf. intro K.
    rewrite (beta _ _ 23) by apart_t. sub. exact K.
Qed.

Theorem derived_theorems : derived_theorems_statement.
Proof.
  intros a b.
  assert (U : forall n, upto6 n -> upto6 n) by auto.
  assert (U4 := H4 upto6 U).
  set (Ax7 := fun n => upto6 n \/ n = A7).
  assert (U7 : forall n, upto6 n -> Ax7 n) by (unfold Ax7; auto).
  assert (H7 : Ax7 A7) by (unfold Ax7; auto).
  set (Ax8 := fun n => upto6 n \/ n = A7 \/ n = A8).
  assert (U8 : forall n, upto6 n -> Ax8 n) by (unfold Ax8; auto).
  assert (H78 : Ax8 A7) by (unfold Ax8; auto).
  assert (H88 : Ax8 A8) by (unfold Ax8; auto).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply th9; auto.
  - unfold th12, th13, th14, th15, th16, th17, th18, th19, th20; cbv zeta.
    repeat split.
    + apply (ded _ U). eapply (alle' _ U); [hyp |]. cvt 60.
    + apply (ded _ U). apply (exi_i _ U _ _ _ _ (V 24 a)
        (Ap (V 5 (Tf To a)) (V 24 a))); [cvt 60 | hyp].
    + apply (ded _ U), (ded _ U), (fora_i upto6); [| cbn; tauto |].
      { intros C HC F; cbn [app In] in HC. destruct HC as [<- | [<- | []]]; cbn in F;
          [tauto | destruct F; discriminate]. }
      apply (mp upto6 _ (V 15 To)); [| hyp].
      eapply (alle' _ U _ _ _ (V 23 a)); [hyp |]. cvt 60.
    + apply (ded _ U).
      apply (exi_imp _ U _ _ _ _ 500 (Ap (V 5 (Tf To a)) (V 500 a)));
        [cvt 600 | cbn; lia |].
      eapply (alle' _ U _ _ _ (V 500 a)); [hyp |]. cvt 600.
    + apply (eq_refl' _ U4).
    + apply (ded _ U), (eq_w _ U). hyp.
    + apply (ded _ U), (eq_arg _ U). hyp.
    + apply (ded _ U), (eq_sym' _ U). hyp.
    + apply (ded _ U), (ded _ U). eapply (eq_trans' _ U); hyp.
  - apply th21'; auto.
  - unfold th22, th23, th24, th29; cbv zeta. repeat split.
    + apply (N0 _ U).
    + apply (NSi _ U).
    + apply (ded _ U), (ded _ U).
      apply (N_ind _ U _ _ _ _ 500); [ctx | cbn; lia | hyp |].
      eapply (alle' _ U _ _ _ (V 500 _)); [hyp |]. cvt 600.
    + apply (down_N _ U).
  - unfold th25, th28; cbv zeta. repeat split.
    + apply (two _ U7 H7).
    + apply (S_ne0 _ U7 H7).
    + apply (kk _ (H4 _ U7)), (S_ne0 _ U7 H7).
  - intros Ax G x F HU HG HF H0 HS.
    apply (N_ind Ax HU G _ _ F x HG HF H0). apply (ded Ax HU), (ded Ax HU).
    rewrite <- app_assoc. exact HS.
  - intro k. split.
    + unfold ax26; cbv zeta. apply (ded _ U8), (ded _ U8), (ded _ U8).
      apply (P26_all _ U8 H78 H88 k); hyp.
    + unfold th30; cbv zeta.
      apply (step1 _ U8 H78 _ (P26_all _ U8 H78 H88 k)).
Qed.

(* ================= Statement 3: the axioms in models =============== *)
(* ================= Statement 8: the bridge to Ty2 ================== *)

Lemma round_trips : FunExt -> forall E W a,
  (forall x, dn (E := E) (W := W) a (up a x) = x) /\
  (forall y, up (E := E) (W := W) a (dn a y) = y).
Proof.
  intros FE E W a; induction a as [| | a [Ia1 Ia2] b [Ib1 Ib2]];
    try (split; reflexivity).
  unfold up, dn in *. split; intro f; apply FE; intro x; cbn.
  - rewrite Ib1, Ia1; reflexivity.
  - rewrite Ib2, Ia2; reflexivity.
Qed.

Section Bridge.
Hypothesis FE : FunExt.
Variable W : wmodel csym.
Hypothesis rt : forall a x, dn (E := windividuals W) (W := worlds W) a (up a x) = x.
Notation M := (church_of W rt).

Lemma ud : forall a (y : wdomain (windividuals W) (worlds W) (tt a)), up (E := windividuals W) (W := worlds W) a (dn a y) = y.
Proof. intros; apply (round_trips FE). Qed.

Lemma tr_sound : forall a (A : tm a) G (s : nenv G) (rho : wenv W G) (r : cenv M),
  (forall x c, weval W (s x c) rho = up c (r x c)) ->
  weval W (tr A s) rho = up a (eval M A r).
Proof.
  intros a A; induction A; intros G s rho r H.
  - apply H.
  - apply FE; intro x. cbn [tr weval]. rewrite wneg_value. reflexivity.
  - apply FE; intro x; apply FE; intro y. cbn [tr weval]. rewrite wneg_value.
    unfold BooleanModels.bimp. rewrite negb_involutive. reflexivity.
  - apply FE; intro f. cbn [tr weval].
    change (wforall (wquantifiers W) (tt a) (fun x => f x) =
      wforall (wquantifiers W) (tt a) (fun x => f (up a (dn a x)))).
    f_equal. apply FE; intro x. rewrite ud. reflexivity.
  - apply FE; intro f. cbn [tr weval].
    change (wlexical W _ (sel a) f = up a (dn a (wlexical W _ (sel a)
      (fun x => f (up a (dn a x)))))).
    rewrite ud. f_equal. apply FE; intro x. rewrite ud. reflexivity.
  - apply FE; intro v. cbn [tr weval].
    change (weval W (tr A (nlift s x b)) (wextend rho v) =
      up a (eval M A (@upd M r x b (dn b v)))).
    apply IHA. intros y c. unfold nlift, upd.
    destruct (Nat.eqb x y); [| rewrite (weval_weaken (M := W) FE); apply H].
    destruct (ty_eq_dec b c) as [e |]; [| rewrite (weval_weaken (M := W) FE); apply H].
    destruct e. cbn. symmetry; apply ud.
  - transitivity (up (W := worlds W) (Tf a b) (eval M A1 r)
      (up (W := worlds W) b (eval M A2 r))).
    { exact (f_equal2 (fun (f : wdomain (windividuals W) (worlds W) (tt (Tf a b))) x
        => f x) (IHA1 G s rho r H) (IHA2 G s rho r H)). }
    change (up (W := worlds W) a (eval M A1 r (dn (W := worlds W) b
              (up (W := worlds W) b (eval M A2 r)))) =
            up (W := worlds W) a (eval M A1 r (eval M A2 r))).
    exact (f_equal (fun z => up a (eval M A1 r z)) (rt b (eval M A2 r))).
Qed.

Lemma embed_sound : forall a (A : tm a) (rho : wenv W []),
  weval W (embed A) rho = up a (eval M A (env_of W rt)).
Proof.
  intros. apply tr_sound. intros x c. cbn. unfold env_of. symmetry; apply ud.
Qed.
End Bridge.

Lemma church_dec : forall W rt, decided (church_of W rt).
Proof. intros W rt p; apply bool_decided. Qed.

Lemma ext_valid : forall W rt, valid (church_of W rt) (axE _p _q).
Proof.
  intros W rt rho. pose proof (church_dec W rt) as Dec.
  unfold axE, iffo; cbv zeta.
  rewrite (h_imp _ Dec), (h_and _ Dec), !(h_imp _ Dec), ev_eq.
  intros [H1 H2]. apply (q_refl _ Dec). cbn in *.
  destruct (rho 15 To), (rho 16 To); try reflexivity;
    [discriminate (H1 eq_refl) | discriminate (H2 eq_refl)].
Qed.

Section Instance.
Hypothesis FE : FunExt.
Hypothesis CL : ClassicalTruth.
Variable eps : forall A : Type, inhabited A ->
  forall P : A -> Prop, {x : A | (exists y, P y) -> P x}.

Definition wpt a : wdomain nat unit (tt a) := up a (dom_pt nat bool 0 true a).
Definition lex : forall w, csym w -> wdomain nat unit w :=
  fun w c => match c in csym w return wdomain nat unit w with
  | sel a => fun f => proj1_sig (eps _ (inhabits (wpt a)) (fun x => f x = true))
  | par x a => wpt a
  end.
Definition W0 : wmodel csym :=
  world_decision_model (choice_dec CL eps) (inhabits 0) (inhabits Datatypes.tt) lex.

Lemma W0_all : forall rt n, validates (church_of W0 rt) n.
Proof.
  intros rt n. set (M := church_of W0 rt).
  assert (Dec : decided M) by apply church_dec.
  assert (Com : comprehensive M).
  { intros a P. exists (fun x => b_of (choice_dec CL eps) (P x)). intro y.
    apply b_of_spec. }
  destruct (val78 M Dec Com nat_inf) as [V7 V8].
  assert (n = A7 \/ n = A8 \/ (n <> A7 /\ n <> A8)) as [-> | [-> | [N7 N8]]]
    by (destruct n; auto; right; right; split; discriminate).
  - exact V7.
  - exact V8.
  - apply val_rest; try assumption; [exact (com_sep M Com) |].
    intros a f x Hx. cbn in *.
    destruct (eps _ _ _) as [y Hy]; cbn. apply Hy. exists (up a x).
    rewrite rt. exact Hx.
Qed.
End Instance.

Theorem ty2_bridge : ty2_bridge_statement.
Proof.
  intro FE. split; [exact (round_trips FE) | split].
  - intros W rt rho. split; [| split].
    + intros a A. apply embed_sound, FE.
    + intros Ax B HAx H. rewrite (embed_sound FE W rt).
      apply (proves_sound FE (church_of W rt) Ax [] B HAx H). intros ? [].
    + rewrite (embed_sound FE W rt). apply ext_valid.
  - intros CL [eps]. split; [exact (indepE FE CL eps) |].
    exists (W0 CL eps). intros B H rho.
    pose (rt := fun a => proj1 (round_trips FE (windividuals (W0 CL eps))
                                  (worlds (W0 CL eps)) a)).
    rewrite (embed_sound FE _ rt).
    apply (proves_sound FE (church_of _ rt) every [] B); [| exact H | intros ? []].
    intros n _. apply W0_all, FE.
Qed.

Print Assumptions unique_reading.
Print Assumptions rules_sound.
Print Assumptions axioms_valid.
Print Assumptions independence.
Print Assumptions no_26_at_o.
Print Assumptions deduction.
Print Assumptions derived_theorems.
Print Assumptions ty2_bridge.
