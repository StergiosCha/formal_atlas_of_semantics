(* DtreesProofs.v -- proofs of the statements in DtreesSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Require Questions_Partitions.
Require Focus_Alternatives.
From DTREES Require Import DtreesSpec.

(* ---------------- General facts ---------------- *)

Lemma ss_refl : forall A (S : A -> Prop), sameset S S.
Proof. intros A S x; tauto. Qed.

Lemma ct_ext : forall E W a (M : phr E W a) S T, sameset S T -> ct M S -> ct M T.
Proof.
  intros E W a M S T H HS. destruct M; simpl in *.
  - intros x. rewrite <- (H x). apply HS.
  - destruct HS as (B & C & HB & HC & K). exists B, C. split; [exact HB|]. split; [exact HC|].
    intros x. rewrite <- (H x). apply K.
  - intros x. rewrite <- (H x). apply HS.
  - destruct HS as (y & Hy & K). exists y. split; [exact Hy|].
    intros x. rewrite <- (H x). apply K.
Qed.

Lemma qeq_refl : forall W (Q : hq W), qeq Q Q.
Proof. intros W Q; split; intros p Hp; exists p; split; auto; intros w; reflexivity. Qed.
Lemma qeq_sym : forall W (Q R : hq W), qeq Q R -> qeq R Q.
Proof.
  intros W Q R [H1 H2]; split; intros p Hp.
  - destruct (H2 p Hp) as (q & Hq & K). exists q. split; [exact Hq|]. intros w; symmetry; apply K.
  - destruct (H1 p Hp) as (q & Hq & K). exists q. split; [exact Hq|]. intros w; symmetry; apply K.
Qed.
Lemma qeq_trans : forall W (Q R T : hq W), qeq Q R -> qeq R T -> qeq Q T.
Proof.
  intros W Q R T [H1 H2] [K1 K2]; split; intros p Hp.
  - destruct (H1 p Hp) as (q & Hq & E1). destruct (K1 q Hq) as (r & Hr & E2).
    exists r. split; [exact Hr|]. intros w; rewrite (E1 w); apply E2.
  - destruct (K2 p Hp) as (q & Hq & E1). destruct (H2 q Hq) as (r & Hr & E2).
    exists r. split; [exact Hr|]. intros w; rewrite (E2 w); apply E1.
Qed.
Lemma qeq_ss : forall W (Q R : hq W), sameset Q R -> qeq Q R.
Proof.
  intros W Q R H; split; intros p Hp; exists p; (split; [apply H; exact Hp | intros w; reflexivity]).
Qed.

(* ---------------- Statement 1 ---------------- *)

Theorem ct_focus : ct_focus_statement.
Proof.
  intros E W a M. split; [|split].
  - induction M; simpl; try reflexivity. rewrite <- IHM1, <- IHM2. reflexivity.
  - induction M; intros r.
    + simpl. split.
      * intros ->. exists (eq d). split; [apply ss_refl | reflexivity].
      * intros (S & H & K). symmetry. apply H. exact K.
    + simpl atl. rewrite (proj2 (FA.focus_application _ _ (atl M1) (atl M2)) r). split.
      * intros (f & x & Hf & Hx & ->).
        apply IHM1 in Hf. apply IHM2 in Hx.
        destruct Hf as (B & HB & Bf). destruct Hx as (C & HC & Cx).
        exists (fun r => exists b c, B b /\ C c /\ r = b c). split.
        -- exists B, C. split; [exact HB|]. split; [exact HC | apply ss_refl].
        -- exists f, x. auto.
      * intros (S & (B & C & HB & HC & K) & Sr). apply K in Sr.
        destruct Sr as (f & x & Bf & Cx & ->). exists f, x.
        split; [apply IHM1; exists B; auto|]. split; [apply IHM2; exists C; auto | reflexivity].
    + simpl. split.
      * intros H. eexists. split; [apply ss_refl | exact H].
      * intros (S & H & K). apply H. exact K.
    + simpl. split.
      * intros H. exists (eq r). split; [exists r; split; [exact H | apply ss_refl] | reflexivity].
      * intros (S & (x & Hx & K) & Sr). apply K in Sr. subst r. exact Hx.
  - induction M; intros N S.
    + simpl. unfold sameset. split; intros H x; rewrite (H x); split; intros K; symmetry; exact K.
    + destruct N as [N1 N2].
      assert (F : forall x, snd (atl (App a b M1 M2)) x <->
                exists f y, snd (atl M1) f /\ snd (atl M2) y /\ x = f y)
        by (exact (proj2 (FA.focus_application _ _ (atl M1) (atl M2)))).
      split.
      * intros (B & C & HB & HC & K) x. rewrite (K x), (F x).
        apply (IHM1 N1) in HB. apply (IHM2 N2) in HC.
        split; intros (f & y & Hf & Hy & Hx); exists f, y;
          (split; [apply HB; exact Hf | split; [apply HC; exact Hy | exact Hx]]).
      * intros K. exists (snd (atl M1)), (snd (atl M2)).
        split; [apply (IHM1 N1); apply ss_refl|].
        split; [apply (IHM2 N2); apply ss_refl|].
        intros x. rewrite (K x). apply F.
    + simpl. tauto.
    + destruct N.
Qed.

(* ---------------- Statement 2 ---------------- *)

Lemma CF_val : forall E W (ate : E -> E -> prp W) x y S,
  ct (CF ate x y) S <-> exists x', sameset S (what_did ate x').
Proof.
  intros E W ate x y S. split.
  - intros (B & C & (B1 & C1 & HB1 & HC1 & HB) & (x' & _ & HC) & K).
    exists x'. intros p. rewrite (K p). split.
    + intros (b & c & Bb & Cc & ->). apply HB in Bb. destruct Bb as (g & y' & Hg & _ & ->).
      apply HB1 in Hg. subst g. apply HC in Cc. subst c. exists y'. reflexivity.
    + intros (y' & ->). exists (ate y'), x'. split; [|split; [apply HC; reflexivity | reflexivity]].
      apply HB. exists ate, y'. split; [apply HB1; reflexivity|].
      split; [apply HC1; exact I | reflexivity].
  - intros (x' & K).
    exists (fun r => exists b c, eq ate b /\ @full E c /\ r = b c), (eq x').
    split; [|split].
    + exists (eq ate), full. split; [apply ss_refl|]. split; apply ss_refl.
    + exists x'. split; [exact I | apply ss_refl].
    + intros p. rewrite (K p). split.
      * intros (y' & ->). exists (ate y'), x'. split; [|auto].
        exists ate, y'. split; [reflexivity|]. split; [exact I | reflexivity].
      * intros (b & c & (g & y' & <- & _ & ->) & <- & ->). exists y'. reflexivity.
Qed.

Lemma FC_val : forall E W (ate : E -> E -> prp W) x y S,
  ct (FC ate x y) S <-> exists y', sameset S (who_ate ate y').
Proof.
  intros E W ate x y S. split.
  - intros (B & C & (B1 & C1 & HB1 & (y' & _ & HC1) & HB) & HC & K).
    exists y'. intros p. rewrite (K p). split.
    + intros (b & c & Bb & _ & ->). apply HB in Bb. destruct Bb as (g & z & Hg & Hz & ->).
      apply HB1 in Hg. subst g. apply HC1 in Hz. subst z. exists c. reflexivity.
    + intros (c & ->). exists (ate y'), c. split; [|split; [apply HC; exact I | reflexivity]].
      apply HB. exists ate, y'. split; [apply HB1; reflexivity|].
      split; [apply HC1; reflexivity | reflexivity].
  - intros (y' & K).
    exists (fun r => exists b c, eq ate b /\ eq y' c /\ r = b c), full.
    split; [|split].
    + exists (eq ate), (eq y'). split; [apply ss_refl|]. split; [|apply ss_refl].
      exists y'. split; [exact I | apply ss_refl].
    + apply ss_refl.
    + intros p. rewrite (K p). split.
      * intros (c & ->). exists (ate y'), c. split; [|split; [exact I | reflexivity]].
        exists ate, y'. auto.
      * intros (b & c & (g & z & <- & <- & ->) & _ & ->). exists c. reflexivity.
Qed.

Theorem beans_values : beans_values_statement.
Proof.
  intros E W ate can x y. split; [apply CF_val|]. split; [apply FC_val|].
  split; [|split].
  - intros p. rewrite (proj1 (proj2 (ct_focus _ _ _ (CF ate x y))) p). split.
    + intros (S & HS & Sp). apply CF_val in HS. destruct HS as (x' & K).
      apply K in Sp. destruct Sp as (y' & ->). exists x', y'. reflexivity.
    + intros (x' & y' & ->). exists (what_did ate x'). split.
      * apply CF_val. exists x'. apply ss_refl.
      * exists y'. reflexivity.
  - intros p. rewrite (proj1 (proj2 (ct_focus _ _ _ (FC ate x y))) p). split.
    + intros (S & HS & Sp). apply FC_val in HS. destruct HS as (y' & K).
      apply K in Sp. destruct Sp as (x' & ->). exists x', y'. reflexivity.
    + intros (x' & y' & ->). exists (who_ate ate y'). split.
      * apply FC_val. exists y'. apply ss_refl.
      * exists x'. reflexivity.
  - intros S. split.
    + intros (B & C & HB & (x' & _ & HC) & K). exists x'. intros p. rewrite (K p). split.
      * intros (b & c & Bb & Cc & ->). apply HB in Bb. apply HC in Cc. subst. reflexivity.
      * intros <-. exists can, x'. split; [apply HB; reflexivity|].
        split; [apply HC; reflexivity | reflexivity].
    + intros (x' & K). exists (eq can), (eq x'). split; [apply ss_refl|].
      split; [exists x'; split; [exact I | apply ss_refl]|].
      intros p. rewrite (K p). split.
      * intros <-. exists can, x'. auto.
      * intros (b & c & <- & <- & ->). reflexivity.
Qed.

(* ---------------- Statement 3 ---------------- *)

Lemma inct_CF : forall E W (ate : E -> E -> prp W) x y Q,
  inct Q (CF ate x y) <-> exists x', qeq Q (what_did ate x').
Proof.
  intros. split.
  - intros (S & HS & K). apply CF_val in HS. destruct HS as (x' & H).
    exists x'. eapply qeq_trans; [exact K | apply qeq_ss; exact H].
  - intros (x' & K). exists (what_did ate x'). split; [|exact K].
    apply CF_val. exists x'. apply ss_refl.
Qed.
Lemma inct_FC : forall E W (ate : E -> E -> prp W) x y Q,
  inct Q (FC ate x y) <-> exists y', qeq Q (who_ate ate y').
Proof.
  intros. split.
  - intros (S & HS & K). apply FC_val in HS. destruct HS as (x' & H).
    exists x'. eapply qeq_trans; [exact K | apply qeq_ss; exact H].
  - intros (x' & K). exists (who_ate ate x'). split; [|exact K].
    apply FC_val. exists x'. apply ss_refl.
Qed.

Lemma what_who : forall E W (ate : E -> E -> prp W) x y,
  ate_inj ate -> qeq (what_did ate x) (who_ate ate y) -> forall u v : E, u = v.
Proof.
  intros E W ate x y inj [H1 H2].
  assert (A : forall z, z = y).
  { intros z. destruct (H1 (ate z x)) as (q & (x' & ->) & K); [exists z; reflexivity|].
    exact (proj2 (inj _ _ _ _ K)). }
  intros u v. rewrite (A u), (A v). reflexivity.
Qed.

Lemma eats_inj : ate_inj eats.
Proof.
  intros x y x' y' H. specialize (H (fun a b => match a, b, x, y with
    | Fred, Fred, Fred, Fred | Fred, Mary, Fred, Mary | Fred, Beans, Fred, Beans
    | Fred, Eggplant, Fred, Eggplant | Mary, Fred, Mary, Fred | Mary, Mary, Mary, Mary
    | Mary, Beans, Mary, Beans | Mary, Eggplant, Mary, Eggplant
    | Beans, Fred, Beans, Fred | Beans, Mary, Beans, Mary | Beans, Beans, Beans, Beans
    | Beans, Eggplant, Beans, Eggplant | Eggplant, Fred, Eggplant, Fred
    | Eggplant, Mary, Eggplant, Mary | Eggplant, Beans, Eggplant, Beans
    | Eggplant, Eggplant, Eggplant, Eggplant => true
    | _, _, _, _ => false end)).
  unfold eats in H.
  destruct x, y, x', y'; try (split; reflexivity); discriminate H.
Qed.

Theorem exchange : exchange_statement.
Proof.
  split; [|split; [|exact eats_inj]].
  - intros E W ate x y inj. split.
    + intros (Q & H1 & H2). apply inct_CF in H1. apply inct_FC in H2.
      destruct H1 as (x' & H1). destruct H2 as (y' & H2).
      apply (what_who E W ate x' y' inj).
      eapply qeq_trans; [apply qeq_sym; exact H1 | exact H2].
    + intros One. exists (what_did ate x). split.
      * apply inct_CF. exists x. apply qeq_refl.
      * apply inct_FC. exists y. split; intros p (z & ->).
        -- exists (ate y x). split; [exists x; reflexivity|]. rewrite (One z y). intros w; reflexivity.
        -- exists (ate y x). split; [exists y; reflexivity|]. rewrite (One z x). intros w; reflexivity.
  - exists (fun _ _ _ => true). split.
    + apply inct_FC. exists true. split; intros p (z & ->);
        (exists (fun _ => true); split; [exists true; reflexivity | intros w; reflexivity]).
    + apply inct_CF. exists true. split; intros p (z & ->);
        (exists (fun _ => true); split; [exists true; reflexivity | intros w; reflexivity]).
Qed.

(* ---------------- Trees ---------------- *)

Lemma snoc_two : forall (q : path) i a b, [a; b] = q ++ [i] -> q = [a] /\ i = b.
Proof. intros q i a b H. apply (app_inj_tail [a] q b i) in H. destruct H; auto. Qed.
Lemma snoc_one : forall (q : path) i a, [a] = q ++ [i] -> q = [] /\ i = a.
Proof. intros q i a H. apply (app_inj_tail [] q a i) in H. destruct H; auto. Qed.

Lemma ques_fun : forall E W (D : dtree E W) q Q Q', ques D q Q -> ques D q Q' -> Q = Q'.
Proof. intros E W D q Q Q' (e & t & H) (e' & t' & H'). rewrite H in H'. injection H'; auto. Qed.
Lemma ass_fun : forall E W (D : dtree E W) q Q Q', ass D q Q -> ass D q Q' -> Q = Q'.
Proof. intros E W D q Q Q' (e & t & H) (e' & t' & H'). rewrite H in H'. injection H'; auto. Qed.
Lemma ass_ques : forall E W (D : dtree E W) q M Q, ass D q M -> ques D q Q -> False.
Proof. intros E W D q M Q (e & t & H) (e' & t' & H'). rewrite H in H'. discriminate H'. Qed.

(* Candidates for a move at depth two are the daughters of the root. *)
Lemma cand2 : forall E W (D : dtree E W) a b s, cand D [a; b] s -> exists k, s = [k].
Proof.
  intros E W D a b s (q & i & H & _ & K). apply snoc_two in H. destruct H as [-> ->].
  destruct K as [-> | (c & j & k & H & ->)]; [exists a; reflexivity|].
  apply snoc_one in H. destruct H as [-> _]. exists k. reflexivity.
Qed.
Lemma cand1 : forall E W (D : dtree E W) a s, cand D [a] s -> s = [].
Proof.
  intros E W D a s (q & i & H & _ & K). apply snoc_one in H. destruct H as [-> ->].
  destruct K as [-> | (c & j & k & H & ->)]; [reflexivity|]. destruct c; discriminate H.
Qed.
Lemma cand_in : forall E W (D : dtree E W) a b k Q, ques D [a] Q -> cand D [a; b] [k].
Proof.
  intros E W D a b k Q H. exists [a], b. split; [reflexivity|]. split; [exists Q; exact H|].
  right. exists [], a, k. split; reflexivity.
Qed.

Lemma what_neq : forall E W (ate : E -> E -> prp W) f m, ate_inj ate -> f <> m ->
  ~ qeq (what_did ate f) (what_did ate m).
Proof.
  intros E W ate f m inj N [H _]. destruct (H (ate f f)) as (q & (y & ->) & K); [exists f; reflexivity|].
  exact (N (proj1 (inj _ _ _ _ K))).
Qed.
Lemma who_neq : forall E W (ate : E -> E -> prp W) b e, ate_inj ate -> b <> e ->
  ~ qeq (who_ate ate b) (who_ate ate e).
Proof.
  intros E W ate b e inj N [H _]. destruct (H (ate b b)) as (q & (y & ->) & K); [exists b; reflexivity|].
  exact (N (proj2 (inj _ _ _ _ K))).
Qed.

Ltac qs := eexists; eexists; reflexivity.

(* ---------------- Statement 4 ---------------- *)

Theorem congruence : congruence_statement.
Proof.
  intros E W ate f m b e inj Nfm Nbe.
  assert (NW : forall x y, ~ qeq (what_did ate x) (who_ate ate y))
    by (intros x y K; exact (Nfm (what_who E W ate x y inj K f m))).
  split; [|split; [|split; [|split; [|split]]]].
  - split; exists [0], (what_did ate f), [1], (what_did ate m);
      (split; [|split; [|exact (what_neq E W ate f m inj Nfm)]];
       (split; [eapply cand_in; qs | split; [qs | apply inct_CF; eexists; apply qeq_refl]])).
  - split; exists [0], (who_ate ate b), [1], (who_ate ate e);
      (split; [|split; [|exact (who_neq E W ate b e inj Nbe)]];
       (split; [eapply cand_in; qs | split; [qs | apply inct_FC; eexists; apply qeq_refl]])).
  - intros (s & Q & C & HQ & K). apply cand2 in C. destruct C as (k & ->).
    apply inct_FC in K. destruct K as (y & K).
    destruct HQ as (ex & ts & HQ). destruct k as [|[|k]]; simpl in HQ.
    + injection HQ as _ <- _. exact (NW _ _ K).
    + injection HQ as _ <- _. exact (NW _ _ K).
    + destruct k; discriminate HQ.
  - intros (s & Q & C & HQ & K). apply cand2 in C. destruct C as (k & ->).
    apply inct_CF in K. destruct K as (y & K). apply qeq_sym in K.
    destruct HQ as (ex & ts & HQ). destruct k as [|[|k]]; simpl in HQ.
    + injection HQ as _ <- _. exact (NW _ _ K).
    + injection HQ as _ <- _. exact (NW _ _ K).
    + destruct k; discriminate HQ.
  - split.
    + exists [], (what_did ate f). split; [|split; [qs | apply inct_CF; eexists; apply qeq_refl]].
      exists [], 0. split; [reflexivity|]. split; [eexists; qs | left; reflexivity].
    + intros (s1 & Q1 & s2 & Q2 & (C1 & H1 & _) & (C2 & H2 & _) & N).
      apply cand1 in C1. apply cand1 in C2. subst s1 s2.
      rewrite (ques_fun _ _ _ _ _ _ H1 H2) in N. exact (N (qeq_refl _ _)).
  - intros (s & Q & C & HQ & K). apply cand1 in C. subst s.
    destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
    apply inct_CF in K. destruct K as (x & [K _]).
    destruct (K (ate b f)) as (q & (y & ->) & P); [exists f, b; reflexivity|].
    destruct (K (ate b m)) as (q & (z & ->) & R); [exists m, b; reflexivity|].
    apply Nfm. rewrite (proj1 (inj _ _ _ _ P)), (proj1 (inj _ _ _ _ R)). reflexivity.
Qed.

(* ---------------- Statement 5 ---------------- *)

Lemma prec_irr : forall r, ~ prec r r.
Proof.
  intros r [(i & t & H) | (c & i & j & t & u & L & H1 & H2)].
  - assert (K : length r = length (r ++ i :: t)) by (rewrite <- H; reflexivity).
    rewrite length_app in K. simpl in K. lia.
  - rewrite H1 in H2. apply app_inv_head in H2. injection H2 as -> _. lia.
Qed.

(* Enumerate the nodes of a concrete tree. *)
Ltac walk r H :=
  let i := fresh "i" in
  destruct r as [|i r]; simpl in H;
  [ | repeat (destruct i as [|i]; simpl in H; try discriminate H); try walk r H ].

Definition w_all : bw := fun _ _ => true.
Definition w_fb : bw := fun a b => match a, b with Fred, Beans => true | _, _ => false end.
Definition w_no : bw := fun _ _ => false.

(* Two worlds left in J that differ on p. *)
Lemma unsettled : forall W (J : W -> Prop) p u v,
  J u -> J v -> p u = true -> p v = false -> ~ settled J p.
Proof.
  intros W J p u v Ju Jv Pu Pv [H | H]; [rewrite (H v Jv) in Pv | rewrite (H u Ju) in Pu]; discriminate.
Qed.

Lemma tree21_ass : forall s M, ass tree21 s M -> s = [0;0] /\ M = CF eats Fred Beans.
Proof.
  intros s M (ex & ts & H). walk s H; try discriminate H;
  injection H as _ <- _; auto.
Qed.
Lemma mixed_ass : forall s M, ass tree_mixed s M -> s = [0;0] /\ M = FC eats Fred Beans.
Proof.
  intros s M (ex & ts & H). walk s H; try discriminate H;
  injection H as _ <- _; auto.
Qed.

Lemma cg21 : forall r w, (r = [0;0] \/ w Fred Beans = true) -> cg (fun _ => True) tree21 r w.
Proof.
  intros r w H. split; [exact I|]. intros s M P HM.
  apply tree21_ass in HM. destruct HM as [-> ->]. destruct H as [-> | H]; [|exact H].
  destruct (prec_irr _ P).
Qed.
Lemma cgmx : forall r w, (r = [0;0] \/ w Fred Beans = true) -> cg (fun _ => True) tree_mixed r w.
Proof.
  intros r w H. split; [exact I|]. intros s M P HM.
  apply mixed_ass in HM. destruct HM as [-> ->]. destruct H as [-> | H]; [|exact H].
  destruct (prec_irr _ P).
Qed.

(* The assertion "Fred ate the beans" leaves "Who ate what?" open. *)
Lemma fb_open : ~ complete (eats Beans Fred) (who_what eats).
Proof.
  intros H. apply (unsettled _ (tr (eats Beans Fred)) (eats Beans Mary) w_all w_fb);
    try reflexivity. apply H. exists Mary, Beans. reflexivity.
Qed.

Lemma self_answers : forall W (p : prp W) (Q : hq W), Q p -> answers p Q.
Proof. intros W p Q H. exists p. split; [exact H|]. left. intros w K; exact K. Qed.

Ltac info_q p0 cgl :=
  split;
  [ intros M (ex' & ts' & HM); discriminate HM
  | intros Q (ex' & ts' & HQ); simpl in HQ; injection HQ as _ <- _;
    exists p0; split; [repeat eexists
    | apply (unsettled _ _ _ w_all w_fb); try reflexivity; apply cgl; right; reflexivity] ].

Ltac rel_q q0 i0 p0 :=
  right; eexists; split;
  [ exists q0, i0; split; [reflexivity | qs]
  | split;
    [ intros M (ex' & ts' & HM); discriminate HM
    | intros Q (ex' & ts' & HQ); simpl in HQ; injection HQ as _ <- _;
      exists p0; split; [repeat eexists | split;
        [exists w_all; reflexivity | apply self_answers; repeat eexists]] ] ].

Lemma wf21 : wf (fun _ => True) tree21.
Proof.
  split; [|split].
  - intros r D' H. walk r H; try discriminate H.
    + split; [info_q (eats Beans Mary) cg21 | left; reflexivity].
    + split; [info_q (eats Eggplant Fred) cg21 | rel_q (@nil nat) 0 (eats Beans Fred)].
    + split.
      * split; [|intros Q (ex' & ts' & HQ); discriminate HQ].
        intros M HM. apply tree21_ass in HM. destruct HM as [_ ->].
        apply (unsettled _ _ _ w_all w_no); try reflexivity; apply cg21; left; reflexivity.
      * right. eexists. split; [exists [0], 0; split; [reflexivity | qs]|]. split.
        -- intros M HM. apply tree21_ass in HM. destruct HM as [_ ->].
           apply self_answers. exists Beans. reflexivity.
        -- intros Q (ex' & ts' & HQ); discriminate HQ.
    + split; [info_q (eats Beans Mary) cg21 | rel_q (@nil nat) 1 (eats Beans Mary)].
  - intros r M q Q HM HQ (i & t & Hr) HC. apply tree21_ass in HM. destruct HM as [-> ->].
    destruct q as [|a [|b q]].
    + destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _. destruct (fb_open HC).
    + simpl in Hr. injection Hr as <- <- <-. exists 0. reflexivity.
    + simpl in Hr. injection Hr as _ _ Hr. destruct q; discriminate Hr.
  - intros r M _ HM _. apply tree21_ass in HM. destruct HM as [-> ->].
    exists [0], (what_did eats Fred), [1], (what_did eats Mary).
    split; [|split; [|apply what_neq; [exact eats_inj | discriminate]]];
      (split; [eapply cand_in; qs | split; [qs | apply inct_CF; eexists; apply qeq_refl]]).
Qed.

Lemma wfmx : wf (fun _ => True) tree_mixed.
Proof.
  split; [|split].
  - intros r D' H. walk r H; try discriminate H.
    + split; [info_q (eats Beans Mary) cgmx | left; reflexivity].
    + split; [info_q (eats Eggplant Fred) cgmx | rel_q (@nil nat) 0 (eats Beans Fred)].
    + split.
      * split; [|intros Q (ex' & ts' & HQ); discriminate HQ].
        intros M HM. apply mixed_ass in HM. destruct HM as [_ ->].
        apply (unsettled _ _ _ w_all w_no); try reflexivity; apply cgmx; left; reflexivity.
      * right. eexists. split; [exists [0], 0; split; [reflexivity | qs]|]. split.
        -- intros M HM. apply mixed_ass in HM. destruct HM as [_ ->].
           apply self_answers. exists Beans. reflexivity.
        -- intros Q (ex' & ts' & HQ); discriminate HQ.
    + split; [info_q (eats Beans Mary) cgmx | rel_q (@nil nat) 1 (eats Beans Mary)].
    + split; [info_q (eats Eggplant Mary) cgmx | rel_q (@nil nat) 2 (eats Eggplant Mary)].
  - intros r M q Q HM HQ (i & t & Hr) HC. apply mixed_ass in HM. destruct HM as [-> ->].
    destruct q as [|a [|b q]].
    + destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _. destruct (fb_open HC).
    + simpl in Hr. injection Hr as <- <- <-. exists 0. reflexivity.
    + simpl in Hr. injection Hr as _ _ Hr. destruct q; discriminate Hr.
  - intros r M _ HM _. apply mixed_ass in HM. destruct HM as [-> ->].
    exists [1], (who_ate eats Beans), [2], (who_ate eats Eggplant).
    split; [|split; [|apply who_neq; [exact eats_inj | discriminate]]];
      (split; [eapply cand_in; qs | split; [qs | apply inct_FC; eexists; apply qeq_refl]]).
Qed.

Theorem other_questions : other_questions_statement.
Proof.
  split; [|split; [|split]].
  - intros E W D r M. exists (fun _ => False). intros s [].
  - intros E W ate D r x y dec (s1 & Q1 & s2 & Q2 & (C1 & H1 & K1) & (C2 & H2 & K2) & N).
    apply inct_CF in K1. apply inct_CF in K2.
    destruct K1 as (x1 & K1). destruct K2 as (x2 & K2).
    destruct (dec x1 x) as [-> | N1]; [|exists x1, s1, Q1; auto].
    destruct (dec x2 x) as [-> | N2]; [|exists x2, s2, Q2; auto].
    destruct N. eapply qeq_trans; [exact K1 | apply qeq_sym; exact K2].
  - split; [exact wf21|]. split.
    + intros r. split.
      * intros (m & ts & H). walk r H; try discriminate H; auto.
      * intros [-> | ->]; qs.
    + apply (unsettled _ _ _ w_all w_fb); try reflexivity; apply cg21; right; reflexivity.
  - split; [exact wfmx|]. split.
    + intros r. split.
      * intros (m & ts & H). walk r H; try discriminate H; auto.
      * intros [-> | ->]; qs.
    + intros K. apply inct_FC in K. destruct K as (y & K).
      discriminate (what_who _ _ _ _ _ eats_inj K Fred Mary).
Qed.

(* ---------------- Statement 6 ---------------- *)

Lemma part_question : forall W (Q : hq W), QP.is_question W (part Q).
Proof.
  intros W Q. split; [|split].
  - intros i p _; reflexivity.
  - intros i j H p Hp; symmetry; exact (H p Hp).
  - intros i j k H K p Hp; rewrite (H p Hp); exact (K p Hp).
Qed.

Theorem ct_questions : ct_questions_statement.
Proof.
  split; [|split; [|split]].
  - intros E W M. pose proof (proj1 (proj2 (ct_focus E W TT M))) as U. split.
    + intros S HS. split; [apply part_question|]. intros i j H p Hp.
      apply H. apply U. exists S. auto.
    + intros i j. split.
      * intros H S HS p Hp. apply H. apply U. exists S. auto.
      * intros H p Hp. apply U in Hp. destruct Hp as (S & HS & Sp). exact (H S HS p Sp).
  - intros E W ate dom x fin i j. rewrite QP.who_from_whether. split.
    + intros H y _. apply (H (ate y x)). exists y. reflexivity.
    + intros H p (y & ->). exact (H y (fin y)).
  - intros H. specialize (H w_no (fun a b => match a with Mary => true | _ => false end)).
    assert (K : part (what_did eats Fred) w_no (fun a b => match a with Mary => true | _ => false end))
      by (intros p (y & ->); reflexivity).
    pose proof (H K (eats Beans Mary) (ex_intro _ Mary (ex_intro _ Beans eq_refl))) as C.
    discriminate C.
  - intros W p w0. unfold QP.whether, QP.of_denotation. repeat split.
    + intros H. exact (H p eq_refl).
    + intros H q <-. exact H.
    + intros H. exact (H p (or_introl eq_refl)).
    + intros H q [-> | ->]; [exact H | unfold neg; rewrite H; reflexivity].
    + intros H. pose proof (H (neg p) eq_refl) as K. unfold neg in K.
      destruct (p i), (p j); simpl in K; congruence.
    + intros H q <-. unfold neg. rewrite H. reflexivity.
    + intros [H _]. destruct (H p eq_refl) as (q & <- & K). specialize (K w0).
      unfold neg in K. destruct (p w0); discriminate K.
Qed.

(* ---------------- Counting ---------------- *)

Lemma cnt_le : forall N w, cnt N w <= N.
Proof.
  intros N w. unfold cnt. rewrite <- (length_seq N 0) at 2. generalize (seq 0 N).
  induction l as [|a l IH]; simpl; [lia|]. destruct (w a); simpl; lia.
Qed.

Definition wk (k : nat) : nw := fun x => x <? k.
Lemma cnt_wk : forall N k, k <= N -> cnt N (wk k) = k.
Proof.
  intros N k L. unfold cnt. replace N with (k + (N - k)) by lia.
  rewrite seq_app, filter_app, length_app. simpl.
  assert (A : forall l, (forall x, In x l -> x < k) -> length (filter (wk k) l) = length l).
  { induction l as [|a l IH]; intros H; simpl; [reflexivity|]. unfold wk at 1.
    rewrite (proj2 (Nat.ltb_lt a k)); [simpl; rewrite IH; auto|]; auto with datatypes. }
  assert (B : forall l, (forall x, In x l -> k <= x) -> length (filter (wk k) l) = 0).
  { induction l as [|a l IH]; intros H; simpl; [reflexivity|]. unfold wk at 1.
    rewrite (proj2 (Nat.ltb_ge a k)); [apply IH|]; auto with datatypes. }
  rewrite A, B, length_seq; [lia| |]; intros x H; apply in_seq in H; lia.
Qed.

Lemma all_cnt : forall N w, d_all N hold w = (cnt N w =? N).
Proof.
  intros N w. unfold d_all, hold, cnt.
  assert (G : forall l, forallb (fun x => w x) l = (length (filter w l) =? length l)).
  { induction l as [|a l IH]; [reflexivity|]. simpl. destruct (w a); simpl; [exact IH|].
    symmetry. apply Nat.eqb_neq. pose proof (filter_length_le w l). lia. }
  rewrite G, length_seq. reflexivity.
Qed.
Lemma some_cnt : forall N w, d_some N hold w = (1 <=? cnt N w).
Proof.
  intros N w. unfold d_some, hold, cnt. induction (seq 0 N) as [|a l IH]; [reflexivity|].
  simpl. destruct (w a); simpl; [reflexivity | exact IH].
Qed.
Lemma none_cnt : forall N w, d_all N (fun x => neg (hold x)) w = (cnt N w =? 0).
Proof.
  intros N w. unfold d_all, hold, cnt, neg. induction (seq 0 N) as [|a l IH]; [reflexivity|].
  simpl. destruct (w a); simpl; [reflexivity | exact IH].
Qed.
Lemma most_cnt : forall N w, d_most N hold w = (N <? 2 * cnt N w).
Proof. reflexivity. Qed.

(* A proposition that fixes the count is a complete answer to "How many",
   and one true at two worlds with different counts is not. *)
Lemma fixes : forall N (p : prp nw) n, (forall w, p w = true -> cnt N w = n) ->
  complete p (how_many N).
Proof.
  intros N p n H q (m & ->). destruct (Nat.eq_dec n m) as [-> | K].
  - left. intros w Hw. apply Nat.eqb_eq. exact (H w Hw).
  - right. intros w Hw. apply Nat.eqb_neq. rewrite (H w Hw). exact K.
Qed.
Lemma not_fixes : forall N (p : prp nw) i j, i <= N -> j <= N -> i <> j ->
  p (wk i) = true -> p (wk j) = true -> ~ complete p (how_many N).
Proof.
  intros N p i j Li Lj Nij Pi Pj H.
  apply (unsettled _ (tr p) (fun w => cnt N w =? i) (wk i) (wk j)); auto.
  - apply Nat.eqb_eq. apply cnt_wk. exact Li.
  - apply Nat.eqb_neq. rewrite cnt_wk; auto.
  - apply H. exists i. reflexivity.
Qed.

Lemma all_complete : forall N, complete (d_all N hold) (how_many N).
Proof. intros N. apply (fixes N _ N). intros w H. rewrite all_cnt in H. apply Nat.eqb_eq. exact H. Qed.
Lemma none_complete : forall N, complete (d_all N (fun x => neg (hold x))) (how_many N).
Proof. intros N. apply (fixes N _ 0). intros w H. rewrite none_cnt in H. apply Nat.eqb_eq. exact H. Qed.
Lemma some_open : forall N, 2 <= N -> ~ complete (d_some N hold) (how_many N).
Proof.
  intros N L. apply (not_fixes N _ 1 2); try lia; rewrite some_cnt, cnt_wk; try lia; reflexivity.
Qed.
Lemma most_open : forall N, 3 <= N -> ~ complete (d_most N hold) (how_many N).
Proof.
  intros N L. apply (not_fixes N _ N (N - 1)); try lia;
    rewrite most_cnt, cnt_wk; try lia; apply Nat.ltb_lt; lia.
Qed.

(* ---------------- Statement 7 ---------------- *)

Lemma tree40_ass : forall N s M, ass (tree40 N) s M ->
  (s = [0;0] /\ M = Lex TT (d_some N hold)) \/ (s = [1;0] /\ M = Lex TT (d_most N hold)).
Proof.
  intros N s M (ex & ts & H). walk s H; try discriminate H; injection H as _ <- _; auto.
Qed.
Lemma tree44_ass : forall N s M, ass (tree44 N) s M ->
  (s = [0;0] /\ M = Lex TT (d_some N hold)) \/ (s = [1;0] /\ M = Lex TT (d_most N hold)) \/
  (s = [3] /\ M = Lex TT (d_all N hold)).
Proof.
  intros N s M (ex & ts & H). walk s H; try discriminate H; injection H as _ <- _; auto.
Qed.

Lemma dom2 : forall (q : path) a b i t, [a; b] = q ++ i :: t -> q = [] \/ exists j, [a;b] = q ++ [j].
Proof.
  intros q a b i t H. destruct q as [|x [|y q]]; [left; reflexivity | right | exfalso].
  - simpl in H. injection H as <- _ _. exists b. reflexivity.
  - simpl in H. injection H as _ _ H. destruct q; discriminate H.
Qed.
Lemma dom1 : forall (q : path) a i t, [a] = q ++ i :: t -> [a] = q ++ [a].
Proof.
  intros q a i t H. destruct q as [|x q]; [reflexivity|].
  simpl in H. injection H as _ H. destruct q; discriminate H.
Qed.

Lemma printed_one : forall E W (D : dtree E W) r M q1 Q1 q2 Q2,
  min_printed D -> ass D r M -> ques D q1 Q1 -> ques D q2 Q2 ->
  complete (ord M) Q1 -> complete (ord M) Q2 -> q1 = q2.
Proof.
  intros E W D r M q1 Q1 q2 Q2 H HM H1 H2 C1 C2.
  destruct (H r M q1 Q1 HM H1 C1) as (i & Hi). destruct (H r M q2 Q2 HM H2 C2) as (j & Hj).
  rewrite Hi in Hj. apply app_inj_tail in Hj. exact (proj1 Hj).
Qed.

Lemma self_complete : forall W (p : prp W), complete p (polar1 p).
Proof. intros W p q <-. left. intros w H; exact H. Qed.

Lemma most_some : forall N, complete (d_most N hold) (polar1 (d_some N hold)).
Proof.
  intros N q <-. left. intros w H. unfold tr in H. rewrite most_cnt in H.
  rewrite some_cnt. apply Nat.ltb_lt in H. apply Nat.leb_le. lia.
Qed.

Theorem attachment : attachment_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros W p Q (w0 & H0). split.
    + intros H i j Hi Hj q Hq. destruct (H q Hq) as [K | K]; rewrite (K i Hi), (K j Hj); reflexivity.
    + intros H q Hq. destruct (q w0) eqn:Eq; [left | right]; intros w Hw;
        rewrite (H w w0 Hw H0 q Hq); exact Eq.
  - intros E W M p. pose proof (proj1 (proj2 (ct_focus E W TT M))) as U. split.
    + intros H S HS q Hq. apply H. apply U. exists S. auto.
    + intros H q Hq. apply U in Hq. destruct Hq as (S & HS & Sq). exact (H S HS q Sq).
  - exact printed_one.
  - intros N L. repeat split.
    + intros H.
      assert (C : [2] = @nil nat); [|discriminate C].
      apply (printed_one _ _ _ [2;0] (Lex TT (d_all N hold)) _ (polar1 (d_all N hold)) _ (how_many N) H);
        try qs; [apply self_complete | apply all_complete].
    + intros H.
      assert (C : [2] = @nil nat); [|discriminate C].
      apply (printed_one _ _ _ [3] (Lex TT (d_all N hold)) _ (polar1 (d_all N hold)) _ (how_many N) H);
        try qs; [apply self_complete | apply all_complete].
    + intros H.
      assert (C : [0] = [1]); [|discriminate C].
      apply (printed_one _ _ _ [1;0] (Lex TT (d_most N hold)) _ (polar1 (d_some N hold))
               _ (polar1 (d_most N hold)) H);
        try qs; [apply most_some | apply self_complete].
    + intros H. destruct (H [2;0] (Lex TT (d_all N hold)) [] (how_many N)) as (i & Hi);
        [qs | qs | exists 2, [0]; reflexivity | apply all_complete | discriminate Hi].
    + intros r M q Q HM HQ (i & t & Hr) HC. apply tree44_ass in HM.
      destruct HM as [[-> ->] | [[-> ->] | [-> ->]]].
      * destruct (dom2 _ _ _ _ _ Hr) as [-> | K]; [|exact K].
        destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        destruct (some_open N ltac:(lia) HC).
      * destruct (dom2 _ _ _ _ _ Hr) as [-> | K]; [|exact K].
        destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        destruct (most_open N L HC).
      * exists 3. exact (dom1 _ _ _ _ Hr).
    + intros r M q Q HM HQ (i & t & Hr) HC. apply tree40_ass in HM.
      destruct HM as [[-> ->] | [-> ->]];
        (destruct (dom2 _ _ _ _ _ Hr) as [-> | K]; [|exact K]);
        destruct HQ as (ex & ts & HQ); simpl in HQ; injection HQ as _ <- _.
      * destruct (some_open N ltac:(lia) HC).
      * destruct (most_open N L HC).
  - intros N. split; [|split].
    + split.
      * intros H. destruct (le_lt_dec N 2) as [K | K]; [exact K | destruct (most_open N K H)].
      * intros L. apply (fixes N _ N). intros w H. rewrite most_cnt in H. apply Nat.ltb_lt in H.
        pose proof (cnt_le N w). lia.
    + split.
      * intros H. destruct (le_lt_dec N 1) as [K | K]; [exact K |].
        destruct (not_fixes N (fun w => 1 <=? N - cnt N w) 0 1); try lia; try exact H;
          rewrite cnt_wk by lia; apply Nat.leb_le; lia.
      * intros L. apply (fixes N _ 0). intros w H. apply Nat.leb_le in H.
        pose proof (cnt_le N w). lia.
    + apply (fixes N _ (N - 1)). intros w H. apply Nat.eqb_eq in H. lia.
Qed.

(* ---------------- Statement 8 ---------------- *)

(* A set with at most two members is not "How many", for N >= 2. *)
Lemma two_not_many : forall N (S : hq nw) a b, 2 <= N ->
  (forall p, S p -> p = a \/ p = b) -> ~ qeq (how_many N) S.
Proof.
  intros N S a b L H [K _].
  assert (V : forall n, n <= N -> peqv (fun w => cnt N w =? n) a \/ peqv (fun w => cnt N w =? n) b).
  { intros n _. destruct (K (fun w => cnt N w =? n)) as (q & Sq & E); [exists n; reflexivity|].
    destruct (H q Sq) as [-> | ->]; auto. }
  assert (X : forall m n c, m <= N -> peqv (fun w => cnt N w =? m) c ->
                 peqv (fun w => cnt N w =? n) c -> m = n).
  { intros m n c Lm P Q. specialize (P (wk m)). specialize (Q (wk m)).
    rewrite <- Q in P. rewrite (cnt_wk N m Lm), Nat.eqb_refl in P.
    symmetry in P. apply Nat.eqb_eq. exact P. }
  destruct (V 0) as [V0 | V0]; [lia| |]; (destruct (V 1) as [V1 | V1]; [lia| |]);
    (destruct (V 2) as [V2 | V2]; [lia| |]);
    first [ discriminate (X 0 1 _ ltac:(lia) V0 V1) | discriminate (X 0 2 _ ltac:(lia) V0 V2)
          | discriminate (X 1 2 _ ltac:(lia) V1 V2) ].
Qed.

Lemma yn_val : forall N g S,
  ct (App TT TT (Foc (Arr TT TT) yn (Lex (Arr TT TT) g))
        (App (Arr TE TT) TT (ALL_CT N) (Lex (Arr TE TT) hold))) S <->
  exists X : den nat nw detT, sameset S (polar2 (X hold)).
Proof.
  intros N g S. split.
  - intros (B & C & HB & (B1 & C1 & (X & _ & HB1) & HC1 & HC) & K). exists X.
    assert (E : forall c, C c <-> c = X hold).
    { intros c. rewrite (HC c). split.
      - intros (b & d & Hb & Hd & ->). apply HB1 in Hb. apply HC1 in Hd. subst. reflexivity.
      - intros ->. exists X, hold. split; [apply HB1; reflexivity|].
        split; [apply HC1; reflexivity | reflexivity]. }
    intros p. rewrite (K p). split.
    + intros (b & c & Hb & Hc & ->). apply HB in Hb. apply E in Hc. subst c.
      destruct Hb as [-> | ->]; [left | right]; reflexivity.
    + intros [-> | ->].
      * exists (fun p => p), (X hold). split; [apply HB; left; reflexivity|].
        split; [apply E; reflexivity | reflexivity].
      * exists neg, (X hold). split; [apply HB; right; reflexivity|].
        split; [apply E; reflexivity | reflexivity].
  - intros (X & K). exists yn, (eq (X hold)). split; [apply ss_refl|]. split.
    + exists (eq X), (eq (hold : den nat nw (Arr TE TT))).
      split; [exists X; split; [exact I | apply ss_refl]|]. split; [apply ss_refl|].
      intros c. split.
      * intros <-. exists X, hold. auto.
      * intros (b & d & <- & <- & ->). reflexivity.
    + intros p. rewrite (K p). split.
      * intros [-> | ->]; [exists (fun p => p), (X hold) | exists neg, (X hold)];
          (split; [|split; reflexivity]); [left | right]; reflexivity.
      * intros (b & c & [-> | ->] & <- & ->); [left | right]; reflexivity.
Qed.

Lemma all_not_two : forall N S, ct (all_not N) S -> exists a b, forall p, S p -> p = a \/ p = b.
Proof.
  intros N S (B & C & (X & _ & HB) & (B1 & C1 & HB1 & HC1 & HC) & K).
  exists (X hold), (X (fun x => neg (hold x))). intros p Hp. apply K in Hp.
  destruct Hp as (b & c & Hb & Hc & ->). apply HB in Hb. subst b.
  apply HC in Hc. destruct Hc as (f & d & Hf & Hd & ->).
  apply HB1 in Hf. apply HC1 in Hd. subst d. destruct Hf as [-> | ->]; [left | right]; reflexivity.
Qed.

(* Under a root question that A answers completely, A is immediately
   dominated by the root, which has no sister. *)
Lemma root_only : forall E W (D : dtree E W) r M Q,
  ques D [] Q -> hi_att D -> ass D r M -> complete (ord M) Q -> ind1 D r M -> inct Q M.
Proof.
  intros E W D r M Q HQ H HM HC (s & Q' & C & HQ' & K).
  destruct r as [|i t]; [destruct (ass_ques _ _ _ _ _ _ HM HQ)|].
  destruct (H _ _ [] Q HM HQ) as (j & Hj); [exists i, t; reflexivity | exact HC |].
  simpl in Hj. rewrite Hj in C. apply cand1 in C. subst s.
  rewrite (ques_fun _ _ _ _ _ _ HQ HQ'). exact K.
Qed.

Definition tree_pol (N : nat) : dtree nat nw :=
  Node true (Ques (how_many N))
    [Node false (Ques (polar2 (d_all N hold))) [Node true (Ass (not_all N)) []];
     Node false (Ques (polar2 (d_some N hold))) []].

Lemma not_all_val : forall N w, ord (not_all N) w = negb (cnt N w =? N).
Proof. intros N w. unfold not_all. simpl. unfold neg. rewrite all_cnt. reflexivity. Qed.

Lemma tree_pol_ass : forall N s M, ass (tree_pol N) s M -> s = [0;0] /\ M = not_all N.
Proof.
  intros N s M (ex & ts & H). walk s H; try discriminate H; injection H as _ <- _; auto.
Qed.
Lemma cgpol : forall N r k, k <= N -> (r = [0;0] \/ k < N) -> cg (fun _ => True) (tree_pol N) r (wk k).
Proof.
  intros N r k L H. split; [exact I|]. intros s M P HM.
  apply tree_pol_ass in HM. destruct HM as [-> ->].
  destruct H as [-> | H]; [destruct (prec_irr _ P)|].
  rewrite not_all_val, cnt_wk by exact L. rewrite (proj2 (Nat.eqb_neq k N)); [reflexivity | lia].
Qed.
Lemma cgpol_all : forall N, cg (fun _ => True) (tree_pol N) [0] (wk N).
Proof.
  intros N. split; [exact I|]. intros s M P HM. exfalso.
  apply tree_pol_ass in HM. destruct HM as [-> _].
  destruct P as [(i & t & H) | (c & i & j & t & u & Lij & H1 & H2)]; [discriminate H|].
  destruct c as [|x c]; simpl in H1, H2.
  - injection H1 as <- _. injection H2 as <- _. lia.
  - injection H2 as _ H2. destruct c; discriminate H2.
Qed.

Lemma not_all_complete : forall N, complete (ord (not_all N)) (how_many N) <-> N <= 1.
Proof.
  intros N. split.
  - intros H. destruct (le_lt_dec N 1) as [K | K]; [exact K|].
    destruct (not_fixes N (ord (not_all N)) 0 1); try lia; try exact H;
      rewrite not_all_val, cnt_wk by lia; rewrite (proj2 (Nat.eqb_neq _ _)); try reflexivity; lia.
  - intros L. apply (fixes N _ 0). intros w H. rewrite not_all_val in H.
    apply negb_true_iff, Nat.eqb_neq in H. pose proof (cnt_le N w). lia.
Qed.

Lemma pol_neq : forall N, 2 <= N ->
  ~ qeq (polar2 (d_all N hold)) (polar2 (d_some N hold)).
Proof.
  intros N L [H _]. destruct (H (d_all N hold)) as (q & [-> | ->] & K); [left; reflexivity| |].
  - specialize (K (wk 1)). rewrite all_cnt, some_cnt, cnt_wk in K by lia.
    rewrite (proj2 (Nat.eqb_neq 1 N)) in K by lia. discriminate K.
  - specialize (K (wk 0)). unfold neg in K. rewrite all_cnt, some_cnt, cnt_wk in K by lia.
    rewrite (proj2 (Nat.eqb_neq 0 N)) in K by lia. discriminate K.
Qed.

Lemma some_true : forall N k, 1 <= k -> k <= N -> d_some N hold (wk k) = true.
Proof. intros N k L K. rewrite some_cnt, cnt_wk by exact K. apply Nat.leb_le. exact L. Qed.
Lemma some_false : forall N, d_some N hold (wk 0) = false.
Proof. intros N. rewrite some_cnt, cnt_wk by lia. reflexivity. Qed.
Lemma all_true : forall N, d_all N hold (wk N) = true.
Proof. intros N. rewrite all_cnt, cnt_wk by lia. apply Nat.eqb_refl. Qed.
Lemma all_false : forall N k, k < N -> d_all N hold (wk k) = false.
Proof. intros N k L. rewrite all_cnt, cnt_wk by lia. apply Nat.eqb_neq. lia. Qed.

Lemma wf_pol : forall N, 2 <= N -> wf (fun _ => True) (tree_pol N).
Proof.
  intros N L. split; [|split].
  - intros r D' H. walk r H; try discriminate H.
    + split; [|left; reflexivity]. split; [intros M (ex & ts & HM); discriminate HM|].
      intros Q (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
      exists (fun w => cnt N w =? 0). split; [exists 0; reflexivity|].
      apply (unsettled _ _ _ (wk 0) (wk 1)).
      * apply cgpol; [lia | right; lia].
      * apply cgpol; [lia | right; lia].
      * rewrite cnt_wk by lia. reflexivity.
      * rewrite cnt_wk by lia. reflexivity.
    + split.
      * split; [intros M (ex & ts & HM); discriminate HM|].
        intros Q (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        exists (d_all N hold). split; [left; reflexivity|].
        apply (unsettled _ _ _ (wk N) (wk 0));
          [apply cgpol_all | apply cgpol; [lia | right; lia] | apply all_true | apply all_false; lia].
      * right. exists (how_many N). split; [exists [], 0; split; [reflexivity | qs]|].
        split; [intros M (ex & ts & HM); discriminate HM|].
        intros Q (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        exists (d_all N hold). split; [left; reflexivity|].
        split; [exists (wk N); apply all_true|].
        exists (fun w => cnt N w =? N). split; [exists N; reflexivity|].
        apply all_complete. exists N. reflexivity.
    + split.
      * split; [|intros Q (ex & ts & HQ); discriminate HQ].
        intros M HM. apply tree_pol_ass in HM. destruct HM as [_ ->].
        apply (unsettled _ _ _ (wk 0) (wk N)).
        -- apply cgpol; [lia | left; reflexivity].
        -- apply cgpol; [lia | left; reflexivity].
        -- rewrite not_all_val, cnt_wk by lia. rewrite (proj2 (Nat.eqb_neq 0 N)) by lia. reflexivity.
        -- rewrite not_all_val, cnt_wk by lia. rewrite Nat.eqb_refl. reflexivity.
      * right. eexists. split; [exists [0], 0; split; [reflexivity | qs]|].
        split; [|intros Q (ex & ts & HQ); discriminate HQ].
        intros M HM. apply tree_pol_ass in HM. destruct HM as [_ ->].
        apply self_answers. right. reflexivity.
    + split.
      * split; [intros M (ex & ts & HM); discriminate HM|].
        intros Q (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        exists (d_some N hold). split; [left; reflexivity|].
        apply (unsettled _ _ _ (wk 1) (wk 0));
          [apply cgpol; [lia | right; lia] | apply cgpol; [lia | right; lia]
          | apply some_true; lia | apply some_false].
      * right. exists (how_many N). split; [exists [], 1; split; [reflexivity | qs]|].
        split; [intros M (ex & ts & HM); discriminate HM|].
        intros Q (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
        exists (d_some N hold). split; [left; reflexivity|].
        split; [exists (wk 1); apply some_true; lia|].
        exists (fun w => cnt N w =? 0). split; [exists 0; reflexivity|].
        right. intros w Hw. unfold tr in Hw. rewrite some_cnt in Hw.
        apply Nat.leb_le in Hw. apply Nat.eqb_neq. lia.
  - intros r M q Q HM HQ (i & t & Hr) HC. apply tree_pol_ass in HM. destruct HM as [-> ->].
    destruct (dom2 _ _ _ _ _ Hr) as [-> | K]; [|exact K].
    destruct HQ as (ex & ts & HQ). simpl in HQ. injection HQ as _ <- _.
    apply not_all_complete in HC. lia.
  - intros r M _ HM _. apply tree_pol_ass in HM. destruct HM as [-> ->].
    exists [0], (polar2 (d_all N hold)), [1], (polar2 (d_some N hold)).
    split; [|split; [|exact (pol_neq N L)]];
      (split; [eapply cand_in; qs | split; [qs|]]);
      (eexists; split; [apply yn_val; eexists; apply ss_refl | apply qeq_refl]).
Qed.

Theorem scope_inversion : scope_inversion_statement.
Proof.
  split; [|split; [|split]].
  - intros N L. split; [|split].
    + intros D r HQ H. split; intros HM K.
      * destruct (root_only _ _ D r _ _ HQ H HM (none_complete N) K) as (S & HS & E).
        destruct (all_not_two N S HS) as (a & b & T). exact (two_not_many N S a b L T E).
      * destruct (root_only _ _ D r _ _ HQ H HM (all_complete N) K) as (S & HS & E).
        apply yn_val in HS. destruct HS as (X & T).
        apply (two_not_many N S (X hold) (neg (X hold)) L); [|exact E].
        intros p Hp. apply T. exact Hp.
    + exists (tree_pol N), [0;0]. split; [exact (wf_pol N L)|]. split; [qs|]. split; qs.
    + apply (unsettled _ _ _ (wk 1) (wk 0)).
      * unfold tr. rewrite not_all_val, cnt_wk by lia. rewrite (proj2 (Nat.eqb_neq 1 N)) by lia. reflexivity.
      * unfold tr. rewrite not_all_val, cnt_wk by lia. rewrite (proj2 (Nat.eqb_neq 0 N)) by lia. reflexivity.
      * apply some_true; lia.
      * apply some_false.
  - intros N k. destruct (k 0) eqn:Ek; [left | right]; intros w Hw;
      unfold tr in Hw; change (ord (all_not N)) with (d_all N (fun x => neg (hold x))) in Hw;
      rewrite none_cnt in Hw; apply Nat.eqb_eq in Hw; rewrite Hw; exact Ek.
  - exact not_all_complete.
  - intros E W g X P M.
    assert (A : forall S, ct M S -> forall p, S p).
    { intros S (B & C & HB & (B1 & C1 & (Y & _ & HB1) & HC1 & HC) & K) p. apply K.
      exists (fun _ => p), (Y P). split; [apply HB; exact I|]. split; [|reflexivity].
      apply HC. exists Y, P. split; [apply HB1; reflexivity|].
      split; [apply HC1; reflexivity | reflexivity]. }
    split; [exact A|]. intros p (u & Hu) (v & Hv). split.
    + intros (S & HS & [_ H]). destruct (H (fun _ => true) (A S HS _)) as (q & <- & Eq).
      specialize (Eq v). rewrite Hv in Eq. discriminate Eq.
    + intros (S & HS & [_ H]). destruct (H (fun _ => true) (A S HS _)) as (q & [-> | ->] & Eq).
      * specialize (Eq v). rewrite Hv in Eq. discriminate Eq.
      * specialize (Eq u). unfold neg in Eq. rewrite Hu in Eq. discriminate Eq.
Qed.

(* The hypotheses of statement 8(a) can be met: the answer directly under
   "How many" satisfies highest attachment (and has no strategy). *)
Lemma hyp_8a_met : forall N,
  let D := pair_tree (how_many N) (all_not N) in
  ques D [] (how_many N) /\ hi_att D /\ ass D [0] (all_not N).
Proof.
  intros N D. split; [qs|]. split; [|qs].
  intros r M q Q (ex & ts & HM) _ (i & t & Hr) _. walk r HM; try discriminate HM.
  exists 0. exact (dom1 _ _ _ _ Hr).
Qed.

Print Assumptions ct_focus.
Print Assumptions beans_values.
Print Assumptions exchange.
Print Assumptions congruence.
Print Assumptions other_questions.
Print Assumptions ct_questions.
Print Assumptions attachment.
Print Assumptions scope_inversion.
