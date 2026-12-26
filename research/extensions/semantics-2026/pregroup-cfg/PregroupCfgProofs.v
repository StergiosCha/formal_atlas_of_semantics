(* PregroupCfgProofs.v -- proofs of the statements in PregroupCfgSpec.v.
   No statement was changed to make a proof go through.  The switching
   lemma for the Atlas relation is used from PregroupCfgBase.v, which is
   copied from an unreviewed study. *)

From Coq Require Import List ZArith Lia Bool Relations Arith.
Import ListNotations.
Require Lambek.
Require DisCoCat.
From PGCFG Require Import PregroupCfgBase PregroupCfgSpec.

(* ================================================================== *)
(* Part A.  Contractions, nested pairs, the recognition function.      *)
(* ================================================================== *)

Section PartA.
Variable B : Type.
Local Notation Ty := (PG.Ty B).
Local Notation Simple := (PG.Simple B).

Lemma cstar_trans : forall x y z : Ty, cstar x y -> cstar y z -> cstar x z.
Proof. intros x y z. apply star_trans. Qed.

Lemma cstar_nil_inv : forall y : Ty, cstar [] y -> y = [].
Proof.
  intros y H. inversion H as [| y1 z Hc Hs]; [reflexivity |]. exfalso.
  destruct (contr_pair B _ _ Hc) as [u [a [v E]]].
  destruct u; discriminate.
Qed.

Lemma to_nil : forall x : Ty, PG.Le x [] -> cstar x [].
Proof.
  intros x [d]. destruct (normal_form B x [] d) as [z [C E]].
  destruct (estar_length B z [] E) as [K | K]; [subst; exact C |].
  simpl in K. lia.
Qed.

Lemma Bal_insert : forall (w : Ty), Bal w -> forall (u v : Ty) (a : Simple),
  w = u ++ v -> Bal (u ++ a :: PG.radj a :: v).
Proof.
  intros w H. induction H as [| b x y Hx IHx Hy IHy]; intros u v a E.
  - symmetry in E. apply app_eq_nil in E. destruct E; subst.
    exact (Bal_pair a [] [] Bal_nil Bal_nil).
  - destruct u as [| c u'].
    + simpl in E. subst v. simpl.
      exact (Bal_pair a [] _ Bal_nil (Bal_pair b x y Hx Hy)).
    + simpl in E. injection E as E1 E2. subst c.
      apply app_eq_app in E2. destruct E2 as [l [[K1 K2] | [K1 K2]]].
      * subst x v. pose proof (IHx u' l a eq_refl) as K.
        pose proof (Bal_pair b _ y K Hy) as K'.
        simpl. rewrite <- app_assoc in K'. simpl in K'. exact K'.
      * destruct l as [| c' l'].
        -- simpl in K2. subst v. rewrite app_nil_r in K1. subst u'.
           pose proof (IHx x [] a (eq_sym (app_nil_r x))) as K.
           pose proof (Bal_pair b _ y K Hy) as K'.
           simpl. rewrite <- app_assoc in K'. simpl in K'. exact K'.
        -- simpl in K2. injection K2 as K2 K3. subst c' y u'.
           pose proof (IHy l' v a eq_refl) as K.
           pose proof (Bal_pair b x _ Hx K) as K'.
           simpl. rewrite <- app_assoc. simpl. exact K'.
Qed.

Lemma cstar_Bal : forall x : Ty, cstar x [] -> Bal x.
Proof.
  intros x H. remember (@nil Simple) as e eqn:Ee.
  induction H as [x | x y z Hc Hs IH]; subst.
  - constructor.
  - destruct Hc as [u v a]. apply (Bal_insert (u ++ v)); auto.
Qed.

Lemma Bal_cstar : forall x : Ty, Bal x -> cstar x [].
Proof.
  intros x H. induction H as [| a x y Hx IHx Hy IHy]; [constructor |].
  apply cstar_trans with (a :: PG.radj a :: y).
  - apply (cstar_app_l B [a]). apply (cstar_app_r B (PG.radj a :: y) x [] IHx).
  - apply cstar_trans with y; [| exact IHy].
    econstructor; [exact (contr_step [] y a) | constructor].
Qed.

Lemma cstar_term_Bal : forall (x : Ty) (t : Simple), cstar x [t] ->
  exists u v, x = u ++ t :: v /\ Bal u /\ Bal v.
Proof.
  intros x t H. remember [t] as e eqn:Ee.
  induction H as [x | x y z Hc Hs IH]; subst.
  - exists [], []. repeat split; constructor.
  - destruct (IH eq_refl) as [u [v [E [Hu Hv]]]].
    destruct Hc as [u0 v0 a].
    apply app_eq_app in E. destruct E as [l [[K1 K2] | [K1 K2]]].
    + destruct l as [| c l'].
      * simpl in K2. rewrite app_nil_r in K1. subst u0 v0.
        exists (u ++ [a; PG.radj a]), v. split; [| split].
        -- rewrite <- app_assoc. reflexivity.
        -- apply (Bal_insert u Hu u [] a). symmetry. apply app_nil_r.
        -- exact Hv.
      * simpl in K2. injection K2 as K2 K3. subst c v u0.
        exists u, (l' ++ a :: PG.radj a :: v0). split; [| split].
        -- rewrite <- app_assoc. reflexivity.
        -- exact Hu.
        -- apply (Bal_insert (l' ++ v0) Hv). reflexivity.
    + subst u v0.
      exists (u0 ++ a :: PG.radj a :: l), v. split; [| split].
      * rewrite <- app_assoc. reflexivity.
      * apply (Bal_insert (u0 ++ l) Hu). reflexivity.
      * exact Hv.
Qed.

Lemma Bal_term_cstar : forall (u v : Ty) (t : Simple),
  Bal u -> Bal v -> cstar (u ++ t :: v) [t].
Proof.
  intros u v t Hu Hv. apply cstar_trans with (t :: v).
  - apply (cstar_app_r B (t :: v) u [] (Bal_cstar u Hu)).
  - apply (cstar_app_l B [t] v [] (Bal_cstar v Hv)).
Qed.

Lemma Le_Bal : forall x : Ty, PG.Le x [] <-> Bal x.
Proof.
  intros x. split.
  - intros H. apply cstar_Bal, to_nil, H.
  - intros H. apply cstar_Le, Bal_cstar, H.
Qed.

Lemma Le_term_Bal : forall (x : Ty) (t : Simple),
  PG.Le x [t] <-> exists u v, x = u ++ t :: v /\ Bal u /\ Bal v.
Proof.
  intros x t. split.
  - intros H. apply cstar_term_Bal, to_term, H.
  - intros [u [v [E [Hu Hv]]]]. subst. apply cstar_Le, Bal_term_cstar; assumption.
Qed.

(* Adjoints of compound types. *)
Lemma ladj_ty_cons : forall (a : Simple) (y : Ty),
  PG.ladj_ty (a :: y) = PG.ladj_ty y ++ [PG.ladj a].
Proof. reflexivity. Qed.

Lemma radj_ty_cons : forall (a : Simple) (y : Ty),
  PG.radj_ty (a :: y) = PG.radj_ty y ++ [PG.radj a].
Proof. reflexivity. Qed.

Lemma Le_ladj_cup : forall y : Ty, PG.Le (PG.ladj_ty y ++ y) [].
Proof.
  induction y as [| a y IH]; [apply PG.Le_refl |].
  rewrite ladj_ty_cons, <- app_assoc.
  eapply PG.Le_trans; [| exact IH].
  exact (PG.Le_subst B (PG.ladj_ty y) y [PG.ladj a; a] [] (PG.Le_cup_l B a)).
Qed.

Lemma Le_ladj_cap : forall y : Ty, PG.Le [] (y ++ PG.ladj_ty y).
Proof.
  induction y as [| a y IH]; [apply PG.Le_refl |].
  rewrite ladj_ty_cons.
  eapply PG.Le_trans; [exact (PG.Le_cap_l B a) |].
  pose proof (PG.Le_subst B [a] [PG.ladj a] [] _ IH) as K.
  simpl in K. simpl. rewrite <- app_assoc in K. exact K.
Qed.

Lemma Le_radj_cup : forall y : Ty, PG.Le (y ++ PG.radj_ty y) [].
Proof.
  induction y as [| a y IH]; [apply PG.Le_refl |].
  rewrite radj_ty_cons.
  eapply PG.Le_trans; [| exact (PG.Le_cup_r B a)].
  pose proof (PG.Le_subst B [a] [PG.radj a] _ [] IH) as K.
  simpl in K. simpl. rewrite <- app_assoc in K. exact K.
Qed.

Lemma Le_radj_cap : forall y : Ty, PG.Le [] (PG.radj_ty y ++ y).
Proof.
  induction y as [| a y IH]; [apply PG.Le_refl |].
  rewrite radj_ty_cons, <- app_assoc.
  eapply PG.Le_trans; [exact IH |].
  exact (PG.Le_subst B (PG.radj_ty y) y [] [PG.radj a; a] (PG.Le_cap_r B a)).
Qed.

Lemma dual_l : forall x y : Ty, PG.Le x y <-> PG.Le (PG.ladj_ty y ++ x) [].
Proof.
  intros x y. split; intros H.
  - eapply PG.Le_trans; [| exact (Le_ladj_cup y)].
    apply PG.Le_tensor; [apply PG.Le_refl | exact H].
  - pose proof (PG.Le_tensor B _ _ _ _ (Le_ladj_cap y) (PG.Le_refl B x)) as K1.
    pose proof (PG.Le_tensor B _ _ _ _ (PG.Le_refl B y) H) as K2.
    simpl in K1. rewrite <- app_assoc in K1. rewrite app_nil_r in K2.
    exact (PG.Le_trans B _ _ _ K1 K2).
Qed.

Lemma dual_r : forall x y : Ty, PG.Le x y <-> PG.Le (x ++ PG.radj_ty y) [].
Proof.
  intros x y. split; intros H.
  - eapply PG.Le_trans; [| exact (Le_radj_cup y)].
    apply PG.Le_tensor; [exact H | apply PG.Le_refl].
  - pose proof (PG.Le_tensor B _ _ _ _ (PG.Le_refl B x) (Le_radj_cap y)) as K1.
    pose proof (PG.Le_tensor B _ _ _ _ H (PG.Le_refl B y)) as K2.
    rewrite app_nil_r in K1. rewrite app_assoc in K1. simpl in K2.
    exact (PG.Le_trans B _ _ _ K1 K2).
Qed.

(* The recognition function. *)
Section Decide.
Variable eqb : B -> B -> bool.
Hypothesis eqb_spec : forall a b, eqb a b = true <-> a = b.

Lemma simple_eqb_spec : forall a b : Simple, simple_eqb eqb a b = true <-> a = b.
Proof.
  intros [a n] [b m]. unfold simple_eqb. simpl.
  rewrite andb_true_iff, eqb_spec, Z.eqb_eq. split.
  - intros [E1 E2]. subst. reflexivity.
  - intros E. injection E as E1 E2. auto.
Qed.

Lemma skipn_len_app : forall (X : Type) (l1 l2 : list X), skipn (length l1) (l1 ++ l2) = l2.
Proof. intros X l1 l2. induction l1; simpl; auto. Qed.

Lemma firstn_len_app : forall (X : Type) (l1 l2 : list X), firstn (length l1) (l1 ++ l2) = l1.
Proof. intros X l1 l2. induction l1; simpl; [reflexivity | f_equal; auto]. Qed.

Lemma balf_sound : forall n (x : Ty), balf eqb n x = true -> Bal x.
Proof.
  induction n as [| n IH]; intros x H; destruct x as [| a rest]; simpl in H;
    try constructor; try discriminate.
  apply existsb_exists in H. destruct H as [i [_ H]].
  destruct (skipn i rest) as [| b y] eqn:E; [discriminate |].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply simple_eqb_spec in H1. subst b.
  rewrite <- (firstn_skipn i rest), E.
  apply Bal_pair; apply IH; assumption.
Qed.

Lemma balf_complete : forall n (x : Ty), Bal x -> length x <= n -> balf eqb n x = true.
Proof.
  induction n as [| n IH]; intros x H L; destruct H as [| a x1 y H1 H2];
    try reflexivity.
  - simpl in L. lia.
  - simpl. apply existsb_exists. exists (length x1).
    simpl in L. rewrite length_app in L. simpl in L. split.
    + apply in_seq. rewrite length_app. simpl. lia.
    + rewrite skipn_len_app, firstn_len_app.
      rewrite (proj2 (simple_eqb_spec _ _) eq_refl). simpl.
      rewrite (IH x1 H1), (IH y H2) by lia. reflexivity.
Qed.

Lemma leb_spec : forall x y : Ty, PG.Le x y <-> leb eqb x y = true.
Proof.
  intros x y. unfold leb. rewrite dual_r, Le_Bal. split.
  - intros H. apply balf_complete; [exact H | lia].
  - apply balf_sound.
Qed.
End Decide.

Lemma Le_single_eq : forall a b : Simple, PG.Le [a] [b] -> a = b.
Proof.
  intros a b H. apply to_term in H. apply cstar_single in H.
  injection H as E. auto.
Qed.

End PartA.

(* ---------------- Statement 1 ---------------- *)
Theorem contractions_only : contractions_only_statement.
Proof.
  intros B. split; [| split; [| split; [| split]]].
  - intros x t. split; [apply to_term | apply cstar_Le].
  - intros x. split; [apply to_nil | apply cstar_Le].
  - intros a. split; [apply PG.Le_cap_r |].
    intros H. apply cstar_nil_inv in H. discriminate.
  - intros x. split; [apply cstar_Bal | apply Bal_cstar].
  - intros x t. split; [apply cstar_term_Bal |].
    intros [u [v [E [Hu Hv]]]]. subst. apply Bal_term_cstar; assumption.
Qed.

(* ---------------- Statement 2 ---------------- *)
Theorem duality_decision : duality_decision_statement.
Proof.
  intros B. split; [| split].
  - intros x y. split; [apply dual_l | apply dual_r].
  - intros eqb Heq x y. apply leb_spec. exact Heq.
  - intros f Hf a b.
    destruct (f [(a, 0%Z)] [(b, 0%Z)]) eqn:E.
    + left. apply Hf in E. apply Le_single_eq in E. injection E as E. exact E.
    + right. intros K. subst b.
      rewrite (proj1 (Hf _ _) (PG.Le_refl B _)) in E. discriminate.
Qed.

(* ================================================================== *)
(* Part B.  Rewriting systems; the grammar G1.                         *)
(* ================================================================== *)

Section Rewrite.
Variable V : Type.
Variable R : rules V.

Lemma derives_trans : forall x y z : list V,
  derives R x y -> derives R y z -> derives R x z.
Proof.
  intros x y z H. unfold derives in *.
  induction H as [x | x y0 y Hs Hd IH]; intros K; [exact K |].
  econstructor 2; [exact Hs | apply IH; exact K].
Qed.

Lemma step_ctx : forall (u v x y : list V),
  step R x y -> step R (u ++ x ++ v) (u ++ y ++ v).
Proof.
  intros u v x y [u0 v0 A alpha H].
  replace (u ++ (u0 ++ A :: v0) ++ v) with ((u ++ u0) ++ A :: (v0 ++ v))
    by (rewrite <- !app_assoc; reflexivity).
  replace (u ++ (u0 ++ alpha ++ v0) ++ v) with ((u ++ u0) ++ alpha ++ (v0 ++ v))
    by (rewrite <- !app_assoc; reflexivity).
  constructor. exact H.
Qed.

Lemma derives_ctx : forall (u v x y : list V),
  derives R x y -> derives R (u ++ x ++ v) (u ++ y ++ v).
Proof.
  intros u v x y H. induction H; [constructor |].
  econstructor; [apply step_ctx; eassumption | assumption].
Qed.

Lemma derives_app : forall x1 y1 x2 y2 : list V,
  derives R x1 y1 -> derives R x2 y2 -> derives R (x1 ++ x2) (y1 ++ y2).
Proof.
  intros x1 y1 x2 y2 H1 H2. apply derives_trans with (y1 ++ x2).
  - pose proof (derives_ctx [] x2 _ _ H1) as K. exact K.
  - pose proof (derives_ctx y1 [] _ _ H2) as K. rewrite !app_nil_r in K. exact K.
Qed.

Lemma derives_one : forall (A : V) (alpha : list V), R A alpha -> derives R [A] alpha.
Proof.
  intros A alpha H. econstructor; [| constructor].
  pose proof (step_rule V R [] [] A alpha H) as K.
  simpl in K. rewrite app_nil_r in K. exact K.
Qed.

Lemma derives_cons : forall (A : V) (x y : list V),
  derives R x y -> derives R (A :: x) (A :: y).
Proof.
  intros A x y H. pose proof (derives_ctx [A] [] _ _ H) as K.
  rewrite !app_nil_r in K. exact K.
Qed.

(* Parallel derivations: every symbol is kept or rewritten by a rule whose
   right-hand side is derived further. *)
Inductive gens : list V -> list V -> Prop :=
| gens_nil  : gens [] []
| gens_keep : forall A x y, gens x y -> gens (A :: x) (A :: y)
| gens_rule : forall A beta y1 x y2,
    R A beta -> gens beta y1 -> gens x y2 -> gens (A :: x) (y1 ++ y2).

Lemma gens_refl : forall x, gens x x.
Proof. induction x; constructor; auto. Qed.

Lemma gens_app : forall x1 y1 x2 y2,
  gens x1 y1 -> gens x2 y2 -> gens (x1 ++ x2) (y1 ++ y2).
Proof.
  intros x1 y1 x2 y2 H1 H2. induction H1; simpl; auto.
  - constructor. auto.
  - rewrite <- app_assoc. econstructor; eauto.
Qed.

Lemma gens_app_inv : forall x1 x2 y,
  gens (x1 ++ x2) y -> exists y1 y2, y = y1 ++ y2 /\ gens x1 y1 /\ gens x2 y2.
Proof.
  induction x1 as [| A x1 IH]; intros x2 y H.
  - exists [], y. repeat split; [constructor | exact H].
  - simpl in H. inversion H as [| A' x' y' H' | A' beta z1 x' z2 HR Hb H']; subst.
    + destruct (IH _ _ H') as [y1 [y2 [E [K1 K2]]]]. subst.
      exists (A :: y1), y2. repeat split; [constructor; auto | auto].
    + destruct (IH _ _ H') as [y1 [y2 [E [K1 K2]]]]. subst.
      exists (z1 ++ y1), y2. split; [apply app_assoc |].
      split; [econstructor; eauto | auto].
Qed.

Lemma gens_trans : forall x y, gens x y -> forall z, gens y z -> gens x z.
Proof.
  intros x y H. induction H as [| A x y H IH | A beta y1 x y2 HR H1 IH1 H2 IH2];
    intros z K.
  - exact K.
  - inversion K as [| A' x' z' K' | A' beta z1 x' z2 HR Hb K']; subst.
    + constructor. auto.
    + econstructor; eauto.
  - apply gens_app_inv in K. destruct K as [z1 [z2 [E [K1 K2]]]]. subst.
    econstructor; eauto.
Qed.

Lemma step_gens : forall x y, step R x y -> gens x y.
Proof.
  intros x y [u v A alpha H]. apply gens_app; [apply gens_refl |].
  econstructor; [exact H | apply gens_refl | apply gens_refl].
Qed.

Lemma derives_gens : forall x y, derives R x y -> gens x y.
Proof.
  intros x y H. induction H; [apply gens_refl |].
  eapply gens_trans; [apply step_gens; eassumption | assumption].
Qed.

Lemma gens_derives : forall x y, gens x y -> derives R x y.
Proof.
  intros x y H. induction H as [| A x y H IH | A beta y1 x y2 HR H1 IH1 H2 IH2].
  - constructor.
  - apply derives_cons. exact IH.
  - apply derives_trans with (beta ++ x).
    + pose proof (derives_ctx [] x _ _ (derives_one A beta HR)) as K. exact K.
    + apply derives_app; assumption.
Qed.

End Rewrite.

Arguments gens {V} R _ _.

Section G1.
Variable B : Type.
Variable S : PG.Simple B -> Prop.
Local Notation Ty := (PG.Ty B).
Local Notation Simple := (PG.Simple B).

Definition ef (X : nsym B) : Ty := match X with NE => [] | NT t => [t] end.
Definition erase (x : list (nsym B)) : Ty := flat_map ef x.

Lemma erase_app : forall x y, erase (x ++ y) = erase x ++ erase y.
Proof. intros. apply flat_map_app. Qed.

Lemma erase_map_NT : forall x : Ty, erase (map NT x) = x.
Proof. induction x; simpl; [reflexivity | f_equal; auto]. Qed.

Lemma g1_erase : forall A alpha, g1 S A alpha -> PG.Le (erase alpha) (erase [A]).
Proof.
  intros A alpha H. destruct H as [t Ht | X HX | X HX | t Ht Ht'].
  - apply PG.Le_refl.
  - simpl. apply PG.Le_refl.
  - unfold erase. simpl. rewrite !app_nil_r. apply PG.Le_refl.
  - exact (PG.Le_cup_r B t).
Qed.

Lemma step_erase : forall x y, step (g1 S) x y -> PG.Le (erase y) (erase x).
Proof.
  intros x y [u v A alpha H].
  replace (u ++ A :: v) with (u ++ [A] ++ v) by reflexivity.
  rewrite !erase_app. apply PG.Le_subst. apply g1_erase. exact H.
Qed.

Lemma derives_erase : forall x y, derives (g1 S) x y -> PG.Le (erase y) (erase x).
Proof.
  intros x y H. induction H as [x | x y z Hs Hd IH]; [apply PG.Le_refl |].
  eapply PG.Le_trans; [exact IH | apply step_erase; exact Hs].
Qed.

Lemma g1_insert : forall (u v : Ty) (a : Simple),
  Forall S (u ++ a :: PG.radj a :: v) -> u ++ v <> [] ->
  derives (g1 S) (map NT (u ++ v)) (map NT (u ++ a :: PG.radj a :: v)).
Proof.
  intros u v a HS Hne.
  apply Forall_app in HS. destruct HS as [HSu HS].
  inversion HS as [| ? ? Ha HS']; subst. inversion HS' as [| ? ? Har HSv]; subst.
  destruct v as [| c v'].
  - rewrite app_nil_r in Hne. destruct (exists_last Hne) as [u' [c E]]. subst u.
    apply Forall_app in HSu. destruct HSu as [_ HSc].
    inversion HSc as [| ? ? Hc _]; subst.
    rewrite app_nil_r, <- !app_assoc, !map_app. simpl.
    assert (K : derives (g1 S) [NT c] [NT c; NT a; NT (PG.radj a)]).
    { apply derives_trans with [NT c; NE].
      - apply derives_one. apply g1_XE. exact Hc.
      - apply derives_cons. apply derives_one. apply g1_con; assumption. }
    pose proof (derives_ctx _ (g1 S) (map NT u') [] _ _ K) as K'.
    rewrite !app_nil_r in K'. exact K'.
  - inversion HSv as [| ? ? Hc _]; subst.
    rewrite !map_app. simpl.
    assert (K : derives (g1 S) [NT c] [NT a; NT (PG.radj a); NT c]).
    { apply derives_trans with [NE; NT c].
      - apply derives_one. apply g1_EX. exact Hc.
      - pose proof (derives_ctx _ (g1 S) [] [NT c] _ _
                      (derives_one _ (g1 S) NE _ (g1_con S a Ha Har))) as K.
        exact K. }
    exact (derives_ctx _ (g1 S) (map NT u) (map NT v') _ _ K).
Qed.

Lemma contr_Forall : forall x y : Ty, contr x y -> Forall S x -> Forall S y.
Proof.
  intros x y [u v a] H. apply Forall_app in H. destruct H as [Hu H].
  inversion H as [| ? ? _ H']; subst. inversion H' as [| ? ? _ Hv]; subst.
  apply Forall_app. split; assumption.
Qed.

Lemma g1_complete_t : forall (x : Ty) (t : Simple),
  cstar x [t] -> Forall S x -> derives (g1 S) [NT t] (map NT x).
Proof.
  intros x t H. remember [t] as e eqn:Ee.
  induction H as [x | x y z Hc Hs IH]; intros HS; subst.
  - constructor.
  - eapply derives_trans; [apply IH; [reflexivity | eapply contr_Forall; eassumption] |].
    destruct Hc as [u v a]. apply g1_insert; [exact HS |].
    intros E. rewrite E in Hs. apply cstar_nil_inv in Hs. discriminate.
Qed.

Lemma g1_complete_E : forall (x : Ty),
  cstar x [] -> Forall S x -> x <> [] -> derives (g1 S) [NE] (map NT x).
Proof.
  intros x H. remember (@nil Simple) as e eqn:Ee.
  induction H as [x | x y z Hc Hs IH]; intros HS Hne; subst.
  - contradiction.
  - destruct Hc as [u v a].
    destruct (u ++ v) as [| c w] eqn:E.
    + apply app_eq_nil in E. destruct E; subst. simpl.
      simpl in HS. inversion HS as [| ? ? Ha HS']; subst.
      inversion HS' as [| ? ? Har _]; subst.
      apply derives_one. apply g1_con; assumption.
    + rewrite <- E in *.
      eapply derives_trans.
      * apply IH; [reflexivity | eapply contr_Forall; [constructor | exact HS] |].
        rewrite E. discriminate.
      * apply g1_insert; [exact HS | rewrite E; discriminate].
Qed.

End G1.

(* ---------------- Statement 3 ---------------- *)
Theorem g1_correct : g1_correct_statement.
Proof.
  intros B S x HS. split.
  - intros t Ht. split.
    + intros H. apply g1_complete_t; [apply to_term; exact H | exact HS].
    + intros H. apply derives_erase in H. rewrite erase_map_NT in H. exact H.
  - intros Hne. split.
    + intros H. apply g1_complete_E; [apply to_nil; exact H | exact HS | exact Hne].
    + intros H. apply derives_erase in H. rewrite erase_map_NT in H. exact H.
Qed.

(* ================================================================== *)
(* Part C.  The grammars G2, G3, G4.                                   *)
(* ================================================================== *)

Section PartC.
Variables Sigma B : Type.
Variable G : pgrammar Sigma B.
Local Notation Ty := (PG.Ty B).
Local Notation Simple := (PG.Simple B).
Local Notation s2 := (sym2 Sigma B).
Local Notation s3 := (sym3 Sigma B).

Definition tm2 (t : Simple) : s2 := N2 (NT t).

(* ---- Q(G) and S(G) ---- *)
Lemma inQ_lex : forall a g, In (a, g) (lex G) -> inQ G g.
Proof. intros a g H. exists a, g, []. auto. Qed.

Lemma inQ_nil : forall a g, In (a, g) (lex G) -> inQ G [].
Proof. intros a g H. exists a, g, g. split; [exact H | symmetry; apply app_nil_r]. Qed.

Lemma inQ_suffix : forall c d, inQ G (c ++ d) -> inQ G d.
Proof.
  intros c d [a [g [c0 [H E]]]]. exists a, g, (c0 ++ c).
  split; [exact H | rewrite <- app_assoc; exact E].
Qed.

Lemma inQ_Forall : forall q, inQ G q -> Forall (inS G) q.
Proof.
  intros q [a [g [c [H E]]]]. apply Forall_forall. intros t Ht.
  exists a, g. split; [exact H |]. subst g. apply in_or_app. right. exact Ht.
Qed.

Lemma assigned_Forall : forall w Gs, assigned G w Gs -> Forall (inS G) (concat Gs).
Proof.
  intros w Gs H. induction H as [| a g w Gs Hag H IH]; simpl; [constructor |].
  apply Forall_app. split; [| exact IH].
  apply Forall_forall. intros t Ht. exists a, g. auto.
Qed.

(* ---- Soundness: an interpretation of the symbols of G3 ---- *)

(* A run of the automaton behind G3: in state epsilon it reads X(a),
   writes a and goes to a type of a; in state t q it reads t. *)
Inductive run : Ty -> list s2 -> list Sigma -> Ty -> Prop :=
| run_nil : forall q, run q [] [] q
| run_X : forall a g z w q', In (a, g) (lex G) -> run g z w q' ->
    run [] (X2 a :: z) (a :: w) q'
| run_t : forall t q z w q', run q z w q' -> run (t :: q) (tm2 t :: z) w q'.

Definition tf (X : s2) : Ty := match X with N2 (NT t) => [t] | _ => [] end.
Definition terms (z : list s2) : Ty := flat_map tf z.
Definition ends_term (z : list s2) : Prop := exists z' t, z = z' ++ [tm2 t].

Definition M (A : s3) (w : list Sigma) : Prop :=
  match A with
  | Tm a => w = [a]
  | Tr q (X2 a) q' => w = [a] /\ q = [] /\ In (a, q') (lex G)
  | Tr q (N2 X) q' =>
      exists z, run q z w q' /\ PG.Le (terms z) (ef B X) /\ ends_term z
  end.

Fixpoint Ms (x : list s3) (w : list Sigma) : Prop :=
  match x with
  | [] => w = []
  | A :: x' => exists w1 w2, w = w1 ++ w2 /\ M A w1 /\ Ms x' w2
  end.

Lemma run_app : forall q z1 w1 q1 z2 w2 q2,
  run q z1 w1 q1 -> run q1 z2 w2 q2 -> run q (z1 ++ z2) (w1 ++ w2) q2.
Proof.
  intros q z1 w1 q1 z2 w2 q2 H. induction H; intros K; simpl.
  - exact K.
  - econstructor; eauto.
  - constructor. auto.
Qed.

Lemma terms_app : forall z1 z2, terms (z1 ++ z2) = terms z1 ++ terms z2.
Proof. intros. apply flat_map_app. Qed.

Lemma ends_term_app : forall z1 z2, ends_term z2 -> ends_term (z1 ++ z2).
Proof.
  intros z1 z2 [z' [t E]]. subst. exists (z1 ++ z'), t. apply app_assoc.
Qed.

Lemma Ms_app_intro : forall x y w1 w2, Ms x w1 -> Ms y w2 -> Ms (x ++ y) (w1 ++ w2).
Proof.
  induction x as [| A x IH]; intros y w1 w2 H1 H2; simpl in *.
  - subst. exact H2.
  - destruct H1 as [wa [wb [E [HA Hx]]]]. subst.
    exists wa, (wb ++ w2). split; [symmetry; apply app_assoc |]. split; auto.
Qed.

Lemma Ms_app_inv : forall x y w, Ms (x ++ y) w ->
  exists w1 w2, w = w1 ++ w2 /\ Ms x w1 /\ Ms y w2.
Proof.
  induction x as [| A x IH]; intros y w H; simpl in *.
  - exists [], w. auto.
  - destruct H as [wa [wb [E [HA Hx]]]].
    destruct (IH _ _ Hx) as [w1 [w2 [E' [K1 K2]]]]. subst.
    exists (wa ++ w1), w2. split; [apply app_assoc |].
    split; [exists wa, w1; auto | exact K2].
Qed.

Lemma g2_bin_inv : forall X Y Z, g2 G X [Y; Z] ->
  (exists X', inN (inS G) X' /\ X = N2 X' /\ Y = N2 NE /\ Z = N2 X') \/
  (exists X', inN (inS G) X' /\ X = N2 X' /\ Y = N2 X' /\ Z = N2 NE) \/
  (exists t, inS G t /\ inS G (PG.radj t) /\
             X = N2 NE /\ Y = tm2 t /\ Z = tm2 (PG.radj t)) \/
  (exists a t, inSigma G a /\ inS G t /\ X = tm2 t /\ Y = X2 a /\ Z = tm2 t).
Proof.
  intros X Y Z H. inversion H as [X' alpha H1 E1 E2 | a t Ha Ht E1 E2]; subst.
  - destruct H1 as [t Ht | X0 HX | X0 HX | t Ht Ht']; simpl in E2;
      try discriminate; injection E2 as E2 E3; subst.
    + left. exists X0. auto.
    + right; left. exists X0. auto.
    + right; right; left. exists t. auto.
  - right; right; right. exists a, t. auto.
Qed.

Lemma g2_un_inv : forall X Y, g2 G X [Y] ->
  exists t, inS G t /\ X = tm2 t /\ Y = tm2 t.
Proof.
  intros X Y H. inversion H as [X' alpha H1 E1 E2 | a t Ha Ht E1 E2]; subst.
  destruct H1 as [t Ht | X0 HX | X0 HX | t Ht Ht']; simpl in E2;
    try discriminate; injection E2 as E2; subst.
  exists t. auto.
Qed.

Lemma g3_sound : forall A alpha, g3 G A alpha -> forall w, Ms alpha w -> M A w.
Proof.
  intros A alpha H w Hw.
  destruct H as [X Y Z q1 q2 q3 H2 Q1 Q2 Q3 | X Y q1 q2 H2 Q1 Q2 | t q Hq | a g Hag].
  - simpl in Hw. destruct Hw as [w1 [w' [E [HY [w2 [w3 [E' [HZ E3]]]]]]]].
    subst. rewrite app_nil_r.
    destruct (g2_bin_inv _ _ _ H2)
      as [[X' [HX [E1 [E2 E3]]]] | [[X' [HX [E1 [E2 E3]]]] |
          [[t [Ht [Ht' [E1 [E2 E3]]]]] | [a [t [Ha [Ht [E1 [E2 E3]]]]]]]]]; subst.
    + destruct HY as [z1 [R1 [L1 T1]]]. destruct HZ as [z2 [R2 [L2 T2]]].
      exists (z1 ++ z2). split; [eapply run_app; eassumption |].
      split; [| apply ends_term_app; exact T2].
      rewrite terms_app. exact (PG.Le_tensor B _ _ _ _ L1 L2).
    + destruct HY as [z1 [R1 [L1 T1]]]. destruct HZ as [z2 [R2 [L2 T2]]].
      exists (z1 ++ z2). split; [eapply run_app; eassumption |].
      split; [| apply ends_term_app; exact T2].
      rewrite terms_app. pose proof (PG.Le_tensor B _ _ _ _ L1 L2) as K.
      simpl in K. rewrite app_nil_r in K. exact K.
    + destruct HY as [z1 [R1 [L1 T1]]]. destruct HZ as [z2 [R2 [L2 T2]]].
      exists (z1 ++ z2). split; [eapply run_app; eassumption |].
      split; [| apply ends_term_app; exact T2].
      rewrite terms_app.
      exact (PG.Le_trans B _ _ _ (PG.Le_tensor B _ _ _ _ L1 L2) (PG.Le_cup_r B t)).
    + destruct HY as [E1 [E2 Hin]]. subst. destruct HZ as [z2 [R2 [L2 T2]]].
      exists (X2 a :: z2). split; [econstructor; eassumption |].
      split; [exact L2 |].
      destruct T2 as [z' [t' E]]. subst. exists (X2 a :: z'), t'. reflexivity.
  - simpl in Hw. destruct Hw as [w1 [w' [E [HY E']]]]. subst. rewrite app_nil_r.
    destruct (g2_un_inv _ _ H2) as [t [Ht [E1 E2]]]. subst. exact HY.
  - simpl in Hw. subst.
    exists [tm2 t]. split; [constructor; constructor |].
    split; [apply PG.Le_refl | exists [], t; reflexivity].
  - simpl in Hw. destruct Hw as [w1 [w' [E [HY E']]]]. subst.
    simpl. auto.
Qed.

Lemma step_sound : forall x y, step (g3 G) x y -> forall w, Ms y w -> Ms x w.
Proof.
  intros x y [u v A alpha H] w Hw.
  apply Ms_app_inv in Hw. destruct Hw as [wu [w' [E [Hu Hw]]]].
  apply Ms_app_inv in Hw. destruct Hw as [wa [wv [E' [Ha Hv]]]]. subst.
  apply Ms_app_intro; [exact Hu |].
  exists wa, wv. split; [reflexivity |]. split; [| exact Hv].
  eapply g3_sound; eassumption.
Qed.

Lemma derives_sound : forall x y, derives (g3 G) x y -> forall w, Ms y w -> Ms x w.
Proof.
  intros x y H. induction H as [x | x y z Hs Hd IH]; intros w Hw; [exact Hw |].
  eapply step_sound; [exact Hs | apply IH; exact Hw].
Qed.

Lemma Ms_Tm : forall w, Ms (map Tm w) w.
Proof.
  induction w as [| a w IH]; simpl; [reflexivity |].
  exists [a], w. auto.
Qed.

Lemma derives_M : forall A w, derives (g3 G) [A] (map Tm w) -> M A w.
Proof.
  intros A w H. pose proof (derives_sound _ _ H w (Ms_Tm w)) as K.
  simpl in K. destruct K as [w1 [w2 [E [K1 K2]]]]. subst.
  rewrite app_nil_r. exact K1.
Qed.

Lemma run_assign : forall q z w q', run q z w q' -> q' = [] ->
  exists Gs, assigned G w Gs /\ terms z = q ++ concat Gs.
Proof.
  intros q z w q' H. induction H as [q | a g z w q' Hag H IH | t q z w q' H IH];
    intros E.
  - subst. exists []. split; [constructor | reflexivity].
  - destruct (IH E) as [Gs [K1 K2]]. exists (g :: Gs).
    split; [constructor; assumption | exact K2].
  - destruct (IH E) as [Gs [K1 K2]]. exists Gs.
    split; [exact K1 |]. unfold terms in *. simpl. rewrite K2. reflexivity.
Qed.

Lemma run_noout : forall q z w q', run q z w q' -> w = [] ->
  z = map tm2 (terms z) /\ q = terms z ++ q'.
Proof.
  intros q z w q' H. induction H as [q | a g z w q' Hag H IH | t q z w q' H IH];
    intros E.
  - auto.
  - discriminate.
  - destruct (IH E) as [K1 K2]. unfold terms in *. simpl.
    split; [f_equal; exact K1 | f_equal; exact K2].
Qed.

Lemma lang3_sound : forall w, lang3 G w -> lang G w.
Proof.
  intros w H. apply derives_M in H. destruct H as [z [R [L _]]].
  destruct (run_assign _ _ _ _ R eq_refl) as [Gs [HA E]]. simpl in E.
  rewrite E in L. simpl in L. split.
  - intros K. subst w. inversion HA; subst. simpl in L.
    apply to_term in L. apply cstar_nil_inv in L. discriminate.
  - exists Gs. auto.
Qed.

(* ---- Completeness: lifting derivations of G2 to G3 ---- *)

Inductive ann : Ty -> list s2 -> Ty -> list s3 -> Prop :=
| ann_nil : forall q, inQ G q -> ann q [] q []
| ann_cons : forall q X q1 xs q' ys, inQ G q -> ann q1 xs q' ys ->
    ann q (X :: xs) q' (Tr q X q1 :: ys).

Lemma ann_inQ : forall q x q' y, ann q x q' y -> inQ G q /\ inQ G q'.
Proof. intros q x q' y H. induction H; tauto. Qed.

Lemma ann_app : forall q x1 qm y1 x2 q' y2,
  ann q x1 qm y1 -> ann qm x2 q' y2 -> ann q (x1 ++ x2) q' (y1 ++ y2).
Proof.
  intros q x1 qm y1 x2 q' y2 H. induction H; intros K; simpl; [exact K |].
  constructor; auto.
Qed.

Lemma ann_app_inv : forall x1 x2 q q' y, ann q (x1 ++ x2) q' y ->
  exists qm y1 y2, y = y1 ++ y2 /\ ann q x1 qm y1 /\ ann qm x2 q' y2.
Proof.
  induction x1 as [| X x1 IH]; intros x2 q q' y H.
  - exists q, [], y. split; [reflexivity |]. split; [| exact H].
    constructor. exact (proj1 (ann_inQ _ _ _ _ H)).
  - simpl in H. inversion H as [| ? ? q1 ? ? ys Hq H']; subst.
    destruct (IH _ _ _ _ H') as [qm [y1 [y2 [E [K1 K2]]]]]. subst.
    exists qm, (Tr q X q1 :: y1), y2. split; [reflexivity |].
    split; [constructor; assumption | exact K2].
Qed.

Lemma lift_rule : forall A alpha qm qn y2,
  g2 G A alpha -> ann qm alpha qn y2 -> g3 G (Tr qm A qn) y2.
Proof.
  intros A alpha qm qn y2 H Ha.
  assert (C : (exists Y, alpha = [Y]) \/ (exists Y Z, alpha = [Y; Z])).
  { destruct H as [X alpha H1 | a t Ha' Ht].
    - destruct H1; simpl; eauto.
    - eauto. }
  destruct C as [[Y E] | [Y [Z E]]]; subst.
  - inversion Ha as [| ? ? q1 ? ? ys Hq H1]; subst.
    inversion H1 as [? Hq' |]; subst. apply g3_II; assumption.
  - inversion Ha as [| ? ? q1 ? ? ys Hq H1]; subst.
    inversion H1 as [| ? ? q2 ? ? ys' Hq1 H2']; subst.
    inversion H2' as [? Hq' |]; subst. apply g3_I; assumption.
Qed.

Lemma lift_step : forall x y, step (g2 G) x y -> forall q q' y', ann q y q' y' ->
  exists x', ann q x q' x' /\ step (g3 G) x' y'.
Proof.
  intros x y [u v A alpha H] q q' y' Ha.
  apply ann_app_inv in Ha. destruct Ha as [qm [y1 [y23 [E [K1 K23]]]]].
  apply ann_app_inv in K23. destruct K23 as [qn [y2 [y3 [E' [K2 K3]]]]]. subst.
  exists (y1 ++ Tr qm A qn :: y3). split.
  - eapply ann_app; [exact K1 |]. constructor; [| exact K3].
    exact (proj2 (ann_inQ _ _ _ _ K1)).
  - constructor. eapply lift_rule; eassumption.
Qed.

Lemma lift_derives : forall x y, derives (g2 G) x y -> forall q q' y', ann q y q' y' ->
  exists x', ann q x q' x' /\ derives (g3 G) x' y'.
Proof.
  intros x y H. induction H as [x | x x1 y Hs Hd IH]; intros q q' y' Ha.
  - exists y'. split; [exact Ha | constructor].
  - destruct (IH _ _ _ Ha) as [x1' [K1 K2]].
    destruct (lift_step _ _ Hs _ _ _ K1) as [x' [K3 K4]].
    exists x'. split; [exact K3 | econstructor; eassumption].
Qed.

Lemma g1_g2 : forall x y, derives (g1 (inS G)) x y ->
  derives (g2 G) (map N2 x) (map N2 y).
Proof.
  intros x y H. induction H as [x | x x1 y Hs Hd IH]; [constructor |].
  econstructor; [| exact IH].
  destruct Hs as [u v A alpha HR]. rewrite !map_app. simpl.
  constructor. constructor. exact HR.
Qed.

Fixpoint chain (ts d : Ty) : list s3 :=
  match ts with
  | [] => []
  | t :: ts' => Tr (ts ++ d) (tm2 t) (ts' ++ d) :: chain ts' d
  end.

Lemma ann_chain : forall ts d, inQ G (ts ++ d) ->
  ann (ts ++ d) (map tm2 ts) d (chain ts d).
Proof.
  induction ts as [| t ts IH]; intros d H; simpl.
  - constructor. exact H.
  - constructor; [exact H |]. apply IH. exact (inQ_suffix [t] _ H).
Qed.

Lemma chain_null : forall ts d, inQ G (ts ++ d) -> derives (g3 G) (chain ts d) [].
Proof.
  induction ts as [| t ts IH]; intros d H; simpl; [constructor |].
  pose proof (derives_app _ (g3 G) [_] [] _ [] (derives_one _ (g3 G) _ _ (g3_III _ _ G t (ts ++ d) H))
                (IH d (inQ_suffix [t] _ H))) as K.
  exact K.
Qed.

Lemma map_tm2 : forall x : Ty, map N2 (map NT x) = map tm2 x.
Proof. intros x. rewrite map_map. reflexivity. Qed.

Lemma insert_X : forall w Gs, assigned G w Gs -> nonempty_types G -> inQ G [] ->
  exists z y', derives (g2 G) (map tm2 (concat Gs)) z /\ ann [] z [] y' /\
               derives (g3 G) y' (map Tm w).
Proof.
  intros w Gs H Hne Hnil. induction H as [| a g w Gs Hag H IH].
  - exists [], []. split; [constructor |]. split; constructor. exact Hnil.
  - destruct IH as [z [y' [K1 [K2 K3]]]].
    destruct g as [| t g'] eqn:Eg; [exfalso; exact (Hne a [] Hag eq_refl) |].
    rewrite <- Eg in *.
    assert (HQ : inQ G (g ++ [])) by (rewrite app_nil_r; exact (inQ_lex a g Hag)).
    exists (X2 a :: map tm2 g ++ z), (Tr [] (X2 a) g :: chain g [] ++ y').
    split; [| split].
    + simpl. rewrite map_app.
      change (X2 a :: map tm2 g ++ z) with ((X2 a :: map tm2 g) ++ z).
      apply derives_app; [| exact K1].
      rewrite Eg. simpl.
      apply (derives_ctx _ (g2 G) [] (map tm2 g') [tm2 t] [X2 a; tm2 t]).
      apply derives_one. apply g2_ins.
      * exists (t :: g'). rewrite <- Eg. exact Hag.
      * exists a, g. split; [exact Hag | rewrite Eg; left; reflexivity].
    + constructor; [exact Hnil |].
      eapply ann_app; [| exact K2].
      pose proof (ann_chain g [] HQ) as K. rewrite app_nil_r in K. exact K.
    + simpl.
      apply (derives_app _ (g3 G) [Tr [] (X2 a) g] [Tm a]).
      * apply derives_one. apply g3_IV. exact Hag.
      * apply (derives_app _ (g3 G) (chain g []) [] y' (map Tm w));
          [apply chain_null; exact HQ | exact K3].
Qed.

Lemma lang3_complete : nonempty_types G -> forall w, lang G w -> lang3 G w.
Proof.
  intros Hne w [Hw [Gs [HA L]]].
  assert (Hnil : inQ G []).
  { destruct HA as [| a g w Gs Hag _]; [contradiction | exact (inQ_nil a g Hag)]. }
  pose proof (assigned_Forall _ _ HA) as HS.
  apply to_term in L.
  pose proof (g1_complete_t B (inS G) _ _ L HS) as D1.
  apply g1_g2 in D1. rewrite map_tm2 in D1. simpl in D1.
  destruct (insert_X _ _ HA Hne Hnil) as [z [y' [K1 [K2 K3]]]].
  pose proof (derives_trans _ _ _ _ _ D1 K1) as D2.
  destruct (lift_derives _ _ D2 _ _ _ K2) as [x' [K4 K5]].
  inversion K4 as [| ? ? q1 ? ? ys Hq H1]; subst.
  inversion H1; subst.
  unfold lang3. eapply derives_trans; [exact K5 | exact K3].
Qed.

(* ---- Lemma 1 ---- *)
Lemma lemma1_only_if : forall (g d : Ty) (Y : nsym B),
  inQ G g -> derives (g3 G) [Tr g (N2 Y) d] [] ->
  exists ts : Ty, ts <> [] /\ Forall (inS G) ts /\ g = ts ++ d /\
                  derives (g1 (inS G)) [Y] (map NT ts).
Proof.
  intros g d Y Hg H.
  pose proof (derives_M _ [] H) as K. destruct K as [z [R [L [z' [t Ez]]]]].
  destruct (run_noout _ _ _ _ R eq_refl) as [K1 K2].
  exists (terms z).
  assert (Hne : terms z <> []).
  { rewrite Ez, terms_app. simpl. intros E. apply app_eq_nil in E.
    destruct E; discriminate. }
  assert (HS : Forall (inS G) (terms z)).
  { apply inQ_Forall in Hg. rewrite K2 in Hg. apply Forall_app in Hg. tauto. }
  split; [exact Hne |]. split; [exact HS |]. split; [exact K2 |].
  destruct Y as [| t0]; simpl in L.
  - apply g1_complete_E; [apply to_nil; exact L | exact HS | exact Hne].
  - apply g1_complete_t; [apply to_term; exact L | exact HS].
Qed.

Lemma lemma1_if : forall (g d ts : Ty) (Y : nsym B),
  inQ G g -> g = ts ++ d -> derives (g1 (inS G)) [Y] (map NT ts) ->
  derives (g3 G) [Tr g (N2 Y) d] [].
Proof.
  intros g d ts Y Hg E H. subst g.
  apply g1_g2 in H. rewrite map_tm2 in H. simpl in H.
  destruct (lift_derives _ _ H _ _ _ (ann_chain ts d Hg)) as [x' [K1 K2]].
  inversion K1 as [| ? ? q1 ? ? ys Hq H1]; subst.
  inversion H1; subst.
  eapply derives_trans; [exact K2 | apply chain_null; exact Hg].
Qed.

(* ---- Proposition 2: removing the nullary rules ---- *)
Lemma g4_g3 : forall A alpha, g4 G A alpha -> derives (g3 G) [A] alpha.
Proof.
  intros A alpha H. destruct H as [A alpha H Hne | A Y Z H HY | A Y Z H HZ].
  - apply derives_one. exact H.
  - eapply derives_trans; [apply derives_one; exact H |].
    exact (derives_ctx _ (g3 G) [] [Z] _ _ HY).
  - eapply derives_trans; [apply derives_one; exact H |].
    exact (derives_ctx _ (g3 G) [Y] [] _ _ HZ).
Qed.

Lemma derives4_3 : forall x y, derives (g4 G) x y -> derives (g3 G) x y.
Proof.
  intros x y H. induction H as [x | x x1 y Hs Hd IH]; [constructor |].
  eapply derives_trans; [| exact IH].
  destruct Hs as [u v A alpha HR].
  exact (derives_ctx _ (g3 G) u v [A] alpha (g4_g3 _ _ HR)).
Qed.

Inductive sub : list s3 -> list s3 -> Prop :=
| sub_nil : sub [] []
| sub_keep : forall A x' x, sub x' x -> sub (A :: x') (A :: x)
| sub_drop : forall A x' x, nullable3 G A -> sub x' x -> sub x' (A :: x).

Lemma sub_derives : forall x' x, sub x' x -> derives (g3 G) x x'.
Proof.
  intros x' x H. induction H as [| A x' x H IH | A x' x HA H IH].
  - constructor.
  - apply derives_cons. exact IH.
  - exact (derives_app _ (g3 G) [A] [] x x' HA IH).
Qed.

Lemma sub_g4 : forall A beta b', g3 G A beta -> sub b' beta -> b' <> [] -> g4 G A b'.
Proof.
  intros A beta b' HR Hs Hne.
  destruct HR as [X Y Z q1 q2 q3 H2 Q1 Q2 Q3 | X Y q1 q2 H2 Q1 Q2 | t q Hq | a g Hag].
  - inversion Hs as [| ? b1 ? Hs1 | ? ? ? HY Hs1]; subst.
    + inversion Hs1 as [| ? b2 ? Hs2 | ? ? ? HZ Hs2]; subst.
      * inversion Hs2; subst. apply g4_keep; [apply g3_I; assumption | discriminate].
      * inversion Hs2; subst.
        apply (g4_dropr _ _ G _ _ _ (g3_I _ _ G X Y Z q1 q2 q3 H2 Q1 Q2 Q3) HZ).
    + inversion Hs1 as [| ? b2 ? Hs2 | ? ? ? HZ Hs2]; subst.
      * inversion Hs2; subst.
        apply (g4_dropl _ _ G _ _ _ (g3_I _ _ G X Y Z q1 q2 q3 H2 Q1 Q2 Q3) HY).
      * inversion Hs2; subst. contradiction.
  - inversion Hs as [| ? b1 ? Hs1 | ? ? ? HY Hs1]; subst.
    + inversion Hs1; subst. apply g4_keep; [apply g3_II; assumption | discriminate].
    + inversion Hs1; subst. contradiction.
  - inversion Hs; subst. contradiction.
  - inversion Hs as [| ? b1 ? Hs1 | ? ? ? HY Hs1]; subst.
    + inversion Hs1; subst. apply g4_keep; [apply g3_IV; assumption | discriminate].
    + inversion Hs1; subst. contradiction.
Qed.

Lemma elim_null : forall x y, gens (g3 G) x y -> forall w, y = map Tm w ->
  exists x', sub x' x /\ gens (g4 G) x' y.
Proof.
  intros x y H.
  induction H as [| A x y H IH | A beta y1 x y2 HR H1 IH1 H2 IH2]; intros w E.
  - exists []. split; constructor.
  - destruct w as [| a w]; [discriminate |]. simpl in E. injection E as E1 E2.
    destruct (IH w E2) as [x' [Hs Hg]].
    exists (A :: x'). split; constructor; assumption.
  - symmetry in E. apply map_eq_app in E. destruct E as [w1 [w2 [Ew [E1 E2]]]].
    destruct (IH1 w1 (eq_sym E1)) as [b' [Hsb Hgb]].
    destruct (IH2 w2 (eq_sym E2)) as [x' [Hsx Hgx]].
    destruct b' as [| C b''].
    + inversion Hgb; subst. exists x'. split; [| exact Hgx].
      apply sub_drop; [| exact Hsx].
      exact (derives_trans _ _ _ _ _ (derives_one _ (g3 G) _ _ HR) (sub_derives _ _ Hsb)).
    + exists (A :: x'). split; [constructor; exact Hsx |].
      apply gens_rule with (beta := C :: b''); [| exact Hgb | exact Hgx].
      eapply sub_g4; [exact HR | exact Hsb | discriminate].
Qed.

Lemma prop2 : forall w, lang4 G w <-> lang3 G w.
Proof.
  intros w. split; [apply derives4_3 |].
  intros H. pose proof (lang3_sound _ H) as [Hw _].
  apply derives_gens in H.
  destruct (elim_null _ _ H w eq_refl) as [x' [Hs Hg]].
  apply gens_derives in Hg.
  inversion Hs as [| ? b1 ? Hs1 | ? ? ? HY Hs1]; subst.
  - inversion Hs1; subst. exact Hg.
  - inversion Hs1; subst. exfalso.
    apply derives_gens in Hg. inversion Hg as [E1 E2 | |].
    destruct w; [contradiction | discriminate].
Qed.

End PartC.

(* ---------------- Statement 4 ---------------- *)
Theorem proposition1 : proposition1_statement.
Proof.
  split; [| split].
  - intros Sigma B G w. apply lang3_sound.
  - intros Sigma B G Hne w. split; [apply lang3_complete; exact Hne | apply lang3_sound].
  - split.
    + split; [discriminate |]. exists [[(tt, 0%Z)]; []]. split.
      * constructor; [simpl; auto |]. constructor; [simpl; auto | constructor].
      * apply PG.Le_refl.
    + intros H. unfold lang3, start3 in H.
      pose proof (derives_M _ _ empty_type_grammar _ [false; true] H) as K.
      destruct K as [z [R [_ HT]]].
      inversion R as [| a g z1 w1 q' Hag R1 |]; subst.
      simpl in Hag. destruct Hag as [Hag | [Hag | []]]; [discriminate |].
      injection Hag as Eg. subst g.
      inversion R1 as [| | t0 q0 z2 w2 q2 R2]; subst.
      inversion R2 as [| a g z3 w3 q3 Hag R3 |]; subst.
      simpl in Hag. destruct Hag as [Hag | [Hag | []]]; [| discriminate].
      injection Hag as Eg. subst g.
      inversion R3; subst. destruct HT as [z' [t E]].
      apply (f_equal (fun l => last l (X2 true))) in E.
      rewrite last_last in E. simpl in E. unfold tm2 in E. discriminate.
Qed.

(* ---------------- Statement 5 ---------------- *)
Theorem lemma1 : lemma1_statement.
Proof.
  intros Sigma B G. split.
  - intros g d Y Hg Hd HY. split.
    + apply lemma1_only_if. exact Hg.
    + intros [ts [Hne [HS [E H]]]]. eapply lemma1_if; eassumption.
  - intros g d a H.
    pose proof (derives_M _ _ G _ [] H) as K. simpl in K.
    destruct K as [K _]. discriminate.
Qed.

(* ---------------- Statement 6 ---------------- *)
Lemma theorem1_b : forall (Sigma B : Type) (G : pgrammar Sigma B),
  nonempty_types G -> forall w : list Sigma, lang G w <-> lang4 G w.
Proof.
  intros Sigma B G Hne w. rewrite prop2. split.
  - apply lang3_complete. exact Hne.
  - apply lang3_sound.
Qed.

Definition atom_eqb (a b : atom) : bool :=
  match a, b with
  | pi2, pi2 | s1, s1 | p2, p2 | o, o => true
  | _, _ => false
  end.

Lemma atom_eqb_spec : forall a b, atom_eqb a b = true <-> a = b.
Proof. intros a b. destruct a, b; simpl; split; intros H; try reflexivity; discriminate. Qed.

Lemma table1_nonempty : nonempty_types table1.
Proof.
  intros a g H. simpl in H.
  repeat (destruct H as [H | H]; [inversion H; discriminate |]). contradiction.
Qed.

Ltac lex_in := simpl; repeat (first [left; reflexivity | right]).
Ltac lex_inv H :=
  simpl in H;
  repeat (destruct H as [H | H]; [try discriminate H; inversion H; subst; clear H |]);
  try contradiction.

Lemma table1_she_goes : lang table1 [she; goes].
Proof.
  split; [discriminate |].
  exists [[(pi2, 0%Z)]; [(pi2, 1%Z); (s1, 0%Z)]]. split.
  - constructor; [lex_in |]. constructor; [lex_in | constructor].
  - apply (proj2 (leb_spec atom atom_eqb atom_eqb_spec _ _)). vm_compute. reflexivity.
Qed.

Lemma table1_we_have_been_seen : lang table1 [we; have; been; seen].
Proof.
  split; [discriminate |].
  exists [[(pi2, 0%Z)]; [(pi2, 1%Z); (s1, 0%Z); (p2, (-1)%Z)];
          [(p2, 0%Z); (o, (-2)%Z); (p2, (-1)%Z)]; [(p2, 0%Z); (o, (-1)%Z)]]. split.
  - constructor; [lex_in |]. constructor; [lex_in |]. constructor; [lex_in |].
    constructor; [lex_in | constructor].
  - apply (proj2 (leb_spec atom atom_eqb atom_eqb_spec _ _)). vm_compute. reflexivity.
Qed.

Theorem theorem1 : theorem1_statement.
Proof.
  split; [| split].
  - intros Sigma B G w. apply prop2.
  - exact theorem1_b.
  - split; [exact table1_she_goes |]. split; [exact table1_we_have_been_seen |].
    split; [apply (theorem1_b _ _ _ table1_nonempty); exact table1_she_goes |].
    split; [apply (theorem1_b _ _ _ table1_nonempty); exact table1_we_have_been_seen |].
    split.
    + intros H. apply (theorem1_b _ _ _ table1_nonempty) in H.
      destruct H as [_ [Gs [HA L]]].
      inversion HA as [| a1 g1 w1 Gs1 H1 HA1]; subst.
      inversion HA1 as [| a2 g2 w2 Gs2 H2 HA2]; subst.
      inversion HA2 as [| a3 g3 w3 Gs3 H3 HA3]; subst.
      inversion HA3; subst.
      lex_inv H1. lex_inv H2. lex_inv H3.
      apply (proj1 (leb_spec atom atom_eqb atom_eqb_spec _ _)) in L.
      vm_compute in L. discriminate L.
    + intros H. apply (theorem1_b _ _ _ table1_nonempty) in H.
      destruct H as [_ [Gs [HA L]]].
      inversion HA as [| a1 g1 w1 Gs1 H1 HA1]; subst.
      inversion HA1 as [| a2 g2 w2 Gs2 H2 HA2]; subst.
      inversion HA2; subst.
      lex_inv H1. lex_inv H2.
      apply (proj1 (leb_spec atom atom_eqb atom_eqb_spec _ _)) in L.
      vm_compute in L. discriminate L.
Qed.

(* ================================================================== *)
(* Part D.  The size of G3.                                            *)
(* ================================================================== *)

Lemma in_suffixes : forall (A : Type) (g q : list A),
  In q (suffixes g) <-> exists c, g = c ++ q.
Proof.
  intros A g. induction g as [| a g IH]; intros q; simpl.
  - split.
    + intros [E | []]. subst. exists []. reflexivity.
    + intros [c E]. symmetry in E. apply app_eq_nil in E. left. symmetry. tauto.
  - split.
    + intros [E | H].
      * subst. exists []. reflexivity.
      * apply IH in H. destruct H as [c E]. subst. exists (a :: c). reflexivity.
    + intros [c E]. destruct c as [| a' c].
      * left. exact E.
      * right. injection E as E1 E2. apply IH. exists c. exact E2.
Qed.

Lemma length_suffixes : forall (A : Type) (g : list A),
  length (suffixes g) = S (length g).
Proof. intros A g. induction g; simpl; [reflexivity | f_equal; exact IHg]. Qed.

Lemma length_flat_map_const : forall (A C : Type) (f : A -> list C) (c : nat) (l : list A),
  (forall x, length (f x) = c) -> length (flat_map f l) = length l * c.
Proof.
  intros A C f c l H. induction l as [| x l IH]; simpl; [reflexivity |].
  rewrite length_app, H, IH. reflexivity.
Qed.

Lemma length_flat_map_le1 : forall (A C : Type) (f : A -> list C) (l : list A),
  (forall x, length (f x) <= 1) -> length (flat_map f l) <= length l.
Proof.
  intros A C f l H. induction l as [| x l IH]; simpl; [lia |].
  rewrite length_app. specialize (H x). lia.
Qed.

Lemma length_flat_suffixes : forall (X A : Type) (l : list (X * list A)),
  length (flat_map (fun e => suffixes (snd e)) l) =
  list_sum (map (fun e => length (snd e)) l) + length l.
Proof.
  intros X A l. induction l as [| e l IH]; [reflexivity |].
  cbn [flat_map map]. rewrite length_app, length_suffixes, IH. simpl. lia.
Qed.

Lemma lex_le_size_gen : forall (X A : Type) (l : list (X * list A)),
  (forall e, In e l -> snd e <> []) ->
  length l <= list_sum (map (fun e => length (snd e)) l).
Proof.
  intros X A l. induction l as [| e l IH]; intros H; simpl; [lia |].
  assert (K : length (snd e) >= 1).
  { specialize (H e (or_introl eq_refl)). destruct (snd e); [contradiction | simpl; lia]. }
  assert (K' : length l <= list_sum (map (fun e => length (snd e)) l)).
  { apply IH. intros e' He'. apply H. right. exact He'. }
  lia.
Qed.

Section PartD.
Variables Sigma B : Type.
Variable eqb : B -> B -> bool.
Variable G : pgrammar Sigma B.
Local Notation Ty := (PG.Ty B).
Local Notation Simple := (PG.Simple B).

Lemma In_Q : forall q : Ty, In q (Q_list G) <-> inQ G q.
Proof.
  intros q. unfold Q_list, inQ. rewrite in_flat_map. split.
  - intros [[a g] [H1 H2]]. simpl in H2. apply in_suffixes in H2.
    destruct H2 as [c E]. exists a, g, c. auto.
  - intros [a [g [c [H E]]]]. exists (a, g). split; [exact H |].
    simpl. apply in_suffixes. exists c. exact E.
Qed.

Lemma In_S : forall t : Simple, In t (S_list G) <-> inS G t.
Proof.
  intros t. unfold S_list, inS. rewrite in_concat. split.
  - intros [l [H1 H2]]. apply in_map_iff in H1. destruct H1 as [[a g] [E H1]].
    simpl in E. subst l. exists a, g. auto.
  - intros [a [g [H1 H2]]]. exists g. split; [| exact H2].
    apply in_map_iff. exists (a, g). auto.
Qed.

Lemma In_Sig : forall a : Sigma, In a (Sig_list G) <-> inSigma G a.
Proof.
  intros a. unfold Sig_list, inSigma. rewrite in_map_iff. split.
  - intros [[a' g] [E H]]. simpl in E. subst. exists g. exact H.
  - intros [g H]. exists (a, g). auto.
Qed.

Lemma In_N : forall X : nsym B, In X (N_list G) <-> inN (inS G) X.
Proof.
  intros X. unfold N_list. simpl. split.
  - intros [E | H]; [subst; exact I |].
    apply in_map_iff in H. destruct H as [t [E H]]. subst. apply In_S. exact H.
  - destruct X as [| t]; [left; reflexivity |]. intros H. right.
    apply in_map_iff. exists t. split; [reflexivity | apply In_S; exact H].
Qed.

Lemma In_un2 : forall X Y, In (X, Y) (un2 G) <-> g2 G X [Y].
Proof.
  intros X Y. unfold un2. rewrite in_map_iff. split.
  - intros [t [E H]]. injection E as E1 E2. subst.
    exact (g2_g1 _ _ G (NT t) [NT t] (g1_id _ t (proj1 (In_S t) H))).
  - intros H. destruct (g2_un_inv _ _ _ _ _ H) as [t [Ht [E1 E2]]]. subst.
    exists t. split; [reflexivity | apply In_S; exact Ht].
Qed.

Lemma g2_lhs : forall X alpha, g2 G X alpha -> In X (syms2 G).
Proof.
  intros X alpha H. unfold syms2. apply in_or_app. left.
  destruct H as [X alpha H1 | a t Ha Ht]; apply in_map; apply In_N; [| exact Ht].
  destruct H1; simpl; auto.
Qed.

Lemma In_nts : forall q1 X q2,
  inQ G q1 -> In X (syms2 G) -> inQ G q2 -> In (Tr q1 X q2) (nts3 G).
Proof.
  intros q1 X q2 H1 HX H2. unfold nts3. apply in_map_iff.
  exists (q1, (X, q2)). split; [reflexivity |].
  apply in_prod; [apply In_Q; exact H1 |]. apply in_prod; [exact HX | apply In_Q; exact H2].
Qed.

Lemma g3_lhs : forall A alpha, g3 G A alpha -> In A (nts3 G).
Proof.
  intros A alpha H.
  destruct H as [X Y Z q1 q2 q3 H2 Q1 Q2 Q3 | X Y q1 q2 H2 Q1 Q2 | t q Hq | a g Hag].
  - apply In_nts; [exact Q1 | eapply g2_lhs; exact H2 | exact Q3].
  - apply In_nts; [exact Q1 | eapply g2_lhs; exact H2 | exact Q2].
  - apply In_nts; [exact Hq | | exact (inQ_suffix _ _ G [t] q Hq)].
    unfold syms2. apply in_or_app. left. apply in_map. apply In_N. simpl.
    pose proof (inQ_Forall _ _ G _ Hq) as K. inversion K; assumption.
  - apply In_nts; [exact (inQ_nil _ _ G a g Hag) | | exact (inQ_lex _ _ G a g Hag)].
    unfold syms2. apply in_or_app. right. apply in_map. apply In_Sig.
    exists g. exact Hag.
Qed.

Section WithEq.
Hypothesis eqb_spec : forall a b, eqb a b = true <-> a = b.

Lemma In_bin2 : forall X Y Z, In (X, (Y, Z)) (bin2 eqb G) <-> g2 G X [Y; Z].
Proof.
  intros X Y Z. unfold bin2. split.
  - intros H. apply in_app_or in H. destruct H as [H | H].
    { apply in_map_iff in H. destruct H as [X0 [E H]]. injection E as E1 E2 E3. subst.
      exact (g2_g1 _ _ G X0 [NE; X0] (g1_EX _ X0 (proj1 (In_N X0) H))). }
    apply in_app_or in H. destruct H as [H | H].
    { apply in_map_iff in H. destruct H as [X0 [E H]]. injection E as E1 E2 E3. subst.
      exact (g2_g1 _ _ G X0 [X0; NE] (g1_XE _ X0 (proj1 (In_N X0) H))). }
    apply in_app_or in H. destruct H as [H | H].
    { apply in_map_iff in H. destruct H as [t [E H]]. injection E as E1 E2 E3. subst.
      apply filter_In in H. destruct H as [H1 H2].
      apply existsb_exists in H2. destruct H2 as [t' [H2 H3]].
      apply (simple_eqb_spec B eqb eqb_spec) in H3. subst t'.
      exact (g2_g1 _ _ G NE [NT t; NT (PG.radj t)]
               (g1_con _ t (proj1 (In_S t) H1) (proj1 (In_S _) H2))). }
    apply in_flat_map in H. destruct H as [a [Ha H]].
    apply in_map_iff in H. destruct H as [t [E H]]. injection E as E1 E2 E3. subst.
    apply g2_ins; [apply In_Sig; exact Ha | apply In_S; exact H].
  - intros H.
    destruct (g2_bin_inv _ _ _ _ _ _ H)
      as [[X' [HX [E1 [E2 E3]]]] | [[X' [HX [E1 [E2 E3]]]] |
          [[t [Ht [Ht' [E1 [E2 E3]]]]] | [a [t [Ha [Ht [E1 [E2 E3]]]]]]]]]; subst.
    + apply in_or_app. left. apply in_map_iff. exists X'.
      split; [reflexivity | apply In_N; exact HX].
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists X'.
      split; [reflexivity | apply In_N; exact HX].
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists t. split; [reflexivity |].
      apply filter_In. split; [apply In_S; exact Ht |].
      apply existsb_exists. exists (PG.radj t). split; [apply In_S; exact Ht' |].
      apply (simple_eqb_spec B eqb eqb_spec). reflexivity.
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists a. split; [apply In_Sig; exact Ha |].
      apply in_map_iff. exists t. split; [reflexivity | apply In_S; exact Ht].
Qed.

Lemma In_rules3 : forall A alpha, In (A, alpha) (rules3 eqb G) <-> g3 G A alpha.
Proof.
  intros A alpha. unfold rules3. split.
  - intros H. apply in_app_or in H. destruct H as [H | H].
    { apply in_map_iff in H. destruct H as [[[X [Y Z]] [q1 [q2 q3]]] [E H]].
      simpl in E. injection E as E1 E2. subst.
      apply in_prod_iff in H. destruct H as [H1 H].
      apply in_prod_iff in H. destruct H as [H2 H].
      apply in_prod_iff in H. destruct H as [H3 H4].
      apply g3_I; [apply In_bin2; exact H1 | apply In_Q; exact H2 |
                   apply In_Q; exact H3 | apply In_Q; exact H4]. }
    apply in_app_or in H. destruct H as [H | H].
    { apply in_map_iff in H. destruct H as [[[X Y] [q1 q2]] [E H]].
      simpl in E. injection E as E1 E2. subst.
      apply in_prod_iff in H. destruct H as [H1 H].
      apply in_prod_iff in H. destruct H as [H2 H3].
      apply g3_II; [apply In_un2; exact H1 | apply In_Q; exact H2 | apply In_Q; exact H3]. }
    apply in_app_or in H. destruct H as [H | H].
    { apply in_flat_map in H. destruct H as [q [Hq H]].
      destruct q as [| t q']; simpl in H; [contradiction |].
      destruct H as [E | []]. injection E as E1 E2. subst.
      apply g3_III. apply In_Q. exact Hq. }
    apply in_map_iff in H. destruct H as [[a g] [E H]].
    simpl in E. injection E as E1 E2. subst. apply g3_IV. exact H.
  - intros H.
    destruct H as [X Y Z q1 q2 q3 H2 Q1 Q2 Q3 | X Y q1 q2 H2 Q1 Q2 | t q Hq | a g Hag].
    + apply in_or_app. left. apply in_map_iff.
      exists ((X, (Y, Z)), (q1, (q2, q3))). split; [reflexivity |].
      apply in_prod; [apply In_bin2; exact H2 |].
      apply in_prod; [apply In_Q; exact Q1 |].
      apply in_prod; apply In_Q; assumption.
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff.
      exists ((X, Y), (q1, q2)). split; [reflexivity |].
      apply in_prod; [apply In_un2; exact H2 |].
      apply in_prod; apply In_Q; assumption.
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      apply in_flat_map. exists (t :: q). split; [apply In_Q; exact Hq |].
      simpl. left. reflexivity.
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
      apply in_map_iff. exists (a, g). split; [reflexivity | exact Hag].
Qed.
End WithEq.

(* Counting. *)
Lemma length_S : length (S_list G) = sizeG G.
Proof.
  unfold S_list, sizeG. induction (lex G) as [| e l IH]; simpl; [reflexivity |].
  rewrite length_app, IH. reflexivity.
Qed.

Lemma length_Q : length (Q_list G) = sizeG G + length (lex G).
Proof.
  unfold Q_list, sizeG. apply length_flat_suffixes.
Qed.

Lemma lex_le_size : nonempty_types G -> length (lex G) <= sizeG G.
Proof.
  intros H. unfold sizeG. apply lex_le_size_gen.
  intros [a g] Hag. simpl. exact (H a g Hag).
Qed.

Lemma poly_bound : forall m : nat,
  2 * m * ((2 * m + 1) * (2 * m)) + m +
  ((m * m + 3 * m + 2) * (2 * m * (2 * m * (2 * m))) +
   (m * (2 * m * (2 * m)) + (2 * m + m))) <= 68 * m ^ 5.
Proof.
  intros m. set (a := m * m).
  assert (F1 : m <= a) by (unfold a; destruct m; simpl; lia).
  assert (F2 : a <= a * m)
    by (unfold a; destruct m; [simpl; lia | rewrite (Nat.mul_succ_r (S m * S m)); lia]).
  assert (F3 : a * m <= a * a) by (apply Nat.mul_le_mono_l; exact F1).
  assert (F4 : a * a <= a * a * m)
    by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; exact F2).
  replace (2 * m * ((2 * m + 1) * (2 * m)) + m +
           ((m * m + 3 * m + 2) * (2 * m * (2 * m * (2 * m))) +
            (m * (2 * m * (2 * m)) + (2 * m + m))))
    with (8 * (a * a * m) + 24 * (a * a) + 28 * (a * m) + 4 * a + 4 * m)
    by (unfold a; ring).
  replace (m ^ 5) with (a * a * m) by (unfold a; simpl; ring).
  lia.
Qed.

Lemma size3_bound : nonempty_types G -> size3 eqb G <= 68 * sizeG G ^ 5.
Proof.
  intros Hne. pose proof (lex_le_size Hne) as Hk.
  set (m := sizeG G) in *. set (k := length (lex G)) in *.
  assert (Lq : length (Q_list G) <= 2 * m) by (rewrite length_Q; fold m k; lia).
  assert (Ls : length (S_list G) = m) by apply length_S.
  assert (Lg : length (Sig_list G) = k) by (unfold Sig_list; apply length_map).
  assert (Ln : length (N_list G) = S m)
    by (unfold N_list; simpl; rewrite length_map, Ls; reflexivity).
  assert (Lb : length (bin2 eqb G) <= m * m + 3 * m + 2).
  { unfold bin2. rewrite !length_app, !length_map, Ln.
    rewrite (length_flat_map_const _ _ _ m)
      by (intros a; rewrite length_map; exact Ls).
    rewrite Lg.
    pose proof (filter_length_le
      (fun t => existsb (simple_eqb eqb (PG.radj t)) (S_list G)) (S_list G)) as F.
    rewrite Ls in F.
    assert (k * m <= m * m) by (apply Nat.mul_le_mono_r; exact Hk). lia. }
  assert (Lu : length (un2 G) = m) by (unfold un2; rewrite length_map; exact Ls).
  assert (Ly : length (syms2 G) <= 2 * m + 1)
    by (unfold syms2; rewrite length_app, !length_map, Ln, Lg; lia).
  set (q := length (Q_list G)) in *.
  assert (Q2 : q * q <= 2 * m * (2 * m)) by (apply Nat.mul_le_mono; exact Lq).
  assert (Q3 : q * (q * q) <= 2 * m * (2 * m * (2 * m)))
    by (apply Nat.mul_le_mono; [exact Lq | exact Q2]).
  assert (Lnts : length (nts3 G) <= 2 * m * ((2 * m + 1) * (2 * m))).
  { unfold nts3. rewrite length_map, !length_prod. fold q.
    apply Nat.mul_le_mono; [exact Lq |]. apply Nat.mul_le_mono; [exact Ly | exact Lq]. }
  assert (Lr : length (rules3 eqb G) <=
               (m * m + 3 * m + 2) * (2 * m * (2 * m * (2 * m))) +
               (m * (2 * m * (2 * m)) + (2 * m + m))).
  { unfold rules3. rewrite !length_app, !length_map, !length_prod. fold q. rewrite Lu.
    apply Nat.add_le_mono; [apply Nat.mul_le_mono; [exact Lb | exact Q3] |].
    apply Nat.add_le_mono; [apply Nat.mul_le_mono_l; exact Q2 |].
    apply Nat.add_le_mono; [| fold k; exact Hk].
    eapply Nat.le_trans; [| exact Lq].
    apply length_flat_map_le1. intros [| t q']; simpl; lia. }
  unfold size3. rewrite Lg.
  eapply Nat.le_trans; [| apply poly_bound]. lia.
Qed.

End PartD.

(* ---------------- Statement 7 ---------------- *)
Theorem size_bound : size_bound_statement.
Proof.
  split.
  - intros Sigma B eqb G. split; [| split].
    + intros Heq A alpha. apply In_rules3. exact Heq.
    + apply g3_lhs.
    + apply size3_bound.
  - intros k.
    assert (HI : forall a g, In (a, g) (lex (one_type_grammar k)) -> g = [(tt, 0%Z)]).
    { intros a g H. simpl in H. apply in_map_iff in H.
      destruct H as [i [E _]]. injection E as E1 E2. auto. }
    split; [| split; [exact HI | split; [| split]]].
    + intros a g H. rewrite (HI a g H). discriminate.
    + unfold Sig_list. simpl. rewrite map_map. simpl. rewrite map_id. apply seq_NoDup.
    + unfold Sig_list. simpl. rewrite !length_map. apply length_seq.
    + unfold rules3. rewrite !length_app.
      assert (E : length (map (fun e : nat * PG.Ty unit =>
                    (Tr (@nil (PG.Simple unit)) (X2 (fst e)) (snd e), [@Tm nat unit (fst e)]))
                    (lex (one_type_grammar k))) = k).
      { simpl. rewrite !length_map. apply length_seq. }
      rewrite E. lia.
Qed.

(* ================================================================== *)
(* Part E.  AB reductions and pregroup reductions.                     *)
(* ================================================================== *)

Section PartE.
Variable Atom : Type.
Local Notation formula := (LC.formula Atom).
Local Notation Ty := (PG.Ty Atom).

Lemma ab_trans : forall x y z : list formula, ab x y -> ab y z -> ab x z.
Proof.
  intros x y z H. unfold ab in *.
  induction H as [x | x y0 y Hs Hd IH]; intros K; [exact K |].
  econstructor 2; [exact Hs | apply IH; exact K].
Qed.

Lemma ab_step_ctx : forall (u v x y : list formula),
  ab_step x y -> ab_step (u ++ x ++ v) (u ++ y ++ v).
Proof.
  intros u v x y [u0 v0 A B | u0 v0 A B].
  - replace (u ++ (u0 ++ A :: LC.bs A B :: v0) ++ v)
      with ((u ++ u0) ++ A :: LC.bs A B :: (v0 ++ v))
      by (rewrite <- !app_assoc; reflexivity).
    replace (u ++ (u0 ++ B :: v0) ++ v) with ((u ++ u0) ++ B :: (v0 ++ v))
      by (rewrite <- !app_assoc; reflexivity).
    constructor.
  - replace (u ++ (u0 ++ LC.sl B A :: A :: v0) ++ v)
      with ((u ++ u0) ++ LC.sl B A :: A :: (v0 ++ v))
      by (rewrite <- !app_assoc; reflexivity).
    replace (u ++ (u0 ++ B :: v0) ++ v) with ((u ++ u0) ++ B :: (v0 ++ v))
      by (rewrite <- !app_assoc; reflexivity).
    constructor.
Qed.

Lemma ab_ctx : forall (u v x y : list formula), ab x y -> ab (u ++ x ++ v) (u ++ y ++ v).
Proof.
  intros u v x y H. unfold ab in *. induction H; [constructor |].
  econstructor 2; [apply ab_step_ctx; eassumption | assumption].
Qed.

Lemma ab_app : forall x1 y1 x2 y2 : list formula,
  ab x1 y1 -> ab x2 y2 -> ab (x1 ++ x2) (y1 ++ y2).
Proof.
  intros x1 y1 x2 y2 H1 H2. apply ab_trans with (y1 ++ x2).
  - exact (ab_ctx [] x2 _ _ H1).
  - pose proof (ab_ctx y1 [] _ _ H2) as K. rewrite !app_nil_r in K. exact K.
Qed.

Lemma ab_refl : forall x : list formula, ab x x.
Proof. intros x. constructor. Qed.

(* AB into the Atlas Lambek calculus. *)
Lemma ab_derivable : forall (G G' : list formula), ab G G' ->
  forall A, LC.derivable G' A -> LC.derivable G A.
Proof.
  intros G G' H. unfold ab in H. induction H as [x | x y z Hs Hd IH]; intros C HC.
  - exact HC.
  - specialize (IH C HC). destruct IH as [d]. destruct Hs as [u v A B | u v A B].
    + exact (inhabits (LC.d_bsL u v B (LC.d_ax A) d)).
    + exact (inhabits (LC.d_slL u v B (LC.d_ax A) d)).
Qed.

(* AB into the pregroup order. *)
Lemma Tctx_app : forall G D : list formula, Tctx (G ++ D) = Tctx G ++ Tctx D.
Proof. intros. apply flat_map_app. Qed.

Lemma Tctx_cons : forall (A : formula) G, Tctx (A :: G) = T A ++ Tctx G.
Proof. reflexivity. Qed.

Lemma ab_step_Le : forall x y : list formula, ab_step x y -> PG.Le (Tctx x) (Tctx y).
Proof.
  intros x y [u v A B | u v A B]; rewrite !Tctx_app, !Tctx_cons.
  - simpl. rewrite !app_assoc. apply PG.Le_tensor; [| apply PG.Le_refl].
    rewrite <- !app_assoc. apply PG.Le_tensor; [apply PG.Le_refl |].
    rewrite app_assoc.
    exact (PG.Le_tensor Atom _ _ _ _ (Le_radj_cup Atom (T A)) (PG.Le_refl Atom (T B))).
  - simpl. rewrite !app_assoc. apply PG.Le_tensor; [| apply PG.Le_refl].
    rewrite <- !app_assoc. apply PG.Le_tensor; [apply PG.Le_refl |].
    pose proof (PG.Le_tensor Atom _ _ _ _ (PG.Le_refl Atom (T B)) (Le_ladj_cup Atom (T A))) as K.
    rewrite app_nil_r in K. exact K.
Qed.

Lemma ab_Le : forall x y : list formula, ab x y -> PG.Le (Tctx x) (Tctx y).
Proof.
  intros x y H. unfold ab in H. induction H; [apply PG.Le_refl |].
  eapply PG.Le_trans; [apply ab_step_Le; eassumption | assumption].
Qed.

(* Flat types. *)
Definition ls (args : list Atom) : Ty := map (fun q => (q, (-1)%Z)) args.

Lemma flat_shape : forall A : formula, flat A ->
  exists p args, T A = (p, 0%Z) :: ls args /\
                 ab (A :: map LC.at_ (rev args)) [LC.at_ p].
Proof.
  intros A H. induction H as [p | A q H IH].
  - exists p, []. split; [reflexivity | apply ab_refl].
  - destruct IH as [p [args [E K]]]. exists p, (args ++ [q]). split.
    + simpl. rewrite E. unfold ls. rewrite map_app. reflexivity.
    + rewrite rev_app_distr. simpl.
      eapply ab_trans; [| exact K].
      econstructor 2; [| constructor].
      exact (ab_sl [] (map LC.at_ (rev args)) (LC.at_ q) A).
Qed.

Definition low (x : Ty) : Prop := Forall (fun t => snd t = 0%Z \/ snd t = (-1)%Z) x.

Lemma low_ls : forall args, low (ls args).
Proof. intros args. apply Forall_forall. intros t H. apply in_map_iff in H.
  destruct H as [q [E _]]. subst. right. reflexivity. Qed.

Lemma low_Tctx : forall As : list formula, Forall flat As -> low (Tctx As).
Proof.
  intros As H. induction H as [| A As HA H IH]; [constructor |].
  rewrite Tctx_cons. apply Forall_app. split; [| exact IH].
  destruct (flat_shape A HA) as [p [args [E _]]]. rewrite E.
  constructor; [left; reflexivity | apply low_ls].
Qed.

Lemma low_opener : forall (a : PG.Simple Atom) (x y : Ty),
  low (a :: x ++ PG.radj a :: y) -> snd a = (-1)%Z.
Proof.
  intros [p n] x y H. inversion H as [| ? ? Ha H']; subst.
  apply Forall_app in H'. destruct H' as [_ H'].
  inversion H' as [| ? ? Hr _]; subst. simpl in *. lia.
Qed.

Lemma split_at_head : forall (As : list formula), Forall flat As ->
  forall (args : list Atom) (x y : Ty) (q : Atom),
  x ++ (q, 0%Z) :: y = ls args ++ Tctx As ->
  exists As1 A As2 a,
    As = As1 ++ A :: As2 /\ x = ls args ++ Tctx As1 /\ y = ls a ++ Tctx As2 /\
    ab (A :: map LC.at_ (rev a)) [LC.at_ q].
Proof.
  intros As H. induction H as [| A As HA H IH].
  - intros args x y q E. exfalso. simpl in E. rewrite app_nil_r in E.
    assert (K : In (q, 0%Z) (ls args)) by (rewrite <- E; apply in_elt).
    apply in_map_iff in K. destruct K as [q' [K _]]. discriminate.
  - destruct (flat_shape A HA) as [p [a0 [EA KA]]].
    induction args as [| c args IHargs]; intros x y q E.
    + rewrite Tctx_cons, EA in E. simpl in E.
      destruct x as [| e x'].
      * simpl in E. injection E as E1 E2. subst.
        exists [], A, As, a0. repeat split. exact KA.
      * simpl in E. injection E as E1 E2. subst e.
        destruct (IH a0 x' y q E2) as [As1 [A' [As2 [a [K1 [K2 [K3 K4]]]]]]].
        subst. exists (A :: As1), A', As2, a. repeat split.
        -- rewrite Tctx_cons, EA. reflexivity.
        -- exact K4.
    + destruct x as [| e x'].
      * simpl in E. discriminate.
      * simpl in E. injection E as E1 E2. subst e.
        destruct (IHargs x' y q E2) as [As1 [A' [As2 [a [K1 [K2 [K3 K4]]]]]]].
        subst x'. exists As1, A', As2, a. repeat split; assumption.
Qed.

Lemma bal_ab : forall z : Ty, Bal z ->
  forall (args : list Atom) (As : list formula),
  Forall flat As -> z = ls args ++ Tctx As -> ab As (map LC.at_ (rev args)).
Proof.
  intros z H. induction H as [| a x y Hx IHx Hy IHy]; intros args As HF E.
  - symmetry in E. apply app_eq_nil in E. destruct E as [E1 E2].
    apply map_eq_nil in E1. subst args.
    destruct As as [| A As]; [apply ab_refl |]. exfalso.
    inversion HF as [| ? ? HA _]; subst.
    destruct (flat_shape A HA) as [p [a0 [EA _]]].
    rewrite Tctx_cons, EA in E2. discriminate.
  - assert (Hlow : low (a :: x ++ PG.radj a :: y)).
    { rewrite E. apply Forall_app. split; [apply low_ls | apply low_Tctx; exact HF]. }
    apply low_opener in Hlow.
    destruct args as [| c args].
    + exfalso. simpl in E. destruct As as [| A As]; [discriminate |].
      inversion HF as [| ? ? HA _]; subst.
      destruct (flat_shape A HA) as [p [a0 [EA _]]].
      rewrite Tctx_cons, EA in E. simpl in E. injection E as E1 E2. subst a.
      simpl in Hlow. discriminate.
    + simpl in E. injection E as E1 E2. subst a.
      change (PG.radj (c, (-1)%Z)) with (c, 0%Z) in E2.
      destruct (split_at_head As HF args x y c E2)
        as [As1 [A [As2 [a [K1 [K2 [K3 K4]]]]]]].
      subst As. apply Forall_app in HF. destruct HF as [HF1 HF2].
      inversion HF2 as [| ? ? HA HF3]; subst.
      simpl. rewrite map_app. simpl.
      apply ab_app; [exact (IHx args As1 HF1 eq_refl) |].
      eapply ab_trans; [| exact K4].
      pose proof (ab_ctx [A] [] _ _ (IHy a As2 HF3 eq_refl)) as K.
      rewrite !app_nil_r in K. exact K.
Qed.

Lemma flat_claim : forall (G : list formula) (s : Atom), Forall flat G ->
  (ab G [LC.at_ s] <-> PG.Le (Tctx G) [(s, 0%Z)]).
Proof.
  intros G s HF. split.
  - intros H. apply ab_Le in H. simpl in H. exact H.
  - intros H. apply Le_term_Bal in H. destruct H as [u [v [E [Hu Hv]]]].
    destruct (split_at_head G HF [] u v s (eq_sym E))
      as [As1 [A [As2 [a [K1 [K2 [K3 K4]]]]]]].
    subst G. apply Forall_app in HF. destruct HF as [HF1 HF2].
    inversion HF2 as [| ? ? HA HF3]; subst.
    pose proof (bal_ab _ Hu [] As1 HF1 eq_refl) as D1. simpl in D1.
    pose proof (bal_ab _ Hv a As2 HF3 eq_refl) as D2.
    change [LC.at_ s] with ([] ++ [@LC.at_ Atom s]).
    apply ab_app; [exact D1 |].
    eapply ab_trans; [| exact K4].
    pose proof (ab_ctx [A] [] _ _ D2) as K. rewrite !app_nil_r in K. exact K.
Qed.

Lemma cc_assigned : forall (Sigma : Type) (I : list (Sigma * formula)) (s : Atom)
  (w : list Sigma) (Gs : list Ty),
  assigned (pg_of_cc I s) w Gs <->
  exists As, Forall2 (fun a A => In (a, A) I) w As /\ Gs = map T As.
Proof.
  intros Sigma I s w Gs. split.
  - intros H. induction H as [| a g w Gs Hag H IH].
    + exists []. split; [constructor | reflexivity].
    + destruct IH as [As [K1 K2]]. simpl in Hag. apply in_map_iff in Hag.
      destruct Hag as [[a' A] [E Hin]]. simpl in E. injection E as E1 E2. subst.
      exists (A :: As). split; [constructor; assumption | reflexivity].
  - intros [As [H E]]. subst Gs. induction H as [| a A w As HaA H IH].
    + constructor.
    + simpl. constructor; [| exact IH]. simpl. apply in_map_iff.
      exists (a, A). split; [reflexivity | exact HaA].
Qed.

End PartE.

(* ---------------- Statement 8 ---------------- *)
Theorem cfg_to_pg : cfg_to_pg_statement.
Proof.
  intros Atom. split; [| split; [| split]].
  - intros G A H. split.
    + apply (ab_derivable Atom G [A] H). exact (inhabits (LC.d_ax A)).
    + pose proof (ab_Le Atom _ _ H) as K. rewrite Tctx_cons in K.
      simpl in K. rewrite app_nil_r in K. exact K.
  - apply flat_claim.
  - intros Sigma I s Hflat w. unfold cc_lang, lang. split.
    + intros [Hw [As [HA H]]]. split; [exact Hw |].
      exists (map T As). split.
      * apply cc_assigned. exists As. auto.
      * rewrite <- flat_map_concat_map.
        apply (ab_Le Atom) in H. simpl in H. exact H.
    + intros [Hw [Gs [HA H]]]. split; [exact Hw |].
      apply cc_assigned in HA. destruct HA as [As [HA E]]. subst Gs.
      exists As. split; [exact HA |].
      rewrite <- flat_map_concat_map in H. simpl in H.
      apply flat_claim; [| exact H].
      clear H Hw. induction HA as [| a A w As HaA HA IH]; constructor.
      * exact (Hflat a A HaA).
      * exact IH.
  - intros s q r x Hxr G. split; [| split].
    + apply Le_term_Bal. exists [], [(r, (-2)%Z); (q, (-1)%Z); (q, 0%Z); (x, (-1)%Z); (x, 0%Z); (r, (-1)%Z)].
      split; [reflexivity |]. split; [constructor |].
      exact (Bal_pair (r, (-2)%Z) [(q, (-1)%Z); (q, 0%Z); (x, (-1)%Z); (x, 0%Z)] []
               (Bal_pair (q, (-1)%Z) [] [(x, (-1)%Z); (x, 0%Z)] Bal_nil
                  (Bal_pair (x, (-1)%Z) [] [] Bal_nil Bal_nil)) Bal_nil).
    + assert (d1 : LC.Deriv true [LC.sl (LC.at_ x) (LC.at_ r); LC.at_ r] (LC.at_ x))
        by exact (LC.d_slL [] [] (LC.at_ x) (LC.d_ax (LC.at_ r)) (LC.d_ax (LC.at_ x))).
      assert (d2 : LC.Deriv true
                [LC.sl (LC.at_ q) (LC.at_ x); LC.sl (LC.at_ x) (LC.at_ r); LC.at_ r]
                (LC.at_ q))
        by exact (LC.d_slL [] [] (LC.at_ q) d1 (LC.d_ax (LC.at_ q))).
      assert (d3 : LC.Deriv true
                [LC.sl (LC.at_ q) (LC.at_ x); LC.sl (LC.at_ x) (LC.at_ r)]
                (LC.sl (LC.at_ q) (LC.at_ r))).
      { refine (@LC.d_slR Atom true
                  [LC.sl (LC.at_ q) (LC.at_ x); LC.sl (LC.at_ x) (LC.at_ r)]
                  (LC.at_ r) (LC.at_ q) d2 _). discriminate. }
      exact (inhabits (LC.d_slL [] [] (LC.at_ s) d3 (LC.d_ax (LC.at_ s)))).
    + intros H. unfold ab in H. inversion H as [| y z Hs Hr]; subst.
      inversion Hs as [u v A B E1 E2 | u v A B E1 E2]; subst.
      * destruct u as [| e1 [| e2 [| e3 u']]]; simpl in E1; inversion E1; subst;
          first [congruence | destruct u'; simpl in *; congruence].
      * destruct u as [| e1 [| e2 [| e3 u']]]; simpl in E1; inversion E1; subst;
          first [congruence | destruct u'; simpl in *; congruence].
Qed.

Print Assumptions contractions_only.
Print Assumptions duality_decision.
Print Assumptions g1_correct.
Print Assumptions proposition1.
Print Assumptions lemma1.
Print Assumptions theorem1.
Print Assumptions size_bound.
Print Assumptions cfg_to_pg.
