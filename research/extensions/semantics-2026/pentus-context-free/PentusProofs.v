(* PentusProofs.v -- proofs of the statements in PentusSpec.v.
   No statement was changed to make a proof go through.

   Plan of the file:
     Part 1  the cut-free calculus CF, cut admissibility (Lambek 1958, the
             paper's reference [8]), PL = CF, and conservativity over the
             Atlas calculus;
     Part 2  the free group: reduced words, Lemma 2, Lemmas 7 and 8;
     Part 3  Lemma 3 (interpolation), by induction on cut-free derivations;
     Part 4  the Remark on parity, Lemma 4, Lemma 5, Theorem 1, Lemma 1;
     Part 5  Theorem 2 and the eight statements. *)

From Coq Require Import List Arith ZArith Lia Bool Setoid Morphisms.
Import ListNotations.
Require Import Lambek.
Require Import Lambek_Count.
Require Import Lambek_Decision.
From Pentus Require Import PentusSpec.

(* ================================================================== *)
(* Part 1.  Lists, the cut-free calculus, cut elimination.             *)
(* ================================================================== *)

(* Equality of two lists up to associativity of ++. *)
Ltac la :=
  simpl;
  repeat (rewrite <- app_assoc || rewrite app_nil_r || rewrite <- app_comm_cons);
  simpl; reflexivity.

Lemma mid_eq : forall (X : Type) (l1 l2 m1 m2 : list X) (x y : X),
  l1 ++ x :: l2 = m1 ++ y :: m2 ->
  (exists k, m1 = l1 ++ x :: k /\ l2 = k ++ y :: m2) \/
  (x = y /\ l1 = m1 /\ l2 = m2) \/
  (exists k, l1 = m1 ++ y :: k /\ m2 = k ++ x :: l2).
Proof.
  intros X; induction l1 as [|a l1 IH]; intros l2 m1 m2 x y E.
  - destruct m1 as [|c m1]; simpl in E; injection E as E1 E2; subst.
    + right; left; auto.
    + left; exists m1; auto.
  - destruct m1 as [|c m1]; simpl in E; injection E as E1 E2; subst.
    + right; right; exists l1; auto.
    + destruct (IH _ _ _ _ _ E2) as [[k [H1 H2]] | [[H1 [H2 H3]] | [k [H1 H2]]]]; subst.
      * left; exists k; auto.
      * right; left; auto.
      * right; right; exists k; auto.
Qed.

Lemma in_app_split : forall (X : Type) (l1 l2 m1 m2 : list X) (x : X),
  l1 ++ l2 = m1 ++ x :: m2 ->
  (exists k, l1 = m1 ++ x :: k /\ m2 = k ++ l2) \/
  (exists k, l2 = k ++ x :: m2 /\ m1 = l1 ++ k).
Proof.
  intros X; induction l1 as [|a l1 IH]; intros l2 m1 m2 x E.
  - right; exists m1; auto.
  - destruct m1 as [|c m1]; simpl in E; injection E as E1 E2; subst.
    + left; exists l1; auto.
    + destruct (IH _ _ _ _ E2) as [[k [H1 H2]] | [k [H1 H2]]]; subst.
      * left; exists k; auto.
      * right; exists k; auto.
Qed.

Section CutFree.
Context {Atom : Type}.
Notation ty := (ty Atom).

Lemma len_pos : forall A : ty, 1 <= len A.
Proof. induction A; simpl; lia. Qed.

(* The calculus of p. 1 without (CUT). *)
Inductive CF : list ty -> ty -> Prop :=
| cf_ax  : forall p, CF [tat p] (tat p)
| cf_prR : forall G D A B, CF G A -> CF D B -> CF (G ++ D) (tpr A B)
| cf_prL : forall G D A B C, CF (G ++ A :: B :: D) C -> CF (G ++ tpr A B :: D) C
| cf_bsR : forall P A B, CF (A :: P) B -> P <> [] -> CF P (tbs A B)
| cf_slR : forall P A B, CF (P ++ [A]) B -> P <> [] -> CF P (tsl B A)
| cf_bsL : forall G F D A B C,
    CF F A -> CF (G ++ B :: D) C -> CF (G ++ F ++ tbs A B :: D) C
| cf_slL : forall G F D A B C,
    CF F A -> CF (G ++ B :: D) C -> CF (G ++ tsl B A :: F ++ D) C.

Lemma cf_eq : forall Sg Sg' C, CF Sg C -> Sg = Sg' -> CF Sg' C.
Proof. intros; subst; assumption. Qed.

Lemma app_mid_nonnil : forall (X : Type) (l m : list X) (x : X), l ++ x :: m <> [].
Proof. intros X [|a l] m x; discriminate. Qed.

Lemma cf_nonempty : forall Sg C, CF Sg C -> Sg <> [].
Proof.
  induction 1; try discriminate; try assumption.
  - intro E; apply app_eq_nil in E; tauto.
  - apply app_mid_nonnil.
  - intro E; apply app_eq_nil in E; destruct E as [_ E]; revert E; apply app_mid_nonnil.
  - apply app_mid_nonnil.
Qed.

Lemma cf_pl : forall Sg C, CF Sg C -> PL Sg C.
Proof.
  induction 1.
  - apply pl_ax.
  - apply pl_prR; assumption.
  - apply pl_prL; assumption.
  - apply pl_bsR; assumption.
  - apply pl_slR; assumption.
  - apply pl_bsL; assumption.
  - apply pl_slL; assumption.
Qed.

Lemma pl_nonempty : forall (Sg : list ty) C, PL Sg C -> Sg <> [].
Proof.
  induction 1; try discriminate; try assumption.
  - intro E; apply app_eq_nil in E; tauto.
  - apply app_mid_nonnil.
  - intro E; apply app_eq_nil in E; destruct E as [_ E]; revert E; apply app_mid_nonnil.
  - apply app_mid_nonnil.
  - intro E; apply app_eq_nil in E; destruct E as [_ E]; apply app_eq_nil in E; tauto.
Qed.

(* Identity on all types from the atomic axioms. *)
Lemma cf_id : forall A : ty, CF [A] A.
Proof.
  induction A as [p | A IHA B IHB | A IHA B IHB | B IHB A IHA].
  - apply cf_ax.
  - apply (cf_prL [] [] A B). exact (cf_prR [A] [B] A B IHA IHB).
  - apply cf_bsR; [| discriminate].
    exact (cf_bsL [] [A] [] A B B IHA IHB).
  - apply cf_slR; [| discriminate].
    exact (cf_slL [] [A] [] A B B IHA IHB).
Qed.

(* Cut, pushed up the right premise.  The three handlers treat the case in
   which the cut formula is principal on the right. *)
Lemma cut_r : forall (X : ty) (Gm : list ty), CF Gm X ->
  (forall A1 A2 S1 S2 C, X = tpr A1 A2 ->
     CF (S1 ++ A1 :: A2 :: S2) C -> CF (S1 ++ Gm ++ S2) C) ->
  (forall A1 A2 P S1 S2 C, X = tbs A1 A2 ->
     CF P A1 -> CF (S1 ++ A2 :: S2) C -> CF (S1 ++ P ++ Gm ++ S2) C) ->
  (forall A1 A2 P S1 S2 C, X = tsl A2 A1 ->
     CF P A1 -> CF (S1 ++ A2 :: S2) C -> CF (S1 ++ Gm ++ P ++ S2) C) ->
  forall Sg C, CF Sg C -> forall D1 D2, Sg = D1 ++ X :: D2 -> CF (D1 ++ Gm ++ D2) C.
Proof.
  intros X Gm HL Hpr Hbs Hsl Sg C H.
  induction H as [p | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                 | G F D A B C H1 IH1 H2 IH2]; intros D1 D2 E.
  - destruct D1 as [|c D1]; simpl in E.
    + injection E as E1 E2; subst. simpl. rewrite app_nil_r. exact HL.
    + injection E as E1 E2. destruct D1; discriminate.
  - apply in_app_split in E. destruct E as [[k [E1 E2]] | [k [E1 E2]]]; subst.
    + refine (cf_eq _ _ _ (cf_prR _ _ _ _ (IH1 D1 k eq_refl) H2) _). la.
    + refine (cf_eq _ _ _ (cf_prR _ _ _ _ H1 (IH2 k D2 eq_refl)) _). la.
  - apply mid_eq in E. destruct E as [[k [E1 E2]] | [[E1 [E2 E3]] | [k [E1 E2]]]]; subst.
    + assert (E : G ++ A :: B :: k ++ X :: D2 = (G ++ A :: B :: k) ++ X :: D2) by la.
      refine (cf_eq _ _ _ (cf_prL G (k ++ Gm ++ D2) A B C _) _); [| la].
      refine (cf_eq _ _ _ (IH _ _ E) _). la.
    + exact (Hpr A B _ _ C eq_refl H).
    + assert (E : (D1 ++ X :: k) ++ A :: B :: D = D1 ++ X :: (k ++ A :: B :: D)) by la.
      refine (cf_eq _ _ _ (cf_prL (D1 ++ Gm ++ k) D A B C _) _); [| la].
      refine (cf_eq _ _ _ (IH _ _ E) _). la.
  - subst. apply cf_bsR.
    + exact (IH (A :: D1) D2 eq_refl).
    + intro E. apply app_eq_nil in E. destruct E as [_ E].
      apply app_eq_nil in E. destruct E as [E _]. exact (cf_nonempty _ _ HL E).
  - subst. apply cf_slR.
    + assert (E : (D1 ++ X :: D2) ++ [A] = D1 ++ X :: (D2 ++ [A])) by la.
      refine (cf_eq _ _ _ (IH _ _ E) _). la.
    + intro E. apply app_eq_nil in E. destruct E as [_ E].
      apply app_eq_nil in E. destruct E as [E _]. exact (cf_nonempty _ _ HL E).
  - assert (E' : (G ++ F) ++ tbs A B :: D = D1 ++ X :: D2) by (rewrite <- E; la).
    clear E. apply mid_eq in E'.
    destruct E' as [[k [E1 E2]] | [[E1 [E2 E3]] | [k [E1 E2]]]]; subst.
    + assert (E : G ++ B :: k ++ X :: D2 = (G ++ B :: k) ++ X :: D2) by la.
      refine (cf_eq _ _ _ (cf_bsL G F (k ++ Gm ++ D2) A B C H1 _) _); [| la].
      refine (cf_eq _ _ _ (IH2 _ _ E) _). la.
    + refine (cf_eq _ _ _ (Hbs A B F G D2 C eq_refl H1 H2) _). la.
    + apply in_app_split in E1. destruct E1 as [[k' [E1 E2]] | [k' [E1 E2]]]; subst.
      * assert (E : (D1 ++ X :: k') ++ B :: D = D1 ++ X :: (k' ++ B :: D)) by la.
        refine (cf_eq _ _ _ (cf_bsL (D1 ++ Gm ++ k') F D A B C H1 _) _); [| la].
        refine (cf_eq _ _ _ (IH2 _ _ E) _). la.
      * refine (cf_eq _ _ _ (cf_bsL G (k' ++ Gm ++ k) D A B C (IH1 k' k eq_refl) H2) _). la.
  - apply mid_eq in E.
    destruct E as [[k [E1 E2]] | [[E1 [E2 E3]] | [k [E1 E2]]]]; subst.
    + apply in_app_split in E2. destruct E2 as [[k' [E1 E2]] | [k' [E1 E2]]]; subst.
      * refine (cf_eq _ _ _ (cf_slL G (k ++ Gm ++ k') D A B C (IH1 k k' eq_refl) H2) _). la.
      * assert (E : G ++ B :: k' ++ X :: D2 = (G ++ B :: k') ++ X :: D2) by la.
        refine (cf_eq _ _ _ (cf_slL G F (k' ++ Gm ++ D2) A B C H1 _) _); [| la].
        refine (cf_eq _ _ _ (IH2 _ _ E) _). la.
    + exact (Hsl A B F D1 D C eq_refl H1 H2).
    + assert (E : (D1 ++ X :: k) ++ B :: D = D1 ++ X :: (k ++ B :: D)) by la.
      refine (cf_eq _ _ _ (cf_slL (D1 ++ Gm ++ k) F D A B C H1 _) _); [| la].
      refine (cf_eq _ _ _ (IH2 _ _ E) _). la.
Qed.

Definition CutP (X : ty) : Prop :=
  forall Gm, CF Gm X -> forall D1 D2 C, CF (D1 ++ X :: D2) C -> CF (D1 ++ Gm ++ D2) C.

(* Cut is admissible in the cut-free calculus (Lambek 1958, the paper's
   reference [8]); induction on the length of the cut formula, then on the
   left premise, then (cut_r) on the right premise. *)
Lemma cut_adm_n : forall n (X : ty), len X <= n -> CutP X.
Proof.
  induction n as [|n IHn]; intros X HX.
  - pose proof (len_pos X); lia.
  - intros Gm HL. revert HX.
    induction HL as [p | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                    | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                    | G F D A B C H1 IH1 H2 IH2]; intros HX D1 D2 C0 HR.
    + exact HR.
    + simpl in HX. pose proof (len_pos A). pose proof (len_pos B).
      refine (cut_r _ _ (cf_prR _ _ _ _ H1 H2) _ _ _ _ _ HR D1 D2 eq_refl).
      * intros A1 A2 S1 S2 C1 E Hc. injection E as E1 E2; subst.
        assert (K1 : CF (S1 ++ G ++ A2 :: S2) C1)
          by (apply (IHn A1 ltac:(lia) G H1 S1 (A2 :: S2) C1 Hc)).
        assert (K2 : CF ((S1 ++ G) ++ A2 :: S2) C1) by (refine (cf_eq _ _ _ K1 _); la).
        refine (cf_eq _ _ _ (IHn A2 ltac:(lia) D H2 (S1 ++ G) S2 C1 K2) _). la.
      * intros; discriminate.
      * intros; discriminate.
    + refine (cf_eq _ _ _ (cf_prL (D1 ++ G) (D ++ D2) A B C0 _) _); [| la].
      refine (cf_eq _ _ _ (IH HX D1 D2 C0 HR) _). la.
    + simpl in HX. pose proof (len_pos A). pose proof (len_pos B).
      refine (cut_r _ _ (cf_bsR _ _ _ H Hne) _ _ _ _ _ HR D1 D2 eq_refl).
      * intros; discriminate.
      * intros A1 A2 P0 S1 S2 C1 E Hp Hc. injection E as E1 E2; subst.
        pose proof (IHn A1 ltac:(lia) P0 Hp [] P A2 H) as K1. simpl in K1.
        refine (cf_eq _ _ _ (IHn A2 ltac:(lia) (P0 ++ P) K1 S1 S2 C1 Hc) _). la.
      * intros; discriminate.
    + simpl in HX. pose proof (len_pos A). pose proof (len_pos B).
      refine (cut_r _ _ (cf_slR _ _ _ H Hne) _ _ _ _ _ HR D1 D2 eq_refl).
      * intros; discriminate.
      * intros; discriminate.
      * intros A1 A2 P0 S1 S2 C1 E Hp Hc. injection E as E1 E2; subst.
        pose proof (IHn A1 ltac:(lia) P0 Hp P [] A2 H) as K1.
        refine (cf_eq _ _ _ (IHn A2 ltac:(lia) (P ++ P0 ++ []) K1 S1 S2 C1 Hc) _). la.
    + refine (cf_eq _ _ _ (cf_bsL (D1 ++ G) F (D ++ D2) A B C0 H1 _) _); [| la].
      refine (cf_eq _ _ _ (IH2 HX D1 D2 C0 HR) _). la.
    + refine (cf_eq _ _ _ (cf_slL (D1 ++ G) F (D ++ D2) A B C0 H1 _) _); [| la].
      refine (cf_eq _ _ _ (IH2 HX D1 D2 C0 HR) _). la.
Qed.

Lemma cut_adm : forall (Gm : list ty) X D1 D2 C,
  CF Gm X -> CF (D1 ++ X :: D2) C -> CF (D1 ++ Gm ++ D2) C.
Proof. intros Gm X D1 D2 C H1 H2. exact (cut_adm_n (len X) X (le_n _) Gm H1 D1 D2 C H2). Qed.

(* Cut elimination: the paper's calculus and the cut-free calculus derive
   the same sequents (p. 1: "The cut-elimination theorem for this calculus
   is proved in [8]"). *)
Lemma pl_cf : forall (Sg : list ty) C, PL Sg C -> CF Sg C.
Proof.
  induction 1.
  - apply cf_ax.
  - apply cf_prR; assumption.
  - apply cf_prL; assumption.
  - apply cf_bsR; assumption.
  - apply cf_slR; assumption.
  - apply cf_bsL; assumption.
  - apply cf_slL; assumption.
  - eapply cut_adm; eassumption.
Qed.

Lemma pl_id : forall A : ty, PL [A] A.
Proof. intros A; apply cf_pl, cf_id. Qed.

End CutFree.

(* ---------------- Conservativity over the Atlas calculus ------------- *)

Section Conservative.
Context {Atom : Type}.

Fixpoint pfree (A : ty Atom) : Prop :=
  match A with
  | tat _ => True
  | tpr _ _ => False
  | tbs A B => pfree A /\ pfree B
  | tsl B A => pfree B /\ pfree A
  end.

(* A left inverse of [emb]; the value on products is immaterial. *)
Fixpoint back (A : ty Atom) : formula Atom :=
  match A with
  | tat p => at_ p
  | tpr A _ => back A
  | tbs A B => bs (back A) (back B)
  | tsl B A => sl (back B) (back A)
  end.

Lemma back_emb : forall A : formula Atom, back (emb A) = A.
Proof. induction A; simpl; congruence. Qed.

Lemma map_back_emb : forall G : list (formula Atom), map back (map emb G) = G.
Proof. induction G; simpl; [reflexivity | rewrite back_emb, IHG; reflexivity]. Qed.

Lemma pfree_emb : forall A : formula Atom, pfree (emb A).
Proof. induction A; simpl; auto. Qed.

Lemma Forall_pfree_emb : forall G : list (formula Atom), Forall pfree (map emb G).
Proof. induction G; simpl; constructor; auto using pfree_emb. Qed.

Lemma deriv_pl : forall b (G : list (formula Atom)) A,
  Deriv b G A -> PL (map emb G) (emb A).
Proof.
  intros b G A d; induction d; simpl.
  - apply pl_id.
  - apply pl_bsR; [exact IHd | destruct Γ; [contradiction | discriminate]].
  - apply pl_slR; [rewrite map_app in IHd; exact IHd | destruct Γ; [contradiction | discriminate]].
  - rewrite !map_app; simpl. rewrite map_app in IHd2. apply pl_bsL; assumption.
  - rewrite map_app; simpl. rewrite map_app. rewrite map_app in IHd2. apply pl_slL; assumption.
  - rewrite !map_app. rewrite map_app in IHd2. simpl in IHd2. eapply pl_cut; eassumption.
Qed.

Lemma cf_deriv : forall (Sg : list (ty Atom)) C, CF Sg C ->
  Forall pfree Sg -> pfree C -> cf_derivable (map back Sg) (back C).
Proof.
  induction 1 as [p | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                 | G F D A B C H1 IH1 H2 IH2]; intros HF HC.
  - constructor. apply d_ax.
  - destruct HC.
  - apply Forall_app in HF. destruct HF as [_ HF]. inversion HF as [|? ? K]. destruct K.
  - destruct HC as [HA HB].
    destruct (IH (Forall_cons _ HA HF) HB) as [d]. constructor.
    apply d_bsR; [exact d | destruct P; [contradiction | discriminate]].
  - destruct HC as [HB HA].
    assert (HF' : Forall pfree (P ++ [A])) by (apply Forall_app; split; auto).
    destruct (IH HF' HB) as [d]. constructor. rewrite map_app in d.
    apply d_slR; [exact d | destruct P; [contradiction | discriminate]].
  - apply Forall_app in HF. destruct HF as [HG HF].
    apply Forall_app in HF. destruct HF as [HF HD].
    inversion HD as [|? ? HAB HD']; subst. simpl in HAB. destruct HAB as [HA HB].
    assert (HF2 : Forall pfree (G ++ B :: D)) by (apply Forall_app; split; auto).
    destruct (IH1 HF HA) as [d1]. destruct (IH2 HF2 HC) as [d2]. constructor.
    rewrite !map_app; simpl. rewrite map_app in d2. simpl in d2.
    exact (d_bsL _ _ _ d1 d2).
  - apply Forall_app in HF. destruct HF as [HG HF].
    inversion HF as [|? ? HAB HF']; subst. simpl in HAB. destruct HAB as [HB HA].
    apply Forall_app in HF'. destruct HF' as [HF' HD].
    assert (HF2 : Forall pfree (G ++ B :: D)) by (apply Forall_app; split; auto).
    destruct (IH1 HF' HA) as [d1]. destruct (IH2 HF2 HC) as [d2]. constructor.
    rewrite map_app; simpl. rewrite map_app. rewrite map_app in d2. simpl in d2.
    exact (d_slL _ _ _ d1 d2).
Qed.

Lemma conservative_iff : forall (G : list (formula Atom)) (A : formula Atom),
  derivable G A <-> PL (map emb G) (emb A).
Proof.
  intros G A; split.
  - intros [d]. exact (deriv_pl _ _ _ d).
  - intros H. apply pl_cf in H.
    pose proof (cf_deriv _ _ H (Forall_pfree_emb G) (pfree_emb A)) as K.
    rewrite map_back_emb, back_emb in K. apply cf_derivable_derivable. exact K.
Qed.

End Conservative.

(* ================================================================== *)
(* Part 2.  The free group: reduced words, lengths, Lemmas 6-8.        *)
(* ================================================================== *)

Section FG.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation letter := (letter Atom).
Notation word := (word Atom).
Notation norm := (norm dec).
Notation cred := (cred dec).
Notation cancels := (cancels dec).
Notation glen := (glen dec).

Lemma linv_invol : forall x : letter, linv (linv x) = x.
Proof. intros [a b]; unfold linv; simpl; rewrite negb_involutive; reflexivity. Qed.

Lemma cancels_spec : forall x y : letter, cancels x y = true <-> x = linv y.
Proof.
  intros [a b] [c d]; unfold PentusSpec.cancels, linv; simpl.
  destruct (dec a c) as [E|N].
  - subst. destruct b, d; simpl; split; intros H; congruence.
  - split; intros H; congruence.
Qed.

Lemma cancels_linv : forall x : letter, cancels (linv x) x = true.
Proof. intros x; apply cancels_spec; reflexivity. Qed.

Lemma cancels_false : forall x y : letter, x <> linv y -> cancels x y = false.
Proof.
  intros x y H. destruct (cancels x y) eqn:E; [| reflexivity].
  apply cancels_spec in E. contradiction.
Qed.

(* Reducedness, recursively. *)
Fixpoint red (w : word) : Prop :=
  match w with
  | [] => True
  | x :: w' => match w' with [] => True | y :: _ => x <> linv y end /\ red w'
  end.

Lemma red_reduced : forall w, red w <-> reduced w.
Proof.
  induction w as [|a w IH]; split.
  - intros _ u x v E. destruct u; discriminate.
  - intros _; exact I.
  - intros [Hh Ht] u x v E. destruct u as [|c u]; simpl in E.
    + injection E as E1 E2; subst. apply Hh. symmetry; apply linv_invol.
    + injection E as E1 E2. exact (proj1 IH Ht u x v E2).
  - intros H; split.
    + destruct w as [|y w]; [exact I |]. intros E; subst.
      apply (H [] (linv y) w). simpl. rewrite linv_invol. reflexivity.
    + apply IH. intros u x v E. apply (H (a :: u) x v). simpl. rewrite E. reflexivity.
Qed.

Lemma red_cred : forall x w, red w -> red (cred x w).
Proof.
  intros x [|y w] H; simpl; [auto |].
  destruct (cancels x y) eqn:E.
  - exact (proj2 H).
  - split; [| exact H]. intros K. apply cancels_spec in K. congruence.
Qed.

Lemma red_norm : forall w, red (norm w).
Proof. induction w; simpl; [exact I | apply red_cred; assumption]. Qed.

Lemma norm_red : forall w, red w -> norm w = w.
Proof.
  induction w as [|x w IH]; intros H; [reflexivity |].
  simpl. rewrite (IH (proj2 H)). destruct w as [|y w]; [reflexivity |].
  simpl. rewrite (cancels_false _ _ (proj1 H)). reflexivity.
Qed.

Lemma norm_idem : forall w, norm (norm w) = norm w.
Proof. intros w; apply norm_red, red_norm. Qed.

Lemma cred_cred : forall y z, red z -> cred (linv y) (cred y z) = z.
Proof.
  intros y [|c z] H; simpl.
  - rewrite cancels_linv. reflexivity.
  - destruct (cancels y c) eqn:E.
    + apply cancels_spec in E. subst. rewrite linv_invol.
      destruct z as [|e z]; [reflexivity |]. simpl.
      rewrite (cancels_false _ _ (proj1 H)). reflexivity.
    + simpl. rewrite cancels_linv. reflexivity.
Qed.

Lemma norm_app_r : forall u v, norm (u ++ v) = norm (u ++ norm v).
Proof.
  induction u as [|a u IH]; intros v; simpl.
  - symmetry; apply norm_idem.
  - rewrite IH. reflexivity.
Qed.

Lemma norm_cred : forall a w v, norm (cred a w ++ v) = cred a (norm (w ++ v)).
Proof.
  intros a [|y w] v; simpl; [reflexivity |].
  destruct (cancels a y) eqn:E; simpl; [| reflexivity].
  apply cancels_spec in E. subst. symmetry. apply cred_cred, red_norm.
Qed.

Lemma norm_app_l : forall u v, norm (u ++ v) = norm (norm u ++ v).
Proof.
  induction u as [|a u IH]; intros v; simpl; [reflexivity |].
  rewrite norm_cred, IH. reflexivity.
Qed.

(* Equality in the free group, as equality of reduced words. *)
Definition geq (u v : word) : Prop := norm u = norm v.

Global Instance geq_equiv : Equivalence geq.
Proof. split; unfold geq; [intros x | intros x y | intros x y z]; congruence. Qed.

Global Instance app_geq : Proper (geq ==> geq ==> geq) (@app letter).
Proof.
  intros u u' Hu v v' Hv. unfold geq in *.
  rewrite (norm_app_l u), (norm_app_l u'), Hu.
  rewrite (norm_app_r _ v), (norm_app_r _ v'), Hv. reflexivity.
Qed.

Lemma geq_norm : forall w, geq (norm w) w.
Proof. intros w; unfold geq; apply norm_idem. Qed.

Lemma winv_app : forall u v : word, winv (u ++ v) = winv v ++ winv u.
Proof. intros; unfold winv; rewrite map_app, rev_app_distr; reflexivity. Qed.

Lemma winv_invol : forall w : word, winv (winv w) = w.
Proof.
  intros w; unfold winv. rewrite map_rev, rev_involutive, map_map.
  rewrite <- (map_id w) at 2. apply map_ext. apply linv_invol.
Qed.

Lemma winv_length : forall w : word, length (winv w) = length w.
Proof. intros; unfold winv; rewrite length_rev, length_map; reflexivity. Qed.

Lemma winv_cons : forall (a : letter) w, winv (a :: w) = winv w ++ [linv a].
Proof. reflexivity. Qed.

Lemma geq_pair : forall x w, geq (x :: linv x :: w) w.
Proof.
  intros x w; unfold geq; simpl.
  rewrite <- (linv_invol x) at 1. apply cred_cred, red_norm.
Qed.

Lemma geq_winv_r : forall w, geq (w ++ winv w) [].
Proof.
  induction w as [|a w IH]; [reflexivity |].
  rewrite winv_cons. change ((a :: w) ++ winv w ++ [linv a]) with ([a] ++ w ++ winv w ++ [linv a]).
  rewrite (app_assoc w), IH. simpl. apply (geq_pair a []).
Qed.

Lemma geq_winv_l : forall w, geq (winv w ++ w) [].
Proof. intros w. rewrite <- (winv_invol w) at 2. apply geq_winv_r. Qed.

Lemma geq_cancel_l : forall a x, geq (winv a ++ a ++ x) x.
Proof. intros a x. rewrite app_assoc, geq_winv_l. reflexivity. Qed.

Lemma geq_cancel_r : forall a x, geq (a ++ winv a ++ x) x.
Proof. intros a x. rewrite app_assoc, geq_winv_r. reflexivity. Qed.

Global Instance winv_geq : Proper (geq ==> geq) winv.
Proof.
  intros u v H.
  assert (K : forall w, geq (winv w) (winv (norm w))).
  { intros w. transitivity (winv w ++ w ++ winv (norm w)).
    - assert (Z : geq (w ++ winv (norm w)) []).
      { transitivity (norm w ++ winv (norm w)).
        - apply app_geq; [symmetry; apply geq_norm | reflexivity].
        - apply geq_winv_r. }
      rewrite Z, app_nil_r. reflexivity.
    - apply geq_cancel_l. }
  rewrite (K u), (K v). unfold geq in H. rewrite H. reflexivity.
Qed.

Global Instance glen_geq : Proper (geq ==> eq) glen.
Proof. intros u v H. unfold PentusSpec.glen. unfold geq in H. rewrite H. reflexivity. Qed.

Lemma red_winv : forall w, red w -> red (winv w).
Proof.
  intros w H. apply red_reduced. apply red_reduced in H.
  intros u x v E. apply (H (winv v) x (winv u)).
  rewrite <- (winv_invol w), E.
  change (u ++ x :: linv x :: v) with (u ++ [x; linv x] ++ v).
  rewrite !winv_app. unfold winv at 2. simpl. rewrite linv_invol.
  rewrite <- app_assoc. reflexivity.
Qed.

Lemma glen_red : forall w, red w -> glen w = length w.
Proof. intros w H; unfold PentusSpec.glen; rewrite norm_red; auto. Qed.

Lemma glen_winv : forall w, glen (winv w) = glen w.
Proof.
  intros w. rewrite <- (geq_norm w) at 1.
  rewrite glen_red by (apply red_winv, red_norm).
  rewrite winv_length. reflexivity.
Qed.

Lemma glen_le : forall w, glen w <= length w.
Proof.
  unfold PentusSpec.glen. induction w as [|a w IH]; simpl; [lia |].
  destruct (norm w) as [|y z]; simpl in *; [lia |].
  destruct (cancels a y); simpl; lia.
Qed.

(* fgeq of the spec is geq. *)
Lemma fgeq_cons : forall (a : letter) u v, fgeq u v -> fgeq (a :: u) (a :: v).
Proof.
  intros a u v H; induction H.
  - apply fgeq_refl.
  - apply fgeq_sym; assumption.
  - eapply fgeq_trans; eassumption.
  - apply (fgeq_cancel (a :: u) x v).
Qed.

Lemma fgeq_norm : forall w, fgeq w (norm w).
Proof.
  induction w as [|a w IH]; [apply fgeq_refl |].
  apply (fgeq_trans _ (a :: norm w)); [apply fgeq_cons; exact IH |].
  simpl. destruct (norm w) as [|y z]; [apply fgeq_refl |]. simpl.
  destruct (cancels a y) eqn:E; [| apply fgeq_refl].
  apply cancels_spec in E. subst.
  rewrite <- (linv_invol y) at 2. apply (fgeq_cancel [] (linv y) z).
Qed.

Lemma fgeq_iff : forall u v, fgeq u v <-> norm u = norm v.
Proof.
  intros u v; split.
  - induction 1; try congruence.
    change (geq (u ++ x :: linv x :: v) (u ++ v)). rewrite geq_pair. reflexivity.
  - intros H. apply (fgeq_trans _ (norm u)); [apply fgeq_norm |].
    rewrite H. apply fgeq_sym, fgeq_norm.
Qed.

(* Closure of reducedness. *)
Lemma red_app_r : forall u v, red (u ++ v) -> red v.
Proof. induction u as [|a u IH]; intros v H; [exact H | exact (IH v (proj2 H))]. Qed.

Lemma red_app_l : forall u v, red (u ++ v) -> red u.
Proof.
  induction u as [|a u IH]; intros v H; [exact I |].
  destruct H as [Hh Ht]. split; [| exact (IH v Ht)].
  destruct u; [exact I | exact Hh].
Qed.

Lemma red_glue : forall a g f, red (a ++ g) -> red (g ++ f) -> g <> [] -> red (a ++ g ++ f).
Proof.
  induction a as [|x a IH]; intros g f H1 H2 Hg; [exact H2 |].
  destruct H1 as [Hh Ht]. split; [| exact (IH g f Ht H2 Hg)].
  destruct a as [|y a]; simpl in *; [| exact Hh].
  destruct g as [|y g]; [contradiction | exact Hh].
Qed.

(* The cancellation between two reduced words: u = a b^-1, v = b c,
   uv = a c (proof of Lemma 6, p. 4). *)
Lemma decomp : forall u v, red u -> red v ->
  exists a b c, u = a ++ winv b /\ v = b ++ c /\ norm (u ++ v) = a ++ c.
Proof.
  induction u as [|x u IH]; intros v Hu Hv.
  - exists [], [], v. simpl. rewrite norm_red by assumption. auto.
  - destruct (IH v (proj2 Hu) Hv) as (a & b & c & E1 & E2 & E3).
    simpl. rewrite E3. destruct a as [|y a].
    + simpl in *. destruct c as [|z c].
      * exists [x], b, []. subst. simpl. auto.
      * simpl. destruct (cancels x z) eqn:E.
        -- apply cancels_spec in E. subst.
           exists [], (b ++ [z]), c. rewrite winv_app. simpl.
           rewrite <- app_assoc. auto.
        -- exists [x], b, (z :: c). subst. auto.
    + exists (x :: y :: a), b, c. subst. simpl.
      destruct Hu as [Hh _]. simpl in Hh.
      rewrite (cancels_false _ _ Hh). auto.
Qed.

(* Lemma 7, p. 4, with the dual conclusion used in Lemma 8. *)
Lemma lemma7_red : forall u v w, red u -> red v -> red w ->
  glen (u ++ v) > Nat.max (glen u) (glen v) ->
  glen (v ++ w) > Nat.max (glen v) (glen w) ->
  glen (u ++ v ++ w) > Nat.max (glen u) (glen (v ++ w)) /\
  glen (u ++ v ++ w) > Nat.max (glen (u ++ v)) (glen w).
Proof.
  intros u v w Hu Hv Hw H1 H2.
  destruct (decomp u v Hu Hv) as (a & b & c & E1 & E2 & E3).
  destruct (decomp v w Hv Hw) as (d & e & f & E4 & E5 & E6).
  assert (L1 : glen (u ++ v) = length a + length c)
    by (unfold PentusSpec.glen; rewrite E3, length_app; reflexivity).
  assert (L2 : glen (v ++ w) = length d + length f)
    by (unfold PentusSpec.glen; rewrite E6, length_app; reflexivity).
  rewrite L1 in *. rewrite L2 in *.
  rewrite (glen_red u Hu), (glen_red v Hv) in H1.
  rewrite (glen_red v Hv), (glen_red w Hw) in H2.
  rewrite (glen_red u Hu), (glen_red w Hw).
  assert (Lu : length u = length a + length b)
    by (rewrite E1, length_app, winv_length; reflexivity).
  assert (Lw : length w = length e + length f) by (rewrite E5, length_app; reflexivity).
  assert (Lv1 : length v = length b + length c) by (rewrite E2, length_app; reflexivity).
  assert (Lv2 : length v = length d + length e)
    by (rewrite E4, length_app, winv_length; reflexivity).
  assert (Ev : b ++ c = d ++ winv e) by congruence.
  apply app_eq_app in Ev. destruct Ev as [g [[Eb Ee] | [Ed Ec]]].
  - exfalso. assert (length b = length d + length g) by (rewrite Eb, length_app; reflexivity).
    lia.
  - assert (Lg : length d = length b + length g) by (rewrite Ed, length_app; reflexivity).
    assert (Hg : g <> []) by (intros K; subst g; simpl in Lg; lia).
    assert (Hr : red (a ++ g ++ f)).
    { apply red_glue; [| | exact Hg].
      - apply (red_app_l _ (winv e)). rewrite <- app_assoc, <- Ec, <- E3. apply red_norm.
      - apply (red_app_r b). rewrite app_assoc, <- Ed, <- E6. apply red_norm. }
    assert (L3 : glen (u ++ v ++ w) = length a + length g + length f).
    { assert (K : geq (u ++ v ++ w) (a ++ g ++ f)).
      { rewrite <- (geq_norm (v ++ w)), E6, E1, Ed.
        rewrite <- !app_assoc. rewrite geq_cancel_l. reflexivity. }
      rewrite K, (glen_red _ Hr), !length_app. lia. }
    rewrite L3. lia.
Qed.

Lemma lemma7_both : forall u v w,
  glen (u ++ v) > Nat.max (glen u) (glen v) ->
  glen (v ++ w) > Nat.max (glen v) (glen w) ->
  glen (u ++ v ++ w) > Nat.max (glen u) (glen (v ++ w)) /\
  glen (u ++ v ++ w) > Nat.max (glen (u ++ v)) (glen w).
Proof.
  intros u v w H1 H2.
  assert (Gu : geq u (norm u)) by (symmetry; apply geq_norm).
  assert (Gv : geq v (norm v)) by (symmetry; apply geq_norm).
  assert (Gw : geq w (norm w)) by (symmetry; apply geq_norm).
  rewrite Gu, Gv in H1. rewrite Gv, Gw in H2. rewrite Gu, Gv, Gw.
  apply lemma7_red; auto using red_norm.
Qed.

(* Lemma 8, p. 4. *)
Lemma lemma8_aux : forall (rest : list word) (u v : word),
  norm (u ++ v ++ concat rest) = [] ->
  exists l1 x y l2, u :: v :: rest = l1 ++ x :: y :: l2 /\
    glen (x ++ y) <= Nat.max (glen x) (glen y).
Proof.
  induction rest as [|w rest IH]; intros u v H.
  - exists [], u, v, []. split; [reflexivity |].
    simpl in H. rewrite app_nil_r in H. unfold PentusSpec.glen at 1. rewrite H. simpl. lia.
  - destruct (le_gt_dec (glen (u ++ v)) (Nat.max (glen u) (glen v))) as [L1 | G1].
    { exists [], u, v, (w :: rest). auto. }
    destruct (le_gt_dec (glen (v ++ w)) (Nat.max (glen v) (glen w))) as [L2 | G2].
    { exists [u], v, w, rest. auto. }
    destruct (lemma7_both u v w G1 G2) as [_ K].
    assert (H' : norm ((u ++ v) ++ w ++ concat rest) = []).
    { rewrite <- H. simpl. rewrite <- app_assoc. reflexivity. }
    destruct (IH (u ++ v) w H') as (l1 & x & y & l2 & E & L).
    destruct l1 as [|c l1]; simpl in E.
    + injection E as E1 E2 E3; subst. rewrite <- app_assoc in L. lia.
    + injection E as E1 E2; subst. exists (u :: v :: l1), x, y, l2.
      split; [| exact L]. simpl. rewrite E2. reflexivity.
Qed.

Lemma lemma8 : forall us : list word,
  length us > 1 -> norm (concat us) = [] ->
  exists l1 u v l2, us = l1 ++ u :: v :: l2 /\
    glen (u ++ v) <= Nat.max (glen u) (glen v).
Proof.
  intros [|u [|v rest]] Hl H; simpl in Hl; try lia.
  apply lemma8_aux. exact H.
Qed.

(* ---------------- Counters, lengths and words ---------------------- *)

Notation sig := (sig dec).
Notation sigc := (sigc dec).

Fixpoint occ (p : Atom) (w : word) : nat :=
  match w with
  | [] => 0
  | x :: w' => (if dec p (fst x) then 1 else 0) + occ p w'
  end.

Lemma occ_app : forall p u v, occ p (u ++ v) = occ p u + occ p v.
Proof. induction u; intros; simpl; [reflexivity | rewrite IHu; lia]. Qed.

Lemma occ_winv : forall p w, occ p (winv w) = occ p w.
Proof.
  induction w as [|a w IH]; [reflexivity |].
  rewrite winv_cons, occ_app, IH. simpl. lia.
Qed.

Lemma sig_occ : forall p A, sig p A = occ p (fg A).
Proof.
  induction A; simpl; rewrite ?occ_app, ?occ_winv; try lia.
Qed.

Lemma fgc_app : forall G D : list (ty Atom), fgc (G ++ D) = fgc G ++ fgc D.
Proof. intros; unfold fgc; rewrite map_app, concat_app; reflexivity. Qed.

Lemma fgc_cons : forall (A : ty Atom) G, fgc (A :: G) = fg A ++ fgc G.
Proof. reflexivity. Qed.

Lemma sigc_app : forall p G D, sigc p (G ++ D) = sigc p G + sigc p D.
Proof. induction G; intros; simpl; [reflexivity | rewrite IHG; lia]. Qed.

Lemma sigc_cons : forall p A G, sigc p (A :: G) = sig p A + sigc p G.
Proof. reflexivity. Qed.

Lemma sigc_occ : forall p G, sigc p G = occ p (fgc G).
Proof.
  induction G; [reflexivity |]. rewrite sigc_cons, fgc_cons, occ_app, sig_occ, IHG. reflexivity.
Qed.

Lemma occ_le1_red : forall w, (forall p, occ p w <= 1) -> red w.
Proof.
  induction w as [|a w IH]; intros H; [exact I |]. split.
  - destruct w as [|y w]; [exact I |]. intros E; subst.
    specialize (H (fst y)). simpl in H.
    destruct (dec (fst y) (fst y)); [lia | contradiction].
  - apply IH. intros p. specialize (H p). simpl in H. lia.
Qed.

Lemma fg_length : forall A : ty Atom, length (fg A) = len A.
Proof. induction A; simpl; rewrite ?length_app, ?winv_length; lia. Qed.

(* Lemma 2, p. 3. *)
Lemma lemma2 : forall (G : list (ty Atom)) C, PL G C -> geq (fgc G) (fg C).
Proof.
  induction 1 as [p | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                 | G F D A B C H1 IH1 H2 IH2 | G F D A B H1 IH1 H2 IH2];
    repeat (rewrite fgc_app in * || rewrite fgc_cons in *); simpl fg.
  - unfold fgc; simpl. reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - rewrite <- IH, <- !app_assoc. reflexivity.
  - rewrite <- IH. rewrite geq_cancel_l. reflexivity.
  - unfold fgc in IH at 2. simpl in IH. rewrite app_nil_r in IH.
    rewrite <- IH, <- app_assoc, geq_winv_r, app_nil_r. reflexivity.
  - rewrite <- IH2, IH1, <- !app_assoc. rewrite geq_cancel_r. reflexivity.
  - rewrite <- IH2, IH1, <- !app_assoc. rewrite geq_cancel_l. reflexivity.
  - rewrite <- IH2, IH1. reflexivity.
Qed.

(* The exponent sum and the Atlas count. *)
Notation expsum := (expsum dec).

Lemma expsum_app : forall p u v, (expsum p (u ++ v) = expsum p u + expsum p v)%Z.
Proof. induction u; intros; simpl; [reflexivity | rewrite IHu; lia]. Qed.

Lemma expsum_winv : forall p w, (expsum p (winv w) = - expsum p w)%Z.
Proof.
  induction w as [|a w IH]; [reflexivity |].
  rewrite winv_cons, expsum_app, IH. simpl.
  destruct (dec p (fst a)); [| lia]. destruct (snd a); cbn [negb]; lia.
Qed.

Lemma expsum_cons : forall p (x : letter) w,
  expsum p (x :: w) =
  ((if dec p (fst x) then (if snd x then 1 else -1) else 0) + expsum p w)%Z.
Proof. reflexivity. Qed.

Lemma expsum_cred : forall p x w,
  (expsum p (cred x w) = expsum p [x] + expsum p w)%Z.
Proof.
  intros p x [|y w].
  - cbn [PentusSpec.cred]. change (expsum p []) with 0%Z. lia.
  - cbn [PentusSpec.cred]. destruct (cancels x y) eqn:E.
    + apply cancels_spec in E. subst. rewrite !expsum_cons. cbn [linv fst snd].
      change (expsum p []) with 0%Z.
      destruct (dec p (fst y)); [| lia]. destruct (snd y); cbn [negb]; lia.
    + rewrite !expsum_cons. change (expsum p []) with 0%Z. lia.
Qed.

Lemma expsum_norm : forall p w, expsum p (norm w) = expsum p w.
Proof.
  induction w as [|a w IH]; [reflexivity |].
  cbn [PentusSpec.norm fold_right]. fold (norm w). rewrite expsum_cred, IH, !expsum_cons.
  change (expsum p []) with 0%Z. lia.
Qed.

Lemma count_expsum : forall p (A : formula Atom),
  count dec p A = expsum p (fg (emb A)).
Proof.
  induction A; simpl.
  - destruct (dec p a); reflexivity.
  - rewrite expsum_app, expsum_winv, IHA1, IHA2. lia.
  - rewrite expsum_app, expsum_winv, IHA1, IHA2. lia.
Qed.

Lemma count_ctx_expsum : forall p (G : list (formula Atom)),
  count_ctx dec p G = expsum p (fgc (map emb G)).
Proof.
  induction G as [|A G IH]; [reflexivity |].
  rewrite count_ctx_cons. simpl map. rewrite fgc_cons, expsum_app, IH, count_expsum.
  reflexivity.
Qed.

End FG.

(* ================================================================== *)
(* Part 3.  Interpolation (Lemma 3, p. 3).                             *)
(* ================================================================== *)

Lemma split2 : forall (X : Type) (l1 l2 G F D : list X), l1 ++ l2 = G ++ F ++ D ->
  (exists D', l1 = G ++ F ++ D' /\ D = D' ++ l2) \/
  (exists G', l2 = G' ++ F ++ D /\ G = l1 ++ G') \/
  (exists F1 F2, F = F1 ++ F2 /\ F1 <> [] /\ F2 <> [] /\ l1 = G ++ F1 /\ l2 = F2 ++ D).
Proof.
  intros X l1 l2 G F D E.
  apply app_eq_app in E. destruct E as [l [[E1 E2] | [E1 E2]]].
  - apply app_eq_app in E2. destruct E2 as [l' [[E3 E4] | [E3 E4]]].
    + destruct l as [|a l].
      * right; left. exists []. simpl in E3. subst. rewrite !app_nil_r. auto.
      * destruct l' as [|b l'].
        -- left. exists []. subst. rewrite !app_nil_r. auto.
        -- right; right. exists (a :: l), (b :: l'). subst.
           repeat split; auto; discriminate.
    + left. exists l'. subst. auto.
  - right; left. exists l. auto.
Qed.

Lemma split_mid : forall (X : Type) (l1 l2 G F D : list X) (a : X), F <> [] ->
  l1 ++ a :: l2 = G ++ F ++ D ->
  (exists D', l1 = G ++ F ++ D' /\ D = D' ++ a :: l2) \/
  (exists G', l2 = G' ++ F ++ D /\ G = l1 ++ a :: G') \/
  (exists F1 F2, F = F1 ++ a :: F2 /\ l1 = G ++ F1 /\ l2 = F2 ++ D).
Proof.
  intros X l1 l2 G F D a HF E.
  apply split2 in E.
  destruct E as [[D' [E1 E2]] | [[G' [E1 E2]] | [F1 [F2 [E1 [N1 [N2 [E2 E3]]]]]]]].
  - left. exists D'. auto.
  - destruct G' as [|c G'].
    + destruct F as [|f F]; [contradiction |]. simpl in E1. injection E1 as E3 E4. subst.
      right; right. exists [], F. rewrite !app_nil_r. auto.
    + simpl in E1. injection E1 as E3 E4. subst. right; left. exists G'. auto.
  - destruct F2 as [|f F2]; [contradiction |]. simpl in E3. injection E3 as E4 E5. subst.
    right; right. exists F1, F2. auto.
Qed.

Section Interp.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation ty := (ty Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).

Lemma sigc_nil : forall p, sigc p [] = 0.
Proof. reflexivity. Qed.

Definition Interp (G F D : list ty) (C : ty) : Prop :=
  exists B, CF F B /\ CF (G ++ B :: D) C /\
    forall p, sig p B <= Nat.min (sigc p F) (sigc p (G ++ D) + sig p C).

Ltac sg :=
  repeat (rewrite sigc_app in * || rewrite sigc_cons in * || rewrite sigc_nil in *);
  simpl PentusSpec.sig in *; lia.

Ltac use_ih IH G F D B0 K1 K2 Kb :=
  let E := fresh "E" in
  let T := type of (IH G F D) in
  match T with ?eqn -> _ => assert (E : eqn) by la end;
  destruct (IH G F D E ltac:(first [assumption | apply app_mid_nonnil | discriminate]))
    as (B0 & K1 & K2 & Kb); clear E.

Lemma interp_cf : forall Sg C, CF Sg C ->
  forall G F D, Sg = G ++ F ++ D -> F <> [] -> Interp G F D C.
Proof.
  induction 1 as [p | G0 D0 A B H1 IH1 H2 IH2 | G0 D0 A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G0 F0 D0 A B C H1 IH1 H2 IH2
                 | G0 F0 D0 A B C H1 IH1 H2 IH2]; intros G F D E HF.
  - (* axiom *)
    destruct G as [|g G]; simpl in E.
    + destruct F as [|f F]; [contradiction |]. simpl in E. injection E as E1 E2.
      symmetry in E2. apply app_eq_nil in E2. destruct E2; subst.
      exists (tat p). split; [apply cf_ax |]. split; [apply cf_ax |].
      intros q. simpl. destruct (dec q p); lia.
    + injection E as E1 E2. symmetry in E2. apply app_eq_nil in E2. destruct E2 as [_ E2].
      apply app_eq_nil in E2. destruct E2; contradiction.
  - (* product, right *)
    apply split2 in E.
    destruct E as [[D' [E1 E2]] | [[G' [E1 E2]] | [F1 [F2 [E1 [N1 [N2 [E2 E3]]]]]]]]; subst.
    + use_ih IH1 G F D' B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_prR _ _ _ _ K2 H2) _). la.
      * intros p; specialize (Kb p); sg.
    + use_ih IH2 G' F D B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_prR _ _ _ _ H1 K2) _). la.
      * intros p; specialize (Kb p); sg.
    + use_ih IH1 G F1 (@nil ty) B1 K1 K2 Kb.
      use_ih IH2 (@nil ty) F2 D B2 K3 K4 Kb'.
      exists (tpr B1 B2). split; [apply cf_prR; assumption |]. split.
      * apply cf_prL. refine (cf_eq _ _ _ (cf_prR _ _ _ _ K2 K4) _). la.
      * intros p; specialize (Kb p); specialize (Kb' p); sg.
  - (* product, left *)
    apply split_mid in E; [| exact HF].
    destruct E as [[D' [E1 E2]] | [[G' [E1 E2]] | [F1 [F2 [E1 [E2 E3]]]]]]; subst.
    + use_ih IH G F (D' ++ A :: B :: D0) B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_prL (G ++ B0 :: D') D0 A B C _) _); [| la].
        refine (cf_eq _ _ _ K2 _). la.
      * intros p; specialize (Kb p); sg.
    + use_ih IH (G0 ++ A :: B :: G') F D B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_prL G0 (G' ++ B0 :: D) A B C _) _); [| la].
        refine (cf_eq _ _ _ K2 _). la.
      * intros p; specialize (Kb p); sg.
    + use_ih IH G (F1 ++ A :: B :: F2) D B0 K1 K2 Kb.
      exists B0. split; [apply cf_prL; exact K1 |]. split; [exact K2 |].
      intros p; specialize (Kb p); sg.
  - (* \, right *)
    subst. use_ih IH (A :: G) F D B0 K1 K2 Kb.
    exists B0. split; [exact K1 |]. split.
    + apply cf_bsR; [exact K2 | apply app_mid_nonnil].
    + intros p; specialize (Kb p); sg.
  - (* /, right *)
    subst. use_ih IH G F (D ++ [A]) B0 K1 K2 Kb.
    exists B0. split; [exact K1 |]. split.
    + apply cf_slR; [| apply app_mid_nonnil]. refine (cf_eq _ _ _ K2 _). la.
    + intros p; specialize (Kb p); sg.
  - (* \, left *)
    assert (E' : (G0 ++ F0) ++ tbs A B :: D0 = G ++ F ++ D) by (rewrite <- E; la).
    clear E. apply split_mid in E'; [| exact HF].
    destruct E' as [[D' [E1 E2]] | [[G' [E1 E2]] | [F1 [F2 [E1 [E2 E3]]]]]].
    + apply split2 in E1.
      destruct E1 as [[D'' [E3 E4]] | [[G' [E3 E4]] | [F1 [F2 [E3 [N1 [N2 [E4 E5]]]]]]]]; subst.
      * use_ih IH2 G F (D'' ++ B :: D0) B0 K1 K2 Kb.
        exists B0. split; [exact K1 |]. split.
        -- refine (cf_eq _ _ _ (cf_bsL (G ++ B0 :: D'') F0 D0 A B C H1 _) _); [| la].
           refine (cf_eq _ _ _ K2 _). la.
        -- intros p; specialize (Kb p); sg.
      * use_ih IH1 G' F D' B0 K1 K2 Kb.
        exists B0. split; [exact K1 |]. split.
        -- refine (cf_eq _ _ _ (cf_bsL G0 (G' ++ B0 :: D') D0 A B C K2 H2) _). la.
        -- intros p; specialize (Kb p); sg.
      * use_ih IH1 (@nil ty) F2 D' B1 K1 K2 Kb.
        use_ih IH2 G F1 (B :: D0) B2 K3 K4 Kb'.
        exists (tpr B2 B1). split; [apply cf_prR; assumption |]. split.
        -- apply cf_prL.
           refine (cf_eq _ _ _ (cf_bsL (G ++ [B2]) (B1 :: D') D0 A B C K2 _) _); [| la].
           refine (cf_eq _ _ _ K4 _). la.
        -- intros p; specialize (Kb p); specialize (Kb' p); sg.
    + subst. use_ih IH2 (G0 ++ B :: G') F D B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_bsL G0 F0 (G' ++ B0 :: D) A B C H1 _) _); [| la].
        refine (cf_eq _ _ _ K2 _). la.
      * intros p; specialize (Kb p); sg.
    + assert (Cover : forall l, G0 = G ++ l -> F1 = l ++ F0 -> Interp G F D C).
      { intros l E4 E5. subst.
        use_ih IH2 G (l ++ B :: F2) D B0 K1 K2 Kb.
        exists B0. split.
        - refine (cf_eq _ _ _ (cf_bsL l F0 F2 A B B0 H1 K1) _). la.
        - split; [exact K2 |]. intros p; specialize (Kb p); sg. }
      apply app_eq_app in E2. destruct E2 as [l [[E4 E5] | [E4 E5]]].
      * exact (Cover l E4 E5).
      * destruct l as [|x l].
        -- apply (Cover []); [rewrite app_nil_r in *; congruence | simpl in *; congruence].
        -- subst.
           use_ih IH1 (@nil ty) (x :: l) F1 B1 K1 K2 Kb.
           use_ih IH2 G0 (B :: F2) D B2 K3 K4 Kb'.
           exists (tbs B1 B2). split.
           ++ apply cf_bsR; [| apply app_mid_nonnil].
              exact (cf_bsL [] (B1 :: F1) F2 A B B2 K2 K3).
           ++ split.
              ** refine (cf_eq _ _ _ (cf_bsL G0 (x :: l) D B1 B2 C K1 K4) _). la.
              ** intros p; specialize (Kb p); specialize (Kb' p); sg.
  - (* /, left *)
    apply split_mid in E; [| exact HF].
    destruct E as [[D' [E1 E2]] | [[G' [E1 E2]] | [F1 [F2 [E1 [E2 E3]]]]]].
    + subst. use_ih IH2 G F (D' ++ B :: D0) B0 K1 K2 Kb.
      exists B0. split; [exact K1 |]. split.
      * refine (cf_eq _ _ _ (cf_slL (G ++ B0 :: D') F0 D0 A B C H1 _) _); [| la].
        refine (cf_eq _ _ _ K2 _). la.
      * intros p; specialize (Kb p); sg.
    + apply split2 in E1.
      destruct E1 as [[D' [E3 E4]] | [[G'' [E3 E4]] | [F1 [F2 [E3 [N1 [N2 [E4 E5]]]]]]]]; subst.
      * use_ih IH1 G' F D' B0 K1 K2 Kb.
        exists B0. split; [exact K1 |]. split.
        -- refine (cf_eq _ _ _ (cf_slL G0 (G' ++ B0 :: D') D0 A B C K2 H2) _). la.
        -- intros p; specialize (Kb p); sg.
      * use_ih IH2 (G0 ++ B :: G'') F D B0 K1 K2 Kb.
        exists B0. split; [exact K1 |]. split.
        -- refine (cf_eq _ _ _ (cf_slL G0 F0 (G'' ++ B0 :: D) A B C H1 _) _); [| la].
           refine (cf_eq _ _ _ K2 _). la.
        -- intros p; specialize (Kb p); sg.
      * use_ih IH1 G' F1 (@nil ty) B1 K1 K2 Kb.
        use_ih IH2 (G0 ++ [B]) F2 D B2 K3 K4 Kb'.
        exists (tpr B1 B2). split; [apply cf_prR; assumption |]. split.
        -- refine (cf_eq _ _ _ (cf_prL (G0 ++ tsl B A :: G') D B1 B2 C _) _); [| la].
           refine (cf_eq _ _ _ (cf_slL G0 (G' ++ [B1]) (B2 :: D) A B C K2 _) _); [| la].
           refine (cf_eq _ _ _ K4 _). la.
        -- intros p; specialize (Kb p); specialize (Kb' p); sg.
    + assert (Cover : forall l, F2 = F0 ++ l -> D0 = l ++ D -> Interp G F D C).
      { intros l E4 E5. subst.
        use_ih IH2 G (F1 ++ B :: l) D B0 K1 K2 Kb.
        exists B0. split.
        - exact (cf_slL F1 F0 l A B B0 H1 K1).
        - split; [exact K2 |]. intros p; specialize (Kb p); sg. }
      apply app_eq_app in E3. destruct E3 as [l [[E4 E5] | [E4 E5]]].
      * destruct l as [|x l].
        -- apply (Cover []); [rewrite app_nil_r in *; congruence | simpl in *; congruence].
        -- subst.
           use_ih IH1 F2 (x :: l) (@nil ty) B1 K1 K2 Kb.
           use_ih IH2 G (F1 ++ [B]) D0 B2 K3 K4 Kb'.
           exists (tsl B2 B1). split.
           ++ apply cf_slR; [| apply app_mid_nonnil].
              refine (cf_eq _ _ _ (cf_slL F1 (F2 ++ [B1]) [] A B B2 K2 _) _); [| la].
              refine (cf_eq _ _ _ K3 _). la.
           ++ split.
              ** exact (cf_slL G (x :: l) D0 B1 B2 C K1 K4).
              ** intros p; specialize (Kb p); specialize (Kb' p); sg.
      * exact (Cover l E4 E5).
Qed.

(* Lemma 3 for the paper's calculus (with cut). *)
Lemma lemma3 : forall (G F D : list ty) C,
  F <> [] -> PL (G ++ F ++ D) C ->
  exists B, PL F B /\ PL (G ++ B :: D) C /\
    forall p, sig p B <= Nat.min (sigc p F) (sigc p (G ++ D) + sig p C).
Proof.
  intros G F D C HF H. apply pl_cf in H.
  destruct (interp_cf _ _ H G F D eq_refl HF) as (B & K1 & K2 & Kb).
  exists B. split; [apply cf_pl; exact K1 |]. split; [apply cf_pl; exact K2 | exact Kb].
Qed.

End Interp.

(* ================================================================== *)
(* Part 4.  Thin sequents, Lemma 4, Lemma 5, Theorem 1, Lemma 1.       *)
(* ================================================================== *)

Ltac sg :=
  repeat (rewrite sigc_app in * || rewrite sigc_cons in * || rewrite sigc_nil in *);
  simpl PentusSpec.sig in *; lia.

Section Thin.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation ty := (ty Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).
Notation glen := (glen dec).
Notation thin := (thin dec).

(* Remark, p. 3: sigma_i(G A) is even for a derivable sequent. *)
Lemma parity : forall (G : list ty) A p, PL G A -> Nat.Even (sigc p G + sig p A).
Proof.
  intros G A p H.
  induction H as [p0 | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                 | G F D A B C H1 IH1 H2 IH2 | G F D A B H1 IH1 H2 IH2].
  - simpl. destruct (dec p p0); [exists 1 | exists 0]; reflexivity.
  - destruct IH1 as [k1 E1]. destruct IH2 as [k2 E2]. exists (k1 + k2). sg.
  - destruct IH as [k E]. exists k. sg.
  - destruct IH as [k E]. exists k. sg.
  - destruct IH as [k E]. exists k. sg.
  - destruct IH1 as [k1 E1]. destruct IH2 as [k2 E2]. exists (k1 + k2). sg.
  - destruct IH1 as [k1 E1]. destruct IH2 as [k2 E2]. exists (k1 + k2). sg.
  - destruct IH1 as [k1 E1]. destruct IH2 as [k2 E2]. exists (k1 + k2 - sig p B). sg.
Qed.

(* Lemma 4, p. 3. *)
Lemma lemma4 : forall (G F D : list ty) C,
  F <> [] -> thin (G ++ F ++ D) C ->
  exists B, thin F B /\ thin (G ++ B :: D) C /\ len B = glen (fgc F).
Proof.
  intros G F D C HF [H Ht].
  destruct (lemma3 dec G F D C HF H) as (B & K1 & K2 & Kb).
  exists B. split; [| split].
  - split; [exact K1 |]. intros p.
    destruct (parity F B p K1) as [k Hk]. specialize (Kb p). specialize (Ht p). sg.
  - split; [exact K2 |]. intros p.
    destruct (parity _ C p K2) as [k Hk]. specialize (Kb p). specialize (Ht p). sg.
  - assert (Hr : red (fg B)).
    { apply (occ_le1_red dec). intros p. rewrite <- sig_occ.
      specialize (Kb p). specialize (Ht p). sg. }
    pose proof (lemma2 dec F B K1) as L. unfold geq in L.
    unfold PentusSpec.glen. rewrite L, (norm_red dec _ Hr), fg_length. reflexivity.
Qed.

Lemma glen_fg_le : forall A : ty, glen (fg A) <= len A.
Proof. intros A. rewrite <- fg_length. apply glen_le. Qed.

(* Lemma 5, p. 4 (proof on p. 5). *)
Lemma lemma5 : forall (m n : nat) (G : list ty) C,
  length G = n -> thin G C -> len C <= m -> Forall (fun A => len A <= m) G ->
  Lcut m G C.
Proof.
  intros m n. induction n as [n IHn] using lt_wf_ind. intros G C Hn Ht HC HG.
  destruct (le_gt_dec (length G) 2) as [Hle | Hgt].
  { apply lc_ax. split; [exact Hle |]. split; [exact (proj1 Ht) |]. split; assumption. }
  pose proof (lemma2 dec G C (proj1 Ht)) as L2.
  assert (Hc : norm dec (concat (map fg G ++ [winv (fg C)])) = []).
  { change (geq dec (concat (map fg G ++ [winv (fg C)])) []).
    rewrite concat_app. simpl. rewrite app_nil_r. change (concat (map fg G)) with (fgc G).
    rewrite L2. apply geq_winv_r. }
  assert (Hl : length (map fg G ++ [winv (fg C)]) > 1)
    by (rewrite length_app, length_map; simpl; lia).
  destruct (lemma8 dec _ Hl Hc) as (l1 & u & v & l2 & E & L).
  induction l2 as [|z l2 _] using rev_ind.
  - (* the pair is the last type and the succedent *)
    assert (E' : map fg G ++ [winv (fg C)] = (l1 ++ [u]) ++ [v]) by (rewrite E; la).
    apply app_inj_tail in E'. destruct E' as [E1 E2].
    apply map_eq_app in E1. destruct E1 as (G1 & G2 & E3 & E4 & E5).
    destruct G2 as [|An G2]; [discriminate |]. simpl in E5. injection E5 as E5 E6.
    apply map_eq_nil in E6. subst.
    assert (HG1 : G1 <> []) by (intros K; subst; simpl in Hgt; lia).
    destruct (lemma4 [] G1 [An] C HG1 Ht) as (B & T1 & T2 & LB).
    apply Forall_app in HG. destruct HG as [HF1 HF2].
    inversion HF2 as [|? ? HAn _]; subst.
    assert (HB : len B <= m).
    { rewrite LB.
      assert (K : geq dec (fgc G1) (winv (fg An ++ winv (fg C)))).
      { rewrite winv_app, winv_invol. rewrite <- L2, fgc_app.
        unfold fgc at 3. simpl. rewrite app_nil_r.
        rewrite <- app_assoc, geq_winv_r, app_nil_r. reflexivity. }
      rewrite K, glen_winv.
      pose proof (glen_fg_le An). pose proof (glen_fg_le C).
      rewrite (glen_winv dec (fg C)) in L. lia. }
    apply (lc_cut m [] G1 [An] C B).
    + apply (IHn (length G1)); auto. rewrite length_app. simpl. lia.
    + apply lc_ax. split; [simpl; lia |]. split; [exact (proj1 T2) |]. split; [exact HC |].
      constructor; [exact HB |]. constructor; [exact HAn | constructor].
  - (* the pair is inside the antecedent *)
    assert (E' : map fg G ++ [winv (fg C)] = (l1 ++ u :: v :: l2) ++ [z]) by (rewrite E; la).
    apply app_inj_tail in E'. destruct E' as [E1 E2].
    apply map_eq_app in E1. destruct E1 as (G1 & Gr & E3 & E4 & E5).
    destruct Gr as [|A1 Gr]; [discriminate |]. simpl in E5. injection E5 as E5 E6.
    destruct Gr as [|A2 G2]; [discriminate |]. simpl in E6. injection E6 as E6 E7.
    subst.
    destruct (lemma4 G1 [A1; A2] G2 C ltac:(discriminate) Ht) as (B & T1 & T2 & LB).
    apply Forall_app in HG. destruct HG as [HF1 HF2].
    inversion HF2 as [|? ? HA1 HF3]; subst. inversion HF3 as [|? ? HA2 HF4]; subst.
    assert (HB : len B <= m).
    { rewrite LB. unfold fgc. simpl. rewrite app_nil_r.
      pose proof (glen_fg_le A1). pose proof (glen_fg_le A2). lia. }
    apply (lc_cut m G1 [A1; A2] G2 C B).
    + apply lc_ax. split; [simpl; lia |]. split; [exact (proj1 T1) |]. split; [exact HB |].
      constructor; [exact HA1 |]. constructor; [exact HA2 | constructor].
    + apply (IHn (length (G1 ++ B :: G2))); auto.
      * rewrite !length_app. simpl. lia.
      * apply Forall_app. split; [exact HF1 |]. constructor; assumption.
Qed.

End Thin.

(* ---------------- Renaming of primitive types ----------------------- *)

Fixpoint tmap {X Y : Type} (f : X -> Y) (A : ty X) : ty Y :=
  match A with
  | tat p => tat (f p)
  | tpr A B => tpr (tmap f A) (tmap f B)
  | tbs A B => tbs (tmap f A) (tmap f B)
  | tsl B A => tsl (tmap f B) (tmap f A)
  end.

Lemma tmap_tmap : forall (X Y Z : Type) (f : X -> Y) (g : Y -> Z) (A : ty X),
  tmap g (tmap f A) = tmap (fun x => g (f x)) A.
Proof. induction A; simpl; congruence. Qed.

Lemma tmap_ext : forall (X Y : Type) (f g : X -> Y), (forall x, f x = g x) ->
  forall A : ty X, tmap f A = tmap g A.
Proof. intros X Y f g H; induction A; simpl; congruence. Qed.

Lemma len_tmap : forall (X Y : Type) (f : X -> Y) (A : ty X), len (tmap f A) = len A.
Proof. induction A; simpl; congruence. Qed.

Lemma map_nonnil : forall (X Y : Type) (f : X -> Y) (l : list X), l <> [] -> map f l <> [].
Proof. intros X Y f [|a l] H; [contradiction | discriminate]. Qed.

Lemma pl_tmap : forall (X Y : Type) (f : X -> Y) (G : list (ty X)) C,
  PL G C -> PL (map (tmap f) G) (tmap f C).
Proof.
  intros X Y f G C H.
  induction H; repeat (rewrite map_app in *; simpl in *); simpl in *.
  - apply pl_ax.
  - apply pl_prR; assumption.
  - apply pl_prL; assumption.
  - apply pl_bsR; [assumption | apply map_nonnil; assumption].
  - apply pl_slR; [assumption | apply map_nonnil; assumption].
  - apply pl_bsL; assumption.
  - apply pl_slL; assumption.
  - eapply pl_cut; eassumption.
Qed.

Lemma cf_tmap : forall (X Y : Type) (f : X -> Y) (G : list (ty X)) C,
  CF G C -> CF (map (tmap f) G) (tmap f C).
Proof.
  intros X Y f G C H.
  induction H; repeat (rewrite map_app in *; simpl in *); simpl in *.
  - apply cf_ax.
  - apply cf_prR; assumption.
  - apply cf_prL; assumption.
  - apply cf_bsR; [assumption | apply map_nonnil; assumption].
  - apply cf_slR; [assumption | apply map_nonnil; assumption].
  - apply cf_bsL; assumption.
  - apply cf_slL; assumption.
Qed.

Lemma lcut_tmap : forall (X Y : Type) (f : X -> Y) m (G : list (ty X)) C,
  Lcut m G C -> Lcut m (map (tmap f) G) (tmap f C).
Proof.
  intros X Y f m G C H. induction H as [G B (H1 & H2 & H3 & H4) | G F D A B H1 IH1 H2 IH2].
  - apply lc_ax. split; [rewrite length_map; exact H1 |].
    split; [apply pl_tmap; exact H2 |]. split; [rewrite len_tmap; exact H3 |].
    apply Forall_map. revert H4. apply Forall_impl. intros a Ha. rewrite len_tmap. exact Ha.
  - repeat (rewrite map_app in *; simpl in *). eapply lc_cut; eassumption.
Qed.

(* New primitive types: paths in the derivation (proof of Theorem 1, p. 5:
   "We introduce a new primitive type for each instance of an axiom"). *)
Definition lb_dec : forall a b : list bool, {a = b} + {a <> b} := list_eq_dec bool_dec.

Lemma sig_cons_tmap : forall (b : bool) (q : list bool) (A : ty (list bool)),
  sig lb_dec q (tmap (cons b) A) =
  match q with [] => 0 | c :: l => if eqb b c then sig lb_dec l A else 0 end.
Proof.
  intros b q A. induction A as [l0 | A IHA B IHB | A IHA B IHB | B IHB A IHA]; simpl.
  - destruct q as [|c l].
    + destruct (lb_dec [] (b :: l0)); [discriminate | reflexivity].
    + destruct (lb_dec (c :: l) (b :: l0)) as [E | N].
      * injection E as E1 E2; subst. rewrite eqb_reflx.
        destruct (lb_dec l0 l0); [reflexivity | contradiction].
      * destruct (eqb b c) eqn:Ebc; [| reflexivity].
        apply eqb_prop in Ebc. subst.
        destruct (lb_dec l l0); [subst; contradiction | reflexivity].
  - rewrite IHA, IHB. destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
  - rewrite IHA, IHB. destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
  - rewrite IHA, IHB. destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
Qed.

Lemma sigc_cons_tmap : forall (b : bool) (q : list bool) (G : list (ty (list bool))),
  sigc lb_dec q (map (tmap (cons b)) G) =
  match q with [] => 0 | c :: l => if eqb b c then sigc lb_dec l G else 0 end.
Proof.
  intros b q G. induction G as [|A G IH].
  - destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
  - simpl map. rewrite !sigc_cons, IH, sig_cons_tmap.
    destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
Qed.

Section Relabel.
Context {Atom : Type}.

Definition hmerge (h1 h2 : list bool -> Atom) (q : list bool) : Atom :=
  match q with
  | false :: l => h1 l
  | true :: l => h2 l
  | [] => h1 []
  end.

Lemma tmap_cons : forall (h h' : list bool -> Atom) (b : bool),
  (forall l, h (b :: l) = h' l) ->
  forall A, tmap h (tmap (cons b) A) = tmap h' A.
Proof. intros h h' b H A. rewrite tmap_tmap. apply tmap_ext. exact H. Qed.

Lemma map_tmap_cons : forall (h h' : list bool -> Atom) (b : bool),
  (forall l, h (b :: l) = h' l) ->
  forall G, map (tmap h) (map (tmap (cons b)) G) = map (tmap h') G.
Proof.
  intros h h' b H G. rewrite map_map. apply map_ext. intros A. apply tmap_cons. exact H.
Qed.

Notation thin2 Sg C :=
  (forall q, sigc lb_dec q Sg + sig lb_dec q C = 0 \/ sigc lb_dec q Sg + sig lb_dec q C = 2).

Ltac relab q T1 T2 :=
  intros q; repeat (rewrite sigc_app || rewrite sigc_cons); simpl PentusSpec.sig;
  rewrite ?sigc_cons_tmap, ?sig_cons_tmap;
  destruct q as [|[|] q]; simpl eqb; cbv iota;
  try (left; reflexivity);
  first [ specialize (T1 q) | idtac ]; first [ specialize (T2 q) | idtac ]; sg.

Lemma relabel : forall (Sg : list (ty Atom)) C, CF Sg C ->
  exists (Sg' : list (ty (list bool))) (C' : ty (list bool)) (h : list bool -> Atom),
    map (tmap h) Sg' = Sg /\ tmap h C' = C /\ CF Sg' C' /\ thin2 Sg' C'.
Proof.
  induction 1 as [p | G D A B H1 IH1 H2 IH2 | G D A B C H IH | P A B H IH Hne
                 | P A B H IH Hne | G F D A B C H1 IH1 H2 IH2
                 | G F D A B C H1 IH1 H2 IH2].
  - exists [tat []], (tat []), (fun _ => p).
    split; [reflexivity |]. split; [reflexivity |]. split; [apply cf_ax |].
    intros q. simpl. destruct (lb_dec q []); [right | left]; reflexivity.
  - destruct IH1 as (G' & A' & h1 & E1 & E2 & K1 & T1).
    destruct IH2 as (D' & B' & h2 & E3 & E4 & K2 & T2).
    exists (map (tmap (cons false)) G' ++ map (tmap (cons true)) D'),
           (tpr (tmap (cons false) A') (tmap (cons true) B')), (hmerge h1 h2).
    split; [| split; [| split]].
    + rewrite map_app.
      rewrite (map_tmap_cons _ h1 false) by reflexivity.
      rewrite (map_tmap_cons _ h2 true) by reflexivity. congruence.
    + simpl. rewrite (tmap_cons _ h1 false) by reflexivity.
      rewrite (tmap_cons _ h2 true) by reflexivity. congruence.
    + apply cf_prR; apply cf_tmap; assumption.
    + relab q T1 T2.
  - destruct IH as (Sg' & C' & h & E1 & E2 & K & T).
    apply map_eq_app in E1. destruct E1 as (G' & R' & E3 & E4 & E5).
    destruct R' as [|A' R']; [discriminate |]. simpl in E5. injection E5 as E5 E6.
    destruct R' as [|B' D']; [discriminate |]. simpl in E6. injection E6 as E6 E7.
    subst. exists (G' ++ tpr A' B' :: D'), C', h.
    split; [rewrite map_app; reflexivity |]. split; [reflexivity |].
    split; [apply cf_prL; exact K |].
    intros q. specialize (T q). sg.
  - destruct IH as (Sg' & C' & h & E1 & E2 & K & T).
    destruct Sg' as [|A' P']; [discriminate |]. simpl in E1. injection E1 as E1 E3.
    subst. exists P', (tbs A' C'), h.
    split; [reflexivity |]. split; [reflexivity |]. split.
    + apply cf_bsR; [exact K |]. intros E; subst; apply Hne; reflexivity.
    + intros q. specialize (T q). sg.
  - destruct IH as (Sg' & C' & h & E1 & E2 & K & T).
    apply map_eq_app in E1. destruct E1 as (P' & R' & E3 & E4 & E5).
    destruct R' as [|A' R']; [discriminate |]. simpl in E5. injection E5 as E5 E6.
    apply map_eq_nil in E6. subst. exists P', (tsl C' A'), h.
    split; [reflexivity |]. split; [reflexivity |]. split.
    + apply cf_slR; [exact K |]. intros E; subst; apply Hne; reflexivity.
    + intros q. specialize (T q). sg.
  - destruct IH1 as (F' & A' & h1 & E1 & E2 & K1 & T1).
    destruct IH2 as (Sg' & C' & h2 & E3 & E4 & K2 & T2).
    apply map_eq_app in E3. destruct E3 as (G' & R' & E5 & E6 & E7).
    destruct R' as [|B' D']; [discriminate |]. simpl in E7. injection E7 as E7 E8.
    subst.
    exists (map (tmap (cons true)) G' ++ map (tmap (cons false)) F' ++
              tbs (tmap (cons false) A') (tmap (cons true) B') :: map (tmap (cons true)) D'),
           (tmap (cons true) C'), (hmerge h1 h2).
    split; [| split; [| split]].
    + repeat (rewrite map_app; simpl).
      rewrite !(map_tmap_cons _ h2 true) by reflexivity.
      rewrite (map_tmap_cons _ h1 false) by reflexivity.
      rewrite (tmap_cons _ h1 false) by reflexivity.
      rewrite (tmap_cons _ h2 true) by reflexivity. reflexivity.
    + apply (tmap_cons _ h2 true). reflexivity.
    + apply cf_bsL; [apply cf_tmap; exact K1 |].
      apply (cf_tmap _ _ (cons true)) in K2. rewrite map_app in K2. exact K2.
    + relab q T1 T2.
  - destruct IH1 as (F' & A' & h1 & E1 & E2 & K1 & T1).
    destruct IH2 as (Sg' & C' & h2 & E3 & E4 & K2 & T2).
    apply map_eq_app in E3. destruct E3 as (G' & R' & E5 & E6 & E7).
    destruct R' as [|B' D']; [discriminate |]. simpl in E7. injection E7 as E7 E8.
    subst.
    exists (map (tmap (cons true)) G' ++
              tsl (tmap (cons true) B') (tmap (cons false) A') ::
              map (tmap (cons false)) F' ++ map (tmap (cons true)) D'),
           (tmap (cons true) C'), (hmerge h1 h2).
    split; [| split; [| split]].
    + repeat (rewrite map_app; simpl).
      rewrite !(map_tmap_cons _ h2 true) by reflexivity.
      rewrite (map_tmap_cons _ h1 false) by reflexivity.
      rewrite (tmap_cons _ h1 false) by reflexivity.
      rewrite (tmap_cons _ h2 true) by reflexivity. reflexivity.
    + apply (tmap_cons _ h2 true). reflexivity.
    + apply cf_slL; [apply cf_tmap; exact K1 |].
      apply (cf_tmap _ _ (cons true)) in K2. rewrite map_app in K2. exact K2.
    + relab q T1 T2.
Qed.

(* Theorem 1, p. 2 (proof on p. 5). *)
Lemma thm1 : forall (m : nat) (G : list (ty Atom)) (D : ty Atom),
  Lcut m G D <-> (Forall (fun A => len A <= m) G /\ len D <= m /\ PL G D).
Proof.
  intros m G D; split.
  - induction 1 as [G B (H1 & H2 & H3 & H4) | G F D A B H1 IH1 H2 IH2].
    + auto.
    + destruct IH1 as (F1 & L1 & P1). destruct IH2 as (F2 & L2 & P2).
      apply Forall_app in F2. destruct F2 as [FG FD]. inversion FD; subst.
      split; [| split; [exact L2 | eapply pl_cut; eassumption]].
      apply Forall_app; split; [assumption |]. apply Forall_app; split; assumption.
  - intros (HF & HD & HP). apply pl_cf in HP.
    destruct (relabel _ _ HP) as (Sg' & C' & h & E1 & E2 & K & T). subst.
    apply lcut_tmap.
    apply (lemma5 lb_dec m (length Sg') Sg' C' eq_refl).
    + split; [apply cf_pl; exact K | exact T].
    + rewrite len_tmap in HD. exact HD.
    + apply Forall_map in HF. revert HF. apply Forall_impl.
      intros a Ha. rewrite len_tmap in Ha. exact Ha.
Qed.

(* Lemma 1, p. 2. *)
Lemma lcutM_cut : forall m (F : list (ty Atom)) B, LcutM m F B ->
  forall G D A, LcutM m (G ++ B :: D) A -> LcutM m (G ++ F ++ D) A.
Proof.
  intros m F B H. induction H as [F B Hax | G0 F0 D0 A0 B0 Hax H IH]; intros G D A K.
  - eapply lm_cut; eassumption.
  - replace (G ++ (G0 ++ F0 ++ D0) ++ D) with ((G ++ G0) ++ F0 ++ (D0 ++ D)) by la.
    apply (lm_cut m _ _ _ _ B0); [exact Hax |].
    replace ((G ++ G0) ++ B0 :: D0 ++ D) with (G ++ (G0 ++ B0 :: D0) ++ D) by la.
    apply IH. exact K.
Qed.

Lemma lemma1 : forall m (G : list (ty Atom)) A, LcutM m G A <-> Lcut m G A.
Proof.
  intros m G A; split.
  - induction 1 as [G B Hax | G F D A B Hax H IH].
    + apply lc_ax; exact Hax.
    + eapply lc_cut; [apply lc_ax; exact Hax | exact IH].
  - induction 1 as [G B Hax | G F D A B H1 IH1 H2 IH2].
    + apply lm_ax; exact Hax.
    + eapply lcutM_cut; eassumption.
Qed.

End Relabel.

(* ================================================================== *)
(* Part 5.  Grammars (Theorem 2, pp. 2-3).                             *)
(* ================================================================== *)

Section Gram.
Context {T Atom : Type}.
Notation sym := (T + ty Atom)%type.

Section Rewriting.
Variable R : ty Atom -> list sym -> Prop.

Lemma rw_trans : forall a b c, rewrites R a b -> rewrites R b c -> rewrites R a c.
Proof.
  induction 1 as [e | e1 X e2 e e' Hr H IH]; intros K; [exact K |].
  eapply rw_step; [exact Hr | exact (IH K)].
Qed.

Lemma rw_one : forall e1 X e2 e, R X e -> rewrites R (e1 ++ inr X :: e2) (e1 ++ e ++ e2).
Proof. intros e1 X e2 e H. eapply rw_step; [exact H | apply rw_refl]. Qed.

Lemma rw_cons : forall x a b, rewrites R a b -> rewrites R (x :: a) (x :: b).
Proof.
  intros x a b H. induction H as [e | e1 X e2 e e' Hr H IH]; [apply rw_refl |].
  exact (rw_step R (x :: e1) X e2 e (x :: e') Hr IH).
Qed.

End Rewriting.

Variable f : T -> list (ty Atom).
Variable m : nat.

Lemma axiom_rule : forall (F : list (ty Atom)) B,
  lcut_axiom m F B -> pentus_rule f m B (map inr F).
Proof.
  intros F B (H1 & H2 & H3 & H4).
  destruct F as [|X [|Y [|Z F]]].
  - exfalso. exact (pl_nonempty _ _ H2 eq_refl).
  - inversion H4; subst. apply pr_un; assumption.
  - inversion H4 as [|? ? HX H5]; subst. inversion H5; subst. apply pr_bin; assumption.
  - simpl in H1. lia.
Qed.

Lemma lcutM_rewrites : forall (G : list (ty Atom)) A,
  LcutM m G A -> rewrites (pentus_rule f m) [inr A] (map inr G).
Proof.
  induction 1 as [G B Hax | G F D A B Hax H IH].
  - apply (rw_step _ [] B [] (map inr G)); [apply axiom_rule; exact Hax |].
    simpl. rewrite app_nil_r. apply rw_refl.
  - eapply rw_trans; [exact IH |].
    rewrite !map_app. simpl. apply rw_one. apply axiom_rule. exact Hax.
Qed.

Lemma lex_rewrites : forall ts Bs, Forall2 (fun t B => In B (f t)) ts Bs ->
  rewrites (pentus_rule f m) (map inr Bs) (map inl ts).
Proof.
  induction 1 as [|t B ts Bs HB H IH]; [apply rw_refl |].
  simpl. apply (rw_step _ [] B (map inr Bs) [inl t]); [apply pr_lex; exact HB |].
  simpl. apply rw_cons. exact IH.
Qed.

Definition typ (x : sym) (B : ty Atom) : Prop :=
  match x with inl t => In B (f t) | inr A => A = B end.

Lemma rewrites_sound : forall a b, rewrites (pentus_rule f m) a b ->
  forall Bs, Forall2 typ a Bs ->
  exists Bs', Forall2 typ b Bs' /\ forall C, PL Bs C -> PL Bs' C.
Proof.
  induction 1 as [e | e1 X e2 e e' Hr H IH]; intros Bs HB.
  - exists Bs. auto.
  - apply Forall2_app_inv_l in HB. destruct HB as (L1 & L2' & HB1 & HB2 & E). subst.
    inversion HB2 as [|? X' ? L2 HX HB3]; subst. simpl in HX. subst X'.
    assert (K : exists M, Forall2 typ e M /\
                forall C, PL (L1 ++ X :: L2) C -> PL (L1 ++ M ++ L2) C).
    { destruct Hr as [t B HIn | A B C HA HB HC HP | A B HA HB HP].
      - exists [B]. split; [constructor; [exact HIn | constructor] | auto].
      - exists [B; C]. split.
        + constructor; [reflexivity |]. constructor; [reflexivity | constructor].
        + intros C0 HC0. exact (pl_cut L1 [B; C] L2 C0 A HP HC0).
      - exists [B]. split.
        + constructor; [reflexivity | constructor].
        + intros C0 HC0. exact (pl_cut L1 [B] L2 C0 A HP HC0). }
    destruct K as (M & HM & HPM).
    destruct (IH (L1 ++ M ++ L2)) as (Bs' & HB' & HP').
    { apply Forall2_app; [exact HB1 |]. apply Forall2_app; assumption. }
    exists Bs'. split; [exact HB' |]. intros C HC. apply HP', HPM, HC.
Qed.

Lemma typ_inl : forall ts Bs, Forall2 typ (map inl ts) Bs ->
  Forall2 (fun t B => In B (f t)) ts Bs.
Proof.
  induction ts as [|t ts IH]; intros Bs H; inversion H; subst; constructor; auto.
Qed.

Lemma forall2_len : (forall t B, In B (f t) -> len B <= m) ->
  forall ts Bs, Forall2 (fun t B => In B (f t)) ts Bs -> Forall (fun A => len A <= m) Bs.
Proof. intros Hm ts Bs H; induction H; constructor; eauto. Qed.

(* Theorem 2: the two languages coincide. *)
Lemma thm2 : forall D : ty Atom,
  len D <= m -> (forall t B, In B (f t) -> len B <= m) ->
  forall ts, lang f D ts <-> cfl (pentus_rule f m) D ts.
Proof.
  intros D HD Hm ts; split.
  - intros (Bs & HF & HP). split.
    + intros E; subst. inversion HF; subst. exact (pl_nonempty _ _ HP eq_refl).
    + eapply rw_trans; [| apply lex_rewrites; exact HF].
      apply lcutM_rewrites. apply lemma1. apply thm1.
      split; [exact (forall2_len Hm _ _ HF) |]. split; assumption.
  - intros [_ Hrw].
    destruct (rewrites_sound _ _ Hrw [D]) as (Bs & HB & HP).
    { constructor; [reflexivity | constructor]. }
    exists Bs. split; [apply typ_inl; exact HB | apply HP, pl_id].
Qed.

(* Finiteness of the rule set. *)
Fixpoint types_upto (atoms : list Atom) (n : nat) : list (ty Atom) :=
  match n with
  | 0 => []
  | S n' =>
      map tat atoms ++
      flat_map (fun A => flat_map (fun B => [tpr A B; tbs A B; tsl A B])
                                  (types_upto atoms n'))
               (types_upto atoms n')
  end.

Lemma types_upto_complete : forall atoms : list Atom, (forall p, In p atoms) ->
  forall n (A : ty Atom), len A <= n -> In A (types_upto atoms n).
Proof.
  intros atoms Hat. induction n as [|n IH]; intros A HA.
  - pose proof (len_pos A). lia.
  - simpl. apply in_or_app.
    destruct A as [p | A B | A B | B A]; simpl in HA.
    + left. apply in_map. apply Hat.
    + pose proof (len_pos A). pose proof (len_pos B). right.
      apply in_flat_map. exists A. split; [apply IH; lia |].
      apply in_flat_map. exists B. split; [apply IH; lia | simpl; auto].
    + pose proof (len_pos A). pose proof (len_pos B). right.
      apply in_flat_map. exists A. split; [apply IH; lia |].
      apply in_flat_map. exists B. split; [apply IH; lia | simpl; auto].
    + pose proof (len_pos A). pose proof (len_pos B). right.
      apply in_flat_map. exists B. split; [apply IH; lia |].
      apply in_flat_map. exists A. split; [apply IH; lia | simpl; auto].
Qed.

Lemma rules_finite : forall (alphabet : list T) (atoms : list Atom),
  (forall t, In t alphabet) -> (forall p, In p atoms) ->
  exists cand : list (ty Atom * list sym),
    forall X e, pentus_rule f m X e -> In (X, e) cand.
Proof.
  intros alphabet atoms Hal Hat.
  set (W := types_upto atoms m).
  exists (flat_map (fun t => map (fun B => (B, [inl t] : list sym)) (f t)) alphabet ++
          flat_map (fun A => flat_map (fun B => flat_map
                      (fun C => [(A, [inr B; inr C] : list sym)]) W) W) W ++
          flat_map (fun A => map (fun B => (A, [inr B] : list sym)) W) W).
  intros X e H. destruct H as [t B HIn | A B C HA HB HC HP | A B HA HB HP].
  - apply in_or_app. left. apply in_flat_map. exists t. split; [apply Hal |].
    apply (in_map (fun B => (B, [inl t] : list sym))). exact HIn.
  - apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. exists A. split; [apply types_upto_complete; assumption |].
    apply in_flat_map. exists B. split; [apply types_upto_complete; assumption |].
    apply in_flat_map. exists C. split; [apply types_upto_complete; assumption |].
    simpl. auto.
  - apply in_or_app. right. apply in_or_app. right.
    apply in_flat_map. exists A. split; [apply types_upto_complete; assumption |].
    apply (in_map (fun B => (A, [inr B] : list sym))).
    apply types_upto_complete; assumption.
Qed.

End Gram.

(* The Atlas language and the language of the embedded lexicon. *)
Lemma atlas_lang_iff : forall (T Atom : Type) (g : T -> list (formula Atom))
    (s : formula Atom) (ts : list T),
  atlas_lang g s ts <-> lang (fun t => map emb (g t)) (emb s) ts.
Proof.
  intros T Atom g s ts; split.
  - intros (Bs & HF & HD). exists (map emb Bs). split.
    + clear HD. induction HF as [|t B ts Bs HIn HF IH]; simpl.
      * constructor.
      * constructor; [apply in_map; exact HIn | exact IH].
    + apply conservative_iff. exact HD.
  - intros (Bs' & HF & HP).
    assert (K : exists Bs, Bs' = map emb Bs /\ Forall2 (fun t B => In B (g t)) ts Bs).
    { clear HP. induction HF as [|t B' ts Bs' HIn HF IH].
      - exists []. split; [reflexivity | constructor].
      - destruct IH as (Bs & E & HF'). apply in_map_iff in HIn.
        destruct HIn as (B & EB & HB). exists (B :: Bs). subst.
        split; [reflexivity | constructor; assumption]. }
    destruct K as (Bs & E & HF'). subst. exists Bs. split; [exact HF' |].
    apply conservative_iff. exact HP.
Qed.

(* ---------------- Small facts for the statements -------------------- *)

Section Remark.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).

Lemma sum_ind0 : forall (atoms : list Atom) p, ~ In p atoms ->
  list_sum (map (fun q => if dec q p then 1 else 0) atoms) = 0.
Proof.
  induction atoms as [|a atoms IH]; intros p H; [reflexivity |].
  simpl. destruct (dec a p) as [E | N].
  - exfalso. apply H. left. exact E.
  - apply IH. intros K. apply H. right. exact K.
Qed.

Lemma sum_ind1 : forall (atoms : list Atom) p, NoDup atoms -> In p atoms ->
  list_sum (map (fun q => if dec q p then 1 else 0) atoms) = 1.
Proof.
  induction atoms as [|a atoms IH]; intros p Hn Hin; [destruct Hin |].
  inversion Hn as [|? ? Ha Hn']; subst. simpl. destruct (dec a p) as [E | N].
  - subst. rewrite sum_ind0 by assumption. reflexivity.
  - destruct Hin as [E | Hin]; [contradiction |]. apply IH; assumption.
Qed.

Lemma sum_add : forall (X : Type) (f g : X -> nat) (l : list X),
  list_sum (map (fun x => f x + g x) l) = list_sum (map f l) + list_sum (map g l).
Proof. induction l; simpl; lia. Qed.

(* Remark, p. 3: ||A|| is the sum of the counters. *)
Lemma len_sum : forall (A : ty Atom) (atoms : list Atom),
  NoDup atoms -> (forall p, sig dec p A > 0 -> In p atoms) ->
  len A = list_sum (map (fun p => sig dec p A) atoms).
Proof.
  intros A atoms Hn. induction A as [p | A IHA B IHB | A IHA B IHB | B IHB A IHA];
    intros H; simpl.
  - symmetry. apply sum_ind1; [exact Hn |]. apply H. simpl.
    destruct (dec p p); [lia | contradiction].
  - rewrite sum_add, <- IHA, <- IHB; [reflexivity | |];
      intros p Hp; apply H; simpl; lia.
  - rewrite sum_add, <- IHA, <- IHB; [reflexivity | |];
      intros p Hp; apply H; simpl; lia.
  - rewrite sum_add, <- IHA, <- IHB; [reflexivity | |];
      intros p Hp; apply H; simpl; lia.
Qed.

End Remark.

Lemma len_le1 : forall (Atom : Type) (A : formula Atom),
  len (emb A) <= 1 -> exists a, A = at_ a.
Proof.
  intros Atom [a | X Y | X Y] H; simpl in H.
  - exists a; reflexivity.
  - pose proof (len_pos (emb X)). pose proof (len_pos (emb Y)). lia.
  - pose proof (len_pos (emb X)). pose proof (len_pos (emb Y)). lia.
Qed.

Lemma len_prim : forall A : ty Fragment.prim,
  len A = sig pdec Fragment.NP A + sig pdec Fragment.N A + sig pdec Fragment.S A.
Proof.
  induction A as [a | A IHA B IHB | A IHA B IHB | B IHB A IHA]; simpl; try lia.
  destruct a; reflexivity.
Qed.

(* ================================================================== *)
(* The eight statements.                                               *)
(* ================================================================== *)

(* ---------------- Statement 1 ---------------- *)
Theorem fg_interpretation : fg_interpretation_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros Atom dec G C H. exact (lemma2 dec G C H).
  - intros Atom dec G A H. apply (lemma2 dec). apply conservative_iff. exact H.
  - intros Atom dec p G A. split.
    + rewrite expsum_norm. apply count_expsum.
    + rewrite expsum_norm. apply count_ctx_expsum.
  - split; [| split].
    + intros p; destruct p; reflexivity.
    + vm_compute. discriminate.
    + exact DecisionExamples.walks_john_rejected.
  - split.
    + vm_compute. reflexivity.
    + exact DecisionExamples.raised_not_lowered.
Qed.

(* ---------------- Statement 2 ---------------- *)
Theorem conservative : conservative_statement.
Proof.
  split; [| split].
  - intros Atom G A. apply conservative_iff.
  - split.
    + apply (derivable_b_spec pdec). vm_compute. reflexivity.
    + intros (B & H1 & _ & Hb).
      destruct H1 as [d].
      pose proof (count_invariant pdec _ _ _ d Fragment.NP) as c1.
      pose proof (count_invariant pdec _ _ _ d Fragment.N) as c2.
      assert (b1 : sig pdec Fragment.NP (emb B) <= 1)
        by (apply (Nat.le_trans _ _ _ (Hb Fragment.NP)); vm_compute; lia).
      assert (b2 : sig pdec Fragment.N (emb B) <= 1)
        by (apply (Nat.le_trans _ _ _ (Hb Fragment.N)); vm_compute; lia).
      assert (b3 : sig pdec Fragment.S (emb B) <= 0)
        by (apply (Nat.le_trans _ _ _ (Hb Fragment.S)); vm_compute; lia).
      pose proof (len_prim (emb B)) as HL.
      assert (HL2 : len (emb B) <= 2) by lia. clear b1 b2 b3 HL Hb d.
      destruct B as [a | X Y | X Y].
      * destruct a; vm_compute in c1, c2; discriminate.
      * simpl in HL2. pose proof (len_pos (emb X)). pose proof (len_pos (emb Y)).
        destruct (len_le1 _ X ltac:(lia)) as [a Ea].
        destruct (len_le1 _ Y ltac:(lia)) as [b Eb]. subst.
        destruct a, b; vm_compute in c1, c2; discriminate.
      * simpl in HL2. pose proof (len_pos (emb X)). pose proof (len_pos (emb Y)).
        destruct (len_le1 _ X ltac:(lia)) as [a Ea].
        destruct (len_le1 _ Y ltac:(lia)) as [b Eb]. subst.
        destruct a, b; vm_compute in c1, c2; discriminate.
  - cbv zeta. split; [| split].
    + simpl. apply (pl_prR [tat Fragment.NP] [tat Fragment.N]); apply pl_ax.
    + simpl. apply (pl_prL [] _ (tat Fragment.NP) (tat Fragment.N)).
      apply (pl_bsL [tat Fragment.NP] [tat Fragment.N] []); [apply pl_ax |].
      apply (pl_bsL [] [tat Fragment.NP] []); apply pl_ax.
    + intros p; destruct p; vm_compute; lia.
Qed.

(* ---------------- Statement 3 ---------------- *)
Theorem interpolation : interpolation_statement.
Proof.
  split.
  - intros Atom dec G F D C HF H. exact (lemma3 dec G F D C HF H).
  - intros Atom p. split; [apply pl_ax |].
    intros [B H]. exact (pl_nonempty _ _ H eq_refl).
Qed.

(* ---------------- Statement 4 ---------------- *)
Theorem thin_interpolation : thin_interpolation_statement.
Proof.
  intros Atom dec. split; [| split; [| split; [| split]]].
  - intros G A p H. exact (parity dec G A p H).
  - intros A atoms Hn H. exact (len_sum dec A atoms Hn H).
  - intros G F D C HF H. exact (lemma4 dec G F D C HF H).
  - intros A. split; [apply fg_length | apply glen_fg_le].
  - intros p q Hpq. split; [| split].
    + split.
      * exact (pl_bsL [] [tat p] [] (tat p) (tat q) (tat q) (pl_ax p) (pl_ax q)).
      * intros r. simpl. destruct (dec r p), (dec r q); subst; try contradiction; lia.
    + exact (pl_slL [] [tat p] [] (tat p) (tat p) (tat p) (pl_ax p) (pl_ax p)).
    + intros [_ H]. specialize (H p). simpl in H.
      destruct (dec p p); [lia | contradiction].
Qed.

(* ---------------- Statement 5 ---------------- *)
Theorem fg_lengths : fg_lengths_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros Atom dec. split; [| split].
    + intros u v. apply fgeq_iff.
    + intros w. apply red_reduced, red_norm.
    + intros w H. apply norm_red, red_reduced, H.
  - intros Atom dec p H.
    specialize (H [(p, true)] [] [(p, false)]).
    assert (E : glen dec ([(p, true)] ++ [] ++ [(p, false)]) = 0).
    { exact (glen_geq dec _ _ (geq_pair dec (p, true) [])). }
    assert (X : forall n, n = 0 -> ~ n > glen dec ([] ++ [(p, false)]))
      by (intros n En; subst; vm_compute; lia).
    apply (X _ E). apply H. vm_compute. lia.
  - cbv zeta. repeat split.
    + apply red_reduced. simpl. intuition discriminate.
    + apply red_reduced. simpl. intuition discriminate.
    + apply red_reduced. simpl. intuition discriminate.
    + discriminate.
    + vm_compute. lia.
    + vm_compute. lia.
  - intros Atom dec u v w H1 H2. exact (proj1 (lemma7_both dec u v w H1 H2)).
  - intros Atom dec us Hl H. exact (lemma8 dec us Hl H).
Qed.

(* ---------------- Statement 6 ---------------- *)
Theorem binary_reduction : binary_reduction_statement.
Proof.
  split; [| split].
  - intros Atom dec m G C Ht HC HG. exact (lemma5 dec m (length G) G C eq_refl Ht HC HG).
  - intros Atom m G D. apply thm1.
  - intros Atom m G A. apply lemma1.
Qed.

(* ---------------- Statement 7 ---------------- *)
Theorem grammar : grammar_statement.
Proof.
  intros T Atom f D m HD Hm. split.
  - intros ts. apply thm2; assumption.
  - intros alphabet atoms Hal Hat. exact (rules_finite f m alphabet atoms Hal Hat).
Qed.

(* ---------------- Statement 8 ---------------- *)
Lemma atlas_grammar_a : forall (T Atom : Type) (g : T -> list (formula Atom))
    (s : formula Atom) (m : nat),
  len (emb s) <= m -> (forall t B, In B (g t) -> len (emb B) <= m) ->
  forall ts, atlas_lang g s ts <->
             cfl (pentus_rule (fun t => map emb (g t)) m) (emb s) ts.
Proof.
  intros T Atom g s m Hs Hm ts. rewrite atlas_lang_iff. apply thm2; [exact Hs |].
  intros t B' HIn. apply in_map_iff in HIn. destruct HIn as (B & E & HB). subst.
  exact (Hm t B HB).
Qed.

Theorem atlas_grammar : atlas_grammar_statement.
Proof.
  assert (Hs : len (emb Sf) <= 4) by (simpl; lia).
  assert (Hm : forall t B, In B (lex t) -> len (emb B) <= 4).
  { intros t B H. destruct t; simpl in H; destruct H as [E | []]; subst; simpl; lia. }
  split; [| split].
  - exact atlas_grammar_a.
  - split.
    + apply (atlas_grammar_a _ _ lex Sf 4 Hs Hm).
      exists [sl (sl Sf (bs NPf Sf)) Nf; Nf; bs NPf Sf]. split.
      * repeat constructor.
      * exact DecisionExamples.every_man_walks.
    + intros H. apply (atlas_grammar_a _ _ lex Sf 4 Hs Hm) in H.
      destruct H as (Bs & HF & HD).
      inversion HF as [|? ? ? ? I1 HF']; subst.
      inversion HF' as [|? ? ? ? I2 HF'']; subst. inversion HF''; subst.
      simpl in I1, I2. destruct I1 as [E1 | []]. destruct I2 as [E2 | []]. subst.
      exact (DecisionExamples.walks_john_rejected HD).
  - split.
    + apply pr_bin; simpl; try lia.
      apply (pl_prR [tat Fragment.NP] [tat Fragment.N]); apply pl_ax.
    + intros A. destruct A; discriminate.
Qed.

Print Assumptions fg_interpretation.
Print Assumptions conservative.
Print Assumptions interpolation.
Print Assumptions thin_interpolation.
Print Assumptions fg_lengths.
Print Assumptions binary_reduction.
Print Assumptions grammar.
Print Assumptions atlas_grammar.
