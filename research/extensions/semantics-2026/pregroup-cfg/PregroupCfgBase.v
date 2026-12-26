(* PregroupCfgBase.v -- definitions and proved lemmas COPIED from an
   UNREVIEWED study, so that this study does not Require that folder:

     Formal_Atlas_Extension_2026-11-14/PREGROUPS_BUSZKOWSKI_2026-12-20/
       PregroupSpec.v    contr, expan, T, Tctx          (definitions)
       PregroupProofs.v  Section Switching              (lemmas and proofs)

   The source study formalises Buszkowski (2001), "Lambek Grammars Based
   on Pregroups"; it is not part of the Atlas and has not been reviewed.
   Nothing here is new.  The text is copied verbatim, except that the
   comments citing page numbers of Buszkowski (2001) are marked [B01].
   Citations of the paper studied here (Buszkowski and Moroz 2008) are in
   PregroupCfgSpec.v. *)

From Coq Require Import List ZArith Lia Bool Relations.
Import ListNotations.
Require Lambek.
Require DisCoCat.

Module LC := Lambek.
Module PG := DisCoCat.

(* [B01] (CON), p. 10: x a^(n) a^(n+1) y <= x y. *)
Inductive contr {B : Type} : PG.Ty B -> PG.Ty B -> Prop :=
| contr_step : forall (u v : PG.Ty B) (a : PG.Simple B),
    contr (u ++ a :: PG.radj a :: v) (u ++ v).

(* [B01] (EXP), p. 10: x y <= x a^(n+1) a^(n) y. *)
Inductive expan {B : Type} : PG.Ty B -> PG.Ty B -> Prop :=
| expan_step : forall (u v : PG.Ty B) (a : PG.Simple B),
    expan (u ++ v) (u ++ PG.radj a :: a :: v).

(* [B01] p. 12: T(p) = p, T(A\B) = T(A)^r T(B), T(A/B) = T(A) T(B)^l, on the
   Atlas formulas (LC.bs A B is A\B, LC.sl B A is B/A) into Atlas types. *)
Fixpoint T {Atom : Type} (A : LC.formula Atom) : PG.Ty Atom :=
  match A with
  | LC.at_ p => [(p, 0%Z)]
  | LC.bs A B => PG.radj_ty (T A) ++ T B
  | LC.sl B A => T B ++ PG.ladj_ty (T A)
  end.

(* [B01] T(A1) ... T(An), p. 12 (Lemma 7). *)
Definition Tctx {Atom : Type} (G : list (LC.formula Atom)) : PG.Ty Atom :=
  flat_map T G.

Section Switching.
Variable B : Type.

Local Notation Ty := (PG.Ty B).
Local Notation Simple := (PG.Simple B).
Local Notation cstar := (clos_refl_trans_1n Ty contr).
Local Notation estar := (clos_refl_trans_1n Ty expan).

Lemma radj_inj : forall a b : Simple, PG.radj a = PG.radj b -> a = b.
Proof.
  intros [a n] [b m] H. unfold PG.radj in H. simpl in H.
  injection H as E1 E2. subst. f_equal. lia.
Qed.

Lemma radj_radj_neq : forall a : Simple, PG.radj (PG.radj a) <> a.
Proof.
  intros [a n] H. unfold PG.radj in H. simpl in H. injection H as E. lia.
Qed.

Lemma star_trans : forall (R : relation Ty) x y z,
  clos_refl_trans_1n Ty R x y -> clos_refl_trans_1n Ty R y z ->
  clos_refl_trans_1n Ty R x z.
Proof.
  intros R x y z H. induction H; intros K; [exact K |].
  econstructor; eauto.
Qed.

(* Contexts. *)
Lemma contr_app_l : forall w x y : Ty, contr x y -> contr (w ++ x) (w ++ y).
Proof. intros w x y [u v a]. rewrite !app_assoc. constructor. Qed.

Lemma contr_app_r : forall w x y : Ty, contr x y -> contr (x ++ w) (y ++ w).
Proof.
  intros w x y [u v a]. rewrite <- !app_assoc. exact (contr_step u (v ++ w) a).
Qed.

Lemma expan_app_l : forall w x y : Ty, expan x y -> expan (w ++ x) (w ++ y).
Proof. intros w x y [u v a]. rewrite !app_assoc. constructor. Qed.

Lemma expan_app_r : forall w x y : Ty, expan x y -> expan (x ++ w) (y ++ w).
Proof.
  intros w x y [u v a]. rewrite <- !app_assoc. exact (expan_step u (v ++ w) a).
Qed.

Lemma cstar_app_l : forall w x y : Ty, cstar x y -> cstar (w ++ x) (w ++ y).
Proof.
  intros w x y H. induction H; [constructor |].
  econstructor; [apply contr_app_l; eassumption | assumption].
Qed.

Lemma cstar_app_r : forall w x y : Ty, cstar x y -> cstar (x ++ w) (y ++ w).
Proof.
  intros w x y H. induction H; [constructor |].
  econstructor; [apply contr_app_r; eassumption | assumption].
Qed.

Lemma estar_app_l : forall w x y : Ty, estar x y -> estar (w ++ x) (w ++ y).
Proof.
  intros w x y H. induction H; [constructor |].
  econstructor; [apply expan_app_l; eassumption | assumption].
Qed.

Lemma estar_app_r : forall w x y : Ty, estar x y -> estar (x ++ w) (y ++ w).
Proof.
  intros w x y H. induction H; [constructor |].
  econstructor; [apply expan_app_r; eassumption | assumption].
Qed.

(* Where two adjacent pairs can sit in the same string. *)
Lemma pair_split : forall (X : Type) (u u' : list X) (c d c' d' : X) v v',
  u ++ c :: d :: v = u' ++ c' :: d' :: v' ->
  (exists w, u = u' ++ c' :: d' :: w /\ v' = w ++ c :: d :: v) \/
  (u = u' ++ [c'] /\ d' = c /\ v' = d :: v) \/
  (u = u' /\ c = c' /\ d = d' /\ v = v') \/
  (u' = u ++ [c] /\ c' = d /\ v = d' :: v') \/
  (exists w, u' = u ++ c :: d :: w /\ v = w ++ c' :: d' :: v').
Proof.
  intros X u. induction u as [| x u IH]; intros u' c d c' d' v v' E.
  - destruct u' as [| y [| z w]]; simpl in E; injection E; intros; subst.
    + right; right; left. auto.
    + right; right; right; left. auto.
    + right; right; right; right. exists w. auto.
  - destruct u' as [| y u'].
    + destruct u as [| z u]; simpl in E; injection E; intros; subst.
      * right; left. auto.
      * left. exists u. auto.
    + simpl in E. injection E as E1 E2. subst y.
      destruct (IH _ _ _ _ _ _ _ E2)
        as [[w [K1 K2]] | [[K1 [K2 K3]] | [[K1 [K2 [K3 K4]]] | [[K1 [K2 K3]] | [w [K1 K2]]]]]];
        subst.
      * left. exists w. auto.
      * right; left. auto.
      * right; right; left. auto.
      * right; right; right; left. auto.
      * right; right; right; right. exists w. auto.
Qed.

(* The key observation of Lemma 5, p. 11, for (EXP) followed by (CON):
   the two steps cancel, or they can be interchanged. *)
Lemma switch : forall x y z : Ty,
  expan x y -> contr y z -> x = z \/ exists y', contr x y' /\ expan y' z.
Proof.
  intros x y z H1 H2. destruct H1 as [u v a].
  inversion H2 as [u' v' b E1 E2]. subst z. symmetry in E1.
  destruct (pair_split _ _ _ _ _ _ _ _ _ E1)
    as [[w [K1 K2]] | [[K1 [K2 K3]] | [[K1 [K2 [K3 K4]]] | [[K1 [K2 K3]] | [w [K1 K2]]]]]];
    subst.
  - right. exists (u' ++ w ++ v). split.
    + rewrite <- app_assoc. exact (contr_step u' (w ++ v) b).
    + rewrite !app_assoc. exact (expan_step (u' ++ w) v a).
  - left. apply radj_inj in K2. subst. rewrite <- app_assoc. reflexivity.
  - exfalso. exact (radj_radj_neq a (eq_sym K3)).
  - left. rewrite <- app_assoc. reflexivity.
  - right. exists (u ++ w ++ v'). split.
    + rewrite !app_assoc. exact (contr_step (u ++ w) v' b).
    + rewrite <- app_assoc. exact (expan_step u (w ++ v') a).
Qed.

Lemma push_one : forall y z : Ty, cstar y z -> forall x, expan x y ->
  exists w, cstar x w /\ (w = z \/ expan w z).
Proof.
  intros y z H. induction H as [y | y y1 z Hc Hs IH]; intros x Hx.
  - exists x. split; [constructor | right; exact Hx].
  - destruct (switch x y y1 Hx Hc) as [E | [y' [Hc' He']]].
    + subst y1. exists z. split; [exact Hs | left; reflexivity].
    + destruct (IH y' He') as [w [Hw1 Hw2]].
      exists w. split; [econstructor; eassumption | exact Hw2].
Qed.

Lemma push : forall x y : Ty, estar x y -> forall z, cstar y z ->
  exists w, cstar x w /\ estar w z.
Proof.
  intros x y H. induction H as [x | x x1 y He Hs IH]; intros z Hz.
  - exists z. split; [exact Hz | constructor].
  - destruct (IH z Hz) as [w1 [Hw1 Hw2]].
    destruct (push_one x1 w1 Hw1 x He) as [w [Hc [E | E]]].
    + subst w. exists w1. split; assumption.
    + exists w. split; [exact Hc | econstructor; eassumption].
Qed.

(* Lemma 5 for the Atlas calculus: contractions first. *)
Lemma normal_form : forall (x y : Ty) (d : PG.Red x y),
  exists z, cstar x z /\ estar z y.
Proof.
  intros x y d. induction d.
  - exists p. split; constructor.
  - destruct IHd1 as [z1 [C1 E1]]. destruct IHd2 as [z2 [C2 E2]].
    destruct (push z1 q E1 z2 C2) as [w [Cw Ew]].
    exists w. split; eapply star_trans; eassumption.
  - exists []. split; [| constructor].
    pose proof (contr_step [] [] (PG.ladj a)) as H.
    rewrite PG.radj_ladj in H. econstructor; [exact H | constructor].
  - exists []. split; [| constructor].
    econstructor; [exact (contr_step [] [] a) | constructor].
  - exists []. split; [constructor |].
    pose proof (expan_step [] [] (PG.ladj a)) as H.
    rewrite PG.radj_ladj in H. econstructor; [exact H | constructor].
  - exists []. split; [constructor |].
    econstructor; [exact (expan_step [] [] a) | constructor].
  - destruct IHd1 as [z1 [C1 E1]]. destruct IHd2 as [z2 [C2 E2]].
    exists (z1 ++ z2). split.
    + apply star_trans with (z1 ++ q);
        [apply cstar_app_r; exact C1 | apply cstar_app_l; exact C2].
    + apply star_trans with (p' ++ z2);
        [apply estar_app_r; exact E1 | apply estar_app_l; exact E2].
Qed.

Lemma contr_Le : forall x y : Ty, contr x y -> PG.Le x y.
Proof.
  intros x y [u v a].
  exact (PG.Le_subst B u v [a; PG.radj a] [] (PG.Le_cup_r B a)).
Qed.

Lemma expan_Le : forall x y : Ty, expan x y -> PG.Le x y.
Proof.
  intros x y [u v a].
  exact (PG.Le_subst B u v [] [PG.radj a; a] (PG.Le_cap_r B a)).
Qed.

Lemma cstar_Le : forall x y : Ty, cstar x y -> PG.Le x y.
Proof.
  intros x y H. induction H; [apply PG.Le_refl |].
  eapply PG.Le_trans; [apply contr_Le; eassumption | assumption].
Qed.

Lemma estar_Le : forall x y : Ty, estar x y -> PG.Le x y.
Proof.
  intros x y H. induction H; [apply PG.Le_refl |].
  eapply PG.Le_trans; [apply expan_Le; eassumption | assumption].
Qed.

Lemma estar_length : forall x y : Ty, estar x y -> x = y \/ length x + 2 <= length y.
Proof.
  intros x y H. induction H as [x | x x1 y He Hs IH]; [left; reflexivity |].
  right. assert (L : length x1 = length x + 2).
  { destruct He as [u v a]. rewrite !length_app. simpl. lia. }
  destruct IH as [E | E]; [subst; lia | lia].
Qed.

Lemma to_term : forall (x : Ty) (t : Simple), PG.Le x [t] -> cstar x [t].
Proof.
  intros x t [d]. destruct (normal_form x [t] d) as [z [C E]].
  destruct (estar_length z [t] E) as [K | K]; [subst; exact C |].
  simpl in K. lia.
Qed.

(* A contraction needs an adjacent pair a, a^r. *)
Lemma contr_pair : forall x y : Ty, contr x y ->
  exists u a v, x = u ++ a :: PG.radj a :: v.
Proof. intros x y [u v a]. exists u, a, v. reflexivity. Qed.

Lemma cstar_single : forall (t : Simple) (y : Ty), cstar [t] y -> y = [t].
Proof.
  intros t y H. inversion H as [| y1 z Hc Hs]; [reflexivity |]. exfalso.
  destruct (contr_pair _ _ Hc) as [u [a [v E]]].
  destruct u as [| ? [| ? ?]]; discriminate.
Qed.

Lemma adjoints_incomparable : forall a : Simple,
  ~ PG.Le [PG.ladj a] [PG.radj a] /\ ~ PG.Le [PG.radj a] [PG.ladj a].
Proof.
  intros [a n]. split; intros H; apply to_term in H;
    apply cstar_single in H; unfold PG.ladj, PG.radj in H; simpl in H;
    injection H as E; lia.
Qed.

End Switching.
