(* Review probe for Astra's C9B statement checkpoint.
   Claude, 15 November 2026.  Rule 8 cross-review.  Not integrated.
   Astra's files are imported unchanged:
     C9B_Relational_NOT_spec.v        cd222419...3fd6
     C9B_Relational_NOT_spec_probe.v  de039239...6c27

   Part 1  the twelve conditional targets of the spec are provable
   Part 2  what the interface forces: on a compatible coercion the relation
           is the graph of the coercion; without collapse it is the
           sub-setoid condition of [CL20] Definition 5.2
   Part 3  premises: which are necessary, which can be weakened
   Part 4  library JMeq: Astra's red-table result as an instance of a
           general transport lemma; the printed axiom has an identity model *)

Require Import Coq.Logic.JMeq.
Require Import C2_CN_Dual_spec C9_Theorem71_spec_probe.
Require Import C9B_Relational_NOT_spec C9B_Relational_NOT_spec_probe.

Module C9BReviewClaude.

Ltac u :=
  cbv delta [C9B.A1_from_premises_statement C9B.A2_from_premises_statement
             C9B.A3_from_premises_statement C9B.A4_from_premises_statement
             C9B.A5_from_premises_statement C9B.Ad1_from_premises_statement
             C9B.Ad2_from_premises_statement C9B.Ad3_from_premises_statement
             C9B.Ad4_from_premises_statement C9B.Ad5_from_premises_statement
             C9B.A1_local_statement C9B.native_NOT_agreement_statement
             C9B.A1_statement C9B.A2_statement C9B.A3_statement
             C9B.A4_statement C9B.A5_statement C9B.Ad1_statement
             C9B.Ad2_statement C9B.Ad3_statement C9B.Ad4_statement
             C9B.Ad5_statement C9B.NOT_R C9B.IS_R C9B.DO_R C9B.refl_R
             C9B.sym_R C9B.trans_R C9B.collapse_R C9B.compatible_R
             C9B.respects_R NOT_native] beta in *.

Section Interface.
  Context (U : Type) (El : U -> Type).
  Context (R : forall a : U, El a -> forall b : U, El b -> Prop).

  (* ---------------------------------------------------------------- *)
  (* Part 1.  The conditional targets.                                 *)
  (* ---------------------------------------------------------------- *)

  Theorem rv_A1 : C9B.A1_from_premises_statement U El R.
  Proof.
    u. intros a refl coll dne p x. split.
    - intros H. apply dne. intros np. apply H. intros y Ryx py.
      apply np. rewrite <- (coll y x Ryx). exact py.
    - intros px N. exact (N x (refl x) px).
  Qed.

  Theorem rv_A2 : C9B.A2_from_premises_statement U El R.
  Proof. u. intros a b p q Hpq y N x Rxy px. exact (N x Rxy (Hpq x px)). Qed.

  Theorem rv_A3 : C9B.A3_from_premises_statement U El R.
  Proof.
    u. intros sym trans a b d c Hc _ p z N x Rxz. apply (N (c x)).
    exact (trans b (c x) a x d z (sym a x b (c x) (Hc x)) Rxz).
  Qed.

  Theorem rv_A4 : C9B.A4_from_premises_statement U El R.
  Proof.
    u. intros trans a b d c Hc _ p H x w Rwx. apply (H (c x) w).
    exact (trans d w a x b (c x) Rwx (Hc x)).
  Qed.

  Theorem rv_A5 : C9B.A5_from_premises_statement U El R.
  Proof.
    u. intros sym trans a b d c Hc _ p [x N]. exists (c x). intros w Rw.
    apply (N w). exact (trans d w b (c x) a x Rw (sym a x b (c x) (Hc x))).
  Qed.

  Theorem rv_Ad1 : C9B.Ad1_from_premises_statement U El R.
  Proof. exact rv_A1. Qed.

  Theorem rv_Ad2 : C9B.Ad2_from_premises_statement U El R.
  Proof.
    u. intros a b p q Hpq y D N. apply D. intros x Rxy px.
    exact (N x Rxy (Hpq x px)).
  Qed.

  Theorem rv_Ad3 : C9B.Ad3_from_premises_statement U El R.
  Proof.
    u. intros sym trans a b d c Hc _ p z D N. apply D. intros x Rxz.
    apply (N (c x)).
    exact (trans b (c x) a x d z (sym a x b (c x) (Hc x)) Rxz).
  Qed.

  Theorem rv_Ad4 : C9B.Ad4_from_premises_statement U El R.
  Proof.
    u. intros trans a b d c Hc _ p H x D. apply (H (c x)). intros N.
    apply D. intros w Rwx. apply (N w).
    exact (trans d w a x b (c x) Rwx (Hc x)).
  Qed.

  Theorem rv_Ad5 : C9B.Ad5_from_premises_statement U El R.
  Proof.
    u. intros sym trans a b d c Hc _ p [x H]. exists (c x). intros D.
    apply H. intros N. apply D. intros w Rw. apply (N w).
    exact (trans d w b (c x) a x Rw (sym a x b (c x) (Hc x))).
  Qed.

  Theorem rv_A1_local : C9B.A1_local_statement U El R.
  Proof.
    u. intros a p x rx resp st. split.
    - intros H. apply st. intros np. apply H. intros y Ryx py.
      exact (np (resp y x Ryx py)).
    - intros px N. exact (N x rx px).
  Qed.

  Theorem rv_native_agreement : C9B.native_NOT_agreement_statement U El R.
  Proof.
    u. intros H a p b y. split; intros N x Hx; apply (N x).
    - exact (proj2 (H a x b y) Hx).
    - exact (proj1 (H a x b y) Hx).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Part 2.  What the interface forces.                               *)
  (* ---------------------------------------------------------------- *)

  (* On a compatible coercion, with collapse at the supertype, the relation
     is the graph of the coercion. *)
  Theorem rv_graph :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c : El a -> El b),
      C9B.collapse_R U El R b -> C9B.compatible_R U El R a b c ->
      forall x y, R a x b y <-> c x = y.
  Proof.
    u. intros sym trans a b c coll Hc x y. split.
    - intros Rxy. apply coll.
      exact (trans b (c x) a x b y (sym a x b (c x) (Hc x)) Rxy).
    - intros <-. apply Hc.
  Qed.

  (* Hence NOT and IS do not depend on R: they are the fibre readings. *)
  Theorem rv_NOT_graph :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c : El a -> El b),
      C9B.collapse_R U El R b -> C9B.compatible_R U El R a b c ->
      forall (p : El a -> Prop) (y : El b),
        C9B.NOT_R U El R a p b y <-> (forall x, c x = y -> ~ p x).
  Proof.
    intros sym trans a b c coll Hc p y.
    pose proof (rv_graph sym trans a b c coll Hc) as G. u. split.
    - intros N x E. exact (N x (proj2 (G x y) E)).
    - intros N x Rxy. exact (N x (proj1 (G x y) Rxy)).
  Qed.

  Theorem rv_IS_graph :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c : El a -> El b),
      C9B.collapse_R U El R b -> C9B.compatible_R U El R a b c ->
      forall y : El b,
        C9B.IS_R U El R b a y <-> ~ ~ (exists x, c x = y).
  Proof.
    intros sym trans a b c coll Hc y.
    pose proof (rv_graph sym trans a b c coll Hc) as G. u. split.
    - intros H nex. apply H. intros x Rxy _. apply nex. exists x.
      exact (proj1 (G x y) Rxy).
    - intros H N. apply H. intros [x E]. exact (N x (proj2 (G x y) E) I).
  Qed.

  (* Coherence: two compatible coercions between the same nouns agree. *)
  Theorem rv_compatible_unique :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c c' : El a -> El b),
      C9B.collapse_R U El R b ->
      C9B.compatible_R U El R a b c -> C9B.compatible_R U El R a b c' ->
      forall x, c x = c' x.
  Proof.
    u. intros sym trans a b c c' coll Hc Hc' x. apply coll.
    exact (trans b (c x) a x b (c' x) (sym a x b (c x) (Hc x)) (Hc' x)).
  Qed.

  (* Injectivity follows; it is not an independent premise of the schemas. *)
  Theorem rv_compatible_injective :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c : El a -> El b),
      C9B.collapse_R U El R a -> C9B.compatible_R U El R a b c -> injective c.
  Proof.
    u. intros sym trans a b c coll Hc x y E. apply coll.
    apply (trans a x b (c x) a y (Hc x)). rewrite E. apply sym. apply Hc.
  Qed.

  Theorem rv_compatible_compose :
    C9B.trans_R U El R ->
    forall a b d (c : El a -> El b) (c' : El b -> El d),
      C9B.compatible_R U El R a b c -> C9B.compatible_R U El R b d c' ->
      C9B.compatible_R U El R a d (fun x => c' (c x)).
  Proof.
    u. intros trans a b d c c' Hc Hc' x.
    exact (trans a x b (c x) d (c' (c x)) (Hc x) (Hc' (c x))).
  Qed.

  (* Two subtypes of one supertype: related iff same image.  The common
     carrier of the finite model is forced, not chosen. *)
  Theorem rv_cospan :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a a' b (c : El a -> El b) (c' : El a' -> El b),
      C9B.collapse_R U El R b ->
      C9B.compatible_R U El R a b c -> C9B.compatible_R U El R a' b c' ->
      forall x x', R a x a' x' <-> c x = c' x'.
  Proof.
    u. intros sym trans a a' b c c' coll Hc Hc' x x'. split.
    - intros Rxx'. apply coll.
      exact (trans b (c x) a x b (c' x') (sym a x b (c x) (Hc x))
               (trans a x a' x' b (c' x') Rxx' (Hc' x'))).
    - intros E. apply (trans a x b (c x) a' x' (Hc x)).
      rewrite E. apply sym. apply Hc'.
  Qed.

  (* Without collapse: the same-type relation of the subtype is that of the
     supertype restricted along c.  This is [CL20] Definition 5.2. *)
  Theorem rv_sub_setoid :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b (c : El a -> El b), C9B.compatible_R U El R a b c ->
    forall x x', R a x a x' <-> R b (c x) b (c x').
  Proof.
    u. intros sym trans a b c Hc x x'. split.
    - intros Rxx'.
      exact (trans b (c x) a x b (c x') (sym a x b (c x) (Hc x))
               (trans a x a x' b (c x') Rxx' (Hc x'))).
    - intros H.
      exact (trans a x b (c x) a x' (Hc x)
               (trans b (c x) b (c x') a x' H (sym a x' b (c x') (Hc x')))).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Part 3.  Premises.                                                *)
  (* ---------------------------------------------------------------- *)

  (* A1 at a noun forces collapse there, given symmetry at that noun. *)
  Theorem rv_A1_needs_collapse :
    forall a, (forall x y : El a, R a x a y -> R a y a x) ->
    C9B.A1_statement U El R a -> C9B.collapse_R U El R a.
  Proof.
    u. intros a syma A1 x y Rxy.
    apply (proj1 (A1 (fun t => t = y) x)).
    intros N. exact (N y (syma x y Rxy) eq_refl).
  Qed.

  (* A1 at one inhabited noun forces double-negation elimination. *)
  Theorem rv_A1_needs_DNE :
    forall a (x0 : El a), R a x0 a x0 ->
    C9B.A1_statement U El R a -> forall P : Prop, ~ ~ P -> P.
  Proof.
    u. intros a x0 r A1 P nnP.
    apply (proj1 (A1 (fun _ => P) x0)).
    intros N. apply nnP. intros pP. exact (N x0 r pP).
  Qed.

  (* A4, A5, Ad4 and Ad5 do not mention the coercion outside the
     injectivity premise.  They follow from a condition on R alone. *)
  Definition subsumed (a b : U) : Prop :=
    forall x : El a, exists y : El b, R a x b y.

  Theorem rv_compatible_subsumed :
    forall a b (c : El a -> El b),
      C9B.compatible_R U El R a b c -> subsumed a b.
  Proof. u. intros a b c Hc x. exists (c x). apply Hc. Qed.

  Theorem rv_A4_subsumed :
    C9B.trans_R U El R -> forall a b d (c : El a -> El b),
    subsumed a b -> C9B.A4_statement U El R a b d c.
  Proof.
    u. intros trans a b d c S _ p H x w Rwx. destruct (S x) as [y Rxy].
    apply (H y w). exact (trans d w a x b y Rwx Rxy).
  Qed.

  Theorem rv_A5_subsumed :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b d (c : El a -> El b),
    subsumed a b -> C9B.A5_statement U El R a b d c.
  Proof.
    u. intros sym trans a b d c S _ p [x N]. destruct (S x) as [y Rxy].
    exists y. intros w Rwy. apply (N w).
    exact (trans d w b y a x Rwy (sym a x b y Rxy)).
  Qed.

  Theorem rv_Ad4_subsumed :
    C9B.trans_R U El R -> forall a b d (c : El a -> El b),
    subsumed a b -> C9B.Ad4_statement U El R a b d c.
  Proof.
    u. intros trans a b d c S _ p H x D. destruct (S x) as [y Rxy].
    apply (H y). intros N. apply D. intros w Rwx. apply (N w).
    exact (trans d w a x b y Rwx Rxy).
  Qed.

  Theorem rv_Ad5_subsumed :
    C9B.sym_R U El R -> C9B.trans_R U El R ->
    forall a b d (c : El a -> El b),
    subsumed a b -> C9B.Ad5_statement U El R a b d c.
  Proof.
    u. intros sym trans a b d c S _ p [x H]. destruct (S x) as [y Rxy].
    exists y. intros D. apply H. intros N. apply D. intros w Rwy.
    apply (N w). exact (trans d w b y a x Rwy (sym a x b y Rxy)).
  Qed.
End Interface.

(* On Astra's finite model: an injective map that is not compatible.
   A4 holds for it, A3 fails for it. *)
Definition wrong : C9B.carrier C9B.Small -> C9B.carrier C9B.Large :=
  fun _ => false.

Example rv_wrong_injective : injective wrong.
Proof. intros [] [] _. reflexivity. Qed.

Example rv_wrong_not_compatible :
  ~ C9B.compatible_R C9B.noun C9B.carrier C9B.same_object
      C9B.Small C9B.Large wrong.
Proof.
  intros H. pose proof (H tt) as E.
  unfold C9B.same_object in E. simpl in E. discriminate E.
Qed.

Example rv_wrong_A4 : forall d,
  C9B.A4_statement C9B.noun C9B.carrier C9B.same_object
    C9B.Small C9B.Large d wrong.
Proof.
  intros d. apply rv_A4_subsumed; [exact C9B.finite_trans|].
  intros []. exists true. reflexivity.
Qed.

Example rv_wrong_A3_fails :
  ~ C9B.A3_statement C9B.noun C9B.carrier C9B.same_object
      C9B.Small C9B.Large C9B.Large wrong.
Proof.
  intros H.
  assert (N : C9B.NOT_R C9B.noun C9B.carrier C9B.same_object
                C9B.Large (fun b : bool => b = false) C9B.Large true).
  { intros x E F. unfold C9B.same_object in E. simpl in E.
    rewrite F in E. discriminate E. }
  exact (H rv_wrong_injective (fun b : bool => b = false) true N tt
           eq_refl eq_refl).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4.  Library JMeq.                                              *)
(* ------------------------------------------------------------------ *)

(* Compatibility at an inhabited subtype equates the two types. *)
Lemma rv_lib_equal_types (A B : Type) (c : A -> B) :
  (forall x : A, JMeq x (c x)) -> A -> A = B.
Proof.
  intros Hc a0.
  exact (match Hc a0 in (@JMeq _ _ T t) return (A = T)
         with JMeq_refl => eq_refl end).
Qed.

(* So every property of the subtype, as a type, holds of the supertype. *)
Lemma rv_lib_transport (A B : Type) (c : A -> B) :
  (forall x : A, JMeq x (c x)) -> A ->
  forall P : Type -> Prop, P A -> P B.
Proof.
  intros Hc a0 P PA. rewrite <- (rv_lib_equal_types A B c Hc a0). exact PA.
Qed.

(* Astra's red-table impossibility, obtained as an instance. *)
Example rv_redtable_again :
  ~ (forall x : C9BReview.RedTable, JMeq x (C9BReview.table_of x)).
Proof.
  intros Hc.
  pose proof (rv_lib_transport C9BReview.RedTable bool C9BReview.table_of Hc
                C9BReview.red_table (fun T : Type => forall x y : T, x = y)
                C9BReview.redtable_singleton) as H.
  discriminate (H true false).
Qed.

(* The formula printed in the appendix, read at fixed abstract nouns, has
   a model: the identity coercion.  It is refutable only at instances
   whose two types can be told apart. *)
Example rv_printed_axiom_identity_model :
  forall A : Set,
    injective (fun x : A => x) -> forall x : A, JMeq x ((fun x : A => x) x).
Proof. intros A _ x. apply JMeq_refl. Qed.

End C9BReviewClaude.

Import C9BReviewClaude.
Print Assumptions rv_A1.  Print Assumptions rv_A2.  Print Assumptions rv_A3.
Print Assumptions rv_A4.  Print Assumptions rv_A5.  Print Assumptions rv_Ad1.
Print Assumptions rv_Ad2. Print Assumptions rv_Ad3. Print Assumptions rv_Ad4.
Print Assumptions rv_Ad5. Print Assumptions rv_A1_local.
Print Assumptions rv_native_agreement.
Print Assumptions rv_graph.  Print Assumptions rv_NOT_graph.
Print Assumptions rv_IS_graph.  Print Assumptions rv_compatible_unique.
Print Assumptions rv_compatible_injective.
Print Assumptions rv_compatible_compose.
Print Assumptions rv_cospan.  Print Assumptions rv_sub_setoid.
Print Assumptions rv_A1_needs_collapse.  Print Assumptions rv_A1_needs_DNE.
Print Assumptions rv_compatible_subsumed.
Print Assumptions rv_A4_subsumed.  Print Assumptions rv_A5_subsumed.
Print Assumptions rv_Ad4_subsumed. Print Assumptions rv_Ad5_subsumed.
Print Assumptions rv_wrong_injective.  Print Assumptions rv_wrong_not_compatible.
Print Assumptions rv_wrong_A4.  Print Assumptions rv_wrong_A3_fails.
Print Assumptions rv_lib_equal_types.  Print Assumptions rv_lib_transport.
Print Assumptions rv_redtable_again.
Print Assumptions rv_printed_axiom_identity_model.
