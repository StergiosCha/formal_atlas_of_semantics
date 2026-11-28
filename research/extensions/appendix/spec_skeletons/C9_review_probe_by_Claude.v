(* C9 REVIEW PROBE by Claude, 14 November 2026.  Scratch only, not integrated.

   Reviewer's checks for Astra's C9 statement checkpoint:
     C9_Theorem71_spec.v        SHA-256 ecc7e08d...87f5
     C9_Theorem71_spec_probe.v  SHA-256 e1e1b098...a6f2
   No C9, C2 or C1 file is edited.  No Axiom, no Parameter, no Admitted:
   every principle is a premise of the lemma that uses it.

   Sources read for this probe:
     [CL20] Chatzikyriakidis and Luo 2020, section 7.1, pp. 151-157.
     [XLC]  Xue, Luo and Chatzikyriakidis, "Propositional Forms of
            Judgemental Interpretations", the 27-page manuscript on the
            second author's page, headed as a manuscript of the Journal of
            Logic, Language and Information.  Section 4.1-4.2, pp. 17-18;
            Appendix C, the last two pages.

   Part 1  Astra's fourteen "Stated only" targets all have short proofs.
   Part 2  For the native inductive, the compatibility premise reaches
           every object of the supertype.  This is OURS, not in a source.
   Part 3  The same for the Rocq library's JMeq, which [XLC] Appendix C
           uses.  OURS.
   Part 4  A relation with only the principles the source proofs use, and
           a finite model of it on a proper inclusion.  OURS. *)

Require Import C2_CN_Dual_spec C9_Theorem71_spec C9_Theorem71_spec_probe.
Require Import Coq.Logic.JMeq.
Import C9.

(* ====================================================================== *)
(* Part 1.  The targets that C9 leaves "Stated only"                      *)
(* ====================================================================== *)

Lemma nh_sym (A : Type) (a : A) (B : Type) (b : B) :
  native_heq A a B b -> native_heq B b A a.
Proof. intro H. destruct H. constructor. Qed.

Lemma nh_trans (A : Type) (a : A) (B : Type) (b : B) (C : Type) (c : C) :
  native_heq A a B b -> native_heq B b C c -> native_heq A a C c.
Proof. intros H K. destruct K. exact H. Qed.

Lemma review_A1_local : A1_local_from_premises_statement.
Proof.
  intros A p x R S. split.
  - intro N. apply S. intro np. apply N. intros a e pa.
    exact (np (R a x e pa)).
  - intros px N. exact (N x (native_heq_refl A x) px).
Qed.

Lemma review_A1 : A1_from_premises_statement.
Proof.
  intros A Hc Hd p x. split.
  - intro N. apply (Hd (p x)). intro np. apply N. intros a e pa.
    apply np. rewrite <- (Hc a x e). exact pa.
  - intros px N. exact (N x (native_heq_refl A x) px).
Qed.

Lemma review_A2 : A2_from_premises_statement.
Proof. intros A B p q Hpq y N a e pa. exact (N a e (Hpq a pa)). Qed.

Lemma review_A3 : A3_from_premises_statement.
Proof.
  intros A B C c Hc _ p z N a e pa.
  exact (N (c a) (nh_trans _ _ _ _ _ _ (nh_sym _ _ _ _ (Hc a)) e) pa).
Qed.

Lemma review_A4 : A4_from_premises_statement.
Proof.
  intros A B C c Hc _ p N x t e pt.
  exact (N (c x) t (nh_trans _ _ _ _ _ _ e (Hc x)) pt).
Qed.

Lemma review_A5 : A5_from_premises_statement.
Proof.
  intros A B C c Hc _ p [x N]. exists (c x). intros t e pt.
  exact (N t (nh_trans _ _ _ _ _ _ e (nh_sym _ _ _ _ (Hc x))) pt).
Qed.

Lemma review_Ad1 : Ad1_from_premises_statement.
Proof. intros A Hc Hd. exact (review_A1 A Hc Hd). Qed.

Lemma review_Ad2 : Ad2_from_premises_statement.
Proof.
  intros A B p q Hpq y D N. apply D. exact (review_A2 A B p q Hpq y N).
Qed.

Lemma review_Ad3 : Ad3_from_premises_statement.
Proof.
  intros A B C c Hc Hi p z D N. apply D.
  exact (review_A3 A B C c Hc Hi p z N).
Qed.

Lemma review_Ad4 : Ad4_from_premises_statement.
Proof.
  intros A B C c Hc Hi p H x D. apply D.
  apply (review_A4 A B C c Hc Hi p).
  intros y t e pt. apply (H y). intro N. exact (N t e pt).
Qed.

Lemma review_Ad5 : Ad5_from_premises_statement.
Proof.
  intros A B C c Hc Hi p [x H].
  destruct (review_A5 A B C c Hc Hi p) as [y N].
  - exists x. intros t e pt. apply H. intro N. exact (N t e pt).
  - exists y. intro D. exact (D N).
Qed.

Lemma review_NOT_stable : NOT_stable_statement.
Proof. intros A B p b NN a e pa. apply NN. intro N. exact (N a e pa). Qed.

Lemma review_not_DO_iff_NOT : not_DO_iff_NOT_statement.
Proof.
  intros A B p b. split.
  - intros H a e pa. apply H. intro N. exact (N a e pa).
  - intros N D. exact (D N).
Qed.

Lemma review_DO_support : DO_support_statement.
Proof.
  intros A B p b. split.
  - intros D H. apply D. intros a e pa. apply H. exists a. split; assumption.
  - intros H N. apply H. intros [a [e pa]]. exact (N a e pa).
Qed.

(* Astra's two necessity lemmas and the sufficiency target close up:
   the unrestricted A1 schema is EQUIVALENT to these two principles. *)
Lemma review_A1_characterized :
  (forall A : Type, A1_statement A) <->
  (double_negation_elimination /\ forall A : Type, same_type_collapse A).
Proof.
  split.
  - intro H. split.
    + exact (A1_unit_requires_DNE (H unit)).
    + intro A. exact (A1_requires_collapse A (H A)).
  - intros [Hd Hc] A. exact (review_A1 A (Hc A) Hd).
Qed.

(* Ad1 is the same proposition as A1, by unfolding DO. *)
Example review_Ad1_is_A1 (A : Type) : Ad1_statement A = A1_statement A.
Proof. reflexivity. Qed.

(* ====================================================================== *)
(* Part 2.  What the compatibility premise forces, native inductive       *)
(* ====================================================================== *)

(* With one object in the subtype, compatibility makes EVERY object of the
   supertype heterogeneously equal to an object of the subtype.  The proof
   is the inductive's own elimination rule with a Prop-valued motive; no
   collapse, no classical step and no cardinality argument. *)
Lemma review_compat_reaches_all (A B : Type) (c : A -> B) :
  coercion_respects_heq A B c -> A ->
  forall y : B, exists x : A, native_heq A x B y.
Proof.
  intros Hc a0.
  exact (native_heq_ind A a0
           (fun (T : Type) (_ : T) =>
              forall y : T, exists x : A, native_heq A x T y)
           (fun y => ex_intro _ y (native_heq_refl A y))
           B (c a0) (Hc a0)).
Qed.

(* So "y is an A" holds of every y in the supertype. *)
Lemma review_compat_every_B_is_an_A (A B : Type) (c : A -> B) :
  coercion_respects_heq A B c -> A -> forall y : B, IS_native B A y.
Proof.
  intros Hc a0 y N.
  destruct (review_compat_reaches_all A B c Hc a0 y) as [x e].
  exact (N x e I).
Qed.

(* The two types are equal. *)
Lemma review_compat_equal_types (A B : Type) (c : A -> B) :
  coercion_respects_heq A B c -> A -> A = B.
Proof.
  intros Hc a0.
  exact (native_heq_ind A a0 (fun (T : Type) (_ : T) => A = T)
           eq_refl B (c a0) (Hc a0)).
Qed.

(* With same-type collapse, which A1 needs, the coercion is onto. *)
Lemma review_compat_collapse_onto (A B : Type) (c : A -> B) :
  coercion_respects_heq A B c -> same_type_collapse B -> A ->
  forall y : B, exists x : A, c x = y.
Proof.
  intros Hc Hk a0 y.
  destruct (review_compat_reaches_all A B c Hc a0 y) as [x e].
  exists x. apply Hk.
  exact (nh_trans _ _ _ _ _ _ (nh_sym _ _ _ _ (Hc x)) e).
Qed.

(* Two subtypes of one type: every object of one "is" of the other. *)
Lemma review_two_subtypes_merge (M W H : Type) (cm : M -> H) (cw : W -> H) :
  coercion_respects_heq M H cm -> coercion_respects_heq W H cw -> M ->
  forall w : W, IS_native W M w.
Proof.
  intros Hm Hw m0 w N.
  destruct (review_compat_reaches_all M H cm Hm m0 (cw w)) as [m e].
  exact (N m (nh_trans _ _ _ _ _ _ e (nh_sym _ _ _ _ (Hw w))) I).
Qed.

(* A subtype given by a predicate, as in [CL20] example (4'), p. 154:
   if one object satisfies the predicate, all do. *)
Lemma review_sigma_subtype_collapse (T : Type) (red : T -> Prop) :
  coercion_respects_heq {t : T | red t} T (@proj1_sig T red) ->
  same_type_collapse T ->
  {t : T | red t} ->
  forall t : T, red t.
Proof.
  intros Hc Hk r0 t.
  destruct (review_compat_collapse_onto _ _ _ Hc Hk r0 t) as [[t' p'] E].
  simpl in E. rewrite <- E. exact p'.
Qed.

(* ====================================================================== *)
(* Part 3.  The same for the Rocq library's JMeq ([XLC] Appendix C)       *)
(* ====================================================================== *)

(* [XLC] Appendix C: NOT over the library JMeq, on Type instead of Set. *)
Definition lib_NOT (A : Type) (p : A -> Prop) (B : Type) (b : B) : Prop :=
  forall x : A, JMeq x b -> ~ p x.
Definition lib_IS (B X : Type) (y : B) : Prop :=
  ~ lib_NOT X (fun _ => True) B y.

(* The premise below is the conclusion of [XLC]'s JMeq_inj at one coercion.
   It is a premise here, never an axiom. *)
Lemma review_lib_reaches_all (A B : Type) (c : A -> B) :
  (forall x : A, JMeq x (c x)) -> A ->
  forall y : B, exists x : A, JMeq x y.
Proof.
  intros Hc a0.
  exact (match Hc a0 in (@JMeq _ _ T t)
               return (forall y : T, exists x : A, JMeq x y)
         with JMeq_refl => fun y => ex_intro _ y JMeq_refl end).
Qed.

Lemma review_lib_every_B_is_an_A (A B : Type) (c : A -> B) :
  (forall x : A, JMeq x (c x)) -> A -> forall y : B, lib_IS B A y.
Proof.
  intros Hc a0 y N.
  destruct (review_lib_reaches_all A B c Hc a0 y) as [x e].
  exact (N x e I).
Qed.

Lemma review_lib_two_subtypes_merge
      (M W H : Type) (cm : M -> H) (cw : W -> H) :
  (forall x : M, JMeq x (cm x)) -> (forall y : W, JMeq y (cw y)) -> M ->
  forall w : W, lib_IS W M w.
Proof.
  intros Hm Hw m0 w N.
  destruct (review_lib_reaches_all M H cm Hm m0 (cw w)) as [m e].
  exact (N m (JMeq_trans e (JMeq_sym (Hw w))) I).
Qed.

(* JMeq_eq is a premise here.  In the library it rests on eq_rect_eq, and
   [XLC] law1 uses it through JMeq_ind. *)
Lemma review_lib_sigma_subtype_collapse (T : Type) (red : T -> Prop) :
  (forall r : {t : T | red t}, JMeq r (proj1_sig r)) ->
  (forall x y : T, JMeq x y -> x = y) ->
  {t : T | red t} ->
  forall t : T, red t.
Proof.
  intros Hc Hk r0 t.
  destruct (review_lib_reaches_all _ _ _ Hc r0 t) as [[t' p'] e].
  assert (E : t' = t).
  { apply Hk. exact (JMeq_trans (JMeq_sym (Hc (exist _ t' p'))) e). }
  rewrite <- E. exact p'.
Qed.

Corollary review_lib_sigma_two_witnesses (T : Type) (red : T -> Prop) :
  (forall r : {t : T | red t}, JMeq r (proj1_sig r)) ->
  (forall x y : T, JMeq x y -> x = y) ->
  (exists t, red t) -> (exists t, ~ red t) -> False.
Proof.
  intros Hc Hk [t1 p1] [t2 n2].
  exact (n2 (review_lib_sigma_subtype_collapse T red Hc Hk
               (exist _ t1 p1) t2)).
Qed.

(* ====================================================================== *)
(* Part 4.  A relation with only the principles the source proofs use     *)
(* ====================================================================== *)

(* [XLC] Appendix C proves its laws with reflexivity, symmetry,
   transitivity, same-type elimination, NNPP and JMeq_inj.  The section
   takes exactly those as premises, over codes of noun types, and has NO
   elimination rule that reaches the type index. *)
Section CoercionAwareRelation.
  Variable U : Type.
  Variable El : U -> Type.
  Variable R : forall u : U, El u -> forall v : U, El v -> Prop.
  Hypothesis R_sym : forall u x v y, R u x v y -> R v y u x.
  Hypothesis R_trans :
    forall u x v y w z, R u x v y -> R v y w z -> R u x w z.

  Definition NOT_R (u : U) (p : El u -> Prop) (v : U) (y : El v) : Prop :=
    forall x : El u, R u x v y -> ~ p x.

  Lemma R_A1 (u : U) :
    (forall x : El u, R u x u x) ->
    (forall x y : El u, R u x u y -> x = y) ->
    (forall P : Prop, ~ ~ P -> P) ->
    forall (p : El u -> Prop) (x : El u), ~ NOT_R u p u x <-> p x.
  Proof.
    intros Hr Hk Hd p x. split.
    - intro N. apply Hd. intro np. apply N. intros x0 e px0.
      apply np. rewrite <- (Hk x0 x e). exact px0.
    - intros px N. exact (N x (Hr x) px).
  Qed.

  Variables (a b : U) (c : El a -> El b).
  Hypothesis R_coe : forall x : El a, R a x b (c x).

  Lemma R_A3 (w : U) (p : El b -> Prop) (z : El w) :
    NOT_R b p w z -> NOT_R a (fun x => p (c x)) w z.
  Proof.
    intros N x e px.
    exact (N (c x) (R_trans _ _ _ _ _ _ (R_sym _ _ _ _ (R_coe x)) e) px).
  Qed.

  Lemma R_A4 (w : U) (p : El w -> Prop) :
    (forall y : El b, NOT_R w p b y) -> forall x : El a, NOT_R w p a x.
  Proof.
    intros N x t e pt. exact (N (c x) t (R_trans _ _ _ _ _ _ e (R_coe x)) pt).
  Qed.

  Lemma R_A5 (w : U) (p : El w -> Prop) :
    (exists x : El a, NOT_R w p a x) -> exists y : El b, NOT_R w p b y.
  Proof.
    intros [x N]. exists (c x). intros t e pt.
    exact (N t (R_trans _ _ _ _ _ _ e (R_sym _ _ _ _ (R_coe x))) pt).
  Qed.
End CoercionAwareRelation.

(* A finite model: two codes, read in one carrier.  The relation is
   equality of the readings.  The inclusion is Astra's unit_into_bool. *)
Inductive code2 : Type := c_one | c_two.
Definition El2 (u : code2) : Type :=
  match u with c_one => unit | c_two => bool end.
Definition emb2 (u : code2) : El2 u -> bool :=
  match u with c_one => fun _ => true | c_two => fun y => y end.
Definition R2 (u : code2) (x : El2 u) (v : code2) (y : El2 v) : Prop :=
  emb2 u x = emb2 v y.
Definition inc2 : El2 c_one -> El2 c_two := fun _ => true.

Lemma R2_refl (u : code2) (x : El2 u) : R2 u x u x.
Proof. reflexivity. Qed.
Lemma R2_sym (u : code2) (x : El2 u) (v : code2) (y : El2 v) :
  R2 u x v y -> R2 v y u x.
Proof. unfold R2. intro H. symmetry. exact H. Qed.
Lemma R2_trans (u : code2) (x : El2 u) (v : code2) (y : El2 v)
      (w : code2) (z : El2 w) : R2 u x v y -> R2 v y w z -> R2 u x w z.
Proof. unfold R2. intros H K. rewrite H. exact K. Qed.
Lemma R2_collapse (u : code2) (x y : El2 u) : R2 u x u y -> x = y.
Proof.
  destruct u; unfold R2; simpl in *.
  - intros _. destruct x, y. reflexivity.
  - intro H. exact H.
Qed.
Lemma R2_coe (x : El2 c_one) : R2 c_one x c_two (inc2 x).
Proof. reflexivity. Qed.

(* The inclusion is proper: injective and not onto. *)
Example review_model_inclusion_proper :
  (forall x y : El2 c_one, inc2 x = inc2 y -> x = y) /\
  ~ (forall y : El2 c_two, exists x : El2 c_one, inc2 x = y).
Proof.
  split.
  - simpl. intros [] [] _. reflexivity.
  - intro H. destruct (H false) as [x E]. discriminate E.
Qed.

(* The subtype does not swallow the supertype: "false is not a c_one",
   and "true is a c_one".  Contrast review_compat_every_B_is_an_A. *)
Example review_model_no_collapse :
  NOT_R code2 El2 R2 c_one (fun _ => True) c_two false /\
  ~ NOT_R code2 El2 R2 c_one (fun _ => True) c_two true.
Proof.
  split.
  - intros x e _. unfold R2 in e. simpl in e. discriminate e.
  - intro N. exact (N tt eq_refl I).
Qed.

(* The three subtyping laws at this proper inclusion, for every third
   code, by the generic proofs.  A1 needs a classical premise, displayed. *)
Example review_model_A3 (w : code2) (p : El2 c_two -> Prop) (z : El2 w) :
  NOT_R code2 El2 R2 c_two p w z ->
  NOT_R code2 El2 R2 c_one (fun x => p (inc2 x)) w z.
Proof.
  exact (R_A3 code2 El2 R2 R2_sym R2_trans c_one c_two inc2 R2_coe w p z).
Qed.

Example review_model_A4 (w : code2) (p : El2 w -> Prop) :
  (forall y : El2 c_two, NOT_R code2 El2 R2 w p c_two y) ->
  forall x : El2 c_one, NOT_R code2 El2 R2 w p c_one x.
Proof.
  exact (R_A4 code2 El2 R2 R2_trans c_one c_two inc2 R2_coe w p).
Qed.

Example review_model_A5 (w : code2) (p : El2 w -> Prop) :
  (exists x : El2 c_one, NOT_R code2 El2 R2 w p c_one x) ->
  exists y : El2 c_two, NOT_R code2 El2 R2 w p c_two y.
Proof.
  exact (R_A5 code2 El2 R2 R2_sym R2_trans c_one c_two inc2 R2_coe w p).
Qed.

Example review_model_A1 (u : code2) :
  (forall P : Prop, ~ ~ P -> P) ->
  forall (p : El2 u -> Prop) (x : El2 u),
    ~ NOT_R code2 El2 R2 u p u x <-> p x.
Proof.
  exact (R_A1 code2 El2 R2 u (R2_refl u) (R2_collapse u)).
Qed.

(* ====================================================================== *)
(* Statements in full, then the assumption audit (amendments A1, A2)      *)
(* ====================================================================== *)

Check review_A1_characterized.
Check review_compat_reaches_all.
Check review_compat_every_B_is_an_A.
Check review_compat_equal_types.
Check review_compat_collapse_onto.
Check review_two_subtypes_merge.
Check review_sigma_subtype_collapse.
Check review_lib_reaches_all.
Check review_lib_every_B_is_an_A.
Check review_lib_two_subtypes_merge.
Check review_lib_sigma_subtype_collapse.
Check review_lib_sigma_two_witnesses.
Check R_A1.
Check R_A3.
Check R_A4.
Check R_A5.
Check review_model_inclusion_proper.
Check review_model_no_collapse.

Print Assumptions review_A1_local.
Print Assumptions review_A1.
Print Assumptions review_A2.
Print Assumptions review_A3.
Print Assumptions review_A4.
Print Assumptions review_A5.
Print Assumptions review_Ad1.
Print Assumptions review_Ad2.
Print Assumptions review_Ad3.
Print Assumptions review_Ad4.
Print Assumptions review_Ad5.
Print Assumptions review_NOT_stable.
Print Assumptions review_not_DO_iff_NOT.
Print Assumptions review_DO_support.
Print Assumptions review_A1_characterized.
Print Assumptions review_Ad1_is_A1.
Print Assumptions review_compat_reaches_all.
Print Assumptions review_compat_every_B_is_an_A.
Print Assumptions review_compat_equal_types.
Print Assumptions review_compat_collapse_onto.
Print Assumptions review_two_subtypes_merge.
Print Assumptions review_sigma_subtype_collapse.
Print Assumptions review_lib_reaches_all.
Print Assumptions review_lib_every_B_is_an_A.
Print Assumptions review_lib_two_subtypes_merge.
Print Assumptions review_lib_sigma_subtype_collapse.
Print Assumptions review_lib_sigma_two_witnesses.
Print Assumptions R_A1.
Print Assumptions R_A3.
Print Assumptions R_A4.
Print Assumptions R_A5.
Print Assumptions review_model_inclusion_proper.
Print Assumptions review_model_no_collapse.
Print Assumptions review_model_A3.
Print Assumptions review_model_A4.
Print Assumptions review_model_A5.
Print Assumptions review_model_A1.
