(* C9B STATEMENT CHECKPOINT, 15 November 2026. Not integrated.
   Question: which source laws survive when heterogeneous equality is an
   abstract relation, without native elimination over its type index?

   [CL20] Chatzikyriakidis and Luo 2020, first edition, section 7.1:
   NOT (7.11), p.155; IS/DO (7.6)-(7.9), p.153; A1-A5 p.153,
   Ad1-Ad5 p.154. Source injectivity is retained in the raw schemas.
   [XLC23] DOI 10.1007/s10849-023-09397-y, published appendix App3,
   figure-i: visually read source proof scripts. Author manuscript
   NOT.pdf, section 4 pp.17-18, Appendix C pp.26-27 also read.
   [McB02] Elimination with a Motive, section 3, author copy PDF pp.4-5.
   Its displayed homogeneous dependent eliminator is NOT asserted here.

   OUR interface design, following Claude's C9 review Part 4. It isolates
   principles used in the source proofs. It is not the native JMeq, not
   a transcription of all McBride rules, and not a model of UTT.
   C2 native_heq and NOT_native remain unchanged and separately testable.
   Each *_statement below defines a proposition, not a proof of it.
   Only finite witnesses and basic finite relation properties are proved.
   No classical, proof-irrelevance or description library is imported.
   Base: Atlas 4cd9ab236ff82f168a2b071eae6f7d2bff25b12b, Rocq 8.20.1. *)

Require Import C2_CN_Dual_spec.

Module C9B.

Section Relational.
  Context (U : Type) (El : U -> Type).
  Context (R : forall a : U, El a -> forall b : U, El b -> Prop).

  (* The formula is the source's NOT, with OUR relation parameter. *)
  Definition NOT_R a (p : El a -> Prop) b (y : El b) : Prop :=
    forall x : El a, R a x b y -> ~ p x.
  Definition IS_R b a (y : El b) : Prop :=
    ~ NOT_R a (fun _ => True) b y.
  Definition DO_R a b (p : El a -> Prop) (y : El b) : Prop :=
    ~ NOT_R a p b y.

  Definition refl_R : Prop := forall a (x : El a), R a x a x.
  Definition sym_R : Prop := forall a x b y, R a x b y -> R b y a x.
  Definition trans_R : Prop :=
    forall a x b y c z, R a x b y -> R b y c z -> R a x c z.
  Definition collapse_R a : Prop :=
    forall x y : El a, R a x a y -> x = y.
  Definition compatible_R a b (c : El a -> El b) : Prop :=
    forall x : El a, R a x b (c x).
  Definition respects_R a (p : El a -> Prop) : Prop :=
    forall x y : El a, R a x a y -> p x -> p y.

  (* Raw source law schemas. These do NOT claim arbitrary R satisfies them. *)
  Definition A1_statement a : Prop :=
    forall (p : El a -> Prop) x, ~ NOT_R a p a x <-> p x.
  Definition A2_statement a b : Prop :=
    forall (p q : El a -> Prop), (forall x, p x -> q x) ->
    forall y, NOT_R a q b y -> NOT_R a p b y.
  Definition A3_statement a b d (c : El a -> El b) : Prop :=
    injective c -> forall (p : El b -> Prop) (z : El d),
    NOT_R b p d z -> NOT_R a (fun x => p (c x)) d z.
  Definition A4_statement a b d (c : El a -> El b) : Prop :=
    injective c -> forall (p : El d -> Prop),
    (forall y, NOT_R d p b y) -> forall x, NOT_R d p a x.
  Definition A5_statement a b d (c : El a -> El b) : Prop :=
    injective c -> forall (p : El d -> Prop),
    (exists x, NOT_R d p a x) -> exists y, NOT_R d p b y.
  Definition Ad1_statement a : Prop :=
    forall (p : El a -> Prop) x, DO_R a a p x <-> p x.
  Definition Ad2_statement a b : Prop :=
    forall (p q : El a -> Prop), (forall x, p x -> q x) ->
    forall y, DO_R a b p y -> DO_R a b q y.
  Definition Ad3_statement a b d (c : El a -> El b) : Prop :=
    injective c -> forall (p : El b -> Prop) (z : El d),
    DO_R a d (fun x => p (c x)) z -> DO_R b d p z.
  Definition Ad4_statement a b d (c : El a -> El b) : Prop :=
    injective c -> forall (p : El d -> Prop),
    (forall y, ~ DO_R d b p y) -> forall x, ~ DO_R d a p x.
  Definition Ad5_statement a b d (c : El a -> El b) : Prop :=
    (* Existential consequent: CL20 p.154 and XLC23 appendix App3.
       Published XLC23 Fig.2 instead prints forall. This discrepancy is
       recorded in C9B_sources.md, not silently attributed to that figure. *)
    injective c -> forall (p : El d -> Prop),
    (exists x, ~ DO_R d a p x) -> exists y, ~ DO_R d b p y.

  (* Sufficient proof premises, NOT a claim of minimality. Injectivity
     stays in the raw source schemas. Compatibility plus collapse would
     imply injectivity, but injectivity alone gives no compatibility. *)
  Definition A1_from_premises_statement : Prop :=
    forall a, (forall x : El a, R a x a x) -> collapse_R a ->
    (forall P : Prop, ~ ~ P -> P) -> A1_statement a.
  Definition A2_from_premises_statement : Prop :=
    forall a b, A2_statement a b.
  Definition A3_from_premises_statement : Prop :=
    sym_R -> trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> A3_statement a b d c.
  Definition A4_from_premises_statement : Prop :=
    trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> A4_statement a b d c.
  Definition A5_from_premises_statement : Prop :=
    sym_R -> trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> A5_statement a b d c.
  Definition Ad1_from_premises_statement : Prop :=
    forall a, (forall x : El a, R a x a x) -> collapse_R a ->
    (forall P : Prop, ~ ~ P -> P) -> Ad1_statement a.
  Definition Ad2_from_premises_statement : Prop :=
    forall a b, Ad2_statement a b.
  Definition Ad3_from_premises_statement : Prop :=
    sym_R -> trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> Ad3_statement a b d c.
  Definition Ad4_from_premises_statement : Prop :=
    trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> Ad4_statement a b d c.
  Definition Ad5_from_premises_statement : Prop :=
    sym_R -> trans_R -> forall a b d (c : El a -> El b),
    compatible_R a b c -> Ad5_statement a b d c.

  (* Constructive local replacement for unrestricted A1. *)
  Definition A1_local_statement : Prop :=
    forall a (p : El a -> Prop) x,
    R a x a x -> respects_R a p -> (~ ~ p x -> p x) ->
    (~ NOT_R a p a x <-> p x).

  (* A useful separating target: native type-index elimination would
     provide this reachability principle. It is NOT part of our interface. *)
  Definition type_index_reachability_statement : Prop :=
    forall a b (x : El a) (y : El b),
    R a x b y -> forall z : El b, exists t : El a, R a t b z.

  (* Native correspondence is a separate sufficient condition, not an
     implicit conversion between the two relations. *)
  Definition native_NOT_agreement_statement : Prop :=
    (forall a x b y, R a x b y <-> native_heq (El a) x (El b) y) ->
    forall a (p : El a -> Prop) b y,
    NOT_R a p b y <-> NOT_native (El a) p (El b) y.
End Relational.

(* OUR finite witness, reusing Claude's review design, not a source model.
   Codes identify two noun domains. The common carrier is local to this
   interpretation, not a required ontology for all MTT developments. *)
Inductive noun : Set := Small | Large.
Definition carrier (a : noun) : Set :=
  match a with Small => unit | Large => bool end.
Definition embed (a : noun) : carrier a -> bool :=
  match a with Small => fun _ => true | Large => fun b => b end.
Definition same_object a (x : carrier a) b (y : carrier b) : Prop :=
  embed a x = embed b y.
Definition inclusion : carrier Small -> carrier Large := fun _ => true.

Example finite_refl : refl_R noun carrier same_object.
Proof. intros a x. reflexivity. Qed.
Example finite_sym : sym_R noun carrier same_object.
Proof. intros a x b y H. symmetry. exact H. Qed.
Example finite_trans : trans_R noun carrier same_object.
Proof. intros a x b y c z H K. unfold same_object in *. rewrite H. exact K. Qed.
Example finite_collapse : forall a, collapse_R noun carrier same_object a.
Proof. intros [] x y H; [destruct x, y; reflexivity | exact H]. Qed.
Example finite_compatibility :
  compatible_R noun carrier same_object Small Large inclusion.
Proof. intros []. reflexivity. Qed.
Example finite_proper_inclusion : injective inclusion /\
  ~ (forall y : carrier Large, exists x : carrier Small, inclusion x = y).
Proof.
  split.
  - intros [] [] _. reflexivity.
  - intro H. destruct (H false) as [x E]. discriminate E.
Qed.
Example finite_positive_negative_membership :
  IS_R noun carrier same_object Large Small true /\
  ~ IS_R noun carrier same_object Large Small false.
Proof.
  split.
  - intro N. exact (N tt eq_refl I).
  - intro D. apply D. intros [] E _. discriminate E.
Qed.
Example finite_no_type_index_reachability :
  ~ type_index_reachability_statement noun carrier same_object.
Proof.
  intro H. destruct (H Small Large tt true eq_refl false) as [[] E].
  discriminate E.
Qed.
Example finite_A1_constant_true :
  ~ NOT_R noun carrier same_object Small (fun _ => True) Small tt <-> True.
Proof. split; [intros _; exact I | intros _ N; exact (N tt eq_refl I)]. Qed.
Example finite_A1_constant_false :
  ~ NOT_R noun carrier same_object Large (fun _ => False) Large false <-> False.
Proof. split; [intro D; apply D; intros x E F; exact F | contradiction]. Qed.

End C9B.

Print C9B.NOT_R.
Print C9B.IS_R.
Print C9B.DO_R.
Print C9B.A1_statement.
Print C9B.A2_statement.
Print C9B.A3_statement.
Print C9B.A4_statement.
Print C9B.A5_statement.
Print C9B.Ad1_statement.
Print C9B.Ad2_statement.
Print C9B.Ad3_statement.
Print C9B.Ad4_statement.
Print C9B.Ad5_statement.
Print C9B.A1_from_premises_statement.
Print C9B.A2_from_premises_statement.
Print C9B.A3_from_premises_statement.
Print C9B.A4_from_premises_statement.
Print C9B.A5_from_premises_statement.
Print C9B.Ad1_from_premises_statement.
Print C9B.Ad2_from_premises_statement.
Print C9B.Ad3_from_premises_statement.
Print C9B.Ad4_from_premises_statement.
Print C9B.Ad5_from_premises_statement.
Print C9B.A1_local_statement.
Print C9B.native_NOT_agreement_statement.
Check C9B.finite_refl.
Check C9B.finite_sym.
Check C9B.finite_trans.
Check C9B.finite_collapse.
Check C9B.finite_compatibility.
Check C9B.finite_proper_inclusion.
Check C9B.finite_positive_negative_membership.
Check C9B.finite_no_type_index_reachability.
Check C9B.finite_A1_constant_true.
Check C9B.finite_A1_constant_false.
Print Assumptions C9B.finite_refl.
Print Assumptions C9B.finite_sym.
Print Assumptions C9B.finite_trans.
Print Assumptions C9B.finite_collapse.
Print Assumptions C9B.finite_compatibility.
Print Assumptions C9B.finite_proper_inclusion.
Print Assumptions C9B.finite_positive_negative_membership.
Print Assumptions C9B.finite_no_type_index_reachability.
Print Assumptions C9B.finite_A1_constant_true.
Print Assumptions C9B.finite_A1_constant_false.
