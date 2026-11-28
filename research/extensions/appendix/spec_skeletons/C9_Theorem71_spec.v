(* C9 STATEMENT CHECKPOINT, 14 November 2026. Not integrated.
   Source: Chatzikyriakidis and Luo, Formal Semantics in Modern Type
   Theories, first edition, ISTE/Wiley 2020, section 7.1, pp. 151-157.
   Printed pp. 153-156 were also inspected as rendered pages.
   NOT: (7.11), p. 155. IS/DO: (7.6)-(7.9), p. 153.
   A1-A5: p. 153. Ad1-Ad5: p. 154. Theorem 7.1: p. 156.

   Source update, same date: the author supplied the undated manuscript
   "Propositional Forms of Judgemental Interpretations", Xue, Luo and
   Chatzikyriakidis. Section 4.2 pp. 17-18 and Appendix B pp. 22-24
   explicitly use classical reasoning, library JMeq elimination and
   JMeq_inj. Its compatibility premise is SOURCE-SUPPLIED, not our new
   axiom. See C9_SOURCE_UPDATE_2026-11-14.md. Declarations below unchanged.

   Reuses C2's unchanged NOT_native and native_heq. That inductive is
   ONE HOST READING, not a formalization of every rule of the source's
   extension with JMeq and coercive subtyping. CN is represented here
   by host Type, with no universe of noun codes or source derivations.
   The source's injective coercion is an explicit c plus injective c.
   Predicate restriction in A3/Ad3 is written out as fun a => p (c a).

   Every *_statement is a proposition DEFINITION, not its proof.
   Printed laws are kept separate from conditional proof targets.
   Coercion/equality compatibility is an explicitly sourced hypothesis,
   not an axiom added to the environment and not claimed of all c.
   No complete proof of any general source law is attempted here.
   Small instances are below. Separating probes are in a separate file.
   Base: Atlas 4cd9ab236ff82f168a2b071eae6f7d2bff25b12b, Rocq 8.20.1. *)

Require Import C2_CN_Dual_spec.

Module C9.

(* Source (7.1)-(7.2), p. 152: reuse C2.predicational_form.
   Source (7.6)-(7.9), p. 153: only notational argument order is explicit. *)
Definition IS_native (B X : Type) (y : B) : Prop :=
  ~ NOT_native X (predicational_form X) B y.
Definition DO_native (A B : Type) (p : A -> Prop) (y : B) : Prop :=
  ~ NOT_native A p B y.

(* Part I. Source law schemas under the displayed host reading.
   Free source variables are explicitly universally bound.
   The quantifier groups in Ad4/Ad5 are bracketed as in A4/A5 and the
   accompanying examples. The typography on p. 154 omits those brackets.
   Nothing below silently adds the equality premises in Part II. *)

Definition A1_statement (A : Type) : Prop :=
  forall (p : A -> Prop) (x : A), ~ NOT_native A p A x <-> p x.

Definition A2_statement (A B : Type) : Prop :=
  forall (p q : A -> Prop),
    (forall x : A, p x -> q x) ->
    forall y : B, NOT_native A q B y -> NOT_native A p B y.

Definition A3_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : B -> Prop) (z : C),
    NOT_native B p C z -> NOT_native A (fun a => p (c a)) C z.

Definition A4_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : C -> Prop),
    (forall y : B, NOT_native C p B y) ->
    forall x : A, NOT_native C p A x.

Definition A5_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : C -> Prop),
    (exists x : A, NOT_native C p A x) ->
    exists y : B, NOT_native C p B y.

Definition Ad1_statement (A : Type) : Prop :=
  forall (p : A -> Prop) (x : A), DO_native A A p x <-> p x.

Definition Ad2_statement (A B : Type) : Prop :=
  forall (p q : A -> Prop),
    (forall x : A, p x -> q x) ->
    forall y : B, DO_native A B p y -> DO_native A B q y.

Definition Ad3_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : B -> Prop) (z : C),
    DO_native A C (fun a => p (c a)) z -> DO_native B C p z.

Definition Ad4_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : C -> Prop),
    (forall y : B, ~ DO_native C B p y) ->
    forall x : A, ~ DO_native C A p x.

Definition Ad5_statement (A B C : Type) (c : A -> B) : Prop :=
  injective c -> forall (p : C -> Prop),
    (exists x : A, ~ DO_native C A p x) ->
    exists y : B, ~ DO_native C B p y.

(* Part II. Explicit premises and comparison-added local refinements.
   The supplied manuscript's JMeq_inj gives compatibility from
   injectivity. Its law1 explicitly uses NNPP and library JMeq_ind.
   Same-type collapse is NOT imported through a JMeq library.
   Classical reasoning is NOT imported through Classical or Description. *)
Definition stable (P : Prop) : Prop := ~ ~ P -> P.
Definition double_negation_elimination : Prop := forall P : Prop, stable P.
Definition same_type_collapse (A : Type) : Prop :=
  forall x y : A, native_heq A x A y -> x = y.
Definition predicate_respects_heq (A : Type) (p : A -> Prop) : Prop :=
  forall x y : A, native_heq A x A y -> p x -> p y.
Definition coercion_respects_heq (A B : Type) (c : A -> B) : Prop :=
  forall a : A, native_heq A a B (c a).

(* This last premise has identity instances. It CANNOT be added for a
   proper unit-to-bool inclusion with this native inductive. Do not use
   the following conditionals to assert adequate proper-subtype models.
   Injectivity stays in the source schema, even where a prospective
   equality-transport proof would not use it. *)

Definition A1_local_from_premises_statement : Prop :=
  forall (A : Type) (p : A -> Prop) (x : A),
    predicate_respects_heq A p -> stable (p x) ->
    (~ NOT_native A p A x <-> p x).
Definition A1_from_premises_statement : Prop :=
  forall A : Type, same_type_collapse A -> double_negation_elimination ->
    A1_statement A.
Definition A2_from_premises_statement : Prop :=
  forall A B : Type, A2_statement A B.
Definition A3_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> A3_statement A B C c.
Definition A4_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> A4_statement A B C c.
Definition A5_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> A5_statement A B C c.

Definition Ad1_from_premises_statement : Prop :=
  forall A : Type, same_type_collapse A -> double_negation_elimination ->
    Ad1_statement A.
Definition Ad2_from_premises_statement : Prop :=
  forall A B : Type, Ad2_statement A B.
Definition Ad3_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> Ad3_statement A B C c.
Definition Ad4_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> Ad4_statement A B C c.
Definition Ad5_from_premises_statement : Prop :=
  forall (A B C : Type) (c : A -> B),
    coercion_respects_heq A B c -> Ad5_statement A B C c.

(* Dependency tests, our statements rather than printed source claims.
   The local converse on unit will be a small probe, not a proof of A1.
   The collapse converse concerns ALL predicates, not a fixed lexicon. *)
Definition A1_unit_requires_DNE_statement : Prop :=
  A1_statement unit -> double_negation_elimination.
Definition A1_requires_collapse_statement : Prop :=
  forall A : Type, A1_statement A -> same_type_collapse A.

(* NOT is a negative proposition. Its stability does not require global
   classical logic. Consequently ~DO can be compared to NOT without
   using A1. DO itself has a double-negated support reading. *)
Definition NOT_stable_statement : Prop :=
  forall (A B : Type) (p : A -> Prop) (b : B),
    stable (NOT_native A p B b).
Definition not_DO_iff_NOT_statement : Prop :=
  forall (A B : Type) (p : A -> Prop) (b : B),
    (~ DO_native A B p b <-> NOT_native A p B b).
Definition DO_support_statement : Prop :=
  forall (A B : Type) (p : A -> Prop) (b : B),
    DO_native A B p b <->
    ~ ~ (exists a : A, native_heq A a B b /\ p a).

(* Part III. Our finite separation, not a source example or source axiom.
   Both carriers are inhabited. The function is genuinely injective.
   These are failure statements for the bare native reading of an
   explicit injection, NOT a refutation of the NOT axioms themselves.
   The extra JMeq_inj axiom's consistency scope needs separate review. *)
Definition unit_into_bool (_ : unit) : bool := true.
Definition strict_inclusion_incompatible_statement : Prop :=
  injective unit_into_bool /\
  ~ coercion_respects_heq unit bool unit_into_bool.
Definition proper_inclusion_separates_statement : Prop :=
  injective unit_into_bool /\
  ~ A3_statement unit bool unit unit_into_bool /\
  ~ A4_statement unit bool unit unit_into_bool /\
  ~ A5_statement unit bool bool unit_into_bool /\
  ~ Ad3_statement unit bool unit unit_into_bool /\
  ~ Ad4_statement unit bool unit unit_into_bool /\
  ~ Ad5_statement unit bool bool unit_into_bool.

(* Small closed instances. No full source-law proof. *)
Example identity_compatibility_instance :
  coercion_respects_heq unit unit (fun x => x).
Proof. intro x. constructor. Qed.
Example unit_collapse_instance : same_type_collapse unit.
Proof. intros [] [] _. reflexivity. Qed.
Example true_stability_instance : stable True.
Proof. intros _. exact I. Qed.
Example proper_injection_instance : injective unit_into_bool.
Proof. intros [] [] _. reflexivity. Qed.
Example positive_DO_instance : DO_native unit unit (fun _ => True) tt.
Proof. intro H. exact (H tt (native_heq_refl unit tt) I). Qed.
Example negative_NOT_instance : NOT_native unit (fun _ => False) unit tt.
Proof. intros x H F. exact F. Qed.
Example IS_unfolds_instance :
  IS_native unit unit tt = ~ NOT_native unit (fun _ => True) unit tt.
Proof. reflexivity. Qed.

End C9.

(* Expanded bodies expose ordinary premises, per amendments A1 and A2. *)
Print NOT_native.
Print native_heq.
Print C9.IS_native.
Print C9.DO_native.
Print C9.A1_statement.
Print C9.A2_statement.
Print C9.A3_statement.
Print C9.A4_statement.
Print C9.A5_statement.
Print C9.Ad1_statement.
Print C9.Ad2_statement.
Print C9.Ad3_statement.
Print C9.Ad4_statement.
Print C9.Ad5_statement.
Print C9.stable.
Print C9.double_negation_elimination.
Print C9.same_type_collapse.
Print C9.predicate_respects_heq.
Print C9.coercion_respects_heq.
Print C9.A1_local_from_premises_statement.
Print C9.A1_from_premises_statement.
Print C9.A2_from_premises_statement.
Print C9.A3_from_premises_statement.
Print C9.A4_from_premises_statement.
Print C9.A5_from_premises_statement.
Print C9.Ad1_from_premises_statement.
Print C9.Ad2_from_premises_statement.
Print C9.Ad3_from_premises_statement.
Print C9.Ad4_from_premises_statement.
Print C9.Ad5_from_premises_statement.
Print C9.A1_unit_requires_DNE_statement.
Print C9.A1_requires_collapse_statement.
Print C9.NOT_stable_statement.
Print C9.not_DO_iff_NOT_statement.
Print C9.DO_support_statement.
Print C9.strict_inclusion_incompatible_statement.
Print C9.proper_inclusion_separates_statement.
Check C9.identity_compatibility_instance.
Check C9.unit_collapse_instance.
Check C9.true_stability_instance.
Check C9.proper_injection_instance.
Check C9.positive_DO_instance.
Check C9.negative_NOT_instance.
Check C9.IS_unfolds_instance.
Print Assumptions C9.identity_compatibility_instance.
Print Assumptions C9.unit_collapse_instance.
Print Assumptions C9.true_stability_instance.
Print Assumptions C9.proper_injection_instance.
Print Assumptions C9.positive_DO_instance.
Print Assumptions C9.negative_NOT_instance.
Print Assumptions C9.IS_unfolds_instance.
