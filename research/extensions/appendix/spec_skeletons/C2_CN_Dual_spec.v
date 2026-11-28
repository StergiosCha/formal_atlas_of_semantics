(* C2 statement checkpoint, 14 November 2026. NOT an integrated development.
   Question: which noun type / image predicate correspondences hold, with
   which equality and witness-extraction assumptions?
   Base: Atlas 4cd9ab236ff82f168a2b071eae6f7d2bff25b12b, Rocq 8.20.1.

   Sources read:
   Babonnaud 2021, CSTFRS pp. 15-24, sections 3.1-3.3 pp. 18-20,
     equations (3)-(4), and section 4 pp. 20-22.
   Chatzikyriakidis and Luo 2020, sections 3.2.1 pp. 51-54,
     3.2.3 pp. 60-65, 5.2 pp. 104-108, 5.3 pp. 108-119,
     7.1 pp. 151-157, especially equation (7.11) p. 155.
   Chatzikyriakidis and Luo 2017, "On the Interpretation of Common
     Nouns: Types Versus Predicates", sections 2-4 pp. 45-57.
   Bekki and Mineshima 2017, section 1.4 pp. 17-19.
   Luo 2012, "Common Nouns as Types", sections 3-4 pp. 176-181.
   Retore 2014, TYPES 2013 proceedings, section 2.2 pp. 209-210.

   All *_statement constants below are propositions, NOT proofs of them.
   Equality is Rocq equality unless a different relation is named.
   Pointwise equivalence is not equality of predicates or of noun types.
   Maps and finite lexicons are comparison infrastructure added here.
   No global logical principles are imported or postulated. *)

Require mtt_ranta.MTT mtt_ranta.MTT_vs_DTS mtt_ranta.DTS.

(* Shared with C1. No counting lemma is proved in C2. *)
Definition proofs_unique {A : Type} (Q : A -> Prop) : Prop :=
  forall x (p q : Q x), p = q.

Definition injective {A B : Type} (f : A -> B) : Prop :=
  forall x y, f x = f y -> x = y.

(* Babonnaud equation (3), reusing the existing Atlas definition. *)
Definition image {A B : Type} (c : A -> B) : B -> Prop :=
  MTT.in_prop A B c.

(* Equation (4), restricted here to a Prop-valued predicate and sig.
   This does not turn a proof of P y into a typing judgement y : A. *)
Definition noun_of_predicate {B : Type} (P : B -> Prop) : Type :=
  MTT.inter_cn B P.

Definition predicate_of_subtype {B : Type} (P : B -> Prop) : B -> Prop :=
  image (fun z : noun_of_predicate P => proj1_sig z).

Definition C2_01_predicate_roundtrip_statement : Prop :=
  forall (B : Type) (P : B -> Prop) y,
    predicate_of_subtype P y <-> P y.

(* Weak image: the witness remains inside a Prop existential. *)
Definition weak_image {A B : Type} (c : A -> B) : Type :=
  {y : B | image c y}.

Definition to_weak_image {A B : Type} (c : A -> B) (a : A) : weak_image c :=
  exist (image c) (c a) (MTT.judgment_to_prop A B c a).

Definition C2_02_forward_injective_statement : Prop :=
  forall (A B : Type) (c : A -> B),
    injective c -> injective (to_weak_image c).

(* This is a sufficient condition, not an independence claim about its
   removal. Proof uniqueness concerns this image predicate only. *)
Definition C2_03_injective_reflection_statement : Prop :=
  forall (A B : Type) (c : A -> B),
    proofs_unique (image c) ->
    (injective (to_weak_image c) <-> injective c).

(* Comparison-added description principle. Its result contains a witness
   in Type. A merely Prop-valued existential is not this interface. *)
Universe c2_level.
Definition UniqueDescription : Type :=
  forall (A : Type@{c2_level}) (P : A -> Prop),
    (exists! a, P a) -> {a : A | P a}.

Definition weak_inverse_laws {A B : Type} (c : A -> B)
    (back : weak_image c -> A) : Prop :=
  (forall a, back (to_weak_image c a) = a) /\
  (forall z, to_weak_image c (back z) = z).

Definition weak_inverse_data {A B : Type} (c : A -> B) : Type :=
  {back : weak_image c -> A | weak_inverse_laws c back}.

Definition C2_04_inverse_with_description_statement : Prop :=
  forall (A B : Type@{c2_level}) (c : A -> B),
    injective c -> proofs_unique (image c) ->
    inhabited (UniqueDescription -> weak_inverse_data c).

(* C2_05 asks for transformations between computational principles.
   The Prop wrapper inhabited only states the proposed existence of such
   a transformation. The input/output types retain their witness data.
   Universes are those printed by Rocq, not an external claim about all
   universes or about an arbitrary topos. *)
Definition all_proofs_unique : Prop :=
  forall (P : Prop) (p q : P), p = q.

Definition WeakImageInverses : Type :=
  forall (A B : Type@{c2_level}) (c : A -> B),
    injective c -> weak_inverse_data c.

Definition C2_05_description_to_inverses_statement : Prop :=
  all_proofs_unique -> inhabited (UniqueDescription -> WeakImageInverses).

Definition C2_05_inverses_to_description_statement : Prop :=
  all_proofs_unique -> inhabited (WeakImageInverses -> UniqueDescription).

(* Strong graph, comparison-added. The original A-witness is data even
   though its equality certificate lives in Prop. Related reassociations
   already occur in DTS.PredicateDTS.context_roundtrip / sorted_roundtrip.
   This is not Babonnaud's weak image and need not be a subobject of B. *)
Definition strong_graph {A B : Type} (c : A -> B) : Type :=
  {y : B & {a : A | c a = y}}.

Definition to_strong_graph {A B : Type} (c : A -> B) (a : A) : strong_graph c :=
  existT (fun y => {a : A | c a = y}) (c a)
    (exist (fun x => c x = c a) a eq_refl).

Definition from_strong_graph {A B : Type} (c : A -> B)
    (z : strong_graph c) : A := proj1_sig (projT2 z).

Definition C2_06_strong_roundtrip_statement : Prop :=
  forall (A B : Type) (c : A -> B),
    (forall a, from_strong_graph c (to_strong_graph c a) = a) /\
    (forall z, to_strong_graph c (from_strong_graph c z) = z).

(* Existing finite book example, CL20 section 5.3.3 pp. 114-116 as its
   linguistic source. It is a separating example for noninjective maps,
   NOT a counterexample to a correspondence restricted to monomorphisms. *)
Definition book_content (b : MTT.Book0) : MTT.Info0 :=
  MTT.info_of MTT.Phy0 MTT.Info0 (MTT.bk0 b).

Definition C2_07_content_projection_statement : Prop :=
  ~ injective book_content /\
  ~ (exists back : MTT.Info0 -> MTT.Book0,
       forall b, back (book_content b) = b).

(* Negation: keep the native heterogeneous equality reading separate.
   This local inductive has the reflexivity/elimination shape of JMeq,
   with NO additional JMeq_eq or coercion-equality principle. *)
Inductive native_heq (A : Type) (a : A) : forall B : Type, B -> Prop :=
| native_heq_refl : native_heq A a A a.

(* CL20 equation (7.11), p. 155. This definition alone does not prove
   the five laws in that source, especially under coercive subtyping. *)
Definition NOT_native (A : Type) (p : A -> Prop) (B : Type) (b : B) : Prop :=
  forall a : A, native_heq A a B b -> ~ p a.

Definition predicational_form (A : Type) (_ : A) : Prop := True.

(* CL17 section 3.2 p. 53 specifies a NOT interface with top type Obj.
   The following image-based implementation is OUR chosen interpretation
   of that interface. It uses ordinary equality in a common carrier,
   not native_heq. Compare Babonnaud section 4.3 p. 22.
   No general equivalence with NOT_native or all CL20 laws is asserted. *)
Definition NOT_image {A E : Type} (c : A -> E)
    (p : A -> Prop) (e : E) : Prop :=
  forall a, c a = e -> ~ p a.

Definition C2_08_image_NOT_statement : Prop :=
  forall (A E : Type) (c : A -> E) e,
    NOT_image c (predicational_form A) e <-> ~ image c e.

(* All following finite lexical choices are ours. Babonnaud section 4.2
   pp. 21-22 supplies the linguistic contrast, not this three-object model.
   Bare plural generics are approximated by finite universal statements.
   Positive bark and the conjunction "but bark" are not encoded. *)
Inductive Entity := dog_e | cat_e | table_e.
Inductive Animate := dog_a | cat_a.
Inductive Table := table_t.

Definition animate_entity (x : Animate) : Entity :=
  match x with dog_a => dog_e | cat_a => cat_e end.
Definition table_entity (_ : Table) : Entity := table_e.
Definition dog (x : Animate) : Prop := x = dog_a.
Definition meow (x : Animate) : Prop := x = cat_a.
Definition meow_total (x : Entity) : Prop := x = cat_e.
Definition cat_entity (_ : unit) : Entity := cat_e.

Definition dogs_NOT_meow : Prop :=
  forall x, dog x -> NOT_image animate_entity meow (animate_entity x).
Definition tables_NOT_meow : Prop :=
  forall x, NOT_image animate_entity meow (table_entity x).
Definition dogs_not_cats : Prop :=
  NOT_image cat_entity (predicational_form unit) dog_e.
Definition tables_not_cats : Prop :=
  NOT_image cat_entity (predicational_form unit) table_e.
Definition dogs_refined_not_meow : Prop := forall x, dog x -> ~ meow x.
Definition dogs_total_not_meow : Prop := ~ meow_total dog_e.
Definition tables_total_not_meow : Prop := ~ meow_total table_e.

Definition C2_08_finite_negation_statement : Prop :=
  dogs_NOT_meow /\ tables_NOT_meow /\
  dogs_not_cats /\ tables_not_cats /\
  dogs_refined_not_meow /\ dogs_total_not_meow /\ tables_total_not_meow.

(* Small closed instances only. General proof attempts are in the probe. *)
Example C2_instance_predicate :
  predicate_of_subtype (fun b : bool => b = true) true.
Proof. exists (exist (fun b : bool => b = true) true eq_refl). reflexivity. Qed.

Example C2_instance_empty_predicate :
  ~ predicate_of_subtype (fun _ : unit => False) tt.
Proof. intros [[x H] E]. exact H. Qed.

Example C2_instance_content_collision :
  book_content true = book_content false /\ true <> false.
Proof. split. reflexivity. discriminate. Qed.

Example C2_instance_strong_retains_book :
  from_strong_graph book_content (to_strong_graph book_content true) = true /\
  from_strong_graph book_content (to_strong_graph book_content false) = false.
Proof. split. reflexivity. reflexivity. Qed.

(* Existing quantifier and negative-predication results are reused, not
   reformulated as new C2 theorems. Their premises are visible in the log. *)
Check MTT_vs_DTS.existential_image.
Print Assumptions MTT_vs_DTS.existential_image.
Check MTT_vs_DTS.universal_image.
Print Assumptions MTT_vs_DTS.universal_image.
Check MTT_vs_DTS.negative_predication.
Print Assumptions MTT_vs_DTS.negative_predication.
Check DTS.PredicateDTS.context_roundtrip.
Print Assumptions DTS.PredicateDTS.context_roundtrip.
Check DTS.PredicateDTS.sorted_roundtrip.
Print Assumptions DTS.PredicateDTS.sorted_roundtrip.
Check MTT.two_books_phy.
Print Assumptions MTT.two_books_phy.
Check MTT.not_two_books_info.
Print Assumptions MTT.not_two_books_info.

Check C2_01_predicate_roundtrip_statement.
Check C2_02_forward_injective_statement.
Check C2_03_injective_reflection_statement.
Check C2_04_inverse_with_description_statement.
Check C2_05_description_to_inverses_statement.
Check C2_05_inverses_to_description_statement.
Check C2_06_strong_roundtrip_statement.
Check C2_07_content_projection_statement.
Check C2_08_image_NOT_statement.
Check C2_08_finite_negation_statement.
Print C2_01_predicate_roundtrip_statement.
Print C2_02_forward_injective_statement.
Print C2_03_injective_reflection_statement.
Print C2_04_inverse_with_description_statement.
Print C2_05_description_to_inverses_statement.
Print C2_05_inverses_to_description_statement.
Print C2_06_strong_roundtrip_statement.
Print C2_07_content_projection_statement.
Print C2_08_image_NOT_statement.
Print C2_08_finite_negation_statement.
Set Printing Universes.
Print UniqueDescription.
Print WeakImageInverses.
Unset Printing Universes.
Check C2_instance_predicate.
Print Assumptions C2_instance_predicate.
Check C2_instance_empty_predicate.
Print Assumptions C2_instance_empty_predicate.
Check C2_instance_content_collision.
Print Assumptions C2_instance_content_collision.
Check C2_instance_strong_retains_book.
Print Assumptions C2_instance_strong_retains_book.
