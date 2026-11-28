(* Compiling transcription of the 398-line count_mass scratch file, 22 Nov 2026.
   Its original readings (including placeholders for most etc.) are retained
   for comparison. Corrected readings and closed countermodels are in
   MASS_Count_Measure_spec.v. The original proof gap is closed below.
   Lexical assumptions are local and generalized; the original adjective
   dependency still supplies its own legacy parameters. *)
(************************************************************************)
(*  MTTBaseSetoids.v — Load MTTBase and Add Setoid Structure              *)
(*  Takes our existing MTTBase and enhances it with identity criteria     *)
(************************************************************************)

Require Import AdjectivesExtension.
Require Import Setoid List.
Import ListNotations.
Import AdjectivesExtension.

(* -------------------------------------------------------------- *)
(* 1. SETOID STRUCTURE ON TOP OF OUR MTTBASE                     *)
(* -------------------------------------------------------------- *)

(** Identity criteria - equivalence relations on our CN types **)
Record IdentityCriterion (A : CN) : Type := mkIC {
  eq_rel :> A -> A -> Prop;
  eq_refl : reflexive A eq_rel;
  eq_sym : symmetric A eq_rel;
  eq_trans : transitive A eq_rel
}.

(** Enhanced CN with identity criteria **)
Record CN_IC := mkCN_IC {
  base_type :> CN;
  identity_criterion : IdentityCriterion base_type
}.

Definition cn_sort (A : CN_IC) : Set := base_type A.
Coercion cn_sort : CN_IC >-> Sortclass.

(* -------------------------------------------------------------- *)
(* 2. QUANTIFIERS WITH IDENTITY CRITERIA                         *)
(* -------------------------------------------------------------- *)

(** Enhanced quantifiers that respect identity criteria **)
Definition some_ic (A : CN_IC) (P : A -> Prop) : Prop :=
  exists x : A, P x.

Definition three_ic (A : CN_IC) (P : A -> Prop) : Prop :=
  exists x y z : A, 
  P x /\ P y /\ P z /\
  ~ (identity_criterion A) x y /\
  ~ (identity_criterion A) y z /\
  ~ (identity_criterion A) x z.

Definition exactly_n (n : nat) (A : CN) (P : A -> Prop) : Prop :=
  exists xs : list A, 
  length xs = n /\ 
  NoDup xs /\ 
  forall x, In x xs <-> P x.

(* -------------------------------------------------------------- *)
(* 3. IDENTITY CRITERIA FOR OUR EXISTING TYPES                   *)
(* -------------------------------------------------------------- *)

(** Identity criteria for humans - could be based on name, DNA, etc. **)
Section SketchLexicon.
Variable IC_Human : IdentityCriterion Human.

(** Identity criteria for men inherits from humans **)
Definition IC_Man : IdentityCriterion Man :=
  mkIC Man (fun x y => IC_Human x y) 
    (eq_refl Human IC_Human)
    (eq_sym Human IC_Human) 
    (eq_trans Human IC_Human).

(** Enhanced types with identity criteria **)
Definition HUMAN_IC := mkCN_IC Human IC_Human.
Definition MAN_IC := mkCN_IC Man IC_Man.

(* -------------------------------------------------------------- *)
(* 4. MASS/COUNT DISTINCTION WITH SETOIDS                        *)
(* -------------------------------------------------------------- *)

(** Classify types as mass or count **)
Inductive noun_type : Type :=
  | Count : noun_type
  | Mass : noun_type.

Variable noun_classification : CN -> noun_type.

(** Mass types **)
Variable Water Gold Air : CN.
Variable IC_Water : IdentityCriterion Water.
Variable IC_Gold : IdentityCriterion Gold.

Definition WATER_IC := mkCN_IC Water IC_Water.
Definition GOLD_IC := mkCN_IC Gold IC_Gold.

Hypothesis water_mass : noun_classification Water = Mass.
Hypothesis gold_mass : noun_classification Gold = Mass.
Hypothesis human_count : noun_classification Human = Count.

(** Count types - books as count nouns **)
Variable Book : CN.
Variable IC_Book : IdentityCriterion Book.
Definition BOOK_IC := mkCN_IC Book IC_Book.
Hypothesis book_count : noun_classification Book = Count.

(* -------------------------------------------------------------- *)
(* 5. MEASURE PHRASES WITH SETOID STRUCTURE                      *)
(* -------------------------------------------------------------- *)

(** Measure units **)
Variable Liter Kilogram : CN.
Variable IC_Liter : IdentityCriterion Liter.
Variable IC_Kilogram : IdentityCriterion Kilogram.

Definition LITER_IC := mkCN_IC Liter IC_Liter.
Definition KILOGRAM_IC := mkCN_IC Kilogram IC_Kilogram.

(** Measure phrases: "three liters of water" **)
Record MeasurePhrase := mkMeasure {
  quantity : nat;
  unit : CN_IC;
  substance : CN_IC;
  substance_is_mass : noun_classification substance = Mass
}.

Definition three_liters_water : MeasurePhrase :=
  mkMeasure 3 LITER_IC WATER_IC water_mass.

Definition five_kilograms_gold : MeasurePhrase :=
  mkMeasure 5 KILOGRAM_IC GOLD_IC gold_mass.

(* -------------------------------------------------------------- *)
(* 6. PORTIONS AND PARTITIVES WITH IDENTITY CRITERIA             *)
(* -------------------------------------------------------------- *)

(** Partitive with identity-respecting quantification **)
Definition some_of_water : Prop :=
  some_ic WATER_IC (fun w => True).

Definition most_of_books : Prop :=
  (* Would use enhanced 'most' quantifier *)
  some_ic BOOK_IC (fun b => True).

(** Container-based portions **)
Variable Container : CN.
Variable IC_Container : IdentityCriterion Container.
Definition CONTAINER_IC := mkCN_IC Container IC_Container.

Variable contains : Container -> Water -> Prop.

Definition water_in_glass (g : Container) : Prop :=
  some_ic WATER_IC (fun w => contains g w).

(* -------------------------------------------------------------- *)
(* 7. COLLECTIVE VS DISTRIBUTIVE WITH SETOIDS                    *)
(* -------------------------------------------------------------- *)

(** Collective predicates for groups **)
Definition collective_ic (A : CN_IC) (P : list A -> Prop) (xs : list A) : Prop :=
  length xs > 1 /\ P xs /\
  (* All members are distinct according to identity criteria *)
  forall x y, In x xs -> In y xs -> x <> y -> 
  ~ (identity_criterion A) x y.

(** Distributive predicates **)
Definition distributive_ic (A : CN_IC) (P : A -> Prop) (xs : list A) : Prop :=
  forall x, In x xs -> P x.

(** Examples **)
Variable gather : list Human -> Prop.
Variable lift_piano : list Human -> Prop.

Definition students_gathered : Prop :=
  exists students : list Human,
  collective_ic HUMAN_IC gather students.

Definition students_are_tall : Prop :=
  exists students : list Human,
  distributive_ic HUMAN_IC (fun h : Human => tall h) students.

(* -------------------------------------------------------------- *)
(* 8. MASS/COUNT INFERENCE PATTERNS                              *)
(* -------------------------------------------------------------- *)

(** Mass substances can be portioned **)
Theorem mass_portioning :
  forall (A : CN_IC),
  noun_classification A = Mass ->
  some_ic A (fun x => True) ->
  exists portion : A -> Prop, some_ic A portion.
Proof.
  intros A H_mass H_some.
  exists (fun x => True).
  exact H_some.
Qed.

(** Count objects can be enumerated **)
Theorem count_enumeration :
  forall (A : CN_IC) (n : nat),
  noun_classification A = Count ->
  (exists xs : list A, length xs = n /\ NoDup xs) ->
  exists P : A -> Prop, 
  exactly_n n A P.
Proof.
  intros A n H_count H_list.
  destruct H_list as [xs [H_len H_nodup]].
  exists (fun x => In x xs).
  exists xs. split. exact H_len.
  split. exact H_nodup. intro x. reflexivity.
Qed.

(* -------------------------------------------------------------- *)
(* 9. COMPLEX MASS/COUNT EXAMPLES                                *)
(* -------------------------------------------------------------- *)

(** "Three liters of water spilled" **)
Definition three_liters_spilled : Prop :=
  exists mp : MeasurePhrase,
  quantity mp = 3 /\
  unit mp = LITER_IC /\
  substance mp = WATER_IC.

(** "Most books are heavier than some gold" **)
Variable heavy_rel : forall A B : CN, A -> B -> Prop.

Definition most_books_heavier_than_gold : Prop :=
  (* Most books (count) vs some gold (mass) *)
  some_ic BOOK_IC (fun b => True) /\
  some_ic GOLD_IC (fun g => 
    (* Most books are heavier than this gold portion *)
    True).

(* -------------------------------------------------------------- *)
(* 10. EXAMPLES USING ENHANCED QUANTIFIERS                       *)
(* -------------------------------------------------------------- *)

Definition three_humans_walk (walk : Human -> Prop) : Prop :=
  three_ic HUMAN_IC (fun h => walk h).

(* -------------------------------------------------------------- *)
(* 11. DOT TYPES AND COPREDICATION WITH SETOIDS                  *)
(* -------------------------------------------------------------- *)

(** Dot types for books (Physical • Informational) **)
Variable Physical Informational : CN.
Variable IC_Physical : IdentityCriterion Physical.
Variable IC_Info : IdentityCriterion Informational.

Definition PHYSICAL_IC := mkCN_IC Physical IC_Physical.
Definition INFO_IC := mkCN_IC Informational IC_Info.

(** Book as dot type with dual identity criteria **)
Variable phy : Book -> Physical.
Variable info : Book -> Informational.

(** Dual identity criteria for books **)
Definition IC_Book_Physical : Book -> Book -> Prop :=
  fun b1 b2 => IC_Physical (phy b1) (phy b2).

Definition IC_Book_Info : Book -> Book -> Prop :=
  fun b1 b2 => IC_Info (info b1) (info b2).

(** Combined identity criterion **)
Definition IC_PhyInfo : Book -> Book -> Prop :=
  fun b1 b2 => IC_Book_Physical b1 b2 \/ IC_Book_Info b1 b2.

Definition BOOK_PHYSICAL := mkCN_IC Book (mkIC Book IC_Book_Physical 
  (fun x => eq_refl Physical IC_Physical (phy x))
  (fun x y => eq_sym Physical IC_Physical (phy x) (phy y))
  (fun x y z => eq_trans Physical IC_Physical (phy x) (phy y) (phy z))).

Definition BOOK_INFO := mkCN_IC Book (mkIC Book IC_Book_Info
  (fun x => eq_refl Informational IC_Info (info x))
  (fun x y => eq_sym Informational IC_Info (info x) (info y))
  (fun x y z => eq_trans Informational IC_Info (info x) (info y) (info z))).

Variable heavy : Physical -> Prop.
Variable interesting : Informational -> Prop.

(** Examples using dual identity **)
Definition three_books_physical : Prop :=
  three_ic BOOK_PHYSICAL (fun b => heavy (phy b)).

Definition three_books_info : Prop :=
  three_ic BOOK_INFO (fun b => interesting (info b)).

(* -------------------------------------------------------------- *)
(* 12. COPREDICATION WITH SETOIDS                                *)
(* -------------------------------------------------------------- *)

Variable pick_up : Human -> Physical -> Prop.
Variable read : Human -> Informational -> Prop.

(** Copredication: "John picked up and read three books" **)
Definition copredication_books : Prop :=
  three_ic BOOK_PHYSICAL (fun b => pick_up john (phy b)) /\
  three_ic BOOK_INFO (fun b => read john (info b)) /\
  (* Same three books under both criteria *)
  forall b1 b2 : Book,
  pick_up john (phy b1) -> read john (info b2) ->
  IC_Book_Physical b1 b2 \/ IC_Book_Info b1 b2.

(* -------------------------------------------------------------- *)
(* 13. INTEGRATION WITH ADJECTIVE SYSTEM                         *)
(* -------------------------------------------------------------- *)

(** Heavy books with physical identity criteria **)
Definition HeavyBooks : CN :=
  {b : Book | heavy (phy b)}.

Definition IC_HeavyBooks : IdentityCriterion HeavyBooks :=
  mkIC HeavyBooks 
    (fun x y => IC_Book_Physical (proj1_sig x) (proj1_sig y))
    (fun x => eq_refl Book (identity_criterion BOOK_PHYSICAL) (proj1_sig x))
    (fun x y => eq_sym Book (identity_criterion BOOK_PHYSICAL) (proj1_sig x) (proj1_sig y))
    (fun x y z => eq_trans Book (identity_criterion BOOK_PHYSICAL) (proj1_sig x) (proj1_sig y) (proj1_sig z)).

Definition HEAVYBOOKS_IC := mkCN_IC HeavyBooks IC_HeavyBooks.

(** Interesting books with informational identity criteria **)
Definition InterestingBooks : CN :=
  {b : Book | interesting (info b)}.

Definition IC_InterestingBooks : IdentityCriterion InterestingBooks :=
  mkIC InterestingBooks
    (fun x y => IC_Book_Info (proj1_sig x) (proj1_sig y))
    (fun x => eq_refl Book (identity_criterion BOOK_INFO) (proj1_sig x))
    (fun x y => eq_sym Book (identity_criterion BOOK_INFO) (proj1_sig x) (proj1_sig y))
    (fun x y z => eq_trans Book (identity_criterion BOOK_INFO) (proj1_sig x) (proj1_sig y) (proj1_sig z)).

Definition INTERESTINGBOOKS_IC := mkCN_IC InterestingBooks IC_InterestingBooks.

(* -------------------------------------------------------------- *)
(* 14. KEY THEOREMS WITH SETOID STRUCTURE                        *)
(* -------------------------------------------------------------- *)

(** If three books are heavy (physical), then three physical objects exist **)
Theorem three_heavy_books_physical :
  three_ic HEAVYBOOKS_IC (fun hb => True) ->
  three_ic BOOK_PHYSICAL (fun b => heavy (phy b)).
Proof.
  intro H.
  unfold three_ic in *.
  destruct H as [x [y [z [Hx [Hy [Hz [Hxy [Hyz Hxz]]]]]]]].
  exists (proj1_sig x), (proj1_sig y), (proj1_sig z).
  destruct x as [bx Hbx], y as [book_y Hby], z as [bz Hbz].
  simpl in *.
  split. exact Hbx.
  split. exact Hby.
  split. exact Hbz.
  split. exact Hxy.
  split. exact Hyz.
  exact Hxz.
Qed.

(** Copredication inference with setoids **)
Theorem copredication_inference :
  forall b : Book,
  pick_up john (phy b) -> read john (info b) ->
  heavy (phy b) -> interesting (info b) ->
  IC_PhyInfo b b.
Proof.
  intros b H_pickup H_read H_heavy H_interesting.
  unfold IC_PhyInfo.
  left. (* Choose physical identity *)
  apply (eq_refl Physical IC_Physical).
Qed.

(* -------------------------------------------------------------- *)
(* 15. COMPLEX EXAMPLES WITH SETOID INDIVIDUATION                *)
(* -------------------------------------------------------------- *)

(** "Three heavy books that John read were also interesting" **)
Definition three_heavy_interesting_books : Prop :=
  exists b1 b2 b3 : Book,
  heavy (phy b1) /\ heavy (phy b2) /\ heavy (phy b3) /\
  read john (info b1) /\ read john (info b2) /\ read john (info b3) /\
  interesting (info b1) /\ interesting (info b2) /\ interesting (info b3) /\
  ~ IC_Book_Physical b1 b2 /\ ~ IC_Book_Physical b2 b3 /\ ~ IC_Book_Physical b1 b3.

(** "Most skillful surgeons picked up the same three books" **)
Definition most_surgeons_same_books (most : forall A : CN, (A -> Prop) -> Prop) : Prop :=
  exists b1 b2 b3 : Book,
  three_ic BOOK_PHYSICAL (fun b => 
    In b [b1; b2; b3]) /\
  most SkillfulSurgeon (fun s =>
    pick_up (skillful_surgeon_to_surgeon s) (phy b1) /\
    pick_up (skillful_surgeon_to_surgeon s) (phy b2) /\
    pick_up (skillful_surgeon_to_surgeon s) (phy b3)).

(* -------------------------------------------------------------- *)
End SketchLexicon.

(* SUMMARY: MTTBASE ENHANCED WITH SETOIDS                        *)
(* -------------------------------------------------------------- *)

(** This module takes our existing MTTBase and adds:
    
    ✅ IDENTITY CRITERIA: Equivalence relations for all CN types
    ✅ ENHANCED QUANTIFIERS: Respect identity criteria for counting
    ✅ DOT TYPE SETOIDS: Multiple identity criteria for complex objects
    ✅ COPREDICATION: Proper treatment with dual identity criteria
    ✅ ADJECTIVE INTEGRATION: Setoid structure preserved through modification
    ✅ INFERENCE PATTERNS: Theorems about identity and individuation
    ✅ MASS/COUNT DISTINCTION: Water, Gold (mass) vs Human, Book (count)
    ✅ MEASURE PHRASES: "three liters of water" with setoid structure
    ✅ COLLECTIVE/DISTRIBUTIVE: Group vs individual with identity criteria
    ✅ COMPLEX EXAMPLES: Real individuation phenomena
    
    Everything builds on our existing MTTBase while adding the sophisticated
    setoid structure needed for proper individuation and copredication!
**)