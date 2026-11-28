(* ========================================================================== *)
(*  C1_Donkey_Sums_spec.v                                                     *)
(*  STATEMENT SKELETON for target C1 (statement checkpoint, 14 November 2026) *)
(*  NOT part of the repository.  NOT yet reviewed.                            *)
(* ========================================================================== *)
(*
   STATUS (amendment A1 of COMMON_GUIDELINES.md applies)
     Revision 3 (14 November 2026) answers the cross-review by Astra:
     the cardinality counterexample is renamed and re-scoped, the models of
     Part 7 live on carriers with complete lists, and two claims about what
     cannot be done are narrowed.
     Every candidate is a [Definition ..._statement : Prop], except two
     that are in Type because their content is the functions themselves.
     That exception awaits the author's approval.
     Such a definition shows only that the statement TYPE-CHECKS
     against the compiled modules mtt_ranta.Ranta and mtt_ranta.Ranta_GQ:
     it is STATED, UNPROVED.  The only proofs in this file are the closed
     [Example]s of Part 7 (finite computation) and one definitional check.
     Proof attempts are in C1_Donkey_Sums_spec_probe.v.
     The file contains no Axiom, Parameter, Admitted or admit.  Principles
     such as uniqueness of proofs are explicit premises of each statement.

   QUESTION
     Sundholm 1989 analyses "most men who own a donkey beat it" over the
     Sigma type of owner-proof pairs.  He names two ways in which its
     cardinal differs from that of the subset type, sketches an alternative
     that counts by first components, and rejects it, choosing to count
     pairs.  Luo 2021 calls that count inadequate, traces it to Sigma
     playing two roles, and repairs the analysis with a weak existential
     inside the collection and a second Sigma in the scope.  Which of these claims are
     provable in Rocq, under which displayed premises, and on which small
     models do the readings come apart?

   SOURCES (paraphrased; locators in appendix/dossiers/C1_donkey_sums.md)
     [L21] Luo, Z. (2021). On Type-Theoretical Semantics of Donkey Anaphora.
       LACL 2021 version, 14 pp.  Sections 2-4, formulas (4)-(7), (9)-(13),
       (16), (18), (22)-(25); Appendix B (finite types), Appendix D (Most).
     [S89] Sundholm, G. (1989). Constructive Generalized Quantifiers.
       Synthese 79(1).  (10)-(14) p. 5; (23) pp. 7-8; (24)-(25) p. 8; (26)
       and the two ways the count can differ, p. 9; A-injections (27) and
       the preference for counting pairs, p. 10.  Formalized so far in
       mtt_ranta.Ranta_GQ.  Pages 10-11 were read from the complete copy
       the author supplied on 14 November 2026; the corpus copy lacks them.
     [R94] Ranta, A. (1994). Type-Theoretical Grammar, as formalized in
       mtt_ranta.Ranta (donkey_ctx, he, it, donkey_sentence, donkey_curry).

   WHAT IS OURS, NOT THE SOURCES'
     - [listing] and [card] render [L21] Appendix B (a bijection with
       Fin(n)) as a duplicate-free complete list; [most_p] renders
       Appendix D with a witness list, as Ranta_GQ.most_wit does for
       [S89] (23).  [most_fin] is the literal Appendix D form.
     - The weak collection is stated for an ARBITRARY proposition [Q] with
       [weak_owner_spec], not only for the literal existential [owner].
       Reason: a complete list of {x | exists y, own x y} needs the proofs
       of that existential to be unique, and Rocq supplies no general
       proof of this.  It IS provable when ownership is functional with
       unique proofs ([functional_owner_proofs_unique_statement]), and
       in particular models.  When someone owns two donkeys Rocq leaves
       it open.  The boolean predicate of Part 7 has unique proofs with
       no axiom.
     - [weak_sum_no_projection_statement] is a formal shadow of the remark
       in [L21] section 4 about small Sigma-propositions.  It is not a
       statement of the paper.
     - The truncation interface of Part 5 is restricted to the one family
       of types the donkey sentence needs.  [L21] (23) truncates any type.
     - In Part 8, [A_injection] is [S89] (27) as printed.  [respects_first]
       and statements S2 to S4 are ours: the paper says only that notions
       such as A-finite can then be defined, and does not define them.
*)

Require Import List Arith Lia Bool.
Import ListNotations.
Require Coq.Vectors.Fin.
Require mtt_ranta.Ranta mtt_ranta.Ranta_GQ.

(* ========================================================================== *)
(*  Part 0 - Vocabulary                                                       *)
(* ========================================================================== *)

(* Shared with target C2 under this exact name and body. *)
Definition proofs_unique {A : Type} (Q : A -> Prop) : Prop :=
  forall x (p q : Q x), p = q.

(* [L21] Appendix B, as a list: every object of A occurs exactly once. *)
Definition listing {A : Type} (l : list A) : Prop :=
  NoDup l /\ forall a : A, In a l.

(* |A| = n. *)
Definition card (A : Type) (n : nat) : Prop :=
  exists l : list A, listing l /\ length l = n.

(* Fidelity of [card] to the Fin(n) bijection of Appendix B.  The second
   half takes decidable equality as a premise: computing the position of an
   object in a list needs it. *)
Definition card_iff_fin_statement : Prop :=
  forall (A : Type) (n : nat),
    ((exists (f : Fin.t n -> A) (g : A -> Fin.t n),
        (forall i, g (f i) = i) /\ (forall a, f (g a) = a)) -> card A n) /\
    ((forall a b : A, {a = b} + {a <> b}) -> card A n ->
      exists (f : Fin.t n -> A) (g : A -> Fin.t n),
        (forall i, g (f i) = i) /\ (forall a, f (g a) = a)).

(* ========================================================================== *)
(*  Part 1 - "Most" as a proposition ([L21] Appendix D)                       *)
(* ========================================================================== *)

(* The literal form: some k at least [n/2]+1 and an injection Fin(k) -> A
   all of whose values satisfy P.  Every quantifier is the weak one. *)
Definition most_fin (A : Type) (nA : nat) (P : A -> Prop) : Prop :=
  exists k : nat, k >= Nat.div nA 2 + 1 /\
  exists f : Fin.t k -> A,
    (forall i j : Fin.t k, f i = f j -> i = j) /\ forall i : Fin.t k, P (f i).

(* The list form used below. *)
Definition most_p {A : Type} (dom : list A) (P : A -> Prop) : Prop :=
  exists w : list A,
    NoDup w /\ incl w dom /\ 2 * length w > length dom /\
    forall x, In x w -> P x.

Definition most_fin_iff_most_p_statement : Prop :=
  forall (A : Type) (dom : list A) (P : A -> Prop),
    listing dom -> (most_fin A (length dom) P <-> most_p dom P).

(* [most_p] is Sundholm's proof object with its Sigma replaced by the weak
   existential: [L21] section 3.2 describes Most this way. *)
Definition most_p_squashes_sundholm_statement : Prop :=
  forall (A : Type) (dom : list A) (P : A -> Prop),
    most_p dom P <-> inhabited (Ranta_GQ.most_wit A dom P).

(* On a decidable predicate it is the counting quantifier of Ranta_GQ. *)
Definition most_p_counting_statement : Prop :=
  forall (A : Type) (dom : list A) (p : A -> bool),
    NoDup dom ->
    (most_p dom (fun x => p x = true) <-> Ranta_GQ.most_c A dom p).

(* ========================================================================== *)
(*  Part 2 - Cardinality of a subset type ([L21] (10); [S89] p. 9, first way) *)
(* ========================================================================== *)

(* [L21] (10): |Sigma x:A. Q(x)| <= |A| when Q has at most one proof. *)
Definition card_subset_le_statement : Prop :=
  forall (A : Type) (Q : A -> Prop), proofs_unique Q ->
  forall (lA : list A) (lS : list {x : A | Q x}),
    listing lA -> listing lS -> length lS <= length lA.

(* For a TYPE-valued family the bound fails: over one object, a family
   with two objects gives a Sigma type of size two.  [S89] p. 9 names
   several proof objects as the first way the count can differ; [L21]
   section 2 as the reason |F_Sigma| >= 29 is an inequality.
   Scope (revision 3): this does NOT show that the premise of the
   Prop-valued statement above is necessary.  Rocq does not exhibit two
   distinguishable proofs of a proposition, so whether that statement
   holds without its premise is left open here.  Proved in the probe. *)
Definition type_valued_fibres_can_increase_cardinality_statement : Prop :=
  exists (A : Type) (Q : A -> Type) (lA : list A) (lS : list {x : A & Q x}),
    listing lA /\ listing lS /\ length lS > length lA.

(* ========================================================================== *)
(*  Part 3 - The donkey sentence with strong and weak sums                    *)
(* ========================================================================== *)

(* [L21] (5), [S89] (24): owner-donkey-proof triples.  This is Ranta's
   context, already in the atlas. *)
Definition FSig (F D : Type) (own : F -> D -> Prop) : Type :=
  Ranta.donkey_ctx F D own.

(* [L21] (13): the weak existential. *)
Definition owner {F D : Type} (own : F -> D -> Prop) (x : F) : Prop :=
  exists y : D, own x y.

(* The weak collection over any proposition Q; see WHAT IS OURS. *)
Definition FW {F : Type} (Q : F -> Prop) : Type := {x : F | Q x}.
Definition FEx {F D : Type} (own : F -> D -> Prop) : Type := FW (owner own).
Definition weak_owner_spec {F D : Type} (own : F -> D -> Prop) (Q : F -> Prop)
  : Prop := forall x, Q x <-> owner own x.

(* The donkeys of x: the second Sigma of [L21] (12). *)
Definition owned {F D : Type} (own : F -> D -> Prop) (x : F) : Type :=
  {y : D | own x y}.

Definition pair_scope {F D : Type} (own beat : F -> D -> Prop)
  (z : FSig F D own) : Prop :=
  beat (Ranta.he F D own z) (Ranta.it F D own z).

Definition strong_scope {F D : Type} (own beat : F -> D -> Prop)
  (Q : F -> Prop) (z : FW Q) : Prop :=
  forall y' : owned own (proj1_sig z), beat (proj1_sig z) (proj1_sig y').

Definition weak_scope {F D : Type} (own beat : F -> D -> Prop)
  (Q : F -> Prop) (z : FW Q) : Prop :=
  exists y' : owned own (proj1_sig z), beat (proj1_sig z) (proj1_sig y').

(* [L21] (7) and [S89] (26): Most over the pairs. *)
Definition most_pair {F D : Type} (own beat : F -> D -> Prop)
  (lS : list (FSig F D own)) : Prop := most_p lS (pair_scope own beat).
(* [L21] (12): the strong reading. *)
Definition most_strong {F D : Type} (own beat : F -> D -> Prop)
  (Q : F -> Prop) (lW : list (FW Q)) : Prop :=
  most_p lW (strong_scope own beat Q).
(* [L21] (16): the weak reading. *)
Definition most_weak {F D : Type} (own beat : F -> D -> Prop)
  (Q : F -> Prop) (lW : list (FW Q)) : Prop :=
  most_p lW (weak_scope own beat Q).

(* Definitional check: the universal sentence over the pairs, [L21] (4),
   IS Ranta's donkey sentence. *)
Example pair_every_is_ranta :
  forall (F D : Type) (own beat : F -> D -> Prop),
    @eq Type (forall z : FSig F D own, pair_scope own beat z)
             (Ranta.donkey_sentence F D own beat).
Proof. intros; reflexivity. Qed.

(* D1.  For "every" the double role of Sigma is harmless: the pair
   reading, the strong reading and the doubly universal sentence agree.
   Compare Ranta.donkey_curry and [S89] p. 8 on (24) and (25). *)
Definition every_readings_agree_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (Q : F -> Prop),
    weak_owner_spec own Q ->
    ((forall z : FSig F D own, pair_scope own beat z) <->
     (forall z : FW Q, strong_scope own beat Q z)) /\
    ((forall z : FW Q, strong_scope own beat Q z) <->
     (forall x y, own x y -> beat x y)).

(* D2.  The strong reading entails the weak one. *)
Definition strong_implies_weak_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (Q : F -> Prop),
    weak_owner_spec own Q ->
    forall lW : list (FW Q),
      most_strong own beat Q lW -> most_weak own beat Q lW.

Definition own_proofs_unique {F D : Type} (own : F -> D -> Prop) : Prop :=
  forall x y (p q : own x y), p = q.
Definition functional_own {F D : Type} (own : F -> D -> Prop) : Prop :=
  forall x y1 y2, own x y1 -> own x y2 -> y1 = y2.
Definition reflects {F D : Type} (R : F -> D -> Prop) (rb : F -> D -> bool)
  : Prop := forall x y, rb x y = true <-> R x y.

(* D0 (revision 3).  When nobody owns two donkeys and ownership has unique
   proofs, the literal existential has unique proofs too.  So the premise
   [proofs_unique Q] is an extra assumption only where the two counts can
   differ. *)
Definition functional_owner_proofs_unique_statement : Prop :=
  forall (F D : Type) (own : F -> D -> Prop),
    functional_own own -> own_proofs_unique own ->
    proofs_unique (owner own).

(* D3.  The weak collection counts owners ([L21] section 3.2). *)
Definition weak_collection_counts_owners_statement : Prop :=
  forall (F D : Type) (own : F -> D -> Prop) (Q : F -> Prop),
    weak_owner_spec own Q -> proofs_unique Q ->
    forall (lF : list F) (lW : list (FW Q)) (ownerb : F -> bool),
      listing lF -> listing lW ->
      (forall x, ownerb x = true <-> owner own x) ->
      length lW = length (filter ownerb lF).

(* D4.  The strong collection counts owner-donkey pairs ([S89] p. 9,
   second way; [L21] section 2), once proofs of ownership are unique. *)
Definition strong_collection_counts_pairs_statement : Prop :=
  forall (F D : Type) (own : F -> D -> Prop) (ownb : F -> D -> bool),
    reflects own ownb -> own_proofs_unique own ->
    forall (lF : list F) (lD : list D) (lS : list (FSig F D own)),
      listing lF -> listing lD -> listing lS ->
      length lS =
      length (filter (fun z => ownb (fst z) (snd z)) (list_prod lF lD)).

(* ---- the counting forms, in the idiom of Ranta_GQ ---- *)

Definition ownerb_of {F D : Type} (ownb : F -> D -> bool) (dD : list D)
  (x : F) : bool := existsb (ownb x) dD.
Definition strongb_of {F D : Type} (ownb beatb : F -> D -> bool)
  (dD : list D) (x : F) : bool :=
  forallb (fun y => implb (ownb x y) (beatb x y)) dD.
Definition weakb_of {F D : Type} (ownb beatb : F -> D -> bool)
  (dD : list D) (x : F) : bool :=
  existsb (fun y => ownb x y && beatb x y) dD.
Definition pairs_of {F D : Type} (ownb : F -> D -> bool) (dF : list F)
  (dD : list D) : list (F * D) :=
  filter (fun z => ownb (fst z) (snd z)) (list_prod dF dD).
Definition owners_of {F D : Type} (ownb : F -> D -> bool) (dF : list F)
  (dD : list D) : list F := filter (ownerb_of ownb dD) dF.

Definition pair_reading_c {F D : Type} (ownb beatb : F -> D -> bool)
  (dF : list F) (dD : list D) : Prop :=
  Ranta_GQ.most_c (F * D)%type (pairs_of ownb dF dD)
    (fun z => beatb (fst z) (snd z)).
Definition strong_reading_c {F D : Type} (ownb beatb : F -> D -> bool)
  (dF : list F) (dD : list D) : Prop :=
  Ranta_GQ.most_c F (owners_of ownb dF dD) (strongb_of ownb beatb dD).
Definition weak_reading_c {F D : Type} (ownb beatb : F -> D -> bool)
  (dF : list F) (dD : list D) : Prop :=
  Ranta_GQ.most_c F (owners_of ownb dF dD) (weakb_of ownb beatb dD).

(* D5-D7.  Each type-level reading equals its counting form.  These
   justify computing the Examples of Part 7 by counting. *)
Definition pair_counting_form_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool),
    reflects own ownb -> reflects beat beatb -> own_proofs_unique own ->
    forall (lF : list F) (lD : list D) (lS : list (FSig F D own)),
      listing lF -> listing lD -> listing lS ->
      (most_pair own beat lS <-> pair_reading_c ownb beatb lF lD).

Definition strong_counting_form_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool)
         (Q : F -> Prop),
    reflects own ownb -> reflects beat beatb ->
    weak_owner_spec own Q -> proofs_unique Q ->
    forall (lF : list F) (lD : list D) (lW : list (FW Q)),
      listing lF -> listing lD -> listing lW ->
      (most_strong own beat Q lW <-> strong_reading_c ownb beatb lF lD).

Definition weak_counting_form_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool)
         (Q : F -> Prop),
    reflects own ownb -> reflects beat beatb ->
    weak_owner_spec own Q -> proofs_unique Q ->
    forall (lF : list F) (lD : list D) (lW : list (FW Q)),
      listing lF -> listing lD -> listing lW ->
      (most_weak own beat Q lW <-> weak_reading_c ownb beatb lF lD).

(* D8.  When the cardinality problem cannot arise: if nobody owns two
   donkeys, the two collections have the same size and all three readings
   agree.  This covers the model of Ranta_GQ.sundholm_donkey_contrast. *)
Definition functional_readings_agree_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (Q : F -> Prop),
    weak_owner_spec own Q -> proofs_unique Q ->
    own_proofs_unique own -> functional_own own ->
    forall (lS : list (FSig F D own)) (lW : list (FW Q)),
      listing lS -> listing lW ->
      length lS = length lW /\
      (most_pair own beat lS <-> most_strong own beat Q lW) /\
      (most_strong own beat Q lW <-> most_weak own beat Q lW).

(* ========================================================================== *)
(*  Part 4 - Combining the two sums ([L21] section 4)                         *)
(* ========================================================================== *)

(* [L21] (9): the impredicative existential. *)
Definition ex9 (A : Type) (P : A -> Prop) : Prop :=
  forall X : Prop, (forall x : A, P x -> X) -> X.
(* [L21] (22): the same shape over a universe of types. *)
Definition ex22 (A : Type) (B : A -> Type) : Type :=
  forall X : Type, (forall x : A, B x -> X) -> X.

Definition ex9_is_exists_statement : Prop :=
  forall (A : Type) (P : A -> Prop), ex9 A P <-> exists x, P x.

(* [L21] section 4: (22) is strong, interderivable with Sigma by functions
   of the theory.  Stated in Type because the functions are the content. *)
Definition ex22_is_strong_statement : Type :=
  forall (A : Type) (B : A -> Type),
    ((ex22 A B -> {x : A & B x}) * ({x : A & B x} -> ex22 A B))%type.

(* OURS.  A weak sum with unique proofs has no projection that returns,
   for each introduction, the witness it was built from, unless its domain
   has at most one object.  Scope (revision 3): this excludes that one
   computation law only.  A selector that picks SOME witness is not
   excluded; the boolean instance of Part 5 computes one by search. *)
Definition weak_sum_no_projection_statement : Prop :=
  forall (D : Type),
    (forall (P : D -> Prop) (p q : exists y, P y), p = q) ->
    forall proj : (forall P : D -> Prop, (exists y, P y) -> D),
      (forall (P : D -> Prop) (y : D) (h : P y),
          proj P (ex_intro P y h) = y) ->
      forall y1 y2 : D, y1 = y2.

(* ========================================================================== *)
(*  Part 5 - The weak sum as a truncation ([L21] (23)-(25))                   *)
(* ========================================================================== *)

(* An interface for the truncation of each [owned own x]: a map into it,
   uniqueness of its objects, and elimination into types with at most one
   object.  All three are premises of the statements. *)
Definition truncated_counts_owners_statement : Prop :=
  forall (F D : Type) (own : F -> D -> Prop)
         (TrO : F -> Type) (trO : forall x : F, owned own x -> TrO x),
    (forall (x : F) (u v : TrO x), u = v) ->
    (forall (x : F) (B : Type),
        (forall b1 b2 : B, b1 = b2) -> (owned own x -> B) -> TrO x -> B) ->
    forall (lF : list F) (lT : list {x : F & TrO x}) (ownerb : F -> bool),
      listing lF -> listing lT ->
      (forall x, ownerb x = true <-> owner own x) ->
      length lT = length (filter ownerb lF).

(* [L21] (24) against its counting form. *)
Definition truncated_strong_counting_form_statement : Prop :=
  forall (F D : Type) (own beat : F -> D -> Prop) (ownb beatb : F -> D -> bool)
         (TrO : F -> Type) (trO : forall x : F, owned own x -> TrO x),
    reflects own ownb -> reflects beat beatb ->
    (forall (x : F) (u v : TrO x), u = v) ->
    (forall (x : F) (B : Type),
        (forall b1 b2 : B, b1 = b2) -> (owned own x -> B) -> TrO x -> B) ->
    forall (lF : list F) (lD : list D) (lT : list {x : F & TrO x}),
      listing lF -> listing lD -> listing lT ->
      (most_p lT (fun z => forall y' : owned own (projT1 z),
                             beat (projT1 z) (proj1_sig y'))
       <-> strong_reading_c ownb beatb lF lD).

(* The interface can be met with no axiom on a decidable, enumerated
   model.  Stated in Type because it supplies the three operations. *)
Definition bool_truncation_instance_statement : Type :=
  forall (F D : Type) (ownb : F -> D -> bool) (lD : list D),
    listing lD ->
    ((forall x : F, owned (fun a b => ownb a b = true) x ->
                    existsb (ownb x) lD = true) *
     (forall (x : F) (u v : existsb (ownb x) lD = true), u = v) *
     (forall (x : F) (B : Type),
        (owned (fun a b => ownb a b = true) x -> B) ->
        existsb (ownb x) lD = true -> B))%type.

(* ========================================================================== *)
(*  Part 6 - Mixed readings ([L21] (17)-(18), after Brasoveanu)               *)
(* ========================================================================== *)

(* "Every person who buys a TV and has a credit card uses it to pay for
   it": strong for the TV, weak for the card. *)
Definition mixed_reading (P T C : Type) (buy : P -> T -> Prop)
  (have : P -> C -> Prop) (pay : P -> T -> C -> Prop) : Prop :=
  forall z : {x : P | (exists y1, buy x y1) /\ (exists y2, have x y2)},
  forall y : {y1 : T | buy (proj1_sig z) y1},
  exists y' : {y2 : C | have (proj1_sig z) y2},
    pay (proj1_sig z) (proj1_sig y) (proj1_sig y').

Definition mixed_reading_unfolds_statement : Prop :=
  forall (P T C : Type) (buy : P -> T -> Prop) (have : P -> C -> Prop)
         (pay : P -> T -> C -> Prop),
    mixed_reading P T C buy have pay <->
    (forall x y1, buy x y1 -> (exists y2, have x y2) ->
                  exists y2, have x y2 /\ pay x y1 y2).

(* ========================================================================== *)
(*  Part 7 - Closed examples (finite computation)                             *)
(* ========================================================================== *)

(* ---- Finite carriers (revision 3, after Astra's review) ----
   The bridges D3 to D8 need COMPLETE lists of their carrier types, and a
   list of some natural numbers is not a complete list of nat.  The models
   below therefore live on bounded carriers, each with a computed complete
   list.  That every such model meets the premises of the owner-side
   bridges is statement I1, proved in the probe file. *)

(* OURS.  The elements of l that pass a boolean test, each packaged with
   its proof. *)
Fixpoint sig_filter {A : Type} (qb : A -> bool) (l : list A)
  : list {x : A | qb x = true} :=
  match l with
  | [] => []
  | a :: l' =>
      match bool_dec (qb a) true with
      | left e => exist _ a e :: sig_filter qb l'
      | right _ => sig_filter qb l'
      end
  end.

Definition Below (k : nat) : Type := {n : nat | n <? k = true}.
Definition below_list (k : nat) : list (Below k) :=
  sig_filter (fun n => n <? k) (seq 0 k).

(* A boolean table on numbers, read on bounded carriers. *)
Definition liftB (k m : nat) (rb : nat -> nat -> bool)
  (x : Below k) (y : Below m) : bool := rb (proj1_sig x) (proj1_sig y).
Definition holds {X Y : Type} (rb : X -> Y -> bool) (x : X) (y : Y) : Prop :=
  rb x y = true.
Definition ownerP {X Y : Type} (rb : X -> Y -> bool) (lY : list Y) (x : X)
  : Prop := ownerb_of rb lY x = true.

(* I1.  Every boolean table on bounded carriers meets the premises of the
   owner-side bridges D3, D6 and D7, with the complete lists named here. *)
Definition below_model_instance_statement : Prop :=
  forall (k m : nat) (ob bb : nat -> nat -> bool),
    listing (below_list k) /\ listing (below_list m) /\
    reflects (holds (liftB k m ob)) (liftB k m ob) /\
    reflects (holds (liftB k m bb)) (liftB k m bb) /\
    own_proofs_unique (holds (liftB k m ob)) /\
    weak_owner_spec (holds (liftB k m ob))
      (ownerP (liftB k m ob) (below_list m)) /\
    proofs_unique (ownerP (liftB k m ob) (below_list m)) /\
    listing (sig_filter (ownerb_of (liftB k m ob) (below_list m))
               (below_list k)).

(* The triples of such a model as a list. *)
Definition to_FSig {F D : Type} (rb : F -> D -> bool)
  (z : {p : F * D | rb (fst p) (snd p) = true}) : FSig F D (holds rb) :=
  existT (fun x => {y : D & holds rb x y}) (fst (proj1_sig z))
    (existT (fun y => holds rb (fst (proj1_sig z)) y) (snd (proj1_sig z))
       (proj2_sig z)).
Definition FSig_list {F D : Type} (rb : F -> D -> bool) (lF : list F)
  (lD : list D) : list (FSig F D (holds rb)) :=
  map (to_FSig rb)
      (sig_filter (fun p => rb (fst p) (snd p)) (list_prod lF lD)).

(* I2.  Stated only: that list is complete and duplicate-free.  The
   pair-side bridges D4 and D5 need it before they can be applied to the
   models below. *)
Definition FSig_list_listing_statement : Prop :=
  forall (F D : Type) (rb : F -> D -> bool) (lF : list F) (lD : list D),
    listing lF -> listing lD -> listing (FSig_list rb lF lD).

(* ---- [L21] section 2: ten farmers.  Farmer 0 owns donkeys 0-19 and beats
   them all; farmers 1-9 own one donkey each (20-28) and do not beat it.
   The tables are on numbers; the model is their reading on the carriers
   with ten and twenty-nine objects. *)
Definition ownb10 (x y : nat) : bool :=
  if x =? 0 then y <? 20 else y =? 19 + x.
Definition beatb10 (x y : nat) : bool := (x =? 0) && (y <? 20).
Definition dF10 : list (Below 10) := below_list 10.
Definition dD29 : list (Below 29) := below_list 29.
Definition ownB10 : Below 10 -> Below 29 -> bool := liftB 10 29 ownb10.
Definition beatB10 : Below 10 -> Below 29 -> bool := liftB 10 29 beatb10.

(* 29 owner-donkey pairs: the lower bound of [L21] section 2, attained
   because boolean ownership has one proof. *)
Example luo_ten_pairs : length (pairs_of ownB10 dF10 dD29) = 29.
Proof. vm_compute; reflexivity. Qed.

Example luo_ten_owners : length (owners_of ownB10 dF10 dD29) = 10.
Proof. vm_compute; reflexivity. Qed.

(* The pair reading is true: 20 of the 29 pairs are beatings. *)
Example luo_ten_pair_reading_true : pair_reading_c ownB10 beatB10 dF10 dD29.
Proof.
  unfold pair_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

(* Nine of the ten owners beat no donkey of theirs. *)
Example luo_ten_nonbeaters :
  length (filter (fun x => negb (weakb_of ownB10 beatB10 dD29 x))
                 (owners_of ownB10 dF10 dD29)) = 9.
Proof. vm_compute; reflexivity. Qed.

(* Both of Luo's readings are false: one owner in ten. *)
Example luo_ten_strong_reading_false :
  ~ strong_reading_c ownB10 beatB10 dF10 dD29.
Proof.
  unfold strong_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

Example luo_ten_weak_reading_false :
  ~ weak_reading_c ownB10 beatB10 dF10 dD29.
Proof.
  unfold weak_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

(* ---- strong against weak ([L21] (14)-(16)): three farmers, two donkeys
   each, every farmer beats exactly one of his two. *)
Definition ownb3 (x y : nat) : bool := (y =? 2 * x) || (y =? 2 * x + 1).
Definition beatb3 (x y : nat) : bool := y =? 2 * x.
Definition dF3 : list (Below 3) := below_list 3.
Definition dD6 : list (Below 6) := below_list 6.
Definition ownB3 : Below 3 -> Below 6 -> bool := liftB 3 6 ownb3.
Definition beatB3 : Below 3 -> Below 6 -> bool := liftB 3 6 beatb3.

Example sep_weak_reading_true : weak_reading_c ownB3 beatB3 dF3 dD6.
Proof.
  unfold weak_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

Example sep_strong_reading_false : ~ strong_reading_c ownB3 beatB3 dF3 dD6.
Proof.
  unfold strong_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

(* ---- the model of Ranta_GQ.sundholm_donkey_contrast: three men, one of
   them an owner, of one donkey, which he does not beat. *)

(* The pairs computed here are the file's own [dom_owners]. *)
Example sundholm_model_pairs :
  pairs_of Ranta_GQ.owns Ranta_GQ.dom_men [Ranta_GQ.d1] = Ranta_GQ.dom_owners.
Proof. vm_compute; reflexivity. Qed.

Example sundholm_model_owners :
  owners_of Ranta_GQ.owns Ranta_GQ.dom_men [Ranta_GQ.d1] = [Ranta_GQ.m1].
Proof. vm_compute; reflexivity. Qed.

(* Luo's readings give the verdict of Sundholm's pair reading there, so
   the contrast with the conditional reading is preserved. *)
Example sundholm_model_strong_false :
  ~ strong_reading_c Ranta_GQ.owns Ranta_GQ.beats Ranta_GQ.dom_men
      [Ranta_GQ.d1].
Proof.
  unfold strong_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

Example sundholm_model_weak_false :
  ~ weak_reading_c Ranta_GQ.owns Ranta_GQ.beats Ranta_GQ.dom_men
      [Ranta_GQ.d1].
Proof.
  unfold weak_reading_c, Ranta_GQ.most_c, Ranta_GQ.cnt; vm_compute; lia.
Qed.

(* ========================================================================== *)
(*  Part 8 - Sundholm's own alternative: A-injections ([S89] (27), p. 10)     *)
(* ========================================================================== *)

(* [S89] (27), as printed: a map out of the Sigma type under which equal
   values come from pairs with equal FIRST components.  The proof objects
   are forgotten.  Sundholm sketches this as a way to count owners and
   then rejects it, because the quantifier definitions would stop being
   uniform in their domain; he keeps the count of pairs (p. 10). *)
Definition A_injection {A : Type} {B : A -> Type} {C : Type}
  (f : {x : A & B x} -> C) : Prop :=
  forall z w : {x : A & B x}, f z = f w -> projT1 z = projT1 w.

(* OURS: the converse condition, which (27) does not contain. *)
Definition respects_first {A : Type} {B : A -> Type} {C : Type}
  (f : {x : A & B x} -> C) : Prop :=
  forall z w : {x : A & B x}, projT1 z = projT1 w -> f z = f w.

(* [S89] (12): surjection, here with the weak existential. *)
Definition onto {X C : Type} (f : X -> C) : Prop :=
  forall c : C, exists z : X, f z = c.

(* S1.  (27) weakens (11): every injection out of a Sigma type is an
   A-injection. *)
Definition injection_is_A_injection_statement : Prop :=
  forall (A : Type) (B : A -> Type) (C : Type) (f : {x : A & B x} -> C),
    (forall z w, f z = f w -> z = w) -> A_injection f.

(* S2.  OURS.  An A-injection onto its target does not fix the count.  For
   one first component with two proofs there is one onto a one-object type
   and one onto a two-object type. *)
Definition A_injection_count_not_unique_statement : Prop :=
  (exists f : {x : unit & bool} -> unit, A_injection f /\ onto f) /\
  (exists f : {x : unit & bool} -> bool, A_injection f /\ onto f).

(* S3.  OURS.  With the converse condition added, the count is the number
   of first components that have a proof: the owners. *)
Definition owner_count_by_A_injection_statement : Prop :=
  forall (A : Type) (B : A -> Type) (C : Type) (f : {x : A & B x} -> C),
    A_injection f -> respects_first f -> onto f ->
    forall (lA : list A) (lC : list C) (inhb : A -> bool),
      listing lA -> listing lC ->
      (forall x, inhb x = true <-> inhabited (B x)) ->
      length lC = length (filter inhb lA).

(* The map that forgets the donkey: from Sundholm's pairs to Luo's
   collection of owners. *)
Definition forward {F D : Type} (own : F -> D -> Prop) (Q : F -> Prop)
  (HQ : weak_owner_spec own Q) (z : FSig F D own) : FW Q :=
  exist Q (Ranta.he F D own z)
    (proj2 (HQ (Ranta.he F D own z))
       (ex_intro (fun y => own (Ranta.he F D own z) y)
          (Ranta.it F D own z) (projT2 (projT2 z)))).

(* S4.  OURS.  Luo's collection is a target of exactly that kind: the
   forgetful map is an A-injection, respects first components and is onto.
   So counting Luo's collection with ordinary bijections is counting
   Sundholm's pairs by first components, and the quantifier stays uniform
   in its domain. *)
Definition forward_realizes_owner_count_statement : Prop :=
  forall (F D : Type) (own : F -> D -> Prop) (Q : F -> Prop)
         (HQ : weak_owner_spec own Q),
    proofs_unique Q ->
    @A_injection F (fun x => {y : D & own x y}) (FW Q) (forward own Q HQ) /\
    @respects_first F (fun x => {y : D & own x y}) (FW Q)
      (forward own Q HQ) /\
    onto (forward own Q HQ).

Print Assumptions pair_every_is_ranta.
Print Assumptions luo_ten_pairs.
Print Assumptions luo_ten_owners.
Print Assumptions luo_ten_pair_reading_true.
Print Assumptions luo_ten_nonbeaters.
Print Assumptions luo_ten_strong_reading_false.
Print Assumptions luo_ten_weak_reading_false.
Print Assumptions sep_weak_reading_true.
Print Assumptions sep_strong_reading_false.
Print Assumptions sundholm_model_pairs.
Print Assumptions sundholm_model_owners.
Print Assumptions sundholm_model_strong_false.
Print Assumptions sundholm_model_weak_false.
