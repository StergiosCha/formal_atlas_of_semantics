(* C10 statement checkpoint: generic numerical quantifiers over setoids and
   pre-setoids, after Chatzikyriakidis & Luo 2020 [CL20], section 5.3.

   Claude, 15 November 2026.  Statements only, plus instance checks.  The
   probe file C10_Numerals_spec_probe.v proves the easy ones.  Nothing here
   is integrated.

   Source correspondence, with locators in CL20:
     (5.13)  a CN is a setoid (A, =)                    -> [is_equiv]
     Def 5.2 sub-setoid: A <= B and =A is =B restricted -> [sub_setoid]
     Def 5.3 Three0(B, P)                                -> [three0]
     Def 5.4 Three(A, B, P), A <= B, B a setoid          -> [three]
     Def 5.5 pre-setoid; the dot pre-setoid with the
             disjunctive relation                        -> [is_pre], [dot_kappa]
     Def 5.6 THREE(A, B, P), B a pre-setoid              -> [three]
     (5.26)  three men talk => three humans talk         -> [S3_sub_setoid_transfer]
     (5.47)-(5.48) double distinctness                    -> [S9_dot_double_distinctness]
     (5.52)-(5.55) three heavy books                      -> [S12_sigma_absorbs_adjective]
   Generalization beyond the book: every numeral n, not "three" only
   ([at_least]); "exactly n"; a counting form on finite carriers.

   Representation choices
     [ARTIFACT-i]  Subtyping A <= B is an explicit function c : A -> B, as in
                   atlas/mtt_ranta/MTT.v (ARTIFACT-iii there).
     [ARTIFACT-ii] The dot-type PHY . INFO is the product B1 * B2, with the
                   two projections as its components.  CL20 App. 6 gives
                   dot-types their own rules; only the projections matter for
                   counting.
     [ARTIFACT-iii] A numeral is "at least n": a list of n objects of A,
                   pairwise distinct under the relation of B, all satisfying
                   P.  The book's D[B](x, y, z) with three variables is the
                   case n = 3 ([S1_three_is_at_least_3]).
   The PDF text layer of CL20 prints D[B] in Def 5.3 and 5.4 as "x =B y";
   the typeset page (p. 112, checked as an image) has "x <>B y", as Def 5.6
   also has with negations. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Module C10.

(* ------------------------------------------------------------------ *)
(* Definitions                                                         *)
(* ------------------------------------------------------------------ *)

Definition is_pre {B : Type} (k : B -> B -> Prop) : Prop :=
  (forall x, k x x) /\ (forall x y, k x y -> k y x).

Definition is_equiv {B : Type} (k : B -> B -> Prop) : Prop :=
  is_pre k /\ (forall x y z, k x y -> k y z -> k x z).

(* The relation of B restricted to A along the coercion c. *)
Definition restrict {A B : Type} (c : A -> B) (k : B -> B -> Prop) : A -> A -> Prop :=
  fun x y => k (c x) (c y).

(* Def 5.2: (A, kA) is a sub-setoid of (B, kB) along c. *)
Definition sub_setoid {A B : Type} (c : A -> B)
  (kA : A -> A -> Prop) (kB : B -> B -> Prop) : Prop :=
  forall x y, kA x y <-> restrict c kB x y.

(* Def 5.5(2): the relation of the dot pre-setoid. *)
Definition dot_kappa {B1 B2 : Type} (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop)
  : B1 * B2 -> B1 * B2 -> Prop :=
  fun p q => k1 (fst p) (fst q) \/ k2 (snd p) (snd q).

(* Pairwise distinctness under k of the images of a list. *)
Definition distinct {A B : Type} (c : A -> B) (k : B -> B -> Prop) (l : list A) : Prop :=
  ForallOrdPairs (fun x y => ~ k (c x) (c y)) l.

(* The generic numeral, Def 5.6 for every n. *)
Definition at_least (n : nat) {A B : Type} (c : A -> B) (k : B -> B -> Prop)
  (P : B -> Prop) : Prop :=
  exists l : list A, length l = n /\ distinct c k l /\ Forall (fun x => P (c x)) l.

Definition exactly (n : nat) {A B : Type} (c : A -> B) (k : B -> B -> Prop)
  (P : B -> Prop) : Prop :=
  at_least n c k P /\ ~ at_least (S n) c k P.

(* Def 5.4 / 5.6 as printed, with three variables. *)
Definition three {A B : Type} (c : A -> B) (k : B -> B -> Prop) (P : B -> Prop) : Prop :=
  exists x y z : A,
    ~ k (c x) (c y) /\ ~ k (c y) (c z) /\ ~ k (c x) (c z) /\
    P (c x) /\ P (c y) /\ P (c z).

(* Def 5.3: the special case A = B. *)
Definition three0 {B : Type} (k : B -> B -> Prop) (P : B -> Prop) : Prop :=
  three (fun x : B => x) k P.

(* Class count on a finite listing, for the counting form. *)
Fixpoint dedup_by {B : Type} (kb : B -> B -> bool) (l : list B) : list B :=
  match l with
  | [] => []
  | x :: t => if existsb (kb x) t then dedup_by kb t else x :: dedup_by kb t
  end.

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

(* S1. The book's three-variable numeral is the generic numeral at 3. *)
Definition S1_three_is_at_least_3 : Prop :=
  forall (A B : Type) (c : A -> B) (k : B -> B -> Prop) (P : B -> Prop),
    three c k P <-> at_least 3 c k P.

(* S2. Def 5.4 with a setoid B restricts to Def 5.3 over the sub-setoid:
   counting A-objects by B's criterion is counting in (A, kB restricted). *)
Definition S2_three_is_three0_on_restriction : Prop :=
  forall (n : nat) (A B : Type) (c : A -> B) (k : B -> B -> Prop) (P : B -> Prop),
    at_least n c k P <-> at_least n (fun x : A => x) (restrict c k) (fun x => P (c x)).

(* S3. (5.26), for every n: if (A, kA) is a sub-setoid of (B, kB), then
   n A's that P entail n B's that P. *)
Definition S3_sub_setoid_transfer : Prop :=
  forall (n : nat) (A B : Type) (c : A -> B)
         (kA : A -> A -> Prop) (kB : B -> B -> Prop) (P : B -> Prop),
    sub_setoid c kA kB ->
    at_least n (fun x : A => x) kA (fun x => P (c x)) ->
    at_least n (fun x : B => x) kB P.

(* S4. Without inheritance the transfer fails: a subtype whose criterion is
   finer than the restriction (passengers counted by trips, persons by
   persons).  There are two passengers and not two persons. *)
Definition S4_transfer_needs_inheritance : Prop :=
  exists (A B : Type) (c : A -> B) (kA : A -> A -> Prop) (kB : B -> B -> Prop)
         (P : B -> Prop),
    is_equiv kA /\ is_equiv kB /\ (forall x y, kA x y -> restrict c kB x y) /\
    at_least 2 (fun x : A => x) kA (fun x => P (c x)) /\
    ~ at_least 2 (fun x : B => x) kB P.

(* S5. Numerals are downward closed: n+1 entails n. *)
Definition S5_downward : Prop :=
  forall (n : nat) (A B : Type) (c : A -> B) (k : B -> B -> Prop) (P : B -> Prop),
    at_least (S n) c k P -> at_least n c k P.

(* S6. Upward monotone in the predicate and along a further coercion. *)
Definition S6_monotone : Prop :=
  forall (n : nat) (A' A B : Type) (d : A' -> A) (c : A -> B)
         (k : B -> B -> Prop) (P Q : B -> Prop),
    (forall b, P b -> Q b) ->
    at_least n (fun x => c (d x)) k P -> at_least n c k Q.

(* S7. The dot relation is a pre-setoid relation when its components are. *)
Definition S7_dot_is_pre : Prop :=
  forall (B1 B2 : Type) (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop),
    is_pre k1 -> is_pre k2 -> is_pre (dot_kappa k1 k2).

(* S8. It is not an identity criterion: transitivity fails even when both
   components are equivalences (the book's remark after Def 5.6). *)
Definition S8_dot_not_transitive : Prop :=
  exists (B1 B2 : Type) (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop),
    is_equiv k1 /\ is_equiv k2 /\ ~ is_equiv (dot_kappa k1 k2).

(* S9. (5.48), for every n: counting under the dot relation is counting
   objects that are distinct under both components. *)
Definition S9_dot_double_distinctness : Prop :=
  forall (n : nat) (A B1 B2 : Type) (c : A -> B1 * B2)
         (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop) (P : B1 * B2 -> Prop),
    at_least n c (dot_kappa k1 k2) P <->
    exists l : list A, length l = n /\
      distinct (fun x => fst (c x)) k1 l /\ distinct (fun x => snd (c x)) k2 l /\
      Forall (fun x => P (c x)) l.

(* S10. Copredication entails the two separate counts. *)
Definition S10_copredication_splits : Prop :=
  forall (n : nat) (A B1 B2 : Type) (c : A -> B1 * B2)
         (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop)
         (P1 : B1 -> Prop) (P2 : B2 -> Prop),
    at_least n c (dot_kappa k1 k2) (fun p => P1 (fst p) /\ P2 (snd p)) ->
    at_least n (fun x => fst (c x)) k1 P1 /\ at_least n (fun x => snd (c x)) k2 P2.

(* S11. The converse fails: "John picked up three books and mastered three
   books" does not entail "John picked up and mastered three books". *)
Definition S11_split_does_not_join : Prop :=
  exists (A B1 B2 : Type) (c : A -> B1 * B2)
         (k1 : B1 -> B1 -> Prop) (k2 : B2 -> B2 -> Prop)
         (P1 : B1 -> Prop) (P2 : B2 -> Prop),
    is_equiv k1 /\ is_equiv k2 /\
    at_least 3 (fun x => fst (c x)) k1 P1 /\ at_least 3 (fun x => snd (c x)) k2 P2 /\
    ~ at_least 3 c (dot_kappa k1 k2) (fun p => P1 (fst p) /\ P2 (snd p)).

(* S12. (5.52)-(5.55): the adjective inside the Sigma-type moves into the
   predicate.  "Three heavy books" counts books that are heavy; no premise on
   proofs of "heavy" is needed, because objects are compared by the
   criterion of B, not by equality in the Sigma-type. *)
Definition S12_sigma_absorbs_adjective : Prop :=
  forall (n : nat) (A B : Type) (Q : A -> Prop) (c : A -> B)
         (k : B -> B -> Prop) (P : B -> Prop),
    at_least n (fun s : {x : A | Q x} => c (proj1_sig s)) k P <->
    exists l : list A, length l = n /\ distinct c k l /\
      Forall (fun x => Q x /\ P (c x)) l.

(* S13. Why a pre-setoid relation must be reflexive: with an empty relation,
   one object counts as two. *)
Definition S13_reflexivity_needed : Prop :=
  at_least 2 (fun x : unit => x) (fun _ _ => False) (fun _ => True).

(* S14. Counting form: on a finite listing, with decidable criterion and
   predicate, "at least n" holds iff the P-objects fall into at least n
   classes. *)
Definition S14_counting_form : Prop :=
  forall (n : nat) (B : Type) (all : list B) (kb : B -> B -> bool) (pb : B -> bool),
    (forall x, In x all) -> is_equiv (fun x y => kb x y = true) ->
    at_least n (fun x : B => x) (fun x y => kb x y = true) (fun x => pb x = true)
    <-> n <= length (dedup_by kb (filter pb all)).

(* ------------------------------------------------------------------ *)
(* Instances                                                           *)
(* ------------------------------------------------------------------ *)

(* MTT.v Part 7, generalized: two copies with one content.  Physically
   exactly two books, informationally exactly one. *)
Definition copies : Type := bool.
Definition phy_of (b : copies) : bool := b.
Definition info_of (_ : copies) : unit := tt.

Definition I1_two_copies_phy : Prop :=
  exactly 2 phy_of (@eq bool) (fun _ => True).
Definition I2_one_content_info : Prop :=
  exactly 1 info_of (@eq unit) (fun _ => True).

(* The S11 model: books as (copy, content) pairs.  Copies 1-3 of content a;
   contents b and c only on copy 1.  Three copies and three contents, but no
   three books distinct in both. *)
Definition split_books : list (nat * nat) := [(1, 0); (2, 0); (3, 0); (1, 1); (1, 2)].
Definition SB : Type := {p : nat * nat | In p split_books}.
Definition sb (s : SB) : nat * nat := proj1_sig s.

Definition I3_split_model : Prop :=
  at_least 3 (fun s => fst (sb s)) (@eq nat) (fun _ => True) /\
  at_least 3 (fun s => snd (sb s)) (@eq nat) (fun _ => True) /\
  ~ at_least 3 sb (dot_kappa (@eq nat) (@eq nat)) (fun _ => True /\ True).

End C10.
