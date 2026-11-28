(* Schwarzschild 1996, chapter 5, (152), (174)-(175), (181).
   Link 1983, reprinted 2002, p.130 (15). Greek readings: AMGL36 slides
   14-19 and KE1_AdditiveKe_spec.v. Source locators and choices in
   PL_CONNECTION_SPEC.md. Supplied covers are global. *)
From Coq Require Import List.
Require Link1983.
Require Import KE1_AdditiveKe_spec.
Import ListNotations.

Definition part {G : Type} (le : G -> G -> Prop)
    (cover vp : G -> Prop) (subject : G) : Prop :=
  forall cell, cover cell -> le cell subject -> vp cell.

(* Translation alternatives in (174) and free cover indices in (181).
   The constructor can be applied repeatedly, as noted in footnote 17. *)
Inductive vp_term :=
| lexical (entry : nat)
| distribute (index : nat) (body : vp_term).

Fixpoint interpret {G : Type} (le : G -> G -> Prop)
    (lexicon covers : nat -> G -> Prop) (e : vp_term) : G -> Prop :=
  match e with
  | lexical n => lexicon n
  | distribute i b => part le (covers i) (interpret le lexicon covers b)
  end.

Inductive translates174 : vp_term -> vp_term -> Prop :=
| base174 : forall t, translates174 t t
| wrap174 : forall t u i, translates174 t u -> translates174 t (distribute i u).

Definition uniform_agreement_statement : Prop :=
  forall (A G : Type) (denotes : A -> G) (le : G -> G -> Prop)
    (cover : G -> Prop) (subject : G) (names : list A),
  (forall vp : G -> Prop,
    part le cover vp subject <->
    double_ke (fun a (_ : unit) => vp (denotes a)) names tt) <->
  (forall g, (cover g /\ le g subject) <->
    exists a, In a names /\ denotes a = g).

(* The actual released symbols, not a redefinition of the two people. *)
Module L := Link1983.LinkPlurals.
Definition link_john_mary_statement : Prop :=
  (forall g, L.Atom g -> L.part_of g L.john_and_mary ->
     g = L.john \/ g = L.mary) ->
  forall vp : L.Entity -> Prop,
    part L.part_of L.Atom vp L.john_and_mary <->
    double_ke (fun g (_ : unit) => vp g) [L.john;L.mary] tt.

Print uniform_agreement_statement.
Print link_john_mary_statement.
