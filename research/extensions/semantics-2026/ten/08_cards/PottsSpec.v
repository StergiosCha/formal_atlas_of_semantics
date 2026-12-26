(* Statement file. Does scale survive smoothing and affect decisions?
   Potts (2012), Goal-Driven Answers in the Cards Dialogue Corpus,
   author version p. 12, Definitions 3-6. Our open-cell graph
   abstracts away coordinates and excludes walls by construction. *)
Require Import List QArith probabilistic.RSA inquisitive.Questions_Partitions.
Import ListNotations QSum.
Open Scope Q_scope.

Section Board.
Context {A : Type}.
Definition valid_board (cells : list A) (next : A -> list A) :=
  NoDup cells /\ (forall a, In a cells) /\ (forall a, next a <> []).
Definition total (cells : list A) (f : A -> Q) := qsum (map f cells).
Definition counts (cells : list A) (f : A -> Q) :=
  (forall a, 0 <= f a) /\ 0 < total cells f.
(* Definition 4. Degree excludes the central cell. *)
Definition degree (ns : list A) := inject_Z (Z.of_nat (length ns)).
Definition smooth (next : A -> list A) (f : A -> Q) (a : A) :=
  (2 * f a + total (next a) f) / degree (next a).
(* Definitions 5 and 6. *)
Fixpoint rounds (next : A -> list A) (n : nat) (f : A -> Q) : A -> Q :=
  match n with
  | O => f
  | S m => smooth next (rounds next m f)
  end.
Definition meaning (cells : list A) next n (f : A -> Q) :=
  normalize (rounds next n f) cells.

(* Our decision rule motivated by Potts pp. 15-17. *)
Definition settles {R : Type} (f : A -> Q) (goal : A -> R) :=
  offers A (fun a => 0 < f a) (of_denotation A goal).
Definition meeting (f : A -> Q) := settles f (fun a => a).
Definition distribution_statement : Prop :=
  forall (cells : list A) next n f,
    valid_board cells next -> counts cells f ->
    counts cells (rounds next n f) /\
    (forall a, 0 < f a -> 0 < rounds next n f a) /\
    (forall a, 0 <= meaning cells next n f a) /\
    total cells (meaning cells next n f) == 1.
Definition scale_statement : Prop :=
  forall (cells : list A) next n f k,
    valid_board cells next -> counts cells f -> 0 < k ->
    forall a, meaning cells next n (fun x => k * f x) a ==
              meaning cells next n f a.
Definition decision_statement : Prop :=
  forall (cells : list A) next n f k (R : Type) (goal : A -> R),
    valid_board cells next -> counts cells f -> 0 < k ->
    (settles (meaning cells next n (fun x => k * f x)) goal <->
     settles (meaning cells next n f) goal).
End Board.

(* Our adjacent pair and four-square examples. *)
Definition adjacent (b : bool) := [negb b].
Definition initial (b : bool) := if b then 2 else 0.
Example pair_raw :
  smooth adjacent initial true == 4 /\ smooth adjacent initial false == 2.
Proof. split; reflexivity. Qed.
Example pair_normalized :
  meaning [true; false] adjacent 1 initial true == (2#3) /\
  meaning [true; false] adjacent 1 initial false == (1#3).
Proof. split; reflexivity. Qed.

Inductive square := NW | NE | SW | SE.
Definition north (a : square) :=
  match a with NW | NE => true | SW | SE => false end.
Definition across_top (a : square) :=
  match a with NW | NE => (1#2) | _ => 0 end.
Definition down_left (a : square) :=
  match a with NW | SW => (1#2) | _ => 0 end.
Definition at_corner (a : square) :=
  match a with NW => 1 | _ => 0 end.
Definition contrast_statement : Prop :=
  (settles across_top north /\ ~ meeting across_top) /\
  (~ settles down_left north /\ ~ meeting down_left) /\
  (settles at_corner north /\ meeting at_corner).
