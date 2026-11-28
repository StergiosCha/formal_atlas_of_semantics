(* Feasibility test, 15 November 2026: three facts about the normal
   distribution of MathComp-Analysis 1.11.0 under Rocq 8.20.1.
   They are the measure-theoretic counterparts of R3's B1-B3, stated for
   the Gaussian with any mean m and any deviation s. *)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect ssralg ssrnum.
From mathcomp Require Import boolp classical_sets reals ereal.
From mathcomp Require Import measure lebesgue_measure lebesgue_integral.
From mathcomp Require Import probability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianTest.
Variable R : realType.
Variables m s : R.
Local Open Scope ereal_scope.

(* The whole line has probability 1. *)
Lemma gaussian_total : normal_prob m s [set: R] = 1.
Proof. exact: probability_setT. Qed.

(* A set and its complement share the unit (R3, B3). *)
Lemma gaussian_complement (A : set R) :
  measurable A -> normal_prob m s (~` A) = 1 - normal_prob m s A.
Proof.
move=> mA.
exact: (@probability_setC _ _ _ [the probability _ _ of normal_prob m s] A mA).
Qed.

(* Probability is monotone along inclusion (R3, B2). *)
Lemma gaussian_monotone (A B : set R) :
  measurable A -> measurable B -> A `<=` B ->
  normal_prob m s A <= normal_prob m s B.
Proof. by move=> mA mB AB; rewrite le_measure// inE. Qed.
End GaussianTest.

Print Assumptions gaussian_total.
Print Assumptions gaussian_complement.
Print Assumptions gaussian_monotone.
