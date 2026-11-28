(* R3b statement checkpoint: predicates as boxes, with exact rational bounds.
   Claude, 15 November 2026.  Statements and worked examples.  Not
   integrated.  The eight X-statements are definitions, not proofs.

   Source [BBCLM19]: Bernardy, Blanck, Chatzikyriakidis, Lappin and
   Maskharashvili 2019, "Predicates as Boxes in Bayesian Semantics for
   Natural Language", NoDaLiDa 2019, pp. 333-337 (ACL Anthology W19-6137).
     sec. 2    p. 333  a predicate is a box, given by lower and upper bounds
     sec. 2.1  p. 334  boxes are closed under intersection
     sec. 2.2  p. 334  "every P is Q" as a test on the bounds
     sec. 2.3  p. 334  "most P are Q": V(P /\ Q) >= theta * V(P)
     sec. 2.4  pp. 334-335  degrees; "taller than k" is a box
     sec. 2.5  p. 335  boxes are not closed under negation or union
     sec. 3    p. 336  inclusion is exact, unlike the angle relaxation
   Worked examples are inferences T15, T31, T76 and T77 of the test suite in
   Bernardy et al. 2019, "Bayesian Inference Semantics: A Modelling System
   and A Test Suite", *SEM 2019, pp. 263-272 (S19-1029).

   Choices that are ours.
     * A box is a list of (lower, upper) bounds.  The paper also uses
       centre and half-width; it notes the two are interchangeable.
     * The unit box U is left out: boxes are taken to lie inside it, where
       the volume of a box is the probability of its predicate.
     * The width of a dimension is max(0, upper - lower), so that an empty
       box has volume 0.  The paper does not say what the volume of an
       empty intersection is.
     * Sampling of box bounds from priors (sec. 2) is left out.

   A mismatch with the source, recorded and not repaired silently.
   Sec. 2.2 prints the test for "every P is Q" as
       forall i, Pl_i <= Ql_i /\ Ph_i <= Qh_i
   ([printed_test] below).  Inclusion of P in Q is
       forall i, Ql_i <= Pl_i /\ Ph_i <= Qh_i
   ([every] below).  Example [E_printed_test_is_not_inclusion] shows that
   the printed condition is neither inclusion.  Whether this is a misprint
   is for the author to judge. *)

From Coq Require Import List QArith Qminmax Qabs.
Import ListNotations.
Open Scope Q_scope.

Module R3b.

Definition box : Type := list (Q * Q).
Definition point : Type := list Q.

(* x is in the box: strictly between the bounds in each dimension. *)
Definition inb (x : point) (P : box) : Prop :=
  Forall2 (fun xi b => fst b < xi /\ xi < snd b) x P.

Definition nonempty (P : box) : Prop := Forall (fun b => fst b < snd b) P.

(* Sec. 2.1: larger lower bound, smaller upper bound. *)
Definition meet (P Q : box) : box :=
  map (fun pq => (Qmax (fst (fst pq)) (fst (snd pq)),
                  Qmin (snd (fst pq)) (snd (snd pq)))) (combine P Q).

(* "Every P is Q": the bounds of Q enclose those of P. *)
Definition every (P Q : box) : Prop :=
  Forall2 (fun p q => fst q <= fst p /\ snd p <= snd q) P Q.

(* The condition as printed in sec. 2.2. *)
Definition printed_test (P Q : box) : Prop :=
  Forall2 (fun p q => fst p <= fst q /\ snd p <= snd q) P Q.

(* Volume: the product of the widths. *)
Definition vol (P : box) : Q :=
  fold_right (fun b acc => Qmax 0 (snd b - fst b) * acc) 1 P.

(* Sec. 2.3. *)
Definition most (theta : Q) (P Q : box) : Prop :=
  theta * vol P <= vol (meet P Q).

(* Sec. 2.4: 1 minus the largest scaled distance from the centre. *)
Definition deg (P : box) (x : point) : Q :=
  1 - fold_right Qmax 0
        (map (fun xb => Qabs (fst xb - (fst (snd xb) + snd (snd xb)) / 2) /
                        ((snd (snd xb) - fst (snd xb)) / 2))
             (combine x P)).

Definition centre (P : box) : point := map (fun b => (fst b + snd b) / 2) P.

(* The box with the same centre and half-widths scaled by r. *)
Definition scale (P : box) (r : Q) : box :=
  map (fun b => ((fst b + snd b) / 2 - r * ((snd b - fst b) / 2),
                 (fst b + snd b) / 2 + r * ((snd b - fst b) / 2))) P.

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

(* X1 (2.1).  The meet of two boxes is their intersection. *)
Definition X1_meet_is_intersection : Prop :=
  forall (P Q : box) (x : point), length P = length Q ->
    (inb x (meet P Q) <-> inb x P /\ inb x Q).

(* X2 (2.2).  For a non-empty box, the test on bounds is inclusion. *)
Definition X2_every_is_inclusion : Prop :=
  forall P Q : box, nonempty P ->
    ((forall x, inb x P -> inb x Q) <-> every P Q).

(* X3 (3).  "Every" is transitive.  Test suite T76. *)
Definition X3_every_transitive : Prop :=
  forall P Q R : box, every P Q -> every Q R -> every P R.

(* X4 (3).  A contained predicate has no larger volume. *)
Definition X4_inclusion_lowers_volume : Prop :=
  forall P Q : box, every P Q -> vol P <= vol Q.

(* X5 (2.3).  "Every" implies "most", for any threshold up to 1. *)
Definition X5_every_implies_most : Prop :=
  forall (theta : Q) (P Q : box), theta <= 1 -> every P Q -> most theta P Q.

(* X6 (2.4).  Membership is positive degree, and the centre has degree 1.
   With it, test suite T15 holds in every box model: if Mary is tall and
   John is taller than Mary, then John is tall. *)
Definition X6_degree : Prop :=
  forall (P : box), nonempty P ->
    (forall x : point, length x = length P -> (inb x P <-> 0 < deg P x)) /\
    deg P (centre P) == 1.

(* X7 (2.4).  "Taller than k" is a box: the same centre, with half-widths
   scaled by 1 minus the degree of k. *)
Definition X7_comparative_is_box : Prop :=
  forall (T : box) (k x : point), nonempty T -> length x = length T ->
    deg T k < 1 ->
    (deg T k < deg T x <-> inb x (scale T (1 - deg T k))).

(* X8 (2.5).  Separation: a union of two boxes that is no box. *)
Definition X8_union_is_not_a_box : Prop :=
  exists P Q : box,
    ~ exists B : box, forall x : point, inb x B <-> inb x P \/ inb x Q.

(* ------------------------------------------------------------------ *)
(* Worked examples                                                     *)
(* ------------------------------------------------------------------ *)

Ltac qc := vm_compute; first [reflexivity | discriminate].
Ltac f2 := repeat (first [apply Forall2_cons | apply Forall2_nil | split]); qc.

(* Two dimensions.  The boxes lie in the unit box. *)
Definition violinist : box := [(1 # 4, 1 # 2); (1 # 4, 1 # 2)].
Definition musician  : box := [(1 # 8, 3 # 4); (1 # 8, 3 # 4)].
Definition reads     : box := [(0, 1); (0, 7 # 8)].
Definition john : point := [3 # 8; 3 # 8].

(* T76.  All violinists are musicians; all musicians read music; so all
   violinists read music. *)
Example E_T76 :
  every violinist musician /\ every musician reads /\ every violinist reads.
Proof. repeat split; f2. Qed.

(* The probabilities of the three predicates. *)
Example E_volumes :
  vol violinist == 1 # 16 /\ vol musician == 25 # 64 /\ vol reads == 7 # 8.
Proof. repeat split; qc. Qed.

(* T77.  ... so 99 percent of violinists read music. *)
Example E_T77 : most (99 # 100) violinist reads.
Proof. unfold most. qc. Qed.

(* T31, instantiation.  John is a violinist; so John is a musician. *)
Example E_T31 : inb john violinist /\ inb john musician.
Proof. split; f2. Qed.

(* T15.  One dimension.  Mary is tall; John is taller than Mary; and John
   is tall. *)
Definition tall : box := [(0, 1)].
Definition mary : point := [1 # 4].
Definition john_height : point := [1 # 2].
Example E_T15 :
  deg tall mary == 1 # 2 /\ deg tall john_height == 1 /\
  0 < deg tall mary /\ deg tall mary < deg tall john_height.
Proof. repeat split; qc. Qed.

(* The condition printed in sec. 2.2 holds of these two boxes, and neither
   is included in the other. *)
Definition P1 : box := [(0, 1)].
Definition Q1 : box := [(1 # 2, 2)].
Example E_printed_test_is_not_inclusion :
  printed_test P1 Q1 /\
  inb [1 # 4] P1 /\ ~ inb [1 # 4] Q1 /\
  inb [3 # 2] Q1 /\ ~ inb [3 # 2] P1.
Proof.
  split; [f2|]. split; [f2|]. split.
  - intros H. inversion H as [|? ? ? ? [A _] _]; subst.
    vm_compute in A. discriminate A.
  - split; [f2|]. intros H. inversion H as [|? ? ? ? [_ A] _]; subst.
    vm_compute in A. discriminate A.
Qed.

End R3b.

Print Assumptions R3b.E_T76.
Print Assumptions R3b.E_volumes.
Print Assumptions R3b.E_T77.
Print Assumptions R3b.E_T31.
Print Assumptions R3b.E_T15.
Print Assumptions R3b.E_printed_test_is_not_inclusion.
