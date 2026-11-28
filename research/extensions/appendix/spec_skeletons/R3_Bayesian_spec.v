(* R3 statement checkpoint: a finite fragment of compositional Bayesian
   semantics, and its connection to the RSA literal listener.
   Claude, 15 November 2026.  Statements and one worked model.  Not
   integrated.  The eight B-statements are definitions, not proofs.

   Source [BBCL18]: Bernardy, Blanck, Chatzikyriakidis and Lappin 2018,
   "A Compositional Bayesian Semantics for Natural Language", Proc. First
   International Workshop on Language Cognition and Computational Models,
   pp. 1-10 (ACL Anthology W18-4101).
     sec. 1 p. 1      a sentence gets a conditional probability p(A | H)
     sec. 2.1 p. 3    observe; modelSimple evaluates to "true : 1"
     sec. 2.4 p. 5    most(cn, vp) = E(1(vp x) | cn x) > theta, eq. (1)-(3);
                      theta = 0.7 for most, 0.6 for many
     sec. 2.4 pp. 5-6 chairExample1 (0.821), chairExample2 (0.653),
                      chairExample3 (0.221)

   The fragment (ours).  [BBCL18] samples individuals and predicates from
   Gaussians and estimates probabilities by MCMC.  Here a model is a finite
   list of configurations with exact rational weights, and observe is
   conditioning.  Vectors, biases, vague predicates (2.3), comparatives
   (2.2) and learning (3) are left out.  The paper's printed numbers are
   sampling estimates under its priors and are not reproduced.

   Compared with atlas/probabilistic/RSA.v: the observable is a
   probability; the map sends an utterance u to the hypothesis
   "u is true" (statement B5). *)

From Coq Require Import List Bool QArith Arith.
Import ListNotations.
Require Import RSA.
Import QSum.
Open Scope Q_scope.

Module R3.

(* Total weight of the configurations satisfying H. *)
Definition mass {W : Type} (prior : W -> Q) (ws : list W) (H : W -> bool) : Q :=
  qsum (map (fun w => if H w then prior w else 0) ws).

(* p(A | H): [BBCL18] sec. 1; observe H, then return A. *)
Definition prob {W : Type} (prior : W -> Q) (ws : list W) (A H : W -> bool) : Q :=
  mass prior ws (fun w => A w && H w) / mass prior ws H.

Definition nonneg {W : Type} (prior : W -> Q) (ws : list W) : Prop :=
  forall w, In w ws -> 0 <= prior w.

(* Eq. (2): the expected value of vp among the cn-individuals exceeds theta.
   The expectation is itself a conditional probability over individuals. *)
Definition gq (theta : Q) {X : Type} (iw : X -> Q) (xs : list X)
  (cn vp : X -> bool) : bool :=
  negb (Qle_bool (prob iw xs vp cn) theta).
Definition many {X : Type} := @gq (3 # 5) X.
Definition most {X : Type} := @gq (7 # 10) X.

(* A configuration together with a sampled individual. *)
Definition joint {W X : Type} (prior : W -> Q) (iw : X -> Q) (p : W * X) : Q :=
  prior (fst p) * iw (snd p).

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

(* B1.  What is entailed by the hypotheses is certain.  modelSimple of
   sec. 2.1 is the case A = H. *)
Definition B1_entailed_is_certain : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (A H : W -> bool),
    nonneg prior ws -> 0 < mass prior ws H ->
    (forall w, In w ws -> H w = true -> A w = true) ->
    prob prior ws A H == 1.

(* B2.  Probability is monotone along entailment. *)
Definition B2_monotone : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (A B H : W -> bool),
    nonneg prior ws -> 0 < mass prior ws H ->
    (forall w, In w ws -> A w = true -> B w = true) ->
    prob prior ws A H <= prob prior ws B H.

(* B3.  A sentence and its negation share the unit. *)
Definition B3_complement : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (A H : W -> bool),
    nonneg prior ws -> 0 < mass prior ws H ->
    0 <= prob prior ws A H /\
    prob prior ws A H + prob prior ws (fun w => negb (A w)) H == 1.

(* B4.  Two observations in sequence are one joint observation. *)
Definition B4_chain : Prop :=
  forall (W : Type) (prior : W -> Q) (ws : list W) (A H1 H2 : W -> bool),
    nonneg prior ws -> 0 < mass prior ws (fun w => H1 w && H2 w) ->
    prob prior ws (fun w => A w && H2 w) H1 ==
    prob prior ws A (fun w => H1 w && H2 w) * prob prior ws H2 H1.

(* B5.  The bridge.  The RSA literal listener, summed over a set of worlds,
   is the probability of that set given that the utterance is true. *)
Definition B5_literal_listener_is_conditioning : Prop :=
  forall (W U : Type) (ws : list W) (meaning : U -> W -> bool) (prior : W -> Q)
         (u : U) (A : W -> bool),
    mass (L0 W U ws meaning prior u) ws A == prob prior ws A (meaning u).

(* B6.  With equal weights on individuals, eq. (2) is eq. (1): a ratio of
   cardinalities. *)
Definition B6_uniform_is_counting : Prop :=
  forall (X : Type) (xs : list X) (cn vp : X -> bool),
    prob (fun _ => 1) xs vp cn ==
    inject_Z (Z.of_nat (length (filter (fun x => vp x && cn x) xs))) /
    inject_Z (Z.of_nat (length (filter cn xs))).

(* B7.  The prediction of sec. 2.4: "if many chairs have four legs, then it
   is likely that any given chair has four legs".  Here "likely" is: more
   probable than the quantifier's threshold. *)
Definition B7_quantifier_supports_instance : Prop :=
  forall (theta : Q) (W X : Type) (ws : list W) (xs : list X)
         (prior : W -> Q) (iw : X -> Q) (cn vp : W -> X -> bool),
    nonneg prior ws -> nonneg iw xs ->
    let H := fun p : W * X =>
               gq theta iw xs (cn (fst p)) (vp (fst p)) && cn (fst p) (snd p) in
    0 < mass (joint prior iw) (list_prod ws xs) H ->
    theta < prob (joint prior iw) (list_prod ws xs)
              (fun p => vp (fst p) (snd p)) H.

(* ------------------------------------------------------------------ *)
(* Worked model                                                        *)
(* ------------------------------------------------------------------ *)

(* Seven individuals 0..6 with equal weights; chairs are 0, 1, 2.
   Configuration true:  0 and 1 and 3..6 have four legs.
   Configuration false: only 0 has four legs.
   Each configuration has prior 1/2. *)
Definition xs7 : list nat := seq 0 7.
Definition cfgs : list bool := [true; false].
Definition half (_ : bool) : Q := 1 # 2.
Definition one (_ : nat) : Q := 1.
Definition chair (_ : bool) (x : nat) : bool := x <? 3.
Definition fourlegs (w : bool) (x : nat) : bool :=
  if w then (x <? 2) || (3 <=? x) else x =? 0.

Definition many_chairs (p : bool * nat) : bool :=
  many one xs7 (chair (fst p)) (fourlegs (fst p)).

(* "Many chairs have four legs" holds in one configuration of the two. *)
Example E1_many_has_mass_half :
  mass half cfgs (fun w => many one xs7 (chair w) (fourlegs w)) == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

(* Before the observation, a chair has four legs with probability 1/2. *)
Example E2_before_observing :
  prob (joint half one) (list_prod cfgs xs7)
       (fun p => fourlegs (fst p) (snd p))
       (fun p => chair (fst p) (snd p)) == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

(* chairExample1: after observing it, 2/3. *)
Example E3_chair_example_1 :
  prob (joint half one) (list_prod cfgs xs7)
       (fun p => fourlegs (fst p) (snd p))
       (fun p => many_chairs p && chair (fst p) (snd p)) == 2 # 3.
Proof. vm_compute. reflexivity. Qed.

(* chairExample2, the inverse inference: 1/3. *)
Example E4_chair_example_2 :
  prob (joint half one) (list_prod cfgs xs7)
       (fun p => chair (fst p) (snd p))
       (fun p => many_chairs p && fourlegs (fst p) (snd p)) == 1 # 3.
Proof. vm_compute. reflexivity. Qed.

(* B8.  Separation, on this model.  The supported instance is not
   entailed: its probability is below 1.  And the inverse inference is not
   supported by the semantics alone: here it is below 1/2.  [BBCL18]
   reports 0.653 for the inverse under its Gaussian priors and 0.221 after
   one more hypothesis; the value depends on the prior. *)
Example B8_supported_not_entailed_and_inverse_fails :
  prob (joint half one) (list_prod cfgs xs7)
       (fun p => fourlegs (fst p) (snd p))
       (fun p => many_chairs p && chair (fst p) (snd p)) < 1 /\
  prob (joint half one) (list_prod cfgs xs7)
       (fun p => chair (fst p) (snd p))
       (fun p => many_chairs p && fourlegs (fst p) (snd p)) < 1 # 2.
Proof. split; vm_compute; reflexivity. Qed.

End R3.

Print Assumptions R3.E1_many_has_mass_half.
Print Assumptions R3.E2_before_observing.
Print Assumptions R3.E3_chair_example_1.
Print Assumptions R3.E4_chair_example_2.
Print Assumptions R3.B8_supported_not_entailed_and_inverse_fails.
