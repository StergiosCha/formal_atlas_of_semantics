(* ========================================================================== *)
(*  A4_Bayes_RSA_spec_probe.v  --  BOUNDED FEASIBILITY PROBE (scratch)        *)
(*  Companion to A4_Bayes_RSA_spec.v.  14 November 2026.                      *)
(* ========================================================================== *)
(*
   WHAT THIS FILE IS.  A time-boxed probe, not a development:
     (i)   the candidates evaluated on concrete examples already in RSA.v;
     (ii)  attempts to REFUTE each candidate by exhaustive search over small
           finite families (a pass is bounded testing, NOT a proof; a failure
           would be a counterexample);
     (iii) ONE short attempt at the central generic lemma, expect_one_iff,
           with Print Assumptions.
   Nothing here proves any candidate statement of the skeleton.

   COMPILE (clone root, after the skeleton):
     coqc -R shallow "" -R deep "" -R extras "" -R ttr_mtt "" -R atlas "" \
          atlas/probabilistic/A4_Bayes_RSA_spec_probe.v
*)

From Coq Require Import QArith Qreduction Lqa Lia List Bool.
Require Import probabilistic.RSA probabilistic.A4_Bayes_RSA_spec.
Import QSum Dist.
Import ListNotations.
Import ScalarImplicature.

Open Scope Q_scope.

(* -------------------------------------------------------------------------- *)
(*  Finite families used by the searches                                      *)
(* -------------------------------------------------------------------------- *)

Definition Qeqb := Qeq_bool.
Definition bools : list bool := [false; true].

(* All 8 Boolean observables on the three-world type W3 of RSA.v. *)
Definition tab3 (x y z : bool) (w : W3) : bool :=
  match w with w0 => x | w1 => y | w2 => z end.
Definition obs3 : list (W3 -> bool) :=
  flat_map (fun x => flat_map (fun y => map (fun z => tab3 x y z) bools) bools) bools.

(* All premise lists of length 0, 1 or 2 over obs3: 1 + 8 + 64 = 73. *)
Definition prems3 : list (list (W3 -> bool)) :=
  [[]] ++ map (fun p => [p]) obs3
       ++ flat_map (fun p => map (fun q => [p; q]) obs3) obs3.

(* Two utterances; all 64 Boolean lexicons U2 -> W3 -> bool. *)
Inductive U2 := ua | ub.
Definition lex2 (m1 m2 : W3 -> bool) (u : U2) : W3 -> bool :=
  match u with ua => m1 | ub => m2 end.
Definition lexicons : list (U2 -> W3 -> bool) :=
  flat_map (fun m1 => map (fun m2 => lex2 m1 m2) obs3) obs3.
Definition us2 : list U2 := [ua; ub].

Definition w3eqb (x y : W3) : bool :=
  match x, y with w0, w0 | w1, w1 | w2, w2 => true | _, _ => false end.

Definition prior_u (_ : W3) : Q := 1 # 3.
Definition prior_s (w : W3) : Q := match w with w0 => 1 # 2 | w1 => 1 # 3 | w2 => 1 # 6 end.
Definition prior_z (w : W3) : Q := match w with w0 => 1 # 2 | w1 => 1 # 2 | w2 => 0 end.
Definition cost_f (_ : U2) : Q := 1.
Definition cost_s (u : U2) : Q := match u with ua => 1 | ub => 1 # 3 end.

Definition count_false (l : list bool) : nat := length (filter negb l).

(* Spaces over W3 with positive weights, structurally different. *)
Definition sp_pos : list (Space W3) :=
  [ world_space ws3 prior_u;
    world_space ws3 prior_s;
    world_space [w0; w1; w1; w2] prior_s;                    (* duplicate point *)
    Image Examples.count2 Examples.PredSp;                   (* non-injective image *)
    Image fst (Sig (world_space ws3 prior_s)                 (* dependent sigma *)
                   (fun w => Distr [(tt, 1 # 2); (tt, match w with w0 => 3 | _ => 1 # 5 end)])) ].
(* Spaces that break positivity: a zero weight, a negative weight, empty. *)
Definition sp_zero : Space W3 := world_space ws3 prior_z.
Definition sp_neg  : Space W3 := Distr [(w0, 1); (w1, 1); (w1, -1 # 2); (w2, -1 # 4)].
Definition sp_empty : Space W3 := Distr [].
Definition sp_all : list (Space W3) := sp_pos ++ [sp_zero; sp_neg; sp_empty].

Definition test_fns : list (W3 -> Q) :=
  [ (fun _ => 1);
    (fun w => match w with w0 => 2 | w1 => -3 | w2 => 1 # 7 end);
    (fun w => ind (tab3 true false true w)) ].

(* -------------------------------------------------------------------------- *)
(*  (ii) Refutation searches                                                  *)
(* -------------------------------------------------------------------------- *)

(* ---- E0, normal form: 8 spaces x 3 test functions. *)
Definition e0_check : list bool :=
  flat_map (fun s => map (fun e =>
     Qeqb (integ s e) (qsum (map (fun xw => snd xw * e (fst xw)) (flatten s))))
     test_fns) sp_all.
Example e0_no_counterexample : count_false e0_check = 0%nat /\ length e0_check = 24%nat.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- E2, filter = conditioning: 8 spaces x 73 premise lists x 3 functions,
   hypothesis-free, so the degenerate spaces are included. *)
Definition e2_check : list bool :=
  flat_map (fun s => flat_map (fun prems => map (fun e =>
     Qeqb (integ (observe_all s prems) e)
          (integ s (fun x => ind (holds_all prems x) * e x)))
     test_fns) prems3) sp_all.
Example e2_no_counterexample : count_false e2_check = 0%nat /\ length e2_check = 1752%nat.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- E1, Kolmogorov laws. *)
Definition nonnegb (s : Space W3) : bool :=
  forallb (fun xw => Qle_bool 0 (snd xw)) (flatten s).
Definition e1_additivity : list bool :=
  flat_map (fun s => flat_map (fun phi => map (fun psi =>
     implb (forallb (fun w => negb (phi w && psi w)) ws3)
           (Qeqb (probT s (fun x => phi x || psi x)) (probT s phi + probT s psi)))
     obs3) obs3) sp_all.
Definition e1_unit_zero : list bool :=
  map (fun s =>
     if Qeqb (measure s) 0
     then forallb (fun phi => Qeqb (probT s phi) 0
                              && match prob s phi with None => true | Some _ => false end) obs3
     else Qeqb (probT s (fun _ => true)) 1) sp_all.
Definition e1_range (s : Space W3) : bool :=
  forallb (fun phi => Qle_bool 0 (probT s phi) && Qle_bool (probT s phi) 1) obs3.
Example e1_no_counterexample :
  count_false e1_additivity = 0%nat /\ length e1_additivity = 512%nat
  /\ count_false e1_unit_zero = 0%nat
  /\ forallb (fun s => implb (nonnegb s) (e1_range s)) sp_all = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* Necessity of nonnegative weights for the range law: with a negative weight
   a "probability" leaves [0,1]. *)
Example e1_range_needs_nonneg :
  nonnegb sp_neg = false /\ e1_range sp_neg = false
  /\ probT sp_neg (tab3 true false false) == 4 # 5
  /\ probT sp_neg (tab3 false false true) == -1 # 5.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- E3 / E4, certainty, exclusion, undefinedness: Boolean renderings. *)
Definition is_some_eq (o : option Q) (q : Q) : bool :=
  match o with Some p => Qeqb p q | None => false end.
Definition is_none (o : option Q) : bool :=
  match o with None => true | Some _ => false end.
Definition satb (s : Space W3) (prems : list (W3 -> bool)) : bool :=
  existsb (fun xw => holds_all prems (fst xw)) (flatten s).
Definition entb (s : Space W3) (prems : list (W3 -> bool)) (h : W3 -> bool) : bool :=
  forallb (fun xw => implb (holds_all prems (fst xw)) (h (fst xw))) (flatten s).

Definition e3_case (s : Space W3) (prems : list (W3 -> bool)) (h : W3 -> bool) : bool :=
  Bool.eqb (is_some_eq (infer s prems h) 1) (satb s prems && entb s prems h)
  && Bool.eqb (is_some_eq (infer s prems h) 0)
              (satb s prems && entb s prems (fun x => negb (h x))).
Definition e4_case (s : Space W3) (prems : list (W3 -> bool)) (h : W3 -> bool) : bool :=
  Bool.eqb (is_none (infer s prems h)) (negb (satb s prems)).
Definition e34_on (s : Space W3) (case : Space W3 -> list (W3 -> bool) -> (W3 -> bool) -> bool)
  : list bool :=
  flat_map (fun prems => map (fun h => case s prems h) obs3) prems3.

(* 5 positive-weight spaces x 73 premise lists x 8 hypotheses. *)
Example e3_no_counterexample :
  count_false (flat_map (fun s => e34_on s e3_case) sp_pos) = 0%nat
  /\ length (flat_map (fun s => e34_on s e3_case) sp_pos) = 2920%nat.
Proof. split; vm_compute; reflexivity. Qed.
Example e4_no_counterexample :
  count_false (flat_map (fun s => e34_on s e4_case) sp_pos) = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(* Necessity of support_pos.  With a zero-weight world both statements fail
   (118 and 80 of 584 cases), so the hypothesis cannot be dropped; likewise
   when a negative weight cancels a positive one.  A negative weight that
   cancels nothing (sp_neg) gave no counterexample: strict positivity is
   sufficient, and what is necessary is the absence of zero net weight. *)
Definition sp_cancel : Space W3 := Distr [(w0, 1); (w1, 1); (w1, -1); (w2, 1 # 2)].
Example e3_e4_need_support_pos :
  count_false (e34_on sp_zero e3_case) = 118%nat
  /\ count_false (e34_on sp_zero e4_case) = 80%nat
  /\ length (e34_on sp_zero e3_case) = 584%nat
  /\ (0 < count_false (e34_on sp_cancel e3_case))%nat
  /\ (0 < count_false (e34_on sp_cancel e4_case))%nat
  /\ count_false (e34_on sp_neg e3_case) = 0%nat
  /\ count_false (e34_on sp_neg e4_case) = 0%nat.
Proof. repeat split; vm_compute; try reflexivity; lia. Qed.
(* One explicit boundary case: w2 is listed with weight 0.  The hypothesis
   "not w2" gets probability 1 with no premises although the listed world w2
   falsifies it; and the premise "w2" is satisfiable on the list but has no
   value. *)
Example e3_zero_weight_boundary :
  infer sp_zero [] (tab3 true true false) = Some 1
  /\ entb sp_zero [] (tab3 true true false) = false
  /\ infer sp_zero [tab3 false false true] (tab3 true true true) = None
  /\ satb sp_zero [tab3 false false true] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- E5, conditional versus material conditional. *)
Definition e5_case (s : Space W3) (a b : W3 -> bool) : bool :=
  Qle_bool (inferT s [a] b) (probT s (fun x => implb (a x) (b x))).
Definition e5_on (s : Space W3) : list bool :=
  flat_map (fun a => map (fun b => e5_case s a b) obs3) obs3.
Example e5_no_counterexample :
  count_false (flat_map e5_on (sp_pos ++ [sp_zero; sp_empty])) = 0%nat
  /\ length (flat_map e5_on (sp_pos ++ [sp_zero; sp_empty])) = 448%nat.
Proof. split; vm_compute; reflexivity. Qed.
(* Necessity of nonnegative weights. *)
Example e5_needs_nonneg : (0 < count_false (e5_on sp_neg))%nat.
Proof. vm_compute. lia. Qed.
(* The inequality is strict in general, and an equality when the antecedent
   is certain. *)
Example e5_strict_and_tight :
  inferT (world_space ws3 prior_u) [tab3 false true true] (tab3 false false true) == 1 # 2
  /\ probT (world_space ws3 prior_u)
           (fun x => implb (tab3 false true true x) (tab3 false false true x)) == 2 # 3
  /\ inferT (world_space ws3 prior_u) [tab3 true true true] (tab3 false false true)
     == probT (world_space ws3 prior_u)
              (fun x => implb (tab3 true true true x) (tab3 false false true x)).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- E6, bridge to the literal listener.  Utterances are the 8 observables
   themselves (identity lexicon). *)
Definition idlex (u : W3 -> bool) (w : W3) : bool := u w.
Definition e6_first (ws : list W3) (prior : W3 -> Q) : list bool :=
  flat_map (fun u => map (fun h =>
     Qeqb (inferT (world_space ws prior) [idlex u] h)
          (expect ws (L0 W3 (W3 -> bool) ws idlex prior u) h)) obs3) obs3.
Definition e6_second (ws : list W3) (prior : W3 -> Q) : list bool :=
  flat_map (fun u => map (fun h =>
     Bool.eqb (is_none (infer (world_space ws prior) [idlex u] h))
              (negb (consistent W3 (W3 -> bool) ws idlex u))) obs3) obs3.
Definition prior_n (w : W3) : Q := match w with w0 => 1 | w1 => -1 # 2 | w2 => 1 # 2 end.
(* First conjunct: hypothesis-free, so tested also with a zero prior, a
   negative prior and a duplicated world. *)
Example e6_first_no_counterexample :
  count_false (e6_first ws3 prior_u ++ e6_first ws3 prior_s ++ e6_first ws3 prior_z
               ++ e6_first ws3 prior_n ++ e6_first [w0; w1; w1; w2] prior_s) = 0%nat.
Proof. vm_compute. reflexivity. Qed.
(* Second conjunct under a positive prior ... *)
Example e6_second_no_counterexample :
  count_false (e6_second ws3 prior_u ++ e6_second ws3 prior_s
               ++ e6_second [w0; w1; w1; w2] prior_s) = 0%nat.
Proof. vm_compute. reflexivity. Qed.
(* ... and its failure without positivity: the utterance "w2" is consistent on
   the list, but w2 has prior 0, so the inference has no value. *)
Example e6_second_needs_positive_prior :
  consistent W3 (W3 -> bool) ws3 idlex (tab3 false false true) = true
  /\ infer (world_space ws3 prior_z) [idlex (tab3 false false true)] (tab3 true true true) = None.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- E7, pragmatic certainty = literal entailment (L1). *)
Definition entailsb (ws : list W3) (m h : W3 -> bool) : bool :=
  forallb (fun w => implb (m w) (h w)) ws.
Definition e7_case (ws : list W3) (us : list U2) (prior : W3 -> Q) (costw : U2 -> Q)
           (alpha : nat) (meaning : U2 -> W3 -> bool) (u : U2) (h : W3 -> bool) : bool :=
  Bool.eqb (Qeqb (expect ws (L1 W3 U2 ws us meaning prior costw alpha u) h) 1)
           (entailsb ws (meaning u) h).
(* guard = true keeps the hypothesis "consistent u"; guard = false drops it. *)
Definition e7_run (guard : bool) (ws : list W3) (us qs : list U2) (prior : W3 -> Q)
           (costw : U2 -> Q) (alpha : nat) : list bool :=
  flat_map (fun meaning => flat_map (fun u =>
     if guard && negb (consistent W3 U2 ws meaning u) then []
     else map (fun h => e7_case ws us prior costw alpha meaning u h) obs3) qs) lexicons.

(* 64 lexicons, both utterances, 8 observables, 2 priors, 2 cost tables,
   alpha 1 and 2, plus a duplicated world list. *)
Example e7_no_counterexample :
  count_false (e7_run true ws3 us2 us2 prior_u cost_f 1) = 0%nat
  /\ count_false (e7_run true ws3 us2 us2 prior_s cost_s 1) = 0%nat
  /\ count_false (e7_run true ws3 us2 us2 prior_u cost_s 2) = 0%nat
  /\ count_false (e7_run true ws3 us2 us2 prior_s cost_f 2) = 0%nat
  /\ count_false (e7_run true [w0; w1; w1; w2] us2 us2 prior_s cost_s 1) = 0%nat
  /\ length (e7_run true ws3 us2 us2 prior_u cost_f 1) = 896%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Each hypothesis of E7 is needed: dropping it produces counterexamples. *)
Example e7_hypotheses_needed :
  (0 < count_false (e7_run true ws3 us2 us2 prior_u cost_f 0))%nat        (* alpha = 0 *)
  /\ (0 < count_false (e7_run false ws3 us2 us2 prior_u cost_f 1))%nat    (* inconsistent u *)
  /\ (0 < count_false (e7_run true ws3 [ua] [ub] prior_u cost_f 1))%nat   (* u not among us *)
  /\ (0 < count_false (e7_run true ws3 us2 us2 prior_z cost_f 1))%nat.    (* zero prior *)
Proof. repeat split; vm_compute; lia. Qed.

(* ---- E7', the same at depths 0..3 under the coverage conditions. *)
Definition coverage (ws : list W3) (us : list U2) (meaning : U2 -> W3 -> bool) : bool :=
  forallb (consistent W3 U2 ws meaning) us && forallb (expressible W3 U2 us meaning) ws.
Definition e7d_run (ws : list W3) (prior : W3 -> Q) (costw : U2 -> Q) (alpha n : nat)
  : list bool :=
  flat_map (fun meaning =>
     if coverage ws us2 meaning
     then flat_map (fun u => map (fun h =>
            Bool.eqb (Qeqb (expect ws (Ln W3 U2 ws us2 meaning prior costw alpha n u) h) 1)
                     (entailsb ws (meaning u) h)) obs3) us2
     else []) lexicons.
Example e7_depth_no_counterexample :
  count_false (e7d_run ws3 prior_s cost_s 1 0 ++ e7d_run ws3 prior_s cost_s 1 1
               ++ e7d_run ws3 prior_s cost_s 1 2 ++ e7d_run ws3 prior_s cost_s 1 3
               ++ e7d_run ws3 prior_u cost_f 2 2) = 0%nat
  /\ length (e7d_run ws3 prior_s cost_s 1 2) = 400%nat.
Proof. split; vm_compute; reflexivity. Qed.
(* The coverage conditions are those of RSA.v's Ln_support and Ln_dist.  Are
   they needed for E7'?  Search without them (u consistent and among us only). *)
Definition e7d_nocov (n : nat) : list bool :=
  flat_map (fun meaning => flat_map (fun u =>
     if consistent W3 U2 ws3 meaning u
     then map (fun h =>
            Bool.eqb (Qeqb (expect ws3 (Ln W3 U2 ws3 us2 meaning prior_u cost_f 1 n u) h) 1)
                     (entailsb ws3 (meaning u) h)) obs3
     else []) us2) lexicons.
(* OUTCOME: no counterexample at depths 1, 2, 3 on the 64 lexicons.  The
   coverage conditions may therefore be stronger than E7' needs; this is a
   bounded search, not a proof, and the existing depth-n theorems would not
   serve as lemmas for the stronger statement. *)
Example e7_depth_without_coverage_no_counterexample :
  count_false (e7d_nocov 1 ++ e7d_nocov 2 ++ e7d_nocov 3) = 0%nat
  /\ length (e7d_nocov 2) = 896%nat.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- E8, coarsening.  Fine worlds: the four subsets of a two-element
   domain; obs counts the subset; coarse worlds: W3. *)
Definition F := (bool * bool)%type.
Definition fs : list F := [(false, false); (false, true); (true, false); (true, true)].
Definition obsF (x : F) : W3 :=
  match x with (false, false) => w0 | (true, true) => w2 | _ => w1 end.
Definition priorF_u (_ : F) : Q := 1 # 4.
Definition priorF_s (x : F) : Q :=
  match x with (false, false) => 1 # 2 | (false, true) => 1 # 4
             | (true, false) => 1 # 8 | (true, true) => 1 # 8 end.
Definition priorF_z (x : F) : Q :=      (* a zero and a negative weight *)
  match x with (false, false) => 1 # 2 | (false, true) => 0
             | (true, false) => -1 # 3 | (true, true) => 1 # 8 end.

Definition e8_case (ws : list F) (vs : list W3) (us : list U2) (prior : F -> Q)
           (costw : U2 -> Q) (alpha n : nat) (meaningV : U2 -> W3 -> bool)
           (u : U2) (v : W3) : bool :=
  Qeqb (qsum (map (fun w =>
                if w3eqb (obsF w) v
                then Ln F U2 ws us (fun u' w' => meaningV u' (obsF w')) prior costw alpha n u w
                else 0) ws))
       (Ln W3 U2 vs us meaningV
           (fun v' => qsum (map (fun w => if w3eqb (obsF w) v' then prior w else 0) ws))
           costw alpha n u v).
Definition e8_run (ws : list F) (vs : list W3) (us : list U2) (prior : F -> Q)
           (costw : U2 -> Q) (alpha n : nat) : list bool :=
  flat_map (fun meaningV => flat_map (fun u => map (fun v =>
     e8_case ws vs us prior costw alpha n meaningV u v) ws3) us2) lexicons.

Example e8_no_counterexample :
  count_false (e8_run fs ws3 us2 priorF_u cost_f 1 0 ++ e8_run fs ws3 us2 priorF_u cost_f 1 1
               ++ e8_run fs ws3 us2 priorF_s cost_s 1 1 ++ e8_run fs ws3 us2 priorF_s cost_s 2 1
               ++ e8_run fs ws3 us2 priorF_s cost_s 1 2 ++ e8_run fs ws3 us2 priorF_u cost_s 2 2
               ++ e8_run fs ws3 us2 priorF_s cost_s 0 2) = 0%nat
  /\ length (e8_run fs ws3 us2 priorF_s cost_s 1 2) = 384%nat.
Proof. split; vm_compute; reflexivity. Qed.
(* Hypothesis-free in the prior and the costs: zero and negative weights, a
   duplicated fine world, an utterance outside us, a singleton us. *)
Example e8_degenerate_no_counterexample :
  count_false (e8_run fs ws3 us2 priorF_z cost_s 1 1 ++ e8_run fs ws3 us2 priorF_z cost_s 2 2
               ++ e8_run ((true, false) :: fs) ws3 us2 priorF_s cost_s 1 2
               ++ e8_run fs ws3 [ua] priorF_s cost_s 1 2) = 0%nat.
Proof. vm_compute. reflexivity. Qed.
(* The two list hypotheses are needed: a duplicated coarse world, or a coarse
   list that misses the image of obs, produce counterexamples. *)
Example e8_hypotheses_needed :
  (0 < count_false (e8_run fs [w0; w1; w1; w2] us2 priorF_s cost_s 1 1))%nat
  /\ (0 < count_false (e8_run fs [w0; w1] us2 priorF_s cost_s 1 1))%nat.
Proof. split; vm_compute; lia. Qed.

(* -------------------------------------------------------------------------- *)
(*  (i) The candidates on concrete examples already in RSA.v                  *)
(* -------------------------------------------------------------------------- *)

(* E7 on the scalar model: "some" does not entail "not all", and the pragmatic
   probability of "not all" stays below 1 at alpha 1, 4, 8 and at depth 3. *)
Example scalar_not_all_never_certain :
  expect ws3 (L1a 1 usome) Examples.not_all == 3 # 4
  /\ expect ws3 (L1a 4 usome) Examples.not_all == 17 # 18
  /\ expect ws3 (L1a 8 usome) Examples.not_all == 257 # 258
  /\ expect ws3 (Lna 3 usome) Examples.not_all == 7 # 8
  /\ entailsb ws3 (meaning3 usome) Examples.not_all = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* E7 on the cookies model of RSA.v (alpha = 4): a very strong implicature,
   still not a certainty; the entailment SOME from ALL is certain. *)
Definition notAllC (w : Cookies.WC) : bool := negb (Cookies.meaningC Cookies.ALL w).
Example cookies_values_as_inference :
  expect Cookies.wsC (Cookies.L1C Cookies.SOME) notAllC == 6485 # 6486
  /\ expect Cookies.wsC (Cookies.L0C Cookies.SOME) notAllC == 5 # 6
  /\ expect Cookies.wsC (Cookies.L1C Cookies.ALL) (Cookies.meaningC Cookies.SOME) == 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* E7 on the faces model: "hat" entails "glasses" (certain); the converse is an
   implicature against, not an entailment. *)
Example faces_as_inference :
  expect Faces.wsF (Faces.L1F Faces.hat) (Faces.meaningF Faces.glasses) == 1
  /\ expect Faces.wsF (Faces.L1F Faces.glasses) (Faces.meaningF Faces.hat) == 1 # 4
  /\ expect Faces.wsF (Faces.L0F Faces.glasses) (Faces.meaningF Faces.hat) == 1 # 2.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* E7' on the two-world table of RSA.v: at depths 1..4 the probability of
   "not all" given "some" is 3/4, 5/6, 7/8, 9/10. *)
Definition notAllB (w : BergenTwoWorlds.WB) : bool :=
  negb (BergenTwoWorlds.meaningB BergenTwoWorlds.ball w).
Example bergen_as_inference :
  expect BergenTwoWorlds.wsB (BergenTwoWorlds.LnB 1 BergenTwoWorlds.bsome) notAllB == 3 # 4
  /\ expect BergenTwoWorlds.wsB (BergenTwoWorlds.LnB 2 BergenTwoWorlds.bsome) notAllB == 5 # 6
  /\ expect BergenTwoWorlds.wsB (BergenTwoWorlds.LnB 3 BergenTwoWorlds.bsome) notAllB == 7 # 8
  /\ expect BergenTwoWorlds.wsB (BergenTwoWorlds.LnB 4 BergenTwoWorlds.bsome) notAllB == 9 # 10.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* E8 on the compositional scalar example of the skeleton.  Fine worlds: the
   four extensions of the predicate over two individuals, uniform prior 1/4;
   lexicon: the compositional semantics of some / all / none; obs: count2. *)
Definition sits1 : list (Examples.C1 -> Examples.I2 -> bool) :=
  map Examples.sit1 Examples.preds2.
Definition lexFine (u : U3) (e : Examples.C1 -> Examples.I2 -> bool) : bool :=
  sem Examples.inds2 (Examples.lex3 u) e.
Definition priorFine (_ : Examples.C1 -> Examples.I2 -> bool) : Q := 1 # 4.
Definition obsFine (e : Examples.C1 -> Examples.I2 -> bool) : W3 :=
  Examples.count2 (e Examples.cHas).
Definition priorPushed (v : W3) : Q :=
  qsum (map (fun e => if w3eqb (obsFine e) v then priorFine e else 0) sits1).

Example pushed_prior_is_not_uniform :
  priorPushed w0 == 1 # 4 /\ priorPushed w1 == 1 # 2 /\ priorPushed w2 == 1 # 4.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The fine pragmatic listener, summed over fibres, at alpha = 1 ... *)
Definition fineL1 (alpha : nat) (u : U3) (v : W3) : Q :=
  qsum (map (fun e => if w3eqb (obsFine e) v
                      then Ln _ U3 sits1 us3 lexFine priorFine costw3 alpha 1 u e
                      else 0) sits1).
Example fine_scalar_values :
  fineL1 1 usome w1 == 8 # 9 /\ fineL1 1 usome w2 == 1 # 9 /\ fineL1 1 usome w0 == 0
  /\ fineL1 4 usome w1 == 164 # 165 /\ fineL1 4 usome w2 == 1 # 165.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* ... agrees with the coarse listener on the pushed-forward prior (an instance
   of E8), and differs from RSA.v's values 3/4 and 1/4, which belong to the
   uniform prior on counts. *)
Example fine_equals_coarse_on_pushed_prior :
  forallb (fun u => forallb (fun v =>
     Qeqb (fineL1 1 u v) (Ln W3 U3 ws3 us3 meaning3 priorPushed costw3 1 1 u v)
     && Qeqb (fineL1 4 u v) (Ln W3 U3 ws3 us3 meaning3 priorPushed costw3 4 1 u v)) ws3) us3
  = true.
Proof. vm_compute. reflexivity. Qed.
Example coarse_uniform_prior_differs :
  L1a 1 usome w1 == 3 # 4 /\ ~ fineL1 1 usome w1 == L1a 1 usome w1.
Proof. split; vm_compute; [reflexivity | discriminate]. Qed.

(* -------------------------------------------------------------------------- *)
(*  (iii) One attempt at the central generic lemma                            *)
(* -------------------------------------------------------------------------- *)

(* For a nonnegative function summing to 1 on the list, an observable has
   probability 1 exactly when it holds wherever the function is positive.
   E3 (through E0 and E2) and E7 / E7' (through the existing support and
   distribution theorems of RSA.v) are expected to reduce to this lemma. *)
Lemma expect_one_iff : forall (W : Type) (ws : list W) (f : W -> Q) (h : W -> bool),
  (forall w, In w ws -> 0 <= f w) ->
  qsum (map f ws) == 1 ->
  (expect ws f h == 1 <-> forall w, In w ws -> 0 < f w -> h w = true).
Proof.
  intros W ws f h Hnn Hsum.
  assert (Hsplit : expect ws f h + expect ws f (fun w => negb (h w)) == 1).
  { unfold expect. rewrite <- qsum_plus.
    transitivity (qsum (map f ws)); [| exact Hsum].
    apply qsum_map_ext_in. intros w _. unfold ind. destruct (h w); simpl; ring. }
  assert (Hzero : expect ws f (fun w => negb (h w)) == 0
                  <-> forall w, In w ws -> 0 < f w -> h w = true).
  { unfold expect. split.
    - intros Hz w Hw Hpos.
      assert (Hnn' : forall x,
                 In x (map (fun w0 => f w0 * ind (negb (h w0))) ws) -> 0 <= x).
      { intros x Hx. apply in_map_iff in Hx. destruct Hx as [w0 [<- Hw0]].
        assert (H0 := Hnn w0 Hw0).
        unfold ind. destruct (h w0); simpl; lra. }
      assert (Hterm := proj1 (qsum_zero_iff _ Hnn') Hz (f w * ind (negb (h w)))
                         (in_map (fun w0 => f w0 * ind (negb (h w0))) ws w Hw)).
      destruct (h w) eqn:E; [reflexivity |].
      unfold ind in Hterm; simpl in Hterm. lra.
    - intros Hall. apply qsum_zero_of. intros w Hw.
      assert (H0 := Hnn w Hw).
      destruct (h w) eqn:E; unfold ind; simpl; [ring |].
      destruct (Qlt_le_dec 0 (f w)) as [Hlt | Hle].
      + rewrite (Hall w Hw Hlt) in E. discriminate E.
      + assert (Hfz : f w == 0) by lra. rewrite Hfz. ring. }
  split.
  - intros H1. apply Hzero. lra.
  - intros Hall. apply Hzero in Hall. lra.
Qed.

Print Assumptions expect_one_iff.
