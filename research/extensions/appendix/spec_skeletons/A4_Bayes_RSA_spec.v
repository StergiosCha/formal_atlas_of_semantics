(* ========================================================================== *)
(*  A4_Bayes_RSA_spec.v  --  STATEMENT SKELETON (specification only)          *)
(*  Candidate extension A4: Bayesian inference semantics connected to, but    *)
(*  not replaced by, the Rational Speech Act model of atlas/probabilistic.    *)
(*  Prepared 14 November 2026 for selection by the author.                    *)
(* ========================================================================== *)
(*
   STATUS.  This file states candidates; it proves none of them.  Every
   candidate is a  Definition <name>_statement : Prop .  A statement that
   type-checks is "stated, unproved".  The only proofs here are closed
   Examples settled by computation.  The file contains no assumed
   constants and no unfinished proofs.

   SOURCE (the one selected paper).
     [BIS22] Bernardy, Blanck, Chatzikyriakidis, Lappin and Maskharashvili,
       "Bayesian Inference Semantics for Natural Language", chapter 5 of
       "Probabilistic Approaches to Linguistic Theory" (CSLI Publications);
       local copy: the editors' draft dated 7 July 2022, printed pp. 159-226.
       Central construction, section 5.2 "Logic with Measurable Spaces"
       (LMS), printed pp. 171-177:
         Fig. 3      spaces  IsTrue(phi) | Sigma(x:A)B | Distr(d) | {e | x:A}
         Def. 1      the integrator "sum over x:A of e", by induction on A
         Def. 2      measure(A) = sum over x:A of 1
         Def. 3      E_{x:A}(e) = (sum over x:A of e) / measure(A)
         Def. 4      P_{x:A}(phi) = E_{x:A}(1(phi))
         p. 176      zero measure: probabilities over the space are undefined
         Theorem 2   finite additivity
       Inference (pp. 163-165, 193): premises are filter spaces IsTrue(..)
       inside the record space Omega of situations; the value of an
       inference is the probability of the conclusion over Omega.
       Quantifiers (eq. 5.39, p. 185): measure(Sigma(x:cn)IsTrue(vp x)) >
       theta * measure(cn).

   THREE LAYERS, KEPT APART.
     (1) Finite exact semantics  -- THIS FILE.  Base distributions are finite
         weighted lists over Q; Def. 1's integral over a density becomes a
         finite sum.  This is a restriction of the source, whose own models
         are continuous (Gaussian vectors, uniform boxes).
     (2) Real-valued, measure-theoretic theory (densities, integrals, the
         Dirac delta of section 5.2.1): NOT stated here.
     (3) Sampling procedures (Gibbs / MCMC, section 5.2.3): NOT stated here.
     Nothing below verifies layer (2) or layer (3).

   WHAT IS ADDED FOR THE COMPARISON (not found in either source).
     flatten / support lists; the option-valued  prob ; the projection used
     by  observe  to keep the record type fixed; the world-coarsening map
     of the last candidate; the finite stand-in fragment of Part C.

   COMPILE (from the root of a clone at 78404c4c, after building
   atlas/probabilistic/RSA.vo), with this file copied to
   atlas/probabilistic/A4_Bayes_RSA_spec.v :
     coqc -R shallow "" -R deep "" -R extras "" -R ttr_mtt "" -R atlas "" \
          atlas/probabilistic/A4_Bayes_RSA_spec.v
*)

From Coq Require Import QArith Qreduction Lqa Lia List Bool.
Require Import probabilistic.RSA.
Import QSum Dist.
Import ListNotations.

Open Scope Q_scope.

(* ========================================================================== *)
(*  Part A -- Finite LMS: spaces, integrator, measure, probability            *)
(*  [BIS22] Fig. 3 and Definitions 1-4, finite-support instance               *)
(* ========================================================================== *)

(* Spaces over a ground type.  Expressions and the dependent part of a sigma
   space are host-language functions (a shallow rendering of LMS terms).
   Distr is a FINITELY SUPPORTED base distribution: a list of (point, weight). *)
Inductive Space : Type -> Type :=
| IsTrue : bool -> Space unit                                   (* filter space *)
| Sig    : forall {A B : Type}, Space A -> (A -> Space B) -> Space (A * B)
| Distr  : forall {A : Type}, list (A * Q) -> Space A
| Image  : forall {A B : Type}, (A -> B) -> Space A -> Space B.

(* The indicator 1(phi). *)
Definition ind (b : bool) : Q := if b then 1 else 0.

(* Def. 1, clause by clause; the Distr clause is a finite sum, not an integral. *)
Fixpoint integ {A : Type} (s : Space A) : (A -> Q) -> Q :=
  match s in Space T return (T -> Q) -> Q with
  | IsTrue b  => fun e => ind b * e tt
  | Sig a b   => fun e => integ a (fun x => integ (b x) (fun y => e (x, y)))
  | Distr l   => fun e => qsum (map (fun xw => snd xw * e (fst xw)) l)
  | Image f a => fun e => integ a (fun x => e (f x))
  end.

(* Def. 2. *)
Definition measure {A : Type} (s : Space A) : Q := integ s (fun _ => 1).

(* Def. 3 and Def. 4 with the total division of QArith (x / 0 = 0): the
   convention RSA.v uses.  A value 0 may therefore mean "undefined". *)
Definition expectT {A : Type} (s : Space A) (e : A -> Q) : Q :=
  integ s e / measure s.
Definition probT {A : Type} (s : Space A) (phi : A -> bool) : Q :=
  expectT s (fun x => ind (phi x)).

(* Def. 4 with the source's undefinedness made explicit: None exactly when the
   space has measure zero ([BIS22] p. 176).  Qred only fixes the representative. *)
Definition prob {A : Type} (s : Space A) (phi : A -> bool) : option Q :=
  if Qeq_bool (measure s) 0 then None else Some (Qred (probT s phi)).

Definition oQeq (x y : option Q) : Prop :=
  match x, y with
  | Some p, Some q => p == q
  | None, None => True
  | _, _ => False
  end.

(* Added infrastructure: the weighted support list of a finite space. *)
Fixpoint flatten {A : Type} (s : Space A) : list (A * Q) :=
  match s in Space T return list (T * Q) with
  | IsTrue b  => if b then [(tt, 1)] else []
  | Sig a b   =>
      flat_map (fun xw =>
                  map (fun yv => ((fst xw, fst yv), snd xw * snd yv))
                      (flatten (b (fst xw))))
               (flatten a)
  | Distr l   => l
  | Image f a => map (fun xw => (f (fst xw), snd xw)) (flatten a)
  end.

Definition weights_nonneg {A : Type} (s : Space A) : Prop :=
  forall xw, In xw (flatten s) -> 0 <= snd xw.
Definition support_pos {A : Type} (s : Space A) : Prop :=
  forall xw, In xw (flatten s) -> 0 < snd xw.

(* ========================================================================== *)
(*  Part B -- Inference: premises as filter spaces                            *)
(*  [BIS22] pp. 163-165 (worked example), p. 193 (conditional probability)    *)
(* ========================================================================== *)

(* THE OBSERVATION STEP.  Adding a premise appends the field  _ : IsTrue(p x)
   to the record of situations; the projection back to x is an image space,
   which by Def. 1 changes no integral (added only to keep the type fixed). *)
Definition observe {A : Type} (s : Space A) (p : A -> bool) : Space A :=
  Image fst (Sig s (fun x => IsTrue (p x))).

Fixpoint observe_all {A : Type} (s : Space A) (prems : list (A -> bool)) : Space A :=
  match prems with
  | [] => s
  | p :: ps => observe_all (observe s p) ps
  end.

Definition holds_all {A : Type} (prems : list (A -> bool)) (x : A) : bool :=
  forallb (fun p => p x) prems.

(* The value of an inference: probability of the hypothesis over the space of
   situations filtered by the premises.  None = no situation of positive
   measure satisfies the premises (zero-probability conditioning). *)
Definition infer {A : Type} (s : Space A) (prems : list (A -> bool)) (h : A -> bool)
  : option Q := prob (observe_all s prems) h.
Definition inferT {A : Type} (s : Space A) (prems : list (A -> bool)) (h : A -> bool)
  : Q := probT (observe_all s prems) h.

Definition sat_on_support {A : Type} (s : Space A) (prems : list (A -> bool)) : Prop :=
  exists xw, In xw (flatten s) /\ holds_all prems (fst xw) = true.
Definition entails_on_support {A : Type} (s : Space A) (prems : list (A -> bool))
           (h : A -> bool) : Prop :=
  forall xw, In xw (flatten s) -> holds_all prems (fst xw) = true -> h (fst xw) = true.

(* ========================================================================== *)
(*  Part C -- A small compositional fragment (finite stand-in)                *)
(*  [BIS22] Fig. 2 (grammar), section 5.3 (types), eq. 5.39 (quantifiers)     *)
(* ========================================================================== *)

(* Quantifier words.  MoreThan theta is the generalised quantifier of eq. 5.39
   ("most", "many", "a few" differ only in theta).  All / SomeQ / NoQ are the
   measure-zero / positive-measure readings chosen here for the finite layer;
   the source gives no LMS clause for "every" in the passages read. *)
Inductive Quant := All | SomeQ | NoQ | MoreThan (theta : Q).

Inductive NP (I C : Type) :=
| PN  : I -> NP I C                         (* proper name *)
| QNP : Quant -> C -> NP I C.               (* QNP : Quant -> CN -> NP *)

Inductive Sent (I C : Type) :=
| SubjPred : NP I C -> C -> Sent I C        (* S1 : NP -> VP -> Cl, positive *)
| NotS : Sent I C -> Sent I C
| AndS : Sent I C -> Sent I C -> Sent I C
| OrS  : Sent I C -> Sent I C -> Sent I C
| IfS  : Sent I C -> Sent I C -> Sent I C.

Arguments PN {I C} _.
Arguments QNP {I C} _ _.
Arguments SubjPred {I C} _ _.
Arguments NotS {I C} _.
Arguments AndS {I C} _ _.
Arguments OrS {I C} _ _.
Arguments IfS {I C} _ _.

Definition Qltb (x y : Q) : bool := negb (Qle_bool y x).

(* A common noun as a space: Sigma(x : Ind) IsTrue(cn x)  ([BIS22] p. 183). *)
Definition cn_space {I : Type} (inds : Space I) (cn : I -> bool) : Space (I * unit) :=
  Sig inds (fun x => IsTrue (cn x)).
(* measure(Sigma(x : cn) IsTrue(vp x)): a measure used INSIDE a proposition. *)
Definition cn_vp_measure {I : Type} (inds : Space I) (cn vp : I -> bool) : Q :=
  measure (Sig (cn_space inds cn) (fun xc => IsTrue (vp (fst xc)))).

Definition sem_quant {I : Type} (inds : Space I) (q : Quant) (cn vp : I -> bool) : bool :=
  match q with
  | All => Qeq_bool (cn_vp_measure inds cn (fun x => negb (vp x))) 0
  | SomeQ => Qltb 0 (cn_vp_measure inds cn vp)
  | NoQ => Qeq_bool (cn_vp_measure inds cn vp) 0
  | MoreThan theta =>                                   (* eq. 5.39, strict > *)
      Qltb (theta * measure (cn_space inds cn)) (cn_vp_measure inds cn vp)
  end.

(* NP = VP -> Prop ; a situation fixes the extension of every predicate. *)
Definition sem_np {I C : Type} (inds : Space I) (ext : C -> I -> bool) (np : NP I C)
  : (I -> bool) -> bool :=
  match np with
  | PN i => fun vp => vp i
  | QNP q cn => sem_quant inds q (ext cn)
  end.

(* THE EVIDENCE MAP: sentence |-> Boolean observable on situations.  This is
   what  observe  conditions on, and what a hypothesis is evaluated by. *)
Fixpoint sem {I C : Type} (inds : Space I) (s : Sent I C) (ext : C -> I -> bool) : bool :=
  match s with
  | SubjPred np vp => sem_np inds ext np (ext vp)
  | NotS s1 => negb (sem inds s1 ext)
  | AndS s1 s2 => sem inds s1 ext && sem inds s2 ext
  | OrS s1 s2 => sem inds s1 ext || sem inds s2 ext
  | IfS s1 s2 => implb (sem inds s1 ext) (sem inds s2 ext)
  end.

(* ========================================================================== *)
(*  Part D -- The RSA side: listeners as distributions over a world list      *)
(* ========================================================================== *)

(* An RSA world list with its prior, read as an LMS base distribution. *)
Definition world_space {W : Type} (ws : list W) (prior : W -> Q) : Space W :=
  Distr (map (fun w => (w, prior w)) ws).

(* Probability that the observable h holds under a listener distribution f. *)
Definition expect {W : Type} (ws : list W) (f : W -> Q) (h : W -> bool) : Q :=
  qsum (map (fun w => f w * ind (h w)) ws).

(* ========================================================================== *)
(*  Part E -- Candidate statements (stated, unproved)                         *)
(* ========================================================================== *)

(* ---- E0 (supporting lemma).  Every finite space integrates like its
   flattened weighted list: the normal form on which E3 and E4 rest. *)
Definition finlms_normal_form_statement : Prop :=
  forall (A : Type) (s : Space A) (e : A -> Q),
    integ s e == qsum (map (fun xw => snd xw * e (fst xw)) (flatten s)).

(* ---- E1.  Kolmogorov laws for finite LMS: [BIS22] Theorem 2 (additivity)
   and the two laws the source calls easy (unit measure, range), with the
   zero-measure case explicit. *)
Definition finlms_kolmogorov_statement : Prop :=
  forall (A : Type) (s : Space A),
    (forall phi psi : A -> bool,
        (forall x, phi x && psi x = false) ->
        probT s (fun x => phi x || psi x) == probT s phi + probT s psi)
    /\ (~ measure s == 0 -> probT s (fun _ => true) == 1)
    /\ (measure s == 0 -> forall phi, probT s phi == 0 /\ prob s phi = None)
    /\ (weights_nonneg s -> forall phi, 0 <= probT s phi /\ probT s phi <= 1).

(* ---- E2.  Premises as filter spaces are conditioning on their conjunction,
   whatever their number and order. *)
Definition filter_is_conditioning_statement : Prop :=
  forall (A : Type) (s : Space A) (prems : list (A -> bool)) (e : A -> Q),
    integ (observe_all s prems) e
    == integ s (fun x => ind (holds_all prems x) * e x).

(* ---- E3.  Probability one is entailment on the support, and probability
   zero is exclusion; both require the premises to be satisfiable. *)
Definition certainty_iff_entailment_statement : Prop :=
  forall (A : Type) (s : Space A) (prems : list (A -> bool)) (h : A -> bool),
    support_pos s ->
    (oQeq (infer s prems h) (Some 1)
       <-> sat_on_support s prems /\ entails_on_support s prems h)
    /\
    (oQeq (infer s prems h) (Some 0)
       <-> sat_on_support s prems
           /\ entails_on_support s prems (fun x => negb (h x))).

(* ---- E4.  Zero evidence: the inference has no value exactly when no support
   point satisfies all premises. *)
Definition undefined_iff_unsatisfiable_statement : Prop :=
  forall (A : Type) (s : Space A) (prems : list (A -> bool)) (h : A -> bool),
    support_pos s ->
    (infer s prems h = None
       <-> forall xw, In xw (flatten s) -> holds_all prems (fst xw) = false).

(* ---- E5.  "If a then b" as an inference problem (conditional probability)
   never exceeds "if a then b" as a statement (material conditional):
   [BIS22] section 5.6.3 distinguishes the two readings. *)
Definition material_vs_conditional_statement : Prop :=
  forall (A : Type) (s : Space A) (a b : A -> bool),
    weights_nonneg s ->
    inferT s [a] b <= probT s (fun x => implb (a x) (b x)).

(* ---- E6 (bridge).  One-premise inference over an RSA world list is the
   literal listener's probability of the hypothesis; the two notions of
   "undefined" (None here, the zero function in RSA.v) correspond. *)
Definition one_premise_is_L0_statement : Prop :=
  forall (W U : Type) (ws : list W) (meaning : U -> W -> bool) (prior : W -> Q)
         (u : U) (h : W -> bool),
    inferT (world_space ws prior) [meaning u] h
    == expect ws (L0 W U ws meaning prior u) h
    /\ ((forall w, In w ws -> 0 < prior w) ->
        (infer (world_space ws prior) [meaning u] h = None
           <-> consistent W U ws meaning u = false)).

(* ---- E7.  Pragmatic certainty is literal entailment: the pragmatic listener
   L1 gives an observable probability one exactly when the utterance entails
   it on the world list. *)
Definition rsa_certainty_iff_entailment_statement : Prop :=
  forall (W U : Type) (ws : list W) (us : list U) (meaning : U -> W -> bool)
         (prior : W -> Q) (costw : U -> Q) (alpha : nat),
    (forall w, In w ws -> 0 < prior w) ->
    (forall u, In u us -> 0 < costw u) ->
    (0 < alpha)%nat ->
    forall (u : U) (h : W -> bool),
      In u us ->
      consistent W U ws meaning u = true ->
      (expect ws (L1 W U ws us meaning prior costw alpha u) h == 1
         <-> forall w, In w ws -> meaning u w = true -> h w = true).

(* ---- E7'.  The same at every depth of the tower, under the coverage
   conditions RSA.v already uses for its depth-n theorems. *)
Definition rsa_depth_certainty_iff_entailment_statement : Prop :=
  forall (W U : Type) (ws : list W) (us : list U) (meaning : U -> W -> bool)
         (prior : W -> Q) (costw : U -> Q) (alpha : nat),
    (forall w, In w ws -> 0 < prior w) ->
    (forall u, In u us -> 0 < costw u) ->
    (0 < alpha)%nat ->
    (forall u, In u us -> consistent W U ws meaning u = true) ->
    (forall w, In w ws -> expressible W U us meaning w = true) ->
    forall (n : nat) (u : U) (h : W -> bool),
      In u us ->
      (expect ws (Ln W U ws us meaning prior costw alpha n u) h == 1
         <-> forall w, In w ws -> meaning u w = true -> h w = true).

(* ---- E8.  RSA commutes with coarsening.  If the lexicon factors through a
   map obs from fine worlds (situations of the compositional semantics) to
   coarse worlds, then at every depth the fine listener, summed over each
   fibre of obs, is the coarse listener run on the pushed-forward prior. *)
Definition rsa_coarsening_statement : Prop :=
  forall (W V U : Type) (ws : list W) (vs : list V) (us : list U)
         (obs : W -> V) (veqb : V -> V -> bool)
         (meaningV : U -> V -> bool) (prior : W -> Q) (costw : U -> Q)
         (alpha : nat),
    (forall v v', veqb v v' = true <-> v = v') ->
    NoDup vs ->
    (forall w, In w ws -> In (obs w) vs) ->
    forall (n : nat) (u : U) (v : V),
      qsum (map (fun w =>
                   if veqb (obs w) v
                   then Ln W U ws us (fun u' w' => meaningV u' (obs w'))
                           prior costw alpha n u w
                   else 0) ws)
      == Ln V U vs us meaningV
            (fun v' => qsum (map (fun w => if veqb (obs w) v' then prior w else 0) ws))
            costw alpha n u v.

(* ========================================================================== *)
(*  Part F -- Closed examples, by computation                                 *)
(* ========================================================================== *)

Module Examples.

(* Two individuals with equal weight; a predicate is a random subset. *)
Inductive I2 := a | b.
Definition inds2 : Space I2 := Distr [(a, 1 # 2); (b, 1 # 2)].
Definition preds2 : list (I2 -> bool) :=
  [ (fun _ => false);
    (fun i => match i with a => true | b => false end);
    (fun i => match i with a => false | b => true end);
    (fun _ => true) ].
Definition PredSp : Space (I2 -> bool) := Distr (map (fun p => (p, 1 # 4)) preds2).

(* F1.  A finite instance of the source's worked example ([BIS22] pp. 163-165):
   the record Omega = [bird : Pred; fly : Pred; p : most bird fly] and the
   hypothesis "a few birds fly".  Here Pred is a uniformly random subset of a
   two-element domain (the source's Pred is a Gaussian or box space), and
   theta_most = 1/2 > theta_few = 1/10.  The inference is certain, which is
   the value the source derives symbolically whenever theta_most > theta_few. *)
Definition OmegaBirds : Space ((I2 -> bool) * ((I2 -> bool) * unit)) :=
  Sig PredSp (fun bird =>
  Sig PredSp (fun fly =>
  IsTrue (sem_quant inds2 (MoreThan (1 # 2)) bird fly))).

Example most_then_a_few :
  prob OmegaBirds
       (fun om => sem_quant inds2 (MoreThan (1 # 10)) (fst om) (fst (snd om)))
  = Some 1.
Proof. vm_compute. reflexivity. Qed.

(* The premise itself is uncertain a priori: 5 of the 16 situations satisfy
   it (an empty restrictor does not: eq. 5.39 is a strict inequality). *)
Example most_birds_fly_prior :
  prob (Sig PredSp (fun bird => PredSp))
       (fun om => sem_quant inds2 (MoreThan (1 # 2)) (fst om) (snd om))
  = Some (5 # 16).
Proof. vm_compute. reflexivity. Qed.

(* Situations for two predicate symbols: all 16 extension assignments. *)
Inductive C2 := cP | cQ.
Definition sit2 (p q : I2 -> bool) : C2 -> I2 -> bool :=
  fun c => match c with cP => p | cQ => q end.
Definition sits2 : list (C2 -> I2 -> bool) :=
  flat_map (fun p => map (fun q => sit2 p q) preds2) preds2.
Definition Omega2 : Space (C2 -> I2 -> bool) :=
  Distr (map (fun e => (e, 1 # 16)) sits2).
Definition ev (s : Sent I2 C2) : (C2 -> I2 -> bool) -> bool := sem inds2 s.

Definition a_is_P : Sent I2 C2 := SubjPred (PN a) cP.
Definition a_is_Q : Sent I2 C2 := SubjPred (PN a) cQ.
Definition all_P_Q : Sent I2 C2 := SubjPred (QNP All cP) cQ.

(* F2.  Instantiation ([BIS22] T30, labelled FOL validity): probability 1. *)
Example instantiation_certain :
  infer Omega2 [ev all_P_Q; ev a_is_P] (ev a_is_Q) = Some 1.
Proof. vm_compute. reflexivity. Qed.

(* F3.  A graded inference.  The premise "a is P" alone leaves "a is Q" at
   its prior value 1/2 ... *)
Example unrelated_premise :
  infer Omega2 [] (ev a_is_Q) = Some (1 # 2)
  /\ infer Omega2 [ev a_is_P] (ev a_is_Q) = Some (1 # 2).
Proof. split; vm_compute; reflexivity. Qed.
(* ... while adding "more than a quarter of the P are Q" raises it to 4/5
   (five situations satisfy both premises, four of them make "a is Q" true):
   a probable inference in the sense of [BIS22] section 5.4.1, principle 2. *)
Example probable_inference :
  infer Omega2 [ev (SubjPred (QNP (MoreThan (1 # 4)) cP) cQ); ev a_is_P] (ev a_is_Q)
  = Some (4 # 5).
Proof. vm_compute. reflexivity. Qed.

(* F4.  THE ZERO-EVIDENCE BOUNDARY.  Inconsistent premises: no value.  The
   total-division value is 0, which read naively would say the hypothesis is
   refuted -- for a hypothesis and for its negation alike. *)
Example inconsistent_premises_undefined :
  infer Omega2 [ev a_is_P; ev (NotS a_is_P)] (ev a_is_Q) = None.
Proof. vm_compute. reflexivity. Qed.

Example inconsistent_premises_total_value :
  inferT Omega2 [ev a_is_P; ev (NotS a_is_P)] (ev a_is_Q) == 0
  /\ inferT Omega2 [ev a_is_P; ev (NotS a_is_P)] (ev (NotS a_is_Q)) == 0.
Proof. split; vm_compute; reflexivity. Qed.

(* F5.  By contrast the conditional with an inconsistent antecedent, taken as
   a hypothesis without premises, has probability 1 (compare the remark on
   reductio in the 2019 paper of the same authors, section 3.1). *)
Example ex_falso_as_hypothesis :
  infer Omega2 [] (ev (IfS (AndS a_is_P (NotS a_is_P)) a_is_Q)) = Some 1.
Proof. vm_compute. reflexivity. Qed.

(* F6.  The two readings of "if a is P then a is Q" differ ([BIS22] 5.6.3). *)
Example conditional_as_inference :
  infer Omega2 [ev a_is_P] (ev a_is_Q) = Some (1 # 2).
Proof. vm_compute. reflexivity. Qed.
Example conditional_as_statement :
  infer Omega2 [] (ev (IfS a_is_P a_is_Q)) = Some (3 # 4).
Proof. vm_compute. reflexivity. Qed.

(* F7.  The scalar lexicon of RSA.v, obtained compositionally.  One predicate
   symbol over the two individuals; the coarsening map counts its extension. *)
Import ScalarImplicature.

Inductive C1 := cThing | cHas.
Definition sit1 (p : I2 -> bool) : C1 -> I2 -> bool :=
  fun c => match c with cThing => (fun _ => true) | cHas => p end.
Definition lex3 (u : U3) : Sent I2 C1 :=
  match u with
  | usome => SubjPred (QNP SomeQ cThing) cHas
  | uall  => SubjPred (QNP All cThing) cHas
  | unone => SubjPred (QNP NoQ cThing) cHas
  end.
Definition count2 (p : I2 -> bool) : W3 :=
  match p a, p b with
  | false, false => w0
  | true, true => w2
  | _, _ => w1
  end.

Example scalar_lexicon_is_compositional :
  forallb (fun u =>
    forallb (fun p => Bool.eqb (sem inds2 (lex3 u) (sit1 p)) (meaning3 u (count2 p)))
            preds2)
          us3 = true.
Proof. vm_compute. reflexivity. Qed.

(* F8.  The same inference "not all", from the premise "some", at three levels:
   literal (Bayesian inference semantics = L0), pragmatic at alpha 1 and 4.
   It is never certain: "some" does not entail "not all". *)
Definition not_all (w : W3) : bool := negb (meaning3 uall w).

Example some_not_all_literal :
  infer (world_space ws3 prior3) [meaning3 usome] not_all = Some (1 # 2)
  /\ expect ws3 (L0e usome) not_all == 1 # 2.
Proof. split; vm_compute; reflexivity. Qed.

Example some_not_all_pragmatic :
  expect ws3 (L1a 1 usome) not_all == 3 # 4
  /\ expect ws3 (L1a 4 usome) not_all == 17 # 18.
Proof. split; vm_compute; reflexivity. Qed.

(* ... whereas the entailment "some" from "all" is certain at both levels. *)
Example all_some_certain :
  infer (world_space ws3 prior3) [meaning3 uall] (meaning3 usome) = Some 1
  /\ expect ws3 (L1a 1 uall) (meaning3 usome) == 1
  /\ expect ws3 (L1a 4 uall) (meaning3 usome) == 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

End Examples.
