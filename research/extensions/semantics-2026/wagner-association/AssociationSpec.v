(* AssociationSpec.v -- statements only.  Proofs are in AssociationProofs.v.

   Source: M. Wagner (2006), "Association by Movement: Evidence from
   NPI-Licensing", Natural Language Semantics 14:297-324.  The copy used is
   the author's manuscript (47 pages, "Final version appears in Natural
   Language Semantics").  Page numbers "ms. p." are pages of that PDF, not
   of the journal.

   Atlas cores reused (pinned at bbd0721):
     atlas/model_theoretic/Focus_Alternatives.v  Fmark, feta, fbind, fapp,
                                                 flower, only, peq, IntroModel
     atlas/model_theoretic/GQ_Properties.v       some, only, MonDown,
                                                 Persistent, sub, model E5

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Bool.
Import ListNotations.
Require model_theoretic.Focus_Alternatives.
Require model_theoretic.GQ_Properties.

Module FA := model_theoretic.Focus_Alternatives.
Module GQ := model_theoretic.GQ_Properties.

(* ------------------------------------------------------------------ *)
(* Definitions                                                         *)
(* ------------------------------------------------------------------ *)

(* A sentence with a presupposition and an assertion (ours, as a pair). *)
Record sent (W : Type) : Type := Sent { pres : W -> Prop; asr : W -> Prop }.
Arguments Sent {W}.
Arguments pres {W}.
Arguments asr {W}.

Definition true_at {W} (s : sent W) (w : W) : Prop := pres s w /\ asr s w.

(* The double arrow of (2): entailment between propositions. *)
Definition entails {W} (P Q : W -> Prop) : Prop := forall w, P w -> Q w.

(* Truth-preserving entailment, sec. 2.1, ms. p. 6.  A sentence is true
   when its presupposition and its assertion both hold (ours; this is what
   makes (12a), ms. p. 7, fail). *)
Definition plain_entails {W} (s t : sent W) : Prop :=
  forall w, true_at s w -> true_at t w.

(* Strawson-entailment, ms. p. 8 (after von Fintel 1999, 98): truth is
   preserved when the presuppositions of premise and conclusion hold. *)
Definition strawson {W} (s t : sent W) : Prop :=
  forall w, pres s w -> pres t w -> asr s w -> asr t w.

(* (2), ms. p. 3.  f is the restrictor, p the scope, C the contextual set
   of alternatives.  F is any type: "a is an element of the same semantic
   type as f". *)
Definition only_asr {F W} (C : F -> Prop) (f : F) (p : F -> W -> Prop) : W -> Prop :=
  fun w => forall a, C a -> p a w -> entails (p f) (p a).
Definition onlyH {F W} (C : F -> Prop) (f : F) (p : F -> W -> Prop) : sent W :=
  Sent (p f) (only_asr C f p).
(* (29), ms. pp. 15-16: same assertion, existential presupposition. *)
Definition onlyE {F W} (C : F -> Prop) (f : F) (p : F -> W -> Prop) : sent W :=
  Sent (fun w => exists x, p x w) (only_asr C f p).

(* The property q is at least as strong as p. *)
Definition below {F W} (q p : F -> W -> Prop) : Prop := forall a, entails (q a) (p a).

(* Ours.  An indefinite or bare plural restrictor is given by its noun
   set N; the scope "V" applied to it is "some N V". *)
Definition dp {E W} (V : E -> W -> Prop) : (E -> Prop) -> W -> Prop :=
  fun N w => exists x, N x /\ V x w.

Definition all {F : Type} : F -> Prop := fun _ => True.
Definition one {F : Type} (a : F) : F -> Prop := fun b => b = a.
Definition two {F : Type} (a b : F) : F -> Prop := fun c => c = a \/ c = b.

(* ------------------------------------------------------------------ *)
(* Statements 1-3: the scope                                           *)
(* ------------------------------------------------------------------ *)

(* Statement 1.  (13), (24), ms. pp. 8-9, 13: "only" is Strawson downward
   entailing in its scope.  C is the same in premise and conclusion.  The
   second premise is ours: an alternative that is entailed under p stays
   entailed under q.  It holds when the alternatives in C are independent
   under p.  Same result for entry (29). *)
Definition scope_sde_statement : Prop :=
  forall (F W : Type) (C : F -> Prop) (f : F) (p q : F -> W -> Prop),
  below q p ->
  ((forall a, C a -> entails (p f) (p a) -> entails (q f) (q a)) ->
   strawson (onlyH C f p) (onlyH C f q) /\
   strawson (onlyE C f p) (onlyE C f q)) /\
  ((forall a, C a -> entails (p f) (p a) -> a = f) ->
   strawson (onlyH C f p) (onlyH C f q) /\
   strawson (onlyE C f p) (onlyE C f q)).

(* The model for (12a) and (13), ms. pp. 7-8. *)
Inductive person : Type := John | Mary.
Inductive food : Type := Kale | Spinach | Steak.
Definition vegetable (y : food) : Prop := y <> Steak.
Definition kale (y : food) : Prop := y = Kale.
Definition eatW : Type := person -> food -> bool.
Definition ate (N : food -> Prop) (x : person) (w : eatW) : Prop :=
  exists y, N y /\ w x y = true.

(* Statement 2.  (12a) and (13): the plain inference fails, the Strawson
   inference holds, whatever C is.  Last part (ours): it fails again if
   the conclusion may choose another C, here {John} against all. *)
Definition kale_inference_statement : Prop :=
  below (ate kale) (ate vegetable) /\
  ~ plain_entails (onlyH all John (ate vegetable)) (onlyH all John (ate kale)) /\
  (forall C, strawson (onlyH C John (ate vegetable)) (onlyH C John (ate kale))) /\
  ~ strawson (onlyH (one John) John (ate vegetable)) (onlyH all John (ate kale)).

(* Individuals with one plural individual, John and Mary (ours). *)
Inductive indiv : Type := J | M | JM | Sue.
Definition liftW : Type := indiv -> bool.
(* "lifted the piano", possibly together, as one lifter *)
Definition lifted (x : indiv) (w : liftW) : Prop := w x = true.
(* "took part in lifting the piano": closed under parts *)
Definition took_part (x : indiv) (w : liftW) : Prop :=
  match x with
  | J => w J = true \/ w JM = true
  | M => w M = true \/ w JM = true
  | JM => (w J = true \/ w JM = true) /\ (w M = true \/ w JM = true)
  | Sue => w Sue = true
  end.

(* Statement 3 (ours).  Without the second premise of statement 1 the
   claim "only is SDE in the second argument" (ms. p. 9) fails for (2) and
   for (29): "Only John and Mary took part in lifting the piano" against
   "Only John and Mary lifted the piano", when they lifted it together and
   John also lifted it alone. *)
Definition scope_condition_needed_statement : Prop :=
  below lifted took_part /\
  ~ strawson (onlyH all JM took_part) (onlyH all JM lifted) /\
  ~ strawson (onlyE all JM took_part) (onlyE all JM lifted).

(* ------------------------------------------------------------------ *)
(* Statements 4-5: the restrictor                                      *)
(* ------------------------------------------------------------------ *)

(* Statement 4 (ours, on (14), (28), (30), ms. pp. 8, 15, 16).  If C is
   the same in premise and conclusion, the assertion of (2) and (29) is
   downward entailing in the restrictor, with no presupposition needed.
   So with one C the inferences (14) and (30), which the paper marks as
   invalid, are valid, like (28). *)
Definition restrictor_fixed_C_statement : Prop :=
  (forall (F W : Type) (C : F -> Prop) (f f' : F) (p : F -> W -> Prop),
     entails (p f') (p f) ->
     entails (asr (onlyH C f p)) (asr (onlyH C f' p))) /\
  (forall (E W : Type) (V : E -> W -> Prop) (C : (E -> Prop) -> Prop)
          (N N' : E -> Prop),
     (forall x, N' x -> N x) ->
     strawson (onlyH C N (dp V)) (onlyH C N' (dp V)) /\
     strawson (onlyE C N (dp V)) (onlyE C N' (dp V))).

(* Ours.  C is a set of alternatives to the restrictor, so when the
   restrictor changes from f to f' the set may change too.  Compare ms.
   p. 19: SDE is "a logical property of the environment in question,
   irrespective of context". *)
Definition restrictor_sde {F W} (only : (F -> Prop) -> F -> (F -> W -> Prop) -> sent W)
    (p : F -> W -> Prop) (f f' : F) : Prop :=
  forall C C' : F -> Prop, C f -> C' f' -> strawson (only C f p) (only C' f' p).

(* The model for (14), ms. p. 8. *)
Inductive eater : Type := Ling | Phil | Prof.
Definition eaterW : Type := eater -> bool.
Definition ate_kale (x : eater) (w : eaterW) : Prop := w x = true.
Definition students (x : eater) : Prop := x <> Prof.
Definition professors (x : eater) : Prop := x = Prof.
Definition ling_students (x : eater) : Prop := x = Ling.
Definition phil_students (x : eater) : Prop := x = Phil.

(* The model for (28) and (30), ms. pp. 15-16.  The focus is on the
   planet; the noun set n is the unfocused part. *)
Inductive planet : Type := TwinEarth | Earth.
Inductive sex : Type := Female | Male.
Definition metW : Type := planet * sex -> bool.
Definition met_pm (x : planet * sex) (w : metW) : Prop := w x = true.
Definition inh (n : sex -> Prop) (pl : planet) : planet * sex -> Prop :=
  fun x => fst x = pl /\ n (snd x).
Definition female (s : sex) : Prop := s = Female.
Definition male (s : sex) : Prop := s = Male.

(* Statement 5.  (12b), (14), (24), (28), ms. pp. 7-8, 13, 15, 18-19: the
   restrictor is not Strawson downward entailing when C goes with the
   restrictor.  First the exact condition (ours): the inference from f to
   f' is safe only if f' entails every alternative that is true together
   with it.  Then (14), and (28)/(30) for the unfocused part, each with
   the two sets C written out; premise true, presupposition of the
   conclusion true, conclusion false, for both entries. *)
Definition restrictor_not_sde_statement : Prop :=
  (forall (F W : Type) (p : F -> W -> Prop) (f f' : F),
     entails (p f') (p f) ->
     (restrictor_sde onlyH p f f' <->
      forall a w, p f' w -> p a w -> entails (p f') (p a)) /\
     (restrictor_sde onlyE p f f' <->
      forall a w, p a w -> entails (p f') (p a))) /\
  (exists w,
     true_at (onlyH (two students professors) students (dp ate_kale)) w /\
     true_at (onlyE (two students professors) students (dp ate_kale)) w /\
     dp ate_kale ling_students w /\
     ~ asr (onlyH (two ling_students phil_students) ling_students (dp ate_kale)) w) /\
  (exists w,
     true_at (onlyH (two (inh all TwinEarth) (inh all Earth))
                    (inh all TwinEarth) (dp met_pm)) w /\
     true_at (onlyE (two (inh all TwinEarth) (inh all Earth))
                    (inh all TwinEarth) (dp met_pm)) w /\
     dp met_pm (inh female TwinEarth) w /\
     ~ asr (onlyH (two (inh female TwinEarth) (inh male TwinEarth))
                  (inh female TwinEarth) (dp met_pm)) w).

(* ------------------------------------------------------------------ *)
(* Statement 6: movement against association in situ                    *)
(* ------------------------------------------------------------------ *)

(* A constituent G n f contains the focus f and unfocused material n; p is
   the rest of the sentence. *)

(* In situ (sec. 2.2, ms. p. 11, and sec. 3.1): the focus alone is the
   first argument, everything else is scope, alternatives come from the
   focus. *)
Definition in_situ {N F R W} (only : (F -> Prop) -> F -> (F -> W -> Prop) -> sent W)
    (Alt : F -> F -> Prop) (G : N -> F -> R) (p : R -> W -> Prop) (n : N) (f : F) : sent W :=
  only (Alt f) f (fun x => p (G n x)).

(* Movement of the whole constituent (sec. 2.2 (27), 3.2 (46), 3.3 (58)):
   the restrictor is G n f and C is the set of its focus alternatives,
   computed by the Atlas focus monad. *)
Definition focus_C {N F R} (Alt : F -> F -> Prop) (G : N -> F -> R) (n : N) (f : F)
    : R -> Prop :=
  snd (FA.fapp (FA.feta (G n)) (FA.Fmark Alt f)).
Definition moved {N F R W} (only : (R -> Prop) -> R -> (R -> W -> Prop) -> sent W)
    (Alt : F -> F -> Prop) (G : N -> F -> R) (p : R -> W -> Prop) (n : N) (f : F) : sent W :=
  only (focus_C Alt G n f) (G n f) p.

(* (43)-(46), ms. pp. 22-23: "John only cut vegetables".  A world says
   what John did to which food; a VP is the proposition it yields for
   John, and the scope of the moved VP is "John x". *)
Inductive verb : Type := Cut | Wash.
Definition choreW : Type := verb -> food -> bool.
Definition vp (n : food -> Prop) (v : verb) : choreW -> Prop :=
  fun w => exists y, n y /\ w v y = true.
Definition john_x (P : choreW -> Prop) : choreW -> Prop := P.

(* Statement 6.
   (a) ms. p. 4: the two analyses have the same truth conditions, for (2).
   (b) (61), ms. p. 29: for (29) the assertions agree and the smaller
       restrictor has the stronger presupposition; not conversely, for
       "John only cut vegetables" with focus on the object.
   (c) in situ, the unfocused material n is a Strawson downward entailing
       position (under the condition of statement 1).
   (d) (28) and (43)/(44): in situ predicts licensing in the unfocused part
       for every choice of alternatives; with the whole constituent as
       restrictor, and C free to go with it, the position is not SDE. *)
Definition in_situ_vs_movement_statement : Prop :=
  (forall (N F R W : Type) (Alt : F -> F -> Prop) (G : N -> F -> R)
          (p : R -> W -> Prop) (n : N) (f : F),
     (forall w, (pres (moved onlyH Alt G p n f) w <-> pres (in_situ onlyH Alt G p n f) w) /\
                (asr (moved onlyH Alt G p n f) w <-> asr (in_situ onlyH Alt G p n f) w)) /\
     (forall w, asr (moved onlyE Alt G p n f) w <-> asr (in_situ onlyE Alt G p n f) w) /\
     entails (pres (in_situ onlyE Alt G p n f)) (pres (moved onlyE Alt G p n f))) /\
  ~ entails (pres (moved onlyE (fun _ => all) (fun v n => vp n v) john_x Cut vegetable))
            (pres (in_situ onlyE (fun _ => all) (fun v n => vp n v) john_x Cut vegetable)) /\
  (forall (N F R W : Type) (Alt : F -> F -> Prop) (G : N -> F -> R)
          (p : R -> W -> Prop) (n n' : N) (f : F),
     (forall x, entails (p (G n' x)) (p (G n x))) ->
     (forall x, Alt f x -> entails (p (G n f)) (p (G n x)) ->
                entails (p (G n' f)) (p (G n' x))) ->
     strawson (in_situ onlyH Alt G p n f) (in_situ onlyH Alt G p n' f)) /\
  ((forall Alt, strawson (in_situ onlyH Alt inh (dp met_pm) all TwinEarth)
                         (in_situ onlyH Alt inh (dp met_pm) female TwinEarth)) /\
   ~ restrictor_sde onlyH (dp met_pm) (inh all TwinEarth) (inh female TwinEarth)) /\
  ((forall Alt, strawson (in_situ onlyH Alt vp john_x vegetable Cut)
                         (in_situ onlyH Alt vp john_x kale Cut)) /\
   ~ restrictor_sde onlyH john_x (vp vegetable Cut) (vp kale Cut)).

(* ------------------------------------------------------------------ *)
(* Statements 7-8: bridges                                             *)
(* ------------------------------------------------------------------ *)

(* "only V [f]F" with the Atlas focus monad: the argument of the Atlas
   "only", as in its theorem association_single. *)
Definition focused_vp {E W} (Alt : E -> E -> Prop) (V : E -> FA.Pr E W) (f : E)
    : FA.FM (FA.Pr E W) :=
  FA.flower (fun k => FA.fbind (FA.Fmark Alt f) (fun y => k (V y))).

(* "s met y", closed under parts (ours). *)
Definition meetW : Type := indiv -> indiv -> bool.
Definition met (y s : indiv) (w : meetW) : Prop :=
  match y with
  | JM => w s J = true /\ w s M = true
  | _ => w s y = true
  end.

(* Statement 7 (ours).  The Atlas "only" (Focus_Alternatives.v, after
   Charlow 2014) asserts the prejacent and asks true alternatives to be
   identical to it; (2) presupposes the prejacent and asks them to be
   entailed by it.
   Preserved: Atlas truth gives truth of (2), and conversely when entailed
   alternatives are identical.  Separating example: Sue met John and Mary.
   Instance: the Atlas model IntroModel meets the hypothesis, with
   "John only introduced Bill to Sue_F" true in w1 and false in w0. *)
Definition focus_bridge_statement : Prop :=
  (forall (E W : Type) (Alt : E -> E -> Prop) (V : E -> FA.Pr E W) (f s : E),
     (forall w, FA.only (focused_vp Alt V f) s w ->
                true_at (onlyH (Alt f) f (fun y => V y s)) w) /\
     ((forall y, Alt f y -> entails (V f s) (V y s) -> FA.peq (V y) (V f)) ->
      forall w, true_at (onlyH (Alt f) f (fun y => V y s)) w ->
                FA.only (focused_vp Alt V f) s w)) /\
  (exists w, true_at (onlyH all JM (fun y => met y Sue)) w /\
             ~ FA.only (focused_vp (fun _ => all) met JM) Sue w) /\
  (let V := FA.IntroModel.intro FA.IntroModel.bill in
   let Alt := FA.IntroModel.Alt in
   let sue := FA.IntroModel.sue in
   let john := FA.IntroModel.john in
   (forall y, Alt sue y -> entails (V sue john) (V y john) -> FA.peq (V y) (V sue)) /\
   FA.only (focused_vp Alt V sue) john FA.IntroModel.w1 /\
   ~ FA.only (focused_vp Alt V sue) john FA.IntroModel.w0).

(* Statement 8 (ours; "Only As are Bs <-> All Bs are As", n. 5, ms. p. 7).
   Worlds are subsets X of a finite universe E, the noun A is a subset, and
   C is {A, not-A}, which changes with A.
   Preserved: for A not empty in E, the assertion of (2) is the Atlas
   determiner "only", and its presupposition is the Atlas "some".  The
   Atlas "only" is MonDown (scope) and Persistent (upward in the
   restrictor).  In the Atlas model E5: it is not downward in the
   restrictor even granting "some A X" (14); with the presupposition added
   to the truth conditions it is not MonDown (12a).
   Separating example: for the empty noun the two come apart. *)
Definition someP {U} (E : list U) (A X : U -> bool) : Prop := GQ.some E A X = true.
Definition gq_bridge_statement : Prop :=
  (forall (U : Type) (E : list U) (A : U -> bool),
     (exists x, In x E /\ A x = true) ->
     forall X, (asr (onlyH (two A (GQ.compl A)) A (someP E)) X <-> GQ.only E A X = true) /\
               (pres (onlyH (two A (GQ.compl A)) A (someP E)) X <-> GQ.some E A X = true)) /\
  (forall (U : Type) (E : list U),
     GQ.MonDown E (GQ.only E) /\ GQ.Persistent E (GQ.only E)) /\
  (exists A B X, GQ.sub GQ.E5 A B /\ GQ.only GQ.E5 B X = true /\
                 GQ.some GQ.E5 A X = true /\ GQ.only GQ.E5 A X = false) /\
  ~ GQ.MonDown GQ.E5 (fun A X => GQ.some GQ.E5 A X && GQ.only GQ.E5 A X) /\
  (asr (onlyH (two GQ.empty (GQ.compl GQ.empty)) GQ.empty (someP GQ.E5)) GQ.man /\
   GQ.only GQ.E5 GQ.empty GQ.man = false).
