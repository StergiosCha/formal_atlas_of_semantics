(* ComparisonSpec.v -- statements only.  Proofs are in ComparisonProofs.v.

   Source: S. Beck, S. Krasikova, D. Fleischer, R. Gergel, S. Hofstetter,
   C. Savelsberg, J. Vanderelst, E. Villalta (2009), "Crosslinguistic
   Variation in Comparison Constructions", Linguistic Variation Yearbook 9.
   Page numbers are those of the 49-page manuscript PDF, not of the volume
   (1-66); examples are cited by the paper's numbers.

   Atlas core reused (pinned at bbd0721):
     atlas/model_theoretic/Scale_Structure.v
       more, AP_rel, AP_max, in_scale, upper_closed

   Everything marked "ours" is not in the paper. *)

From Coq Require Import QArith List Bool Arith NArith.
Import ListNotations.
Require Import Scale_Structure.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Part A.  Parameters and Logical Forms                               *)
(* ------------------------------------------------------------------ *)

(* (62) p. 26, (75) p. 30, (86) p. 34; repeated as (89)-(91) p. 39. *)
Record setting := Setting { dsp : bool; dap : bool; degpp : bool }.

(* P. 40: "If we determine a setting [-DSP] we must have [-DAP] as well";
   DegPs "can only occur if the language ... has the setting [+DAP]". *)
Definition admissible (s : setting) : Prop :=
  (dap s = true -> dsp s = true) /\ (degpp s = true -> dap s = true).

(* Ours: the admissible setting that switches off what cannot be used. *)
Definition normal (s : setting) : setting :=
  Setting (dsp s) (dsp s && dap s) (dsp s && dap s && degpp s).

Inductive adj := Tall | Short | Long | Deep | Expensive.
Definition name := nat.

(* Fillers of the degree argument position (SpecAP): a variable, that is
   the trace of an operator, or a referential measure expression.  The
   second is the case of footnote 10, p. 33 ("John is that tall"), which
   the paper leaves open. *)
Inductive filler := Var (n : nat) | Ref (q : Q).

(* What the context variable c of (39') p. 17 is set to: the degree of an
   individual ("Joe's degree of intelligence") or a named degree ((74)
   p. 30, "taller than 1.70 m"). *)
Inductive standard := OfInd (y : name) | OfDeg (q : Q).

(* Ours: the paper's Logical Forms as one syntax, with de Bruijn indices
   for degree variables.  An optional rational is the differential. *)
Inductive lf :=
| Cnt (a : adj) (x : name)                             (* (66') p. 27 *)
| Lex (r : option Q) (a : adj) (x : name) (c : standard)  (* (39') p. 17 *)
| At (a : adj) (t : filler) (x : name)                 (* (4) p. 5 *)
| Neg (f : lf)
| And (f g : lf)
| Req (f : lf)                                         (* modal of (23) p. 12 *)
| ErC (r : option Q) (than main : lf)  (* (6b) p. 6, (10) p. 8, (19c) p. 10 *)
| ErD (r : option Q) (q : Q) (main : lf)               (* (6a) p. 6, (23) p. 12 *)
| Exactly (q : Q) (main : lf).                         (* (16c) p. 10 *)

(* A declarative, or the degree question (15c) p. 10. *)
Inductive expr := Decl (f : lf) | How (f : lf).

(* The degree variable n occurs in f. *)
Fixpoint occ (n : nat) (f : lf) : bool :=
  match f with
  | Cnt _ _ | Lex _ _ _ _ => false
  | At _ (Var k) _ => Nat.eqb k n
  | At _ (Ref _) _ => false
  | Neg f | Req f => occ n f
  | And f g => occ n f || occ n g
  | ErC _ th mn => occ (S n) th || occ (S n) mn
  | ErD _ _ mn | Exactly _ mn => occ (S n) mn
  end.

Definition push {A : Type} (a : A) (r : nat -> A) : nat -> A :=
  fun n => match n with O => a | S k => r k end.

(* Ours: which LFs a setting licenses, read off the three parameters.
   - A gradable predicate needs [+DSP].
   - An operator that binds a degree variable needs [+DAP] and must bind
     one (no vacuous abstraction, ours).
   - [+DegPP] is needed for what fills SpecAP overtly ((83) p. 33): "how",
     the measure phrase, the trace in a than-clause that is not elided,
     and a referential filler.  By (84)-(85) p. 34 the trace in the main
     clause of a comparative and in an elided than-clause is not overt.
     Ellipsis needs a copy of the main clause's adjective, so sg records,
     for each degree variable, the adjective of its main clause, and a
     trace next to another adjective counts as overt. *)
Fixpoint lic (s : setting) (sg : nat -> adj) (f : lf) : Prop :=
  match f with
  | Cnt _ _ => True
  | Lex _ _ _ _ => dsp s = true
  | At a (Var n) _ => dsp s = true /\ (degpp s = true \/ sg n = a)
  | At _ (Ref _) _ => dsp s = true /\ degpp s = true
  | Neg f | Req f => lic s sg f
  | And f g => lic s sg f /\ lic s sg g
  | ErC _ th mn =>
      dap s = true /\ occ 0 th = true /\ occ 0 mn = true /\
      exists a, lic s (push a sg) th /\ lic s (push a sg) mn
  | ErD _ _ mn =>
      dap s = true /\ occ 0 mn = true /\ exists a, lic s (push a sg) mn
  | Exactly _ mn =>
      dap s = true /\ degpp s = true /\ occ 0 mn = true /\
      exists a, lic s (push a sg) mn
  end.

Definition licensed (s : setting) (e : expr) : Prop :=
  match e with
  | Decl f => exists sg, lic s sg f
  | How f => dap s = true /\ degpp s = true /\ occ 0 f = true /\
             exists sg, lic s sg f
  end.

Fixpoint no_ref (f : lf) : Prop :=
  match f with
  | Cnt _ _ | Lex _ _ _ _ | At _ (Var _) _ => True
  | At _ (Ref _) _ => False
  | Neg f | Req f | ErD _ _ f | Exactly _ f => no_ref f
  | And f g | ErC _ f g => no_ref f /\ no_ref g
  end.

(* No free degree variable and no referential filler. *)
Definition plain (e : expr) : Prop :=
  match e with
  | Decl f => no_ref f /\ forall n, occ n f = false
  | How f => no_ref f /\ forall n, occ (S n) f = false
  end.

(* Statement 1.  The dependencies of p. 40 and the four leaves of (92).
   (a) The admissible settings are the ones "normal" leaves unchanged.
   (b) Two settings license the same expressions exactly when they have
       the same admissible setting, so the eight combinations give four
       languages.
   (c) This rests on SpecAP being filled only by operators (p. 35).  With
       the referential fillers of footnote 10, p. 33, the setting
       [+DSP, -DAP, +DegPP], which p. 40 excludes, is a fifth language. *)
Definition dependency_statement : Prop :=
  (forall s, admissible (normal s) /\ (admissible s <-> normal s = s)) /\
  (forall s s',
     (forall e, plain e -> (licensed s e <-> licensed s' e)) <->
     normal s = normal s') /\
  (forall q x,
     licensed (Setting true false true) (Decl (At Tall (Ref q) x)) /\
     forall s, admissible s -> dap s = false ->
       ~ licensed s (Decl (At Tall (Ref q) x))).

(* ------------------------------------------------------------------ *)
(* Part B.  The constructions of the questionnaire                     *)
(* ------------------------------------------------------------------ *)

(* Column heads of the table on p. 37. *)
Inductive con := DiffC | CompDeg | Scope | NegIs | DegQ | MP | SubC.

(* Names used in the examples; the numbers are arbitrary. *)
Definition apollo : name := 0%nat.
Definition helo : name := 1%nat.
Definition starbuck : name := 2%nat.
Definition paper : name := 3%nat.
Definition shoes : name := 4%nat.
Definition cupboard : name := 5%nat.

Definition v0 : filler := Var 0.

(* The LFs the paper gives.  DiffC and CompDeg have a second one, without
   degree abstraction, on the pattern of (39') p. 17.
   For NegIs, "yes" in the table means that the effect is there (p. 36);
   here, that the degree clause (34) p. 15 is licensed.  "No boy" is
   written over two names (ours).
   Lengths are in cm and pages. *)
Definition analyses (c : con) : list expr :=
  match c with
  | DiffC =>   (* (19) p. 10 *)
      [Decl (ErC (Some 8) (At Tall v0 starbuck) (At Tall v0 helo));
       Decl (Lex (Some 8) Tall helo (OfInd starbuck))]
  | CompDeg => (* (5a) p. 6, (48a) p. 19 *)
      [Decl (ErD None 170 (At Tall v0 apollo));
       Decl (Lex None Tall apollo (OfDeg 170))]
  | Scope =>   (* (23a) p. 12, (52) p. 20 *)
      [Decl (ErD (Some 5) 10 (Req (At Long v0 paper)))]
  | NegIs =>   (* (33)-(34) p. 15 *)
      [Decl (ErC None
               (And (Neg (At Expensive v0 apollo)) (Neg (At Expensive v0 helo)))
               (At Expensive v0 starbuck))]
  | DegQ => [How (At Tall v0 apollo)]                 (* (15) p. 10 *)
  | MP => [Decl (Exactly 174 (At Tall v0 apollo))]    (* (16) p. 10 *)
  | SubC =>    (* (5b) p. 6, (10)-(11) p. 8 *)
      [Decl (ErC None (At Deep v0 cupboard) (At Long v0 shoes))]
  end.

Definition available (s : setting) (c : con) : Prop :=
  exists e, In e (analyses c) /\ licensed s e.

(* The parameter each cluster is evidence for: section 3.1 (DSP), 3.2 and
   p. 33 (DAP), 3.3 (DegPP); clusters on p. 36. *)
Definition parameter_of (c : con) (s : setting) : bool :=
  match c with
  | DiffC | CompDeg => dsp s
  | Scope | NegIs => dap s
  | DegQ | MP | SubC => degpp s
  end.

(* A model.  cnt is "x counts as a in c" (66') p. 27, for one context;
   meas is the measure function of (4) p. 5; acc is R(@,.) of (23) p. 12. *)
Record model := Model {
  World : Type;
  acc : World -> Prop;
  cnt : adj -> World -> name -> Prop;
  meas : adj -> World -> name -> Q
}.

(* (7) p. 6.  max(P) is defined when some d satisfies is_max P d. *)
Definition is_max (P : Q -> Prop) (d : Q) : Prop :=
  P d /\ forall d', P d' -> d' <= d.

(* "exceeds", or "is exactly r more than" (19b) p. 10. *)
Definition exceeds (r : option Q) (m s : Q) : Prop :=
  match r with None => s < m | Some k => m == s + k end.

Definition std_of (M : model) (w : World M) (a : adj) (c : standard) : Q :=
  match c with OfInd y => meas M a w y | OfDeg q => q end.

(* Truth of an LF at a world under an assignment to degree variables. *)
Fixpoint den (M : model) (w : World M) (g : nat -> Q) (f : lf) : Prop :=
  match f with
  | Cnt a x => cnt M a w x
  | Lex r a x c =>
      exists m, is_max (fun d => d <= meas M a w x) m /\
                exceeds r m (std_of M w a c)
  | At a t x => (match t with Var n => g n | Ref q => q end) <= meas M a w x
  | Neg f => ~ den M w g f
  | And f h => den M w g f /\ den M w g h
  | Req f => forall w', acc M w' -> den M w' g f
  | ErC r th mn =>
      exists m1 m2, is_max (fun d => den M w (push d g) th) m1 /\
                    is_max (fun d => den M w (push d g) mn) m2 /\
                    exceeds r m2 m1
  | ErD r q mn =>
      exists m, is_max (fun d => den M w (push d g) mn) m /\ exceeds r m q
  | Exactly q mn =>
      exists m, is_max (fun d => den M w (push d g) mn) m /\ m == q
  end.

(* Statement 2.  Which construction needs which setting: sections 3.1-3.3
   and p. 40.  A construction is available exactly when its cluster's
   parameter is positive in the admissible setting; and for DiffC and
   CompDeg the analysis without degree abstraction (p. 17) has the truth
   conditions of the one with it. *)
Definition clusters_statement : Prop :=
  (forall s c, available s c <-> parameter_of c (normal s) = true) /\
  (forall c, In c [DiffC; CompDeg] ->
     exists f f', analyses c = [Decl f; Decl f'] /\
       forall M w g, den M w g f <-> den M w g f').

(* ------------------------------------------------------------------ *)
(* Part C.  Bridges to the Atlas                                       *)
(* ------------------------------------------------------------------ *)

(* (25b) p. 13: POS, with neutral interval Lc. *)
Definition pos (Lc : Q -> Prop) (m : name -> Q) (x : name) : Prop :=
  forall d, Lc d -> d <= m x.

(* Statement 3.  Bridge to Scale_Structure.v.
   (a) Preserved: the clausal comparative (11) p. 8 and the comparative
       without abstraction (39') p. 17 are the Atlas "more".
   (b) Preserved: the subcomparative (5b) is "more" over pairs of an
       adjective and an individual.
   (c) Preserved: comparison with a degree (6a) is the Atlas AP_rel, the
       relative standard, with the named degree as standard.
   (d) Separating: the paper's positive form is not AP_rel for any
       neutral interval.  (25b) gives "at least as high as the upper
       bound" (p. 13); (24) p. 12 and AP_rel say "exceeds". *)
Definition comparative_bridge_statement : Prop :=
  forall (M : model) (w : World M) (g : nat -> Q),
  (forall a x y,
     (den M w g (ErC None (At a v0 y) (At a v0 x)) <-> more name (meas M a w) x y) /\
     (den M w g (Lex None a x (OfInd y)) <-> more name (meas M a w) x y)) /\
  (forall a b x y,
     den M w g (ErC None (At b v0 y) (At a v0 x)) <->
     more (adj * name) (fun p => meas M (fst p) w (snd p)) (a, x) (b, y)) /\
  (forall a x q,
     den M w g (ErD None q (At a v0 x)) <-> AP_rel name q (meas M a w) x) /\
  (forall (std : Q) (x : name),
     ~ (exists Lc, forall m, pos Lc m x <-> AP_rel name std m x) /\
     (forall m, AP_rel name std m x -> pos (fun d => d <= std) m x) /\
     (exists m, pos (fun d => d <= std) m x /\ ~ AP_rel name std m x)).

(* Degrees on a scale of Kennedy and McNally's typology that no member of
   "boys" reaches: (34) p. 15 with degrees restricted to the scale. *)
Definition unreached {X : Type} (s : scale) (boys : X -> Prop) (m : X -> Q)
  (d : Q) : Prop := in_scale s d /\ forall x, boys x -> ~ d <= m x.

(* Statement 4.  (33)-(34) p. 15: "max undefined!".
   (a) On a scale without upper bound the maximum never exists.
   (b) Ours, over the Atlas scales: it exists exactly when the scale is
       upper closed and no boy reaches its top degree.
   (c) Ours: in that case the comparative is still never true, so the
       sentence is undefined or false on every scale. *)
Definition negative_island_statement : Prop :=
  (forall (X : Type) (boys : X -> Prop) (m : X -> Q),
     ~ exists d, is_max (fun d => forall x, boys x -> ~ d <= m x) d) /\
  (forall (X : Type) (s : scale) (boys : X -> Prop) (m : X -> Q),
     (forall x, boys x -> in_scale s (m x)) ->
     ((exists d, is_max (unreached s boys m) d) <->
      upper_closed s = true /\ forall x, boys x -> ~ AP_max X m x)) /\
  (forall (X : Type) (s : scale) (boys : X -> Prop) (m : X -> Q) (y : X),
     in_scale s (m y) ->
     ~ exists d, is_max (unreached s boys m) d /\ d < m y).

(* ------------------------------------------------------------------ *)
(* Part D.  What the poorer settings cannot say                        *)
(* ------------------------------------------------------------------ *)

(* Ours: contexts respect the scale; whoever is at least as tall as
   someone who counts as tall counts as tall ((67) p. 28). *)
Definition coherent (M : model) : Prop :=
  forall a w x y, cnt M a w x -> meas M a w x <= meas M a w y -> cnt M a w y.

(* f has truth conditions C in every coherent model.  Restricting to
   coherent models makes the negative results below stronger. *)
Definition expresses (f : lf) (C : forall M : model, World M -> Prop) : Prop :=
  forall M, coherent M -> forall w g, den M w g f <-> C M w.

(* (23a) and (23b) p. 12, for "exactly k pages longer than q". *)
Definition wide (k q : Q) : lf := ErD (Some k) q (Req (At Long v0 paper)).
Definition narrow (k q : Q) : lf := Req (ErD (Some k) q (At Long v0 paper)).

Fixpoint neg_free (f : lf) : Prop :=
  match f with
  | Neg _ => False
  | And f g | ErC _ f g => neg_free f /\ neg_free g
  | Req f | ErD _ _ f | Exactly _ f => neg_free f
  | _ => True
  end.

(* Ours: "must not be less than, and need not be other than". *)
Definition at_least_allowed (k q : Q) : lf :=
  And (Req (Neg (And (Neg (Lex None Long paper (OfDeg (q + k))))
                     (Neg (Lex (Some k) Long paper (OfDeg q))))))
      (Neg (Req (Neg (Lex (Some k) Long paper (OfDeg q))))).

(* The situation (22) p. 11: three permitted lengths, 15, 18 and 20. *)
Inductive sit := Sit1 | Sit2 | Sit3.
Definition m22 : model :=
  Model sit (fun _ => True) (fun _ _ _ => False)
    (fun _ w _ => match w with Sit1 => 15 | Sit2 => 18 | Sit3 => 20 end).

(* Statement 5.  Scope: (20)-(23) pp. 11-12, (51)-(52) p. 20.
   (a) In (22) the wide reading (23a) is true and the narrow (23b) false.
   (b) If some world meets the requirements, narrow entails wide; if none
       does, narrow is true and the maximum in wide is undefined.
   (c) Without degree abstraction no LF without negation has the wide
       reading.
   (d) Ours: with negation there is one that entails wide, and wide entails
       it when some permitted length is the shortest.
   (e) Ours: without a shortest permitted length wide can be true although
       no permitted length is 15, so the gloss "the minimum length required
       is 15" of (23a) assumes that there is a shortest one. *)
Definition scope_statement : Prop :=
  (forall w g, den m22 w g (wide 5 10) /\ ~ den m22 w g (narrow 5 10)) /\
  (forall k q M w g,
     ((exists w', acc M w') -> den M w g (narrow k q) -> den M w g (wide k q)) /\
     ((forall w', ~ acc M w') -> den M w g (narrow k q) /\ ~ den M w g (wide k q))) /\
  (forall s sg f k q, dap s = false -> lic s sg f -> neg_free f ->
     ~ expresses f (fun M w => den M w (fun _ => 0) (wide k q))) /\
  (forall k q M w g,
     lic (Setting true false false) (fun _ => Tall) (at_least_allowed k q) /\
     (den M w g (at_least_allowed k q) -> den M w g (wide k q)) /\
     ((exists w0, acc M w0 /\
         forall w', acc M w' -> meas M Long w0 paper <= meas M Long w' paper) ->
      den M w g (wide k q) -> den M w g (at_least_allowed k q))) /\
  (exists M w g, den M w g (wide 5 10) /\
     forall w', acc M w' -> ~ meas M Long w' paper == 15).

(* Statement 6.  Section 3.1.1, pp. 25-28: no degrees, as in Motu.
   (a) Whatever [-DSP] licenses has the same truth value in two models
       that differ only in the measure functions.
   (b) So it cannot express the comparative, comparison with a degree,
       the differential comparative or the measure phrase.
   (c) The Motu sentence (66) p. 27 entails the comparative in every
       coherent context that respects (66'b), and the comparative does
       not entail it.
   (d) If Mary is taller, some coherent context makes (66) true.  So the
       oddness of (66) with 2 m and 1.98 m, (63'b) p. 26, needs the extra
       restriction on contexts that p. 28 appeals to. *)
Definition motu (x y : name) : lf := And (Cnt Tall x) (Cnt Short y).
Definition short_not_tall (M : model) : Prop :=
  forall w x, cnt M Short w x -> ~ cnt M Tall w x.

Definition no_degrees_statement : Prop :=
  (forall s sg f, dsp s = false -> lic s sg f ->
     forall W ac ct ms ms' w g,
       den (Model W ac ct ms) w g f <-> den (Model W ac ct ms') w g f) /\
  (forall s sg f a x y q, dsp s = false -> lic s sg f -> x <> y ->
     ~ expresses f (fun M w => more name (meas M a w) x y) /\
     ~ expresses f (fun M w => AP_rel name q (meas M a w) x) /\
     ~ expresses f (fun M w => meas M a w x == meas M a w y + q) /\
     ~ expresses f (fun M w => meas M a w x == q)) /\
  (forall M w g x y, coherent M -> short_not_tall M ->
     den M w g (motu x y) -> more name (meas M Tall w) x y) /\
  (exists M w, coherent M /\ short_not_tall M /\
     more name (meas M Tall w) 0%nat 1%nat /\
     forall g, ~ den M w g (motu 0%nat 1%nat)) /\
  (forall (h : name -> Q) (x y : name), more name h x y ->
     exists M w, coherent M /\ short_not_tall M /\
       (forall z, meas M Tall w z == h z) /\ forall g, den M w g (motu x y)).

(* No degree is named. *)
Fixpoint nameless (f : lf) : Prop :=
  match f with
  | Lex _ _ _ (OfDeg _) | At _ (Ref _) _ | ErD _ _ _ | Exactly _ _ => False
  | Cnt _ _ | Lex _ _ _ (OfInd _) | At _ (Var _) _ => True
  | Neg f | Req f => nameless f
  | And f g | ErC _ f g => nameless f /\ nameless g
  end.

Definition shift (c : adj -> Q) (M : model) : model :=
  Model (World M) (acc M) (cnt M) (fun a w x => meas M a w x + c a).

(* Statement 7.  No overt degree phrase, [-DegPP], as in Russian,
   section 3.3, pp. 33-34.
   (a) A licensed sentence that names no degree cannot see where the scale
       of one adjective lies relative to that of another: moving each
       scale by its own constant changes nothing.  This covers any nesting
       of degree abstraction, negation and modals.
   (b) So it cannot express the subcomparative.
   (c) The measure phrase differs: every [+DSP] setting expresses its
       truth conditions, as "r more than q".  The gap in the MP column is
       one of structure, as p. 24 says, not of content. *)
Definition subcomparative_statement : Prop :=
  (forall s sg f c M w g g', degpp s = false -> lic s sg f -> nameless f ->
     (forall n, g' n == g n + c (sg n)) ->
     (den M w g f <-> den (shift c M) w g' f)) /\
  (forall s sg f a b x y, degpp s = false -> lic s sg f -> nameless f -> a <> b ->
     ~ expresses f (fun M w => meas M b w y < meas M a w x)) /\
  (forall s sg a x q r M w g, dsp s = true ->
     lic s sg (Lex (Some r) a x (OfDeg q)) /\
     (den M w g (Lex (Some r) a x (OfDeg q)) <->
      den M w g (Exactly (q + r) (At a v0 x)))).

(* ------------------------------------------------------------------ *)
(* Part E.  The tables                                                 *)
(* ------------------------------------------------------------------ *)

Inductive lang :=
| English | German | Bulgarian | HindiUrdu | Hungarian | Thai
| Romanian | Spanish | Guarani | Russian | Turkish
| Chinese | Japanese | Moore | Samoan | Yoruba | Motu.

Definition langs : list lang :=
  [English; German; Bulgarian; HindiUrdu; Hungarian; Thai;
   Romanian; Spanish; Guarani; Russian; Turkish;
   Chinese; Japanese; Moore; Samoan; Yoruba; Motu].

Inductive value := Yes | No | NA.

(* Table on pp. 37-38.  The bracketed "(no)" of Romanian and Spanish is No,
   as the paper takes it (p. 35).  Japanese CompDeg is printed as a percent
   sign; jp is what one puts in that cell. *)
Definition fact (jp : value) (l : lang) (c : con) : value :=
  match l with
  | English | German | Bulgarian | Hungarian | Thai => Yes
  | HindiUrdu => match c with NegIs | SubC => NA | _ => Yes end
  | Romanian | Spanish | Guarani | Russian =>
      match c with DegQ | MP | SubC => No | _ => Yes end
  | Turkish => match c with NegIs | SubC => NA | DegQ | MP => No | _ => Yes end
  | Chinese => match c with DiffC | CompDeg => Yes | _ => No end
  | Japanese => match c with DiffC => Yes | CompDeg => jp | _ => No end
  | Moore | Samoan | Yoruba =>
      match c with DiffC | CompDeg => Yes | NegIs | SubC => NA | _ => No end
  | Motu => match c with Scope | NegIs | SubC => NA | _ => No end
  end.

(* Table on pp. 39-40. *)
Definition assigned (l : lang) : setting :=
  match l with
  | English | German | Bulgarian | HindiUrdu | Hungarian | Thai =>
      Setting true true true
  | Romanian | Spanish | Guarani | Russian | Turkish => Setting true true false
  | Chinese | Japanese | Moore | Samoan | Yoruba => Setting true false false
  | Motu => Setting false false false
  end.

(* Every applicable cell of the row is as the setting predicts. *)
Definition fits (jp : value) (s : setting) (l : lang) : Prop :=
  forall c, match fact jp l c with
            | Yes => available s c
            | No => ~ available s c
            | NA => True
            end.

(* 2 x 2 counts (both, only first, only second, neither); "drop" leaves
   out a language with n/a in either column, otherwise n/a counts as no. *)
Definition is_yes (v : value) : bool := match v with Yes => true | _ => false end.
Definition is_na (v : value) : bool := match v with NA => true | _ => false end.
Definition cell (jp : value) (drop : bool) (c1 c2 : con) (b1 b2 : bool) : nat :=
  length (filter (fun l =>
    negb (drop && (is_na (fact jp l c1) || is_na (fact jp l c2))) &&
    Bool.eqb (is_yes (fact jp l c1)) b1 && Bool.eqb (is_yes (fact jp l c2)) b2)
    langs).

Fixpoint choose (n k : nat) : N :=
  match n, k with
  | _, O => 1%N
  | O, S _ => 0%N
  | S n', S k' => (choose n' k' + choose n' (S k'))%N
  end.

(* Fisher's exact test, two-sided: the total weight of the tables with the
   same margins that are no more probable than the observed one, and the
   weight of all of them. *)
Definition fisher (jp : value) (drop : bool) (c1 c2 : con) : N * N :=
  let a := cell jp drop c1 c2 true true in
  let b := cell jp drop c1 c2 true false in
  let c := cell jp drop c1 c2 false true in
  let d := cell jp drop c1 c2 false false in
  let wt x := (choose (a + b) x * choose (c + d) (a + c - x))%N in
  (fold_right N.add 0%N
     (map (fun x => if (wt x <=? wt a)%N then wt x else 0%N) (seq 0 (S (a + c)))),
   choose (a + b + c + d) (a + c)).

(* The square of the phi coefficient. *)
Definition phi2 (jp : value) (c1 c2 : con) : Q :=
  let n b1 b2 := inject_Z (Z.of_nat (cell jp true c1 c2 b1 b2)) in
  let a := n true true in let b := n true false in
  let c := n false true in let d := n false false in
  (a * d - b * c) * (a * d - b * c) / ((a + b) * (c + d) * (a + c) * (b + d)).

(* Statement 8.  The tables of pp. 37-40.
   (a) Every assigned setting is admissible, and all four admissible
       settings are attested.
   (b) If the Japanese CompDeg cell is "yes" or left open, the assigned
       setting is the only admissible one that fits the row, for each of
       the seventeen languages.
   (c) If it is "no", which p. 36 says is the value used, this holds for
       the other sixteen, and no setting at all fits Japanese.
   (d) The dependencies of p. 37 hold in the table.
   (e) phi = 0.685 for DiffC and CompDeg (footnote 14, p. 38) comes out
       with the value "no"; with "yes" phi is 1.
   (f) (88) p. 38 prints p < 0.01 for Scope and NegIs.  If n/a languages
       are left out, p is 1/55.  If n/a counts as "no", p < 0.01. *)
Definition table_statement : Prop :=
  (forall l, admissible (assigned l)) /\
  (forall s, admissible s -> exists l, assigned l = s) /\
  (forall jp l s, jp <> No -> admissible s -> (fits jp s l <-> s = assigned l)) /\
  (forall l s, l <> Japanese -> admissible s -> (fits No s l <-> s = assigned l)) /\
  (forall s, ~ fits No s Japanese) /\
  (forall jp l,
     (fact jp l Scope = Yes \/ fact jp l DegQ = Yes -> fact jp l DiffC = Yes) /\
     (fact jp l SubC = Yes -> fact jp l Scope = Yes)) /\
  ((6845 # 10000) * (6845 # 10000) < phi2 No DiffC CompDeg /\
   phi2 No DiffC CompDeg < (6855 # 10000) * (6855 # 10000) /\
   phi2 Yes DiffC CompDeg == 1) /\
  (fisher No true Scope NegIs = (1%N, 55%N) /\
   (100 * fst (fisher No false Scope NegIs) < snd (fisher No false Scope NegIs))%N).
