(* ScalarSpec.v -- statements only.  Proofs are in ScalarProofs.v.

   Source: G. Chierchia (2004), "Scalar Implicatures, Polarity Phenomena,
   and the Syntax/Pragmatics Interface", in A. Belletti (ed.), Structures
   and Beyond, Oxford University Press.  Read in the 51-page manuscript
   version (revised May 2002); page numbers are those of that manuscript,
   examples are cited by the paper's numbers, "A(n)" is item (n) of the
   Appendix (pp. 46-49).

   Atlas cores reused (pinned at bbd0721):
     atlas/model_theoretic/GQ_Properties.v   eset, sub, eqset, inter, compl,
                                             empty; determiners every, some,
                                             no, exactly; MonUp, MonDown,
                                             Persistent, AntiPersistent
     atlas/pragmatics/Horn1984.v             q_content, knows, competent,
                                             Numerals.lower, Numerals.q_reading

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Require GQ_Properties.
Require Horn1984.

Module GQ := GQ_Properties.
Module H := Horn1984.

(* ------------------------------------------------------------------ *)
(* Part A.  The fragment: lexical items and functional application,    *)
(* at all types that "end in t" (fn. 4, p. 4; fn. 16, p. 19).          *)
(* ------------------------------------------------------------------ *)

Inductive ty : Type := T | Fn (a b : ty).

Section Fragment.
Context {I : Type}.

(* Ours: a proposition is a set of indices, as an Atlas eset.  An index
   is a world, or a pair of an individual and a world when the sentence
   has a free variable (the "slight abuse" of A(5), p. 47). *)
Definition prop : Type := @GQ.eset I.

Fixpoint den (a : ty) : Type :=
  match a with T => prop | Fn a b => den a -> den b end.

(* fn. 16, p. 19: Boolean operators generalised pointwise. *)
Fixpoint conj (a : ty) : den a -> den a -> den a :=
  match a return den a -> den a -> den a with
  | T => fun p q => GQ.inter p q
  | Fn a b => fun f g x => conj b (f x) (g x)
  end.
Fixpoint neg (a : ty) : den a -> den a :=
  match a return den a -> den a with
  | T => fun p => GQ.compl p
  | Fn a b => fun f x => neg b (f x)
  end.
Fixpoint bot (a : ty) : den a :=
  match a return den a with
  | T => GQ.empty
  | Fn a b => fun _ => bot b
  end.

(* A lexical item carries its value and the other members of its scale
   (A(1a), p. 46); a non-scalar item has no scale mates. *)
Inductive expr : ty -> Type :=
| Lex : forall a, den a -> list (den a) -> expr a
| App : forall a b, expr (Fn a b) -> expr a -> expr b.

(* The plain value ||a|| (section 3.1, p. 17). *)
Fixpoint plain {a : ty} (e : expr a) : den a :=
  match e in expr a return den a with
  | Lex _ v _ => v
  | App _ _ f g => (plain f) (plain g)
  end.

(* A(1), p. 46: the alternatives ||a||^ALT.  "Is a singleton" is read as
   "is a one-element list" (ours). *)
Fixpoint alt {a : ty} (e : expr a) : list (den a) :=
  match e in expr a return list (den a) with
  | Lex _ v ms => v :: ms
  | App _ _ f g =>
      match alt f with
      | [_] => map (plain f) (alt g)
      | fs => map (fun h => h (plain g)) fs
      end
  end.

Variable dom : list I.

(* Entailment, generalised to all types (fn. 4, p. 4).  At type t it is
   the Atlas inclusion of sets relative to the list of indices. *)
Fixpoint le (a : ty) : den a -> den a -> Prop :=
  match a return den a -> den a -> Prop with
  | T => fun p q => GQ.sub dom p q
  | Fn a b => fun f g => forall x, le b (f x) (g x)
  end.
Definition eqv (a : ty) (x y : den a) : Prop := le a x y /\ le a y x.
(* "entails and not vice versa" (A(2), p. 46). *)
Definition sle (a : ty) (x y : den a) : Prop := le a x y /\ ~ le a y x.

(* p. 9-10: f is DE iff f(A) entails f(B) whenever B is included in A. *)
Definition DE (a b : ty) (f : den a -> den b) : Prop :=
  forall x y, le a x y -> le b (f y) (f x).
(* Ours: the paper's rule only asks whether a function is DE. *)
Definition UE (a b : ty) (f : den a -> den b) : Prop :=
  forall x y, le a x y -> le b (f x) (f y).

(* A(2), p. 46-47: S_tgt(A) is the weakest member of A that entails tgt
   and not vice versa, and the contradiction if there is none.  A
   relation, because "the weakest" is fixed only up to equivalence. *)
Definition weakest_stronger (a : ty) (tgt : den a) (A : list (den a))
    (s : den a) : Prop :=
  In s A /\ sle a s tgt /\ forall s', In s' A -> sle a s' tgt -> le a s' s.
Definition isS (a : ty) (tgt : den a) (A : list (den a)) (s : den a) : Prop :=
  weakest_stronger a tgt A s \/
  ((forall s', ~ weakest_stronger a tgt A s') /\ s = bot a).

(* A(3), p. 47: the admissible strong meanings ||a||^s, the smallest set
   closed under B (base), KR (Krifka's rule, (75) p. 18) and SA (Strong
   Application, final version (84) p. 21). *)
Inductive strong : forall a : ty, expr a -> den a -> Prop :=
| sB : forall a v ms, strong a (Lex a v ms) v
| sKR : forall (e : expr T) (x s : prop),
    strong T e x -> isS T (plain e) (alt e) s ->
    strong T e (conj T x (neg T s))
| sSA1 : forall a b (f : expr (Fn a b)) (g : expr a) fv gv,
    ~ DE a b (plain f) -> strong (Fn a b) f fv -> strong a g gv ->
    strong b (App a b f g) (fv gv)
| sSA2 : forall a b (f : expr (Fn a b)) (g : expr a) fv s,
    DE a b (plain f) -> strong (Fn a b) f fv ->
    isS b (plain f (plain g)) (map (plain f) (alt g)) s ->
    strong b (App a b f g) (conj b (fv (plain g)) (neg b s)).

(* Ours, after pp. 4-5 ((7), (9), (10)) and the alternatives the paper
   gives for the global view in (14), (22), (26): the global computation
   applies Krifka's rule once, to the plain value of the root sentence. *)
Definition global (e : expr T) (v : prop) : Prop :=
  exists s, isS T (plain e) (alt e) s /\ v = conj T (plain e) (neg T s).

(* Ours: every function in the tree is DE or UE. *)
Fixpoint monotone_tree {a : ty} (e : expr a) : Prop :=
  match e with
  | Lex _ _ _ => True
  | App a b f g =>
      (DE a b (plain f) \/ UE a b (plain f)) /\
      monotone_tree f /\ monotone_tree g
  end.

End Fragment.

Arguments Lex {I} a _ _.
Arguments App {I a b} _ _.
Arguments strong {I} dom {a} _ _.
Arguments monotone_tree {I} dom {a} _.

(* ------------------------------------------------------------------ *)
(* Part B.  Lexical items used in the statements.                      *)
(* ------------------------------------------------------------------ *)

Definition orv {I : Type} (p q : I -> bool) : I -> bool := fun i => p i || q i.

(* (5), p. 3: the scale <or, and>. *)
Definition OR {I : Type} : @expr I (Fn T (Fn T T)) :=
  Lex (Fn T (Fn T T)) orv [GQ.inter].
Definition AND {I : Type} : @expr I (Fn T (Fn T T)) :=
  Lex (Fn T (Fn T T)) GQ.inter [orv].
Definition NOT {I : Type} : @expr I (Fn T T) := Lex (Fn T T) GQ.compl [].

(* Ours: an Atlas determiner as a function on open propositions.  An
   index is a pair (individual, world); the determiner binds the
   individual. *)
Definition liftD {U W : Type} (d : @GQ.determiner U)
    (R S : U * W -> bool) : U * W -> bool :=
  fun i => d (fun x => R (x, snd i)) (fun x => S (x, snd i)).

(* p. 19, (78): belief as truth in all accessible worlds. *)
Definition bel {I : Type} (acc : I -> list I) (p : I -> bool) : I -> bool :=
  fun i => forallb p (acc i).

(* (5c), p. 4; (8)-(10), pp. 4-5: numerals in the "at least" sense.  The
   index is the count.  numeral lo k n is the numeral n with the scale
   lo, lo+1, ..., lo+k-1 selected ((99a), p. 25). *)
Definition num (n : nat) : nat -> bool := fun c => n <=? c.
Definition numeral (lo k n : nat) : @expr nat T :=
  Lex T (num n) (map num (seq lo k)).

(* Tables for the models (ours). *)
Definition I2 : Type := (nat * nat)%type.
Definition tab (l : list (nat * nat)) : I2 -> bool :=
  fun i => existsb (fun j => Nat.eqb (fst i) (fst j) && Nat.eqb (snd i) (snd j)) l.
Definition allp : I2 -> bool := fun _ => true.

(* Model A, for (25)/(95): three students, three worlds.
   world 0: 0 and 1 smoke only, 2 smokes and drinks;
   world 1: 0 smokes only, 1 smokes and drinks, 2 does neither;
   world 2: 0 and 1 smoke and drink, 2 smokes only. *)
Definition EA : list nat := [0;1;2].
Definition domA : list I2 := list_prod EA [0;1;2].
Definition smokeA := tab [(0,0);(1,0);(2,0); (0,1);(1,1); (0,2);(1,2);(2,2)].
Definition drinkA := tab [(2,0); (1,1); (0,2);(1,2)].
Definition EX2 : @expr I2 (Fn T (Fn T T)) :=
  Lex (Fn T (Fn T T)) (liftD (GQ.exactly EA 2)) [].
(* (95a), p. 24: exactly two students smoke or drink. *)
Definition s95 : @expr I2 T :=
  App (App EX2 (Lex T allp [])) (App (App OR (Lex T smokeA [])) (Lex T drinkA [])).
(* (95b), p. 24. *)
Definition strong95 : I2 -> bool :=
  liftD (GQ.exactly EA 2) allp
    (GQ.inter (orv smokeA drinkA) (GQ.compl (GQ.inter smokeA drinkA))).

(* Model B, for A(5)/(77) and (35): two individuals, four worlds.
   world 0: 0 does the first only; world 1: 0 does both;
   world 2: 0 does the first only, 1 the second only; world 3: both do both. *)
Definition EB : list nat := [0;1].
Definition domB : list I2 := list_prod EB [0;1;2;3].
Definition firstB := tab [(0,0);(0,1);(0,2);(0,3);(1,3)].
Definition secondB := tab [(0,1);(1,2);(0,3);(1,3)].
Definition creditB := tab [(0,0);(0,2);(1,2);(0,3);(1,3)].
Definition vpB : @expr I2 T :=
  App (App OR (Lex T firstB [])) (Lex T secondB []).
Definition orB : I2 -> bool := orv firstB secondB.
Definition xorB : I2 -> bool :=
  GQ.inter orB (GQ.compl (GQ.inter firstB secondB)).

(* Model C, for A(8)/(86)-(87): two individuals, four worlds; 59, 60, 61
   are "lives to be (at least) n".
   world 0: 0 smokes and drinks and reaches 59; 1 smokes only and reaches 61;
   world 1: 0 smokes and drinks and reaches 60;
   world 2: 0 smokes only, reaches nothing; world 3: nobody smokes or drinks. *)
Definition EC : list nat := [0;1].
Definition domC : list I2 := list_prod EC [0;1;2;3].
Definition smokeC := tab [(0,0);(1,0);(0,1);(0,2)].
Definition drinkC := tab [(0,0);(0,1)].
Definition a59 := tab [(0,0);(1,0);(0,1)].
Definition a60 := tab [(1,0);(0,1)].
Definition a61 := tab [(1,0)].
Definition NOc : (I2 -> bool) -> (I2 -> bool) -> I2 -> bool := liftD (GQ.no EC).
Definition SOMEc : (I2 -> bool) -> (I2 -> bool) -> I2 -> bool := liftD (GQ.some EC).
(* A(8), p. 49: nobody that smokes and drinks gets to be 60. *)
Definition s8 : @expr I2 T :=
  App (App (Lex (Fn T (Fn T T)) NOc [])
           (App (App AND (Lex T smokeC [])) (Lex T drinkC [])))
      (Lex T a60 [a59; a61]).

(* ------------------------------------------------------------------ *)
(* Part C.  Domain widening (section 4.2, pp. 30-32).                  *)
(* ------------------------------------------------------------------ *)

(* some_D(P)(Q): the Atlas "some" with the list D as its universe. *)
Definition someD {U W : Type} (D : list U) (P Q : W -> U -> bool) : W -> bool :=
  fun w => GQ.some D (P w) (Q w).
(* (112), p. 30: every g in Delta is increasing at D. *)
Definition widening {U : Type} (Delta : list (list U -> list U)) (D : list U) : Prop :=
  forall g, In g Delta -> incl D (g D).
(* (114b), (115b): universal closure over the domain expansions, for an
   NPI in the context C. *)
Definition closure {U W : Type} (Delta : list (list U -> list U)) (D : list U)
    (C : (W -> bool) -> W -> bool) (P Q : W -> U -> bool) : W -> bool :=
  fun w => forallb (fun g => C (someD (g D) P Q) w) Delta.
(* (116), p. 31: the closure is defined iff it entails the sentence with
   the plain indefinite. *)
Definition licensed {U W : Type} (Ws : list W) (Delta : list (list U -> list U))
    (D : list U) (C : (W -> bool) -> W -> bool) (P Q : W -> U -> bool) : Prop :=
  GQ.sub Ws (closure Delta D C P Q) (C (someD D P Q)).

(* Model D, for (122), (125)-(127), p. 34-36: two people, potato 0 in the
   domain D and potato 1 only in the widened domain, four worlds.
   world 0: nobody has a potato; world 1: person 0 has potato 0;
   world 2: both have potato 0; world 3: both have potato 1 only. *)
Definition ED : list nat := [0;1].
Definition domD : list I2 := list_prod ED [0;1;2;3].
Definition DD : list nat := [0].
Definition DeltaD : list (list nat -> list nat) := [fun l => l; fun l => l ++ [1]].
Definition hasQ : I2 -> nat -> bool :=
  fun i y => existsb (fun t => Nat.eqb (fst i) (fst (fst t)) && Nat.eqb y (snd (fst t))
                               && Nat.eqb (snd i) (snd t))
                     [((0,0),1); ((0,0),2); ((1,0),2); ((0,1),3); ((1,1),3)].
Definition hasD (Dl : list nat) : I2 -> bool := someD Dl (fun _ _ => true) hasQ.
Definition EVERYd := liftD (W := nat) (GQ.every ED).
Definition SOMEd := liftD (W := nat) (GQ.some ED).

(* ================================================================== *)
(* The statements.                                                     *)
(* ================================================================== *)

(* Statement 1.  The Strength Condition (section 3.1, p. 19: "the strong
   value cannot become weaker than the plain value"; p. 21: "making sure
   that the strengthened value remains indeed stronger").
   (a) General: if every function in the tree is DE or UE, every
       admissible strong meaning entails the plain meaning, at every type.
   (b) The reason for the two cases of (80)/(84), pp. 20-21: a strong
       meaning of the argument gives a stronger result under a UE
       function and a result entailed by the plain one under a DE
       function ((78)-(79), pp. 19-20).
   (c) The condition "DE or UE" cannot be dropped: in model A the strong
       meaning (95b) of "exactly two students smoke or drink" and its
       plain meaning (95c) are independent, as the paper says on p. 24. *)
Definition strength_condition_statement : Prop :=
  (forall (I : Type) (dom : list I) (a : ty) (e : @expr I a) (v : den a),
     monotone_tree dom e -> strong dom e v -> le dom a v (plain e)) /\
  (forall (I : Type) (dom : list I) (a b : ty)
          (f : @expr I (Fn a b)) (g : @expr I a) (gv : den a),
     monotone_tree dom g -> strong dom g gv ->
     (UE dom a b (plain f) -> le dom b (plain f gv) (plain f (plain g))) /\
     (DE dom a b (plain f) -> le dom b (plain f (plain g)) (plain f gv))) /\
  (strong domA s95 strong95 /\
   ~ le domA T strong95 (plain s95) /\ ~ le domA T (plain s95) strong95 /\
   ~ monotone_tree domA s95).

(* Statement 2.  What happens in a DE context (section 2.3, pp. 14-16;
   (84), p. 21; "flip-flop", p. 28; fn. 17, p. 21).
   (i)  General: under a DE function every strong meaning is the function
        applied to the PLAIN argument, with the alternatives recomputed
        (and possibly Krifka's rule at the root).  No strong meaning of
        the argument survives.
   (ii) For a scale <w, s> with s the stronger item and DE functions f1,
        f2 without scale mates: unembedded, w has the plain and the
        "w and not s" meaning ((73a), (75)); under f1 the weak item gets
        no implicature ((6), p. 48; "last becomes first", p. 36); the
        strong item gets the indirect implicature "not f1(w)" ((64),
        (81)-(83)); under f1(f2(.)) the weak item gets its implicature
        back (A(7), p. 48; (108), p. 28).
   (iii) Negation is DE and meets the two side conditions of (ii). *)
Definition de_recalibration_statement : Prop :=
  forall (I : Type) (dom : list I),
  (forall (a : ty) (fe : @expr I (Fn a T)) (g : @expr I a) (v : I -> bool),
     DE dom a T (plain fe) -> strong dom (App fe g) v ->
     exists fv s, strong dom fe fv /\
       isS dom T (plain fe (plain g)) (map (plain fe) (alt g)) s /\
       (GQ.eqset dom v (GQ.inter (fv (plain g)) (GQ.compl s)) \/
        exists s', isS dom T (plain fe (plain g)) (alt (App fe g)) s' /\
          GQ.eqset dom v
            (GQ.inter (GQ.inter (fv (plain g)) (GQ.compl s)) (GQ.compl s')))) /\
  (forall (f1 f2 : (I -> bool) -> I -> bool) (w s : I -> bool),
     DE dom T T f1 -> DE dom T T f2 -> sle dom T s w ->
     let F1 := Lex (Fn T T) f1 [] in
     let F2 := Lex (Fn T T) f2 [] in
     let weak := Lex T w [s] in
     let strg := Lex T s [w] in
     strong dom weak w /\ strong dom weak (GQ.inter w (GQ.compl s)) /\
     (exists v, strong dom (App F1 weak) v) /\
     (forall v, strong dom (App F1 weak) v -> GQ.eqset dom v (f1 w)) /\
     (~ le dom T (f1 s) (f1 w) ->
        (exists v, strong dom (App F1 strg) v) /\
        forall v, strong dom (App F1 strg) v ->
          GQ.eqset dom v (GQ.inter (f1 s) (GQ.compl (f1 w)))) /\
     (~ le dom T (f1 (f2 w)) (f1 (f2 s)) ->
        (exists v, strong dom (App F1 (App F2 weak)) v) /\
        forall v, strong dom (App F1 (App F2 weak)) v ->
          GQ.eqset dom v (GQ.inter (f1 (f2 w)) (GQ.compl (f1 (f2 s)))))) /\
  (DE dom T T (@GQ.compl I) /\
   forall w s : I -> bool, sle dom T s w ->
     ~ le dom T (GQ.compl s) (GQ.compl w) /\
     ~ le dom T (GQ.compl (GQ.compl w)) (GQ.compl (GQ.compl s)) /\
     (forall v, strong dom (App NOT (Lex T s [w])) v ->
        GQ.eqset dom v (fun i => negb (s i) && w i)) /\
     (forall v, strong dom (App NOT (App NOT (Lex T w [s]))) v ->
        GQ.eqset dom v (fun i => w i && negb (s i)))).

(* Statement 3.  Bridge to the Atlas determiner core (the paper's
   relational determiners, (31) p. 10; restriction and scope, (33)-(35)).
   (i)   Preserved: for a determiner lifted to open propositions, the
         paper's DE (resp. our UE) in the scope is the Atlas MonDown
         (MonUp), and in the restriction the Atlas AntiPersistent
         (Persistent).
   (ii)  The hypotheses are met by the Atlas every, no, some.
   (iii) Separating example: the Atlas "exactly 2" is neither, on E5.
   (iv)  Consequence for the recursion, (54b)/(55b), p. 14: with the
         Atlas "no" and a scale <w, s> in its scope, every strong meaning
         of "no R is s" is "no R is s and some R is w", and "no R is w"
         has only its plain meaning. *)
Definition determiner_bridge_statement : Prop :=
  (forall (U W : Type) (E : list U) (Ws : list W) (d : @GQ.determiner U),
     E <> [] -> Ws <> [] ->
     let dom := list_prod E Ws in
     (GQ.MonUp E d <-> forall R, UE dom T T (liftD d R)) /\
     (GQ.MonDown E d <-> forall R, DE dom T T (liftD d R)) /\
     (GQ.Persistent E d <-> UE dom T (Fn T T) (liftD d)) /\
     (GQ.AntiPersistent E d <-> DE dom T (Fn T T) (liftD d))) /\
  (forall (U W : Type) (E : list U) (Ws : list W),
     let dom := list_prod E Ws in
     (DE dom T (Fn T T) (liftD (GQ.every E)) /\
      forall R, UE dom T T (liftD (GQ.every E) R)) /\
     (DE dom T (Fn T T) (liftD (GQ.no E)) /\
      forall R, DE dom T T (liftD (GQ.no E) R)) /\
     (UE dom T (Fn T T) (liftD (GQ.some E)) /\
      forall R, UE dom T T (liftD (GQ.some E) R))) /\
  (forall (W : Type) (Ws : list W), Ws <> [] ->
     let dom := list_prod GQ.E5 Ws in
     ~ (forall R, UE dom T T (liftD (GQ.exactly GQ.E5 2) R)) /\
     ~ (forall R, DE dom T T (liftD (GQ.exactly GQ.E5 2) R))) /\
  (forall (U W : Type) (E : list U) (Ws : list W) (R w s : U * W -> bool),
     let dom := list_prod E Ws in
     sle dom T s w ->
     ~ le dom T (liftD (GQ.no E) R s) (liftD (GQ.no E) R w) ->
     let NO1 := Lex (Fn T T) (liftD (GQ.no E) R) [] in
     (exists v, strong dom (App NO1 (Lex T s [w])) v) /\
     (forall v, strong dom (App NO1 (Lex T s [w])) v ->
        GQ.eqset dom v
          (fun i => liftD (GQ.no E) R s i && liftD (GQ.some E) R w i)) /\
     (forall v, strong dom (App NO1 (Lex T w [s])) v ->
        GQ.eqset dom v (liftD (GQ.no E) R w))).

(* Statement 4.  The paper's quantifier examples, in models B and C.
   (35c), p. 10: "every student wrote a squib or made a presentation"
     has the strong meaning "every student did exactly one", strictly
     stronger than the plain one.
   (35a), p. 10: "every student who wrote a squib or made a presentation
     got extra credit": every strong meaning is the plain meaning, which
     differs from the reading with an exclusive restriction.  (Here
     "every" is entered without scale mates; it is the top of its scale.)
   A(8), p. 49, and (86)-(87), p. 22: the derivation of "nobody that
     smokes and drinks gets to be 60" goes through in model C and gives
     (8l); the result is strictly stronger than the plain meaning. *)
Definition quantifier_examples_statement : Prop :=
  (let everyone : @expr I2 (Fn T T) :=
     Lex (Fn T T) (liftD (GQ.every EB) allp) [liftD (GQ.some EB) allp] in
   let r := liftD (GQ.every EB) allp xorB in
   strong domB (App everyone vpB) r /\
   sle domB T r (plain (App everyone vpB))) /\
  (let EVERY : @expr I2 (Fn T (Fn T T)) :=
     Lex (Fn T (Fn T T)) (liftD (GQ.every EB)) [] in
   let e := App (App EVERY vpB) (Lex T creditB []) in
   (exists v, strong domB e v) /\
   (forall v, strong domB e v -> GQ.eqset domB v (plain e)) /\
   ~ GQ.eqset domB (plain e) (liftD (GQ.every EB) xorB creditB)) /\
  (let both := GQ.inter smokeC drinkC in
   let either := orv smokeC drinkC in
   let r8 := GQ.inter (GQ.inter (NOc both a60) (GQ.compl (NOc either a60)))
                      (GQ.compl (NOc both a59)) in
   strong domC s8 r8 /\
   GQ.eqset domC r8
     (fun i => NOc both a60 i && SOMEc either a60 i && SOMEc both a59 i) /\
   sle domC T r8 (plain s8)).

(* Statement 5.  Local against global (section 2.1, pp. 5-8).
   (a) "John believes that some students are waiting", (12)-(14), p. 6,
       for any scale <w, s>.  The local strong meaning is knowledge of
       Horn's Q-content; the global one is the Q-content of the two
       knowledge claims (knows, q_content, competent are the Atlas
       definitions).  Local entails global where the belief state is not
       empty; global entails local where the believer is competent about
       the stronger alternative.
   (b) Neither condition can be dropped (ours).
   (c) (21)-(22), p. 7, with "or" entered without scale mates as in the
       paper: the local meaning is "m or (w and not s)"; every global
       value is the plain meaning or entails "not m"; so no global value
       is the local one as soon as m is true somewhere and "s and not m"
       is true somewhere.
   (d) (25)-(26), p. 8: in model A the global computation adds nothing to
       "exactly two students smoke or drink", and the local strong
       meaning differs from the plain one.
   (e) When they agree (p. 15, on (57)-(58)): under one DE function
       without scale mates, the strong meanings are the global values. *)
Definition local_global_statement : Prop :=
  (forall (I : Type) (dom : list I) (acc : I -> list I) (w s : I -> bool),
     let e := App (Lex (Fn T T) (bel acc) []) (Lex T w [s]) in
     let loc := bel acc (GQ.inter w (GQ.compl s)) in
     let glb := GQ.inter (bel acc w) (GQ.compl (bel acc s)) in
     let K := fun (i : I) (p : I -> Prop) => H.knows I (fun j => In j (acc i)) p in
     (sle dom T s w -> ~ DE dom T T (bel acc) -> strong dom e loc) /\
     (sle dom T (bel acc s) (bel acc w) -> global dom e glb) /\
     (forall i, loc i = true <->
                K i (fun j => H.q_content (w j = true) (s j = true))) /\
     (forall i, glb i = true <->
                H.q_content (K i (fun j => w j = true)) (K i (fun j => s j = true))) /\
     (forall i, acc i <> [] -> loc i = true -> glb i = true) /\
     (forall i, glb i = true ->
        H.competent I (fun j => In j (acc i)) (fun j => s j = true) ->
        loc i = true)) /\
  (let acc := fun i : nat => match i with 0 => [1;2] | _ => [] end in
   let w := fun _ : nat => true in
   let s := Nat.eqb 1 in
   let loc := bel acc (GQ.inter w (GQ.compl s)) in
   let glb := GQ.inter (bel acc w) (GQ.compl (bel acc s)) in
   glb 0 = true /\ loc 0 = false /\ loc 3 = true /\ glb 3 = false) /\
  (forall (I : Type) (dom : list I) (m w s : I -> bool),
     let e := App (App (Lex (Fn T (Fn T T)) orv []) (Lex T m [])) (Lex T w [s]) in
     let loc := orv m (GQ.inter w (GQ.compl s)) in
     sle dom T s w ->
     (~ DE dom T (Fn T T) (@orv I) -> ~ DE dom T T (orv m) -> strong dom e loc) /\
     (forall v, global dom e v ->
        GQ.eqset dom v (orv m w) \/ le dom T v (GQ.compl m)) /\
     (forall i j, In i dom -> In j dom ->
        m i = true -> m j = false -> s j = true ->
        forall v, global dom e v -> ~ GQ.eqset dom v loc)) /\
  ((forall v, global domA s95 v -> GQ.eqset domA v (plain s95)) /\
   ~ GQ.eqset domA strong95 (plain s95)) /\
  (forall (I : Type) (dom : list I) (a : ty) (f : @den I a -> I -> bool)
          (g : @expr I a),
     DE dom a T f ->
     let e := App (Lex (Fn a T) f []) g in
     (forall v, strong dom e v -> exists v', global dom e v' /\ GQ.eqset dom v v') /\
     (forall v', global dom e v' -> strong dom e v')).

(* Statement 6.  Bridge to the Atlas core for Horn 1984 (scales, (3)-(5)
   pp. 3-4; numerals, (8)-(10) pp. 4-5 and (16) p. 6; numerals under
   negation, (66)-(68) p. 15; scale truncation, (99)-(100) p. 25).
   (i)   The numeral scale is the Atlas one.
   (ii)  Preserved: on a scale <w, s>, a strong meaning of w is the plain
         one or Horn's Q-content of w and s; the latter exists.
   (iii) Direct: the numeral n has a strong meaning that is the Atlas
         two-sided reading of n.
   (iv)  Indirect: every strong meaning of "not n+1" is the Atlas
         two-sided reading of n, the next lower numeral.
   (v)   If the selected scale starts at n+1, "not n+1" has only its
         plain meaning.
   (vi)  Separating: the strong meaning of "not n+1" is not the negation
         of the two-sided reading of n+1 (it is false at n+2). *)
Definition horn_scales_statement : Prop :=
  (forall n c, num n c = true <-> H.Numerals.lower n c) /\
  (forall (I : Type) (dom : list I) (w s : I -> bool),
     sle dom T s w ->
     (forall v, strong dom (Lex T w [s]) v ->
        GQ.eqset dom v w \/
        forall i, In i dom -> (v i = true <-> H.q_content (w i = true) (s i = true))) /\
     (exists v, strong dom (Lex T w [s]) v /\
        forall i, v i = true <-> H.q_content (w i = true) (s i = true))) /\
  (forall N n, n < N ->
     let dom := seq 0 (S N) in
     exists v, strong dom (numeral 0 (S N) n) v /\
       forall c, In c dom -> (v c = true <-> H.Numerals.q_reading n c)) /\
  (forall N n, S n <= N ->
     let dom := seq 0 (S N) in
     (exists v, strong dom (App NOT (numeral 0 (S N) (S n))) v) /\
     (forall v, strong dom (App NOT (numeral 0 (S N) (S n))) v ->
        forall c, In c dom -> (v c = true <-> H.Numerals.q_reading n c))) /\
  (forall N n k, S n <= N ->
     let dom := seq 0 (S N) in
     forall v, strong dom (App NOT (numeral (S n) k (S n))) v ->
       forall c, In c dom -> (v c = true <-> ~ H.Numerals.lower (S n) c)) /\
  (forall N n, S (S n) <= N ->
     let dom := seq 0 (S N) in
     forall v, strong dom (App NOT (numeral 0 (S N) (S n))) v ->
       v (S (S n)) = false /\ ~ H.Numerals.q_reading (S n) (S (S n))).

(* Statement 7.  The link with negative polarity items (section 4.2,
   (103)-(104) p. 27, (112)-(118) pp. 30-32; section 4.3, (122),
   (125)-(127), pp. 34-36).
   (a) General.  Widening weakens an existential ((103)); in a DE context
       the closure (116) is defined; in a UE context the plain sentence
       entails the closure ((114c) entails (114b)).
   (b) Ours, on p. 31 ("the only extension of D to be considered will be
       D itself"): if some expansion in Delta leaves D unchanged, (116)
       as printed is met in every context, and if all do, the closure is
       equivalent to the plain sentence in every context.
   (c) (114)-(115), p. 30, in a two-world model: with one proper
       expansion the positive sentence is not licensed and the negated
       one is, with strict strengthening; adding the identity expansion
       licenses the positive sentence.
   (d) Intervention, in model D.  The recursion gives (125a) as a strong
       meaning of "it is not the case that everyone has some potatoes";
       the closure (126) entails the plain meaning ((116) is met) and
       does not entail (125a) ((127) fails).  With "someone" in place of
       "everyone" the competitor has a strong meaning equivalent to its
       plain one and the closure entails it ((130), p. 36). *)
Definition npi_statement : Prop :=
  (forall (U W : Type) (Ws : list W) (Delta : list (list U -> list U))
          (D : list U) (P Q : W -> U -> bool) (C : (W -> bool) -> W -> bool),
     widening Delta D ->
     (forall g, In g Delta -> GQ.sub Ws (someD D P Q) (someD (g D) P Q)) /\
     (DE Ws T T C -> Delta <> [] -> licensed Ws Delta D C P Q) /\
     (UE Ws T T C -> GQ.sub Ws (C (someD D P Q)) (closure Delta D C P Q)) /\
     ((exists g, In g Delta /\ g D = D) -> licensed Ws Delta D C P Q) /\
     (Delta <> [] -> (forall g, In g Delta -> g D = D) ->
        GQ.eqset Ws (closure Delta D C P Q) (C (someD D P Q)))) /\
  (let Ws := [0;1] in
   let D := [0] in
   let gw := fun l : list nat => l ++ [1] in
   let man := fun (_ _ : nat) => true in
   let walked := fun w u : nat => Nat.eqb w 0 && Nat.eqb u 1 in
   let pos := fun p : nat -> bool => p in
   ~ licensed Ws [gw] D pos man walked /\
   licensed Ws [gw] D GQ.compl man walked /\
   ~ GQ.sub Ws (GQ.compl (someD D man walked)) (closure [gw] D GQ.compl man walked) /\
   licensed Ws [(fun l => l); gw] D pos man walked) /\
  (let allq := fun (_ : I2) (_ : nat) => true in
   let EVERYs : @expr I2 (Fn T (Fn T T)) := Lex (Fn T (Fn T T)) EVERYd [SOMEd] in
   let SOMEs : @expr I2 (Fn T (Fn T T)) := Lex (Fn T (Fn T T)) SOMEd [EVERYd] in
   let comp := App NOT (App (App EVERYs (Lex T allp [])) (Lex T (hasD DD) [])) in
   let any := closure DeltaD DD (fun p => GQ.compl (EVERYd allp p)) allq hasQ in
   let s125 := GQ.inter (GQ.compl (EVERYd allp (hasD DD)))
                        (GQ.compl (GQ.compl (SOMEd allp (hasD DD)))) in
   let comp' := App NOT (App (App SOMEs (Lex T allp [])) (Lex T (hasD DD) [])) in
   let any' := closure DeltaD DD (fun p => GQ.compl (SOMEd allp p)) allq hasQ in
   strong domD comp s125 /\
   GQ.eqset domD s125
     (fun i => negb (EVERYd allp (hasD DD) i) && SOMEd allp (hasD DD) i) /\
   GQ.sub domD any (plain comp) /\
   ~ GQ.sub domD any s125 /\
   (exists v, strong domD comp' v /\ GQ.eqset domD v (plain comp') /\
              GQ.sub domD any' v)).

(* Statement 8.  The sets of strong meanings (A(4h), A(5), pp. 47-48;
   (77), p. 19), in model B.
   (a) A(5a), the pattern of A(4h): "e smokes or e drinks" has exactly
       two strong meanings, the plain and the exclusive one.
   (b) "Someone smokes or drinks" has four strong meanings, pairwise
       inequivalent in model B, and no others; the fourth entails the
       other three ("the strongest one", p. 19).  (77b) lists the first,
       second and fourth; A(5e), which is stated with "=", lists the
       first, third and fourth. *)
Definition strong_meaning_sets_statement : Prop :=
  let someone : @expr I2 (Fn T T) :=
    Lex (Fn T T) (liftD (GQ.some EB) allp) [liftD (GQ.every EB) allp] in
  let e := App someone vpB in
  let nev := GQ.compl (liftD (GQ.every EB) allp orB) in
  let v1 := liftD (GQ.some EB) allp orB in
  let v2 := liftD (GQ.some EB) allp xorB in
  let v3 := GQ.inter v1 nev in
  let v4 := GQ.inter v2 nev in
  (strong domB vpB orB /\ strong domB vpB xorB /\
   forall v, strong domB vpB v -> GQ.eqset domB v orB \/ GQ.eqset domB v xorB) /\
  (strong domB e v1 /\ strong domB e v2 /\ strong domB e v3 /\ strong domB e v4) /\
  (~ GQ.eqset domB v1 v2 /\ ~ GQ.eqset domB v1 v3 /\ ~ GQ.eqset domB v1 v4 /\
   ~ GQ.eqset domB v2 v3 /\ ~ GQ.eqset domB v2 v4 /\ ~ GQ.eqset domB v3 v4) /\
  (forall v, strong domB e v ->
     GQ.eqset domB v v1 \/ GQ.eqset domB v v2 \/
     GQ.eqset domB v v3 \/ GQ.eqset domB v v4) /\
  (le domB T v4 v1 /\ le domB T v4 v2 /\ le domB T v4 v3).
