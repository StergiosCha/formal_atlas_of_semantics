(* LewisSpec.v -- definitions and statements only.  Proofs: LewisProofs.v.

   Source: D. Lewis (1970), "General Semantics", Synthese 22:18-67.
   Page numbers are the journal's.  The paper does not number its
   definitions, so they are cited by section and page.

   Atlas cores reused (pinned at bbd0721):
     atlas/montague/PTQ.v                 d_a, d_every, star, emlaw_*
     deep/montague_core/ILSyntax.v        ity, itm, world_type
     deep/montague_core/ILTranslation.v   ieval
     deep/montague_core/Ty2Models.v       wdomain, wmodel, WorldQuantifiers
     deep/montague_core/Models.v          FunExt (a premise, not an axiom)

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Arith.
Import ListNotations.
Require montague.PTQ.
From MontagueProof Require Models Ty2Syntax Ty2Models ILSyntax ILTranslation.

Module P := montague.PTQ.
Module TM := MontagueProof.Ty2Models.
Module IL := MontagueProof.ILSyntax.
Module IT := MontagueProof.ILTranslation.

(* ------------------------------------------------------------------ *)
(* Part A.  Categories and appropriate intensions (sections II-IV).    *)
(* ------------------------------------------------------------------ *)

(* Section II, p. 20: basic categories S, N, C; whenever c, c1, ..., cn
   (n >= 1) are categories, so is (c/c1...cn).  "cats" is a nonempty list,
   so n >= 1 is built in. *)
Inductive cat : Type := cS | cN | cC | cDer (c : cat) (a : cats)
with cats : Type := One (c : cat) | More (c : cat) (a : cats).

Notation "c // d" := (cDer c (One d)) (at level 40, left associativity).

(* Section IV, p. 31: the account of derived categories does not depend on
   what the basic intensions are.  A frame supplies them. *)
Record frame : Type := { bS : Type; bN : Type; bC : Type }.

(* Section IV, p. 28: an appropriate intension for (c/c1...cn) is any
   n-place function from c1-, ..., cn-intensions to c-intensions.
   Encoding (ours): n-place functions are curried. *)
Fixpoint intn (F : frame) (c : cat) : Type :=
  match c with
  | cS => bS F | cN => bN F | cC => bC F
  | cDer c a => funs F a (intn F c)
  end
with funs (F : frame) (a : cats) (R : Type) : Type :=
  match a with
  | One c => intn F c -> R
  | More c a => intn F c -> funs F a R
  end.

Fixpoint args (F : frame) (a : cats) : Type :=
  match a with
  | One c => intn F c
  | More c a => (intn F c * args F a)%type
  end.

(* phi0(phi1...phin), p. 28. *)
Fixpoint apply {F : frame} (a : cats) {R : Type} : funs F a R -> args F a -> R :=
  match a return funs F a R -> args F a -> R with
  | One c => fun f x => f x
  | More c a => fun f x => apply a (f (fst x)) (snd x)
  end.

(* Section III, p. 23: S-intensions are functions from indices to
   truth-values, N-intensions from indices to things, C-intensions from
   indices to sets.  Truth-values are Prop and sets are predicates, so
   sameness of S-intension is "iff at every index" below.  All functions
   here are total; p. 25 also permits partial ones, see statement 2(f). *)
Definition total (I E : Type) : frame :=
  {| bS := I -> Prop; bN := I -> E; bC := I -> E -> Prop |}.

(* ------------------------------------------------------------------ *)
(* Part B.  Meanings (section V, pp. 31-33).                           *)
(* ------------------------------------------------------------------ *)

(* A node is occupied by a pair of a category and an appropriate
   intension for that category (p. 33, first clause). *)
Definition label (F : frame) : Type := {c : cat & intn F c}.

(* Finite ordered trees; a nonterminal node has two or more daughters
   (p. 33).  Encoding (ours): an inductive type instead of a function on
   finite sequences of positive numbers (p. 32); the paper's node
   addresses are recovered by at_node below. *)
Inductive mtree (F : frame) : Type :=
| Leaf (l : label F)
| Node (l : label F) (h : mtree F) (ts : mtrees F)
with mtrees (F : frame) : Type :=
| mone (t : mtree F)
| mmore (t : mtree F) (ts : mtrees F).
Arguments Leaf {F} l.
Arguments Node {F} l h ts.
Arguments mone {F} t.
Arguments mmore {F} t ts.

Definition root {F} (m : mtree F) : label F :=
  match m with Leaf l => l | Node l _ _ => l end.

(* p. 33, second clause: beneath a node <c phi> are nodes <c0 phi0>,
   <c1 phi1>, ..., <cn phin> with c0 = (c/c1...cn), phi = phi0(phi1...phin).
   "wf m" says that the tree m is a meaning in Lewis's sense. *)
Inductive wf {F : frame} : mtree F -> Prop :=
| wf_leaf : forall l, wf (Leaf l)
| wf_node : forall c a (f : intn F (cDer c a)) h ts (xs : args F a),
    wf h -> root h = existT _ (cDer c a) f -> wfs ts a xs ->
    wf (Node (existT _ c (apply a f xs)) h ts)
with wfs {F : frame} : mtrees F -> forall a, args F a -> Prop :=
| wfs_one : forall t c (x : intn F c),
    wf t -> root t = existT _ c x -> wfs (mone t) (One c) x
| wfs_more : forall t ts c a (x : intn F c) (xs : args F a),
    wf t -> root t = existT _ c x -> wfs ts a xs ->
    wfs (mmore t ts) (More c a) (x, xs).

(* The constituent structure of a tree with only the terminal nodes'
   pairs kept (ours, for statement 1). *)
Inductive shape (F : frame) : Type :=
| SL (l : label F)
| SN (h : shape F) (ts : shapes F)
with shapes (F : frame) : Type :=
| sone (t : shape F)
| smore (t : shape F) (ts : shapes F).
Arguments SL {F} l.
Arguments SN {F} h ts.
Arguments sone {F} t.
Arguments smore {F} t ts.

Fixpoint shape_of {F} (m : mtree F) : shape F :=
  match m with
  | Leaf l => SL l
  | Node _ h ts => SN (shape_of h) (shapes_of ts)
  end
with shapes_of {F} (ts : mtrees F) : shapes F :=
  match ts with
  | mone t => sone (shape_of t)
  | mmore t ts => smore (shape_of t) (shapes_of ts)
  end.

(* Section II, p. 20: the phrase-structure rules c -> (c/c1...cn)+c1+...+cn.
   Only categories are looked at. *)
Inductive derives {F : frame} : shape F -> cat -> Prop :=
| der_leaf : forall c x, derives (SL (existT _ c x)) c
| der_node : forall c a h ts,
    derives h (cDer c a) -> derivess ts a -> derives (SN h ts) c
with derivess {F : frame} : shapes F -> cats -> Prop :=
| der_one : forall t c, derives t c -> derivess (sone t) (One c)
| der_more : forall t ts c a,
    derives t c -> derivess ts a -> derivess (smore t ts) (More c a).

(* Statement 1.  Sections IV-V, pp. 28, 31, 33.  For any choice of basic
   intensions:
   (a) a meaning, with the category and intension at every node, is
       determined by its simple constituents and how they are put together;
   (b) a structure has category c by the phrase-structure rules exactly
       when it is the structure of some meaning of category c, so every
       well-formed phrase marker gets an appropriate intension;
   (c) (ours) the projection clause is needed for (a): two trees with
       appropriate intensions at every node and the same structure differ. *)
Definition projection_statement : Prop :=
  (forall F (m m' : mtree F),
     wf m -> wf m' -> shape_of m = shape_of m' -> m = m') /\
  (forall F (s : shape F) (c : cat),
     derives s c <->
     exists m, wf m /\ shape_of m = s /\ projT1 (root m) = c) /\
  (exists F (m m' : mtree F),
     wf m /\ ~ wf m' /\ shape_of m = shape_of m' /\
     projT1 (root m) = projT1 (root m') /\ m <> m').

(* Tree-building notation (ours): a tree together with the intension of
   its topmost node. *)
Definition typed (F : frame) (c : cat) : Type := (mtree F * intn F c)%type.
Definition mng {F c} (t : typed F c) : mtree F := fst t.
Definition int {F c} (t : typed F c) : intn F c := snd t.
Definition good {F c} (t : typed F c) : Prop :=
  wf (mng t) /\ root (mng t) = existT _ c (int t).

Definition lex {F} (c : cat) (x : intn F c) : typed F c :=
  (Leaf (existT _ c x), x).
Definition app1 {F c d} (f : typed F (c // d)) (x : typed F d) : typed F c :=
  (Node (existT _ c (int f (int x))) (mng f) (mone (mng x)), int f (int x)).
Definition app2 {F c d e} (f : typed F (cDer c (More d (One e))))
  (x : typed F d) (y : typed F e) : typed F c :=
  (Node (existT _ c (int f (int x) (int y))) (mng f)
        (mmore (mng x) (mone (mng y))),
   int f (int x) (int y)).

(* "Cointensive", p. 36, for sentences. *)
Definition cointensive {I E} (s t : typed (total I E) cS) : Prop :=
  forall i, int s i <-> int t i.

(* ------------------------------------------------------------------ *)
(* Part C.  Indices, variables and binders (pp. 24-25, 43-45).         *)
(* ------------------------------------------------------------------ *)

(* p. 25: an index is an octuple.  The five sets it is built from are a
   parameter.  Persons are taken to be things. *)
Record coords : Type :=
  { World : Type; Time : Type; Place : Type; Discourse : Type; Thing : Type }.

Record index (K : coords) : Type := {
  world : World K; time : Time K; place : Place K;
  speaker : Thing K; audience : Thing K -> Prop; indicated : Thing K -> Prop;
  discourse : Discourse K; assignment : nat -> Thing K }.
Arguments world {K}. Arguments time {K}. Arguments place {K}.
Arguments speaker {K}. Arguments audience {K}. Arguments indicated {K}.
Arguments discourse {K}. Arguments assignment {K}.

Definition with_assignment {K} (i : index K) (g : nat -> Thing K) : index K :=
  {| world := world i; time := time i; place := place i;
     speaker := speaker i; audience := audience i; indicated := indicated i;
     discourse := discourse i; assignment := g |}.

(* p. 45: the index with d as the nth term of its assignment coordinate
   and otherwise like i.  Terms are counted from 0 here, from 1 in the
   paper. *)
Definition set_term {K} (i : index K) (n : nat) (d : Thing K) : index K :=
  with_assignment i (fun m => if Nat.eqb m n then d else assignment i m).

Definition LF (K : coords) : frame := total (index K) (Thing K).

(* p. 24: the nth variable intension. *)
Definition var {K} (n : nat) : intn (LF K) cN := fun i => assignment i n.

(* p. 45: the nth binder intension, category (S/N)/S. *)
Definition binder {K} (n : nat) : intn (LF K) ((cS // cN) // cS) :=
  fun s x i => s (set_term i n (x i)).

(* p. 29: P is a Carnapian intension of the verb phrase V. *)
Definition carnapian {I E} (V : intn (total I E) (cS // cN))
  (P : I -> E -> Prop) : Prop := forall x i, V x i <-> P i (x i).
Definition extensional {I E} (V : intn (total I E) (cS // cN)) : Prop :=
  exists P, carnapian V P.

(* p. 25: Carnapian intensions may be partial.  None is "undefined". *)
Definition partial (I E : Type) : frame :=
  {| bS := I -> option Prop; bN := I -> option E; bC := I -> option (E -> Prop) |}.
(* p. 29 read over partial intensions: the value is truth if the thing
   named is a member, falsity otherwise, so it is always defined. *)
Definition extensional_partial {I E} (V : intn (partial I E) (cS // cN)) : Prop :=
  exists P : I -> E -> Prop, forall x i, exists p,
    V x i = Some p /\ (p <-> exists d, x i = Some d /\ P i d).
(* p. 45 read over partial intensions: the clause speaks only of names
   that are defined at i. *)
Definition binds_partial {K} (n : nat)
  (B : intn (partial (index K) (Thing K)) ((cS // cN) // cS)) : Prop :=
  forall s x i d, x i = Some d -> B s x i = s (set_term i n d).

(* Statement 2.  Sections IV and VII, pp. 29-30, 43-46.
   (a) p. 29: there is at most one Carnapian intension of a verb phrase;
   (b) p. 43: a binder makes an extensional verb phrase;
   (c) p. 44, "equivalent to 'grunts'": for an extensional V, x^(V x) is
       cointensive with V exactly when the extension of V does not depend
       on the term of the assignment that is bound (condition ours);
   (d) for a non-extensional V it never is, and there are such V (after
       Partee's example 'is rising', p. 30);
   (e) (ours) the condition in (c) can fail for an extensional V, as with
       'loves x' and the binder of the same x;
   (f) (ours) with the partial intensions permitted on p. 25, (b) holds
       only if the sentence bound into has a truth-value at the indices
       concerned; if it has one everywhere, some binder obeying the clause
       of p. 45 does give an extensional verb phrase. *)
Definition binders_statement : Prop :=
  (forall I E (V : intn (total I E) (cS // cN)) P P',
     carnapian V P -> carnapian V P' -> forall i d, P i d <-> P' i d) /\
  (forall K n (s : intn (LF K) cS), extensional (binder n s)) /\
  (forall K n (V : intn (LF K) (cS // cN)) P, carnapian V P ->
     ((forall x i, binder n (V (var n)) x i <-> V x i) <->
      (forall i d, P (set_term i n d) d <-> P i d))) /\
  ((forall K n (V : intn (LF K) (cS // cN)), ~ extensional V ->
     ~ forall x i, binder n (V (var n)) x i <-> V x i) /\
   exists K (V : intn (LF K) (cS // cN)), ~ extensional V) /\
  (forall n, exists K (V : intn (LF K) (cS // cN)), extensional V /\
     ~ forall x i, binder n (V (var n)) x i <-> V x i) /\
  (forall K n,
     (forall B, binds_partial n B ->
      forall (s : intn (partial (index K) (Thing K)) cS) i d,
        s (set_term i n d) = None -> ~ extensional_partial (B s)) /\
     (exists B, binds_partial (K := K) n B /\
      forall s, (forall i, s i <> None) -> extensional_partial (B s))).

(* ------------------------------------------------------------------ *)
(* Part D.  Quantifier phrases (section VII), and Atlas PTQ.v.         *)
(* ------------------------------------------------------------------ *)

(* p. 41: the intension of 'some'.  It quantifies over N-intensions. *)
Definition lx_some {I E} : intn (total I E) ((cS // (cS // cN)) // cC) :=
  fun c V i => exists x : I -> E, c i (x i) /\ V x i.
(* The paper prints no intension for 'every'; this is the dual (ours). *)
Definition lx_every {I E} : intn (total I E) ((cS // (cS // cN)) // cC) :=
  fun c V i => forall x : I -> E, c i (x i) -> V x i.
(* p. 41 mentions other intensions for 'some' without giving one.  This
   one quantifies over things (ours). *)
Definition lx_some_thing {I E} : intn (total I E) ((cS // (cS // cN)) // cC) :=
  fun c V i => exists d : E, c i d /\ V (fun _ => d) i.
(* p. 50: the pseudo-name 'Porky*'. *)
Definition pseudo {I E} (p : intn (total I E) cN)
  : intn (total I E) (cS // (cS // cN)) := fun V => V p.

(* A transitive verb given by a relation at each index; the first
   argument is the object (pp. 44, 46). *)
Definition tv {I E} (R : I -> E -> E -> Prop) : intn (total I E) ((cS // cN) // cN) :=
  fun o s i => R i (s i) (o i).

(* p. 47: the two base structures for 'Every boy loves some girl'. *)
Definition weak {K} (boy girl : intn (LF K) cC) R (x y : nat) : typed (LF K) cS :=
  app1 (app1 (lex _ lx_every) (lex cC boy))
    (app1 (lex _ (binder x))
      (app1 (app1 (lex _ lx_some) (lex cC girl))
        (app1 (lex _ (binder y))
          (app1 (app1 (lex _ (tv R)) (lex cN (var y))) (lex cN (var x)))))).
Definition strong {K} (boy girl : intn (LF K) cC) R (x : nat) : typed (LF K) cS :=
  app1 (app1 (lex _ lx_some) (lex cC girl))
    (app1 (lex _ (binder x))
      (app1 (app1 (lex _ lx_every) (lex cC boy))
        (app1 (lex _ (tv R)) (lex cN (var x))))).

(* The lexical items do not look at the assignment coordinate (ours). *)
Definition closed_noun {K} (c : intn (LF K) cC) : Prop :=
  forall i n d e, c (set_term i n d) e <-> c i e.
Definition closed_rel {K} (R : index K -> Thing K -> Thing K -> Prop) : Prop :=
  forall i n d e e', R (set_term i n d) e e' <-> R i e e'.

(* Statement 3.  Bridge to Atlas PTQ.v (pp. 40-42, 46-47, 50).
   (a) preserved: on a verb phrase with Carnapian intension P, Lewis's
       'some', 'every' and pseudo-names have at i the truth conditions of
       the Atlas d_a, d_every and star applied to the extensions at i, and
       the thing-quantifying 'some' agrees with the printed one;
   (b) for an arbitrary verb phrase (ours): the printed 'some' is d_a over
       the things that some name of the thing at i makes the sentence true
       of; separating example (p. 41): on a non-extensional verb phrase the
       two versions of 'some' can differ;
   (c) every predicate P is the Carnapian intension of some verb phrase,
       so the hypothesis of (a) can be met;
   (d) the base structures of p. 47 have the truth conditions of the Atlas
       emlaw_surface (weak) and emlaw_inverse (strong), if the lexical
       items ignore the assignment and the two variables are distinct;
   (e) the two senses differ (pp. 41-42). *)
Definition ptq_bridge_statement : Prop :=
  (forall I E (V : intn (total I E) (cS // cN)) P, carnapian V P ->
     forall (c : intn (total I E) cC) (p : intn (total I E) cN) i,
       (lx_some c V i <-> P.d_a E (c i) (P i)) /\
       (lx_every c V i <-> P.d_every E (c i) (P i)) /\
       (pseudo p V i <-> P.star E (p i) (P i)) /\
       (lx_some_thing c V i <-> lx_some c V i)) /\
  ((forall I E (V : intn (total I E) (cS // cN)) (c : intn (total I E) cC) i,
      lx_some c V i <->
      P.d_a E (c i) (fun d => exists x : I -> E, x i = d /\ V x i)) /\
   exists I E (V : intn (total I E) (cS // cN)) (c : intn (total I E) cC) i,
     ~ extensional V /\ lx_some c V i /\ ~ lx_some_thing c V i) /\
  (forall I E (P : I -> E -> Prop), exists V : intn (total I E) (cS // cN),
     carnapian V P) /\
  (forall K (boy girl : intn (LF K) cC) R x y,
     closed_noun boy -> closed_noun girl -> closed_rel R -> x <> y ->
     forall i,
       (int (weak boy girl R x y) i <->
          P.emlaw_surface (Thing K) (boy i) (girl i) (R i)) /\
       (int (strong boy girl R x) i <->
          P.emlaw_inverse (Thing K) (boy i) (girl i) (R i))) /\
  (exists K (boy girl : intn (LF K) cC) R i,
     closed_noun boy /\ closed_noun girl /\ closed_rel R /\
     int (weak boy girl R 0 1) i /\ ~ int (strong boy girl R 0) i).

(* ------------------------------------------------------------------ *)
(* Part E.  Infinitely many variables from a finite lexicon (p. 45).   *)
(* ------------------------------------------------------------------ *)

Fixpoint leaves {F} (m : mtree F) : list (label F) :=
  match m with
  | Leaf l => [l]
  | Node _ h ts => leaves h ++ leavess ts
  end
with leavess {F} (ts : mtrees F) : list (label F) :=
  match ts with
  | mone t => leaves t
  | mmore t ts => leaves t ++ leavess ts
  end.

(* p. 33: m is generated by a set of simple meanings. *)
Definition generated_by {F} (s : label F -> Prop) (m : mtree F) : Prop :=
  forall l, In l (leaves m) -> s l.

(* Assignments with the same terms are equal.  This instance of function
   extensionality is a premise, never an axiom (ours). *)
Definition AssignmentExt (K : coords) : Prop :=
  forall g h : nat -> Thing K, (forall n, g n = h n) -> g = h.

(* Statement 4.
   (a) p. 24: if there is more than one thing, the variable intensions are
       distinct;  (b) (ours) with only one thing they are not;
   (c) p. 45: three lexical items, of categories N, N/N and ((S/N)/S)/N,
       generate a compound for every variable and for every binder.
       Premises (ours): two things, one of which can be told apart from
       everything, and extensionality of assignments.  Both are automatic
       in the paper's classical set theory. *)
Definition finite_lexicon_statement : Prop :=
  (forall K, inhabited (index K) -> (exists a b : Thing K, a <> b) ->
     forall m n, @var K m = var n -> m = n) /\
  (forall K, (forall a b : Thing K, a = b) ->
     forall m n i, @var K m i = var n i) /\
  (forall K (a b : Thing K), a <> b -> (forall d, {d = b} + {d <> b}) ->
     AssignmentExt K ->
     exists (next : intn (LF K) (cN // cN))
            (bind : intn (LF K) (((cS // cN) // cS) // cN)),
       (forall n, next (var n) = var (S n)) /\
       (forall n s x i, bind (var n) s x i = binder n s x i) /\
       forall n, exists (v : typed (LF K) cN) (b : typed (LF K) ((cS // cN) // cS)),
         good v /\ good b /\ int v = var n /\
         (forall s x i, int b s x i = binder n s x i) /\
         let three l := l = existT _ cN (var 0) \/ l = existT _ _ next \/
                        l = existT _ _ bind in
         generated_by three (mng v) /\ generated_by three (mng b)).

(* ------------------------------------------------------------------ *)
(* Part F.  Meanings are finer than intensions; logical truth.         *)
(* ------------------------------------------------------------------ *)

Definition lx_or {I E} : intn (total I E) (cDer cS (More cS (One cS))) :=
  fun p q i => p i \/ q i.
Definition lx_not {I E} : intn (total I E) (cS // cS) := fun p i => ~ p i.

(* p. 31: 'Snow is white or it isn't', with the embedded sentence p. *)
Definition taut {I E} (p : intn (total I E) cS) : typed (total I E) cS :=
  app2 (lex _ lx_or) (lex cS p) (app1 (lex _ lx_not) (lex cS p)).
(* pp. 31-32: double negation. *)
Definition dneg {I E} (p : intn (total I E) cS) : typed (total I E) cS :=
  app1 (lex _ lx_not) (app1 (lex _ lx_not) (lex cS p)).
(* p. 44: 'Porky loves himself', with the nth variable. *)
Definition loves_self {K} R (porky : intn (LF K) cN) (n : nat) : typed (LF K) cS :=
  app1 (app1 (lex _ (binder n))
             (app1 (app1 (lex _ (tv R)) (lex cN (var n))) (lex cN (var n))))
       (lex cN porky).

Definition two_valued {I : Type} (p : I -> Prop) : Prop := forall i, p i \/ ~ p i.

(* Statement 5.  Sections V and VII, pp. 25, 31-32, 45.  Same intension,
   different meaning:
   (a) tautologies whose embedded sentences differ in intension;
   (b) a double negation and the affirmative;
   (c) alphabetic variants: one meaning of 'Porky loves himself' for each
       variable, pairwise different (given two things) and cointensive.
   Premises (ours): two-valuedness, because truth-values are Prop; and in
   (c) 'loves' ignores the assignment. *)
Definition finer_statement : Prop :=
  (forall I E (p q : intn (total I E) cS), two_valued p -> two_valued q ->
     (exists i, ~ (p i <-> q i)) ->
     good (taut p) /\ good (taut q) /\ cointensive (taut p) (taut q) /\
     mng (taut p) <> mng (taut q)) /\
  (forall I E (p : intn (total I E) cS), two_valued p ->
     good (dneg p) /\ cointensive (dneg p) (lex cS p) /\
     mng (dneg p) <> mng (lex cS p)) /\
  (forall K R (porky : intn (LF K) cN), closed_rel R ->
     forall m n,
       good (loves_self R porky m) /\
       cointensive (loves_self R porky m) (loves_self R porky n) /\
       (inhabited (index K) -> (exists a b : Thing K, a <> b) -> m <> n ->
        mng (loves_self R porky m) <> mng (loves_self R porky n))).

(* p. 34, semantic variants: same nodes, same category at each node. *)
Inductive skel : Type := KL (c : cat) | KN (c : cat) (h : skel) (ts : skels)
with skels : Type := kone (t : skel) | kmore (t : skel) (ts : skels).
Fixpoint skel_of {F} (m : mtree F) : skel :=
  match m with
  | Leaf l => KL (projT1 l)
  | Node l h ts => KN (projT1 l) (skel_of h) (skels_of ts)
  end
with skels_of {F} (ts : mtrees F) : skels :=
  match ts with
  | mone t => kone (skel_of t)
  | mmore t ts => kmore (skel_of t) (skels_of ts)
  end.

(* p. 34.  Terminal nodes are addressed by their position from the left,
   which is the same thing once the nodes agree.  "Common intension" is
   read as "same category and intension", the disambiguation of p. 27. *)
Definition variant {F} (m m' : mtree F) : Prop :=
  skel_of m = skel_of m' /\
  forall j k l, nth_error (leaves m) j = Some l -> nth_error (leaves m) k = Some l ->
    nth_error (leaves m') j = nth_error (leaves m') k.
Definition fixed_variant {F} (s : label F -> Prop) (m m' : mtree F) : Prop :=
  variant m m' /\
  forall k l, s l -> nth_error (leaves m) k = Some l -> nth_error (leaves m') k = Some l.

(* p. 34: analytic in the first sense, and s-true. *)
Definition analytic {I E} (m : mtree (total I E)) : Prop :=
  exists p : intn (total I E) cS, root m = existT _ cS p /\ forall i, p i.
Definition s_true {I E} (s : label (total I E) -> Prop) (m : mtree (total I E)) : Prop :=
  forall m', wf m' -> fixed_variant s m m' -> analytic m'.

(* The paper prints no base structure for 'All As are Bs'.  Ours: 'every'
   with the noun, and a copula of category (S/N)/C. *)
Definition lx_isa {I E} : intn (total I E) ((cS // cN) // cC) :=
  fun c x i => c i (x i).
Definition all_are {I E} (a : intn (total I E) cC) (b : typed (total I E) cC)
  : typed (total I E) cS :=
  app1 (app1 (lex _ lx_every) (lex cC a)) (app1 (lex _ lx_isa) b).
Definition logical {I E} (l : label (total I E)) : Prop :=
  l = existT _ _ lx_every \/ l = existT _ _ lx_isa.

(* Statement 6.  Sections V-VI, pp. 34, 37.
   (a) 'All woodchucks are groundhogs', with one intension w for the two
       simple nouns, is logically true;
   (b) 'All squares are equilateral rectangles', with 'equilateral
       rectangle' compound, is analytic when the two noun phrases are
       cointensive but is not logically true;
   (c) (ours) the difference lies in the meanings: (b) holds even when
       the compound has exactly the intension of 'square'. *)
Definition logical_truth_statement : Prop :=
  (forall I E (w : intn (total I E) cC),
     s_true logical (mng (all_are w (lex cC w)))) /\
  (forall I E (i0 : I) (e0 : E) (sq rect : intn (total I E) cC)
          (equi : intn (total I E) (cC // cC)),
     (forall i d, sq i d <-> equi rect i d) ->
     let m := mng (all_are sq (app1 (lex _ equi) (lex cC rect))) in
     wf m /\ analytic m /\ ~ s_true logical m) /\
  (forall I E (i0 : I) (e0 : E) (w : intn (total I E) cC),
     let compound := app1 (lex (cC // cC) (fun c => c)) (lex cC w) in
     int compound = int (lex cC w) /\
     s_true logical (mng (all_are w (lex cC w))) /\
     ~ s_true logical (mng (all_are w compound))).

(* ------------------------------------------------------------------ *)
(* Part G.  Paraphrased performatives (section VIII, pp. 56-61).       *)
(* ------------------------------------------------------------------ *)

(* The category (S/N)/NS of 'command' and 'ask-whether', p. 56. *)
Definition cPerf : cat := cDer (cS // cN) (More cN (One cS)).

(* p. 24: 'I' depends on the speaker coordinate. *)
Definition lx_I {K} : intn (LF K) cN := fun i => speaker i.

(* p. 56: the base structure shared by 'I command you to be late' and
   'Be late!'.  The audience coordinate is a set of persons (p. 25), and
   the paper does not say how the name 'you' gets a thing from it, so the
   N-intension of 'you' is a parameter. *)
Definition perf {K} (v : intn (LF K) cPerf) (you : intn (LF K) cN)
  (r : typed (LF K) cS) : typed (LF K) cS :=
  app1 (app2 (lex cPerf v) (lex cN you) r) (lex cN lx_I).

(* A performative verb given by who does it to whom with what content. *)
Definition pv {K} (R : index K -> Thing K -> Thing K -> intn (LF K) cS -> Prop)
  : intn (LF K) cPerf := fun y s x i => R i (x i) (y i) s.

(* p. 61: 'you are late' as (S/N)/(C/C) 'be', C/C 'late', N 'you'.  The
   intension of 'be' is ours: the adjective applied to the noun true of
   everything. *)
Definition lx_be {K} : intn (LF K) ((cS // cN) // (cC // cC)) :=
  fun a x i => a (fun _ _ => True) i (x i).
Definition you_late {K} (late : intn (LF K) (cC // cC)) (you : intn (LF K) cN)
  : typed (LF K) cS :=
  app1 (app1 (lex _ lx_be) (lex _ late)) (lex cN you).

(* p. 32: nodes are addressed by finite sequences of positive numbers. *)
Fixpoint kid {F} (ts : mtrees F) (k : nat) : option (mtree F) :=
  match ts, k with
  | mone t, 0 | mmore t _, 0 => Some t
  | mmore _ ts, S k => kid ts k
  | mone _, S _ => None
  end.
Fixpoint at_node {F} (m : mtree F) (b : list nat) : option (mtree F) :=
  match b with
  | [] => Some m
  | n :: b =>
      match m, n with
      | Node _ h _, 1 => at_node h b
      | Node _ _ ts, S (S k) =>
          match kid ts k with Some t => at_node t b | None => None end
      | _, _ => None
      end
  end.

(* Statement 7.
   (a) pp. 58-59: the performative, hence its non-declarative paraphrase,
       is true at i exactly when the speaker at i does the act to 'you'
       with the intension of the embedded sentence as content;
   (b) p. 59: with 'Be late!' the performative can be true while the
       embedded sentence is false, and false (play-acting) while the
       embedded sentence is true;
   (c) p. 59, against Ross: where a speaker declares something false,
       'I declare that p' is not cointensive with p;
   (d) p. 61: mood and sentence radical are recovered from a performative
       meaning, at nodes <1,1> and <1,3>, so equal meanings have equal
       ones;
   (e) (ours) they are not recovered from the intension: cointensive
       performatives can differ in the intension at <1,1>, and can differ
       in the intension at <1,3>. *)
Definition performatives_statement : Prop :=
  (forall K R (you : intn (LF K) cN) (r : typed (LF K) cS), good r ->
     good (perf (pv R) you r) /\
     forall i, int (perf (pv R) you r) i <-> R i (speaker i) (you i) (int r)) /\
  (exists K R (you : intn (LF K) cN) late i j,
     let r := you_late late you in
     good r /\
     int (perf (pv R) you r) i /\ ~ int r i /\
     ~ int (perf (pv R) you r) j /\ int r j) /\
  (forall K R (you : intn (LF K) cN) (r : typed (LF K) cS) i,
     R i (speaker i) (you i) (int r) -> ~ int r i ->
     ~ cointensive (perf (pv R) you r) r) /\
  ((forall K v (you : intn (LF K) cN) (r : typed (LF K) cS),
      at_node (mng (perf v you r)) [1; 1] = Some (mng (lex cPerf v)) /\
      at_node (mng (perf v you r)) [1; 3] = Some (mng r)) /\
   (forall K v v' (you you' : intn (LF K) cN) (r r' : typed (LF K) cS), good r -> good r' ->
      mng (perf v you r) = mng (perf v' you' r') ->
      v = v' /\ int r = int r')) /\
  (exists K (you : intn (LF K) cN),
     (exists v v' (r : typed (LF K) cS), good r /\
        cointensive (perf v you r) (perf v' you r) /\ v <> v') /\
     (exists v (r r' : typed (LF K) cS), good r /\ good r' /\
        cointensive (perf v you r) (perf v you r') /\ ~ cointensive r r')).

(* ------------------------------------------------------------------ *)
(* Part H.  Bridge to the deep Montague core (intensional logic).      *)
(* ------------------------------------------------------------------ *)

(* Ours: S, N, C go to the IL types of propositions, individual concepts
   and properties; derived categories go to iterated arrows. *)
Fixpoint tr (c : cat) : IL.ity :=
  match c with
  | cS => IL.intens IL.it
  | cN => IL.intens IL.ie
  | cC => IL.intens (IL.iarr IL.ie IL.it)
  | cDer c a => tr_args a (tr c)
  end
with tr_args (a : cats) (b : IL.ity) : IL.ity :=
  match a with
  | One c => IL.iarr (tr c) b
  | More c a => IL.iarr (tr c) (tr_args a b)
  end.

(* The Atlas core is two-valued with truth-values in bool, and its only
   index is a world W. *)
Definition boolean (W E : Type) : frame :=
  {| bS := W -> bool; bN := W -> E; bC := W -> E -> bool |}.

Definition arr_eq {A A' B B' : Type} (p : A = A') (q : B = B')
  : (A -> B) = (A' -> B') :=
  match p in _ = X, q in _ = Y return (A -> B) = (X -> Y) with
  | eq_refl, eq_refl => eq_refl
  end.

(* Appropriate c-intensions are exactly the Atlas denotations of type
   tr c.  An equality of types, used to transport intensions. *)
Fixpoint same (W E : Type) (c : cat)
  : intn (boolean W E) c = TM.wdomain E W (IL.world_type (tr c)) :=
  match c with
  | cS => eq_refl | cN => eq_refl | cC => eq_refl
  | cDer c a => same_args W E a (intn (boolean W E) c) (tr c) (same W E c)
  end
with same_args (W E : Type) (a : cats) (R : Type) (b : IL.ity)
  (q : R = TM.wdomain E W (IL.world_type b))
  : funs (boolean W E) a R = TM.wdomain E W (IL.world_type (tr_args a b)) :=
  match a with
  | One c => arr_eq (same W E c) q
  | More c a => arr_eq (same W E c) (same_args W E a R b q)
  end.

Definition cast {A B : Type} (p : A = B) (x : A) : B :=
  match p in _ = X return X with eq_refl => x end.

(* IL constants named by their own denotations (ours). *)
Definition sym (W E : Type) (a : IL.ity) : Type := TM.wdomain E W (IL.world_type a).

Definition self_model {W E} (Q : TM.WorldQuantifiers E W)
  (HE : inhabited E) (HW : inhabited W) : TM.wmodel (TM.wdomain E W) :=
  {| TM.windividuals := E; TM.worlds := W;
     TM.windividuals_nonempty := HE; TM.worlds_nonempty := HW;
     TM.wlexical := fun _ x => x; TM.wquantifiers := Q |}.

(* The IL term of a Lewis tree: a constant for each simple constituent,
   application at each nonterminal node (ours). *)
Inductive ilterm {W E : Type}
  : mtree (boolean W E) -> forall a, IL.itm (sym W E) [] a -> Prop :=
| il_leaf : forall c x,
    ilterm (Leaf (existT _ c x)) (tr c) (IL.IConst (cast (same W E c) x))
| il_node : forall l h ts a f b t,
    ilterm h a f -> ilterms ts a f b t -> ilterm (Node l h ts) b t
with ilterms {W E : Type}
  : mtrees (boolean W E) -> forall a, IL.itm (sym W E) [] a ->
    forall b, IL.itm (sym W E) [] b -> Prop :=
| il_one : forall m a b (f : IL.itm (sym W E) [] (IL.iarr a b)) x,
    ilterm m a x -> ilterms (mone m) (IL.iarr a b) f b (IL.IApp f x)
| il_more : forall m ts a b (f : IL.itm (sym W E) [] (IL.iarr a b)) x d t,
    ilterm m a x -> ilterms ts b (IL.IApp f x) d t ->
    ilterms (mmore m ts) (IL.iarr a b) f d t.

(* Statement 8.  Bridge to the deep core (pp. 27-29, 33).
   (a) preserved: every meaning of category c has an IL term of type tr c,
       built from its simple constituents by application, and the Atlas
       evaluator ieval gives it the intension of the meaning, in every
       model and at every world;
   (b) separating example: the map forgets constituent structure.  S/NS
       and (S/S)/N are different categories with one IL type, and two
       different sentence meanings have the same IL term;
   (c) no category goes to the extensional types e, t or <e,t>, the last
       being the type of the verb phrase predicates of Atlas PTQ.v;
   (d) instance: under the FunExt premise that the Atlas core itself uses
       for its finite models, a model as required in (a) exists. *)
Definition il_bridge_statement : Prop :=
  (forall W E (Q : TM.WorldQuantifiers E W) HE HW (m : mtree (boolean W E)) c x,
     wf m -> root m = existT _ c x ->
     exists t : IL.itm (sym W E) [] (tr c), ilterm m (tr c) t /\
       forall rho w,
         IT.ieval (fun _ k => k) (self_model Q HE HW) t rho w
         = cast (same W E c) x) /\
  (cDer cS (More cN (One cS)) <> (cS // cS) // cN /\
   tr (cDer cS (More cN (One cS))) = tr ((cS // cS) // cN) /\
   exists W E (m m' : mtree (boolean W E)) (t : IL.itm (sym W E) [] (tr cS)),
     wf m /\ wf m' /\ m <> m' /\ ilterm m _ t /\ ilterm m' _ t) /\
  (forall c, tr c <> IL.ie /\ tr c <> IL.it /\ tr c <> IL.iarr IL.ie IL.it) /\
  (MontagueProof.Models.FunExt -> inhabited (TM.WorldQuantifiers bool bool)).
