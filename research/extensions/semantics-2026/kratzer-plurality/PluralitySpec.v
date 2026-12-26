(* PluralitySpec.v -- statements only.  Proofs are in PluralityProofs.v.

   Source: A. Kratzer (2007), "On the Plurality of Verbs", manuscript
   dated June 2005, 41 pages; its first page says: to appear in
   J. Doelling and T. Heyde-Zybatow (eds.), Event Structures in
   Linguistic Form and Interpretation, Mouton de Gruyter, Berlin.  Page
   numbers are those printed on the manuscript; examples are cited by
   the paper's numbers.  The paper uses the numbers (29)-(36) twice; the
   second run (pp. 30-36) is cited with its page.

   Atlas files reused, as they are defined there:
     atlas/pilots/Davidson1967.v (pinned at bbd0721)       reading
     research/extensions/mereology-vectors/proofs/ (f2dd4e1)
       Mereology.v    Order, Joins, Atomic, Proper, LUB
       Link_spec.v    FinStar (closure under a binary sum), atoms
       Krifka_spec.v  ClosedSum, Cum, CUM, UP
       Krifka.v       bounds, idempotent (used in the proofs only)

   Everything marked "ours" is not in the paper.

   Conventions.  Pairs are written (individual, event), as in the paper's
   (1); its (9)-(11) print them as <event, individual>.  In the models,
   individuals and events are positive binary numbers read as non-empty
   finite sets of atoms: bit i is atom i, the sum is bitwise "or", and
   there is no null element (ours; the paper asks only for domains closed
   under sum, p. 2). *)

From Coq Require Import List PArith.
Import ListNotations.
Require Mereology Link_spec Krifka_spec.
Require pilots.Davidson1967.

Module M := Mereology.
Module L := Link_spec.
Module K := Krifka_spec.
Module Dv := pilots.Davidson1967.

Local Open Scope positive_scope.

(* ------------------------------------------------------------------ *)
(* Part A.  The star operator.                                         *)
(* ------------------------------------------------------------------ *)

Section Star.
Context {D E : Type} (j : D -> D -> D) (k : E -> E -> E).

(* P. 3: "we extend the sum operation to ordered pairs"; the sum of
   <Mary, fall1> and <John, fall2> is <John+Mary, fall1+fall2>. *)
Definition psum (p q : D * E) : D * E :=
  (j (fst p) (fst q), k (snd p) (snd q)).

(* P. 3 and footnote 2: "*" maps a set that comes with a sum operation to
   its smallest cumulative superset; for a relation R of type <e<st>> it
   is  \R \x \e [<x,e> in *{<x,e> : R(x)(e)}].
   For a set of individuals this is the Atlas L.FinStar j P.  For
   relations we apply the same Atlas definition to pairs. *)
Definition star2 (R : D -> E -> Prop) (x : D) (e : E) : Prop :=
  L.FinStar psum (fun p => R (fst p) (snd p)) (x, e).
End Star.

(* Ours: a set has exactly n members. *)
Definition Count {A : Type} (P : A -> Prop) (n : nat) : Prop :=
  exists l : list A, NoDup l /\ length l = n /\ forall a, In a l <-> P a.

(* Footnote 12, p. 10: /x/ is the number of atomic individuals that x is
   the sum of, /{y : y <= x & atom(y)}/.  The atoms are the Atlas
   L.atoms. *)
Definition Card {A : Type} (R : A -> A -> Prop) (x : A) (n : nat) : Prop :=
  Count (L.atoms R x) n.

(* The models.  part x y: x is a part of y (x + y = y). *)
Definition part (x y : positive) : Prop := Pos.lor x y = y.
Definition set (l : list positive) (x : positive) : Prop := In x l.
Definition rel (l : list (positive * positive)) (x e : positive) : Prop :=
  In (x, e) l.
Notation pstar := (star2 Pos.lor Pos.lor).
Notation "x +' y" := (Pos.lor x y) (at level 50, left associativity).

(* (1), p. 3: two falls, one by John and one by Mary. *)
Definition John := 1.   Definition Mary := 2.
Definition fall1 := 1.  Definition fall2 := 2.
Definition fall := rel [(John, fall1); (Mary, fall2)].

(* Statement 1.  Section 1, p. 3 with footnote 2; (1); p. 17 ("starring a
   predicate always extends the original extension").
   (a) For sets: *P contains P, is closed under sum, is the smallest such
       set, "*" is idempotent, and P is cumulative exactly when *P adds
       nothing.  Closure under sum is the Atlas K.ClosedSum.
   (b) For relations between individuals and events: *R contains R, is
       cumulative in the sense of the Atlas K.CUM (Krifka's cumulativity
       of a thematic relation), and is the smallest such relation.
   (c) Mismatch with the Atlas: K.Cum also asks for two distinct members.
       The paper's notion does not: the star of a one-membered set is
       closed under sum and is not K.Cum.  We therefore use K.ClosedSum.
   (d) (1b): the extension of *fall is exactly the three pairs printed. *)
Definition star_laws_statement : Prop :=
  (forall (A : Type) (j : A -> A -> A) (P : A -> Prop),
     (forall x, P x -> L.FinStar j P x) /\
     K.ClosedSum j (L.FinStar j P) /\
     (forall Q : A -> Prop, (forall x, P x -> Q x) -> K.ClosedSum j Q ->
        forall x, L.FinStar j P x -> Q x) /\
     (forall x, L.FinStar j (L.FinStar j P) x <-> L.FinStar j P x) /\
     (K.ClosedSum j P <-> forall x, L.FinStar j P x -> P x)) /\
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (R : D -> E -> Prop),
     (forall x e, R x e -> star2 j k R x e) /\
     K.CUM j k (star2 j k R) /\
     (forall T : D -> E -> Prop, (forall x e, R x e -> T x e) ->
        K.CUM j k T -> forall x e, star2 j k R x e -> T x e)) /\
  (forall (A : Type) (j : A -> A -> A) (a : A), j a a = a ->
     K.ClosedSum j (L.FinStar j (fun x => x = a)) /\
     ~ K.Cum j (L.FinStar j (fun x => x = a))) /\
  (forall x e, pstar fall x e <->
     In (x, e) [(John, fall1); (Mary, fall2); (John +' Mary, fall1 +' fall2)]).

(* ------------------------------------------------------------------ *)
(* Part B.  Lexical cumulativity (section 3).                          *)
(* ------------------------------------------------------------------ *)

(* Table 1, p. 11, with (9) and (10): the two children, the two boxes and
   the four liftings.  We take the extensions to be exactly the four
   pairs printed (the paper's lists end in dots). *)
Definition Casey := 1.  Definition Stacey := 2.
Definition Red := 4.    Definition Green := 8.
Definition e1 := 1.  Definition e2 := 2.  Definition e3 := 4.
Definition e4 := 8.
Definition child := set [Casey; Stacey].
Definition box := set [Red; Green].
Definition lift9 := rel [(Red, e1); (Red, e2); (Red, e3); (Green, e4)].
Definition agent10 :=
  rel [(Casey, e1); (Stacey, e2); (Stacey, e3); (Casey +' Stacey, e4)].

(* The open sentence (12b), p. 13, without its two cardinality conjuncts:
   *N1(x) & *agent(x)(e) & *N2(y) & *V(y)(e). *)
Definition lf12b {D E : Type} (j : D -> D -> D) (k : E -> E -> E)
    (N1 N2 : D -> Prop) (ag V : D -> E -> Prop) (x y : D) (e : E) : Prop :=
  L.FinStar j N1 x /\ star2 j k ag x e /\ L.FinStar j N2 y /\ star2 j k V y e.

(* Statement 2.  Section 3, pp. 9-10 with (7), and p. 13 with (12): if
   the denotations of verbs and thematic role predicates are cumulative,
   the cumulative interpretation is available with no further operator.
   (a) If ag and V are cumulative (Atlas K.CUM), the relation between
       individuals "some event has x as its ag and y as its V" is already
       closed under the sum of pairs: starring it (the pluralization of a
       2-place relation mentioned on p. 30) adds nothing.
   (b) Sums of assignments that verify (12b) verify (12b), for any basic
       predicates.
   (c) Cumulativity is needed: with the unstarred extensions (9) and (10)
       the starred 2-place relation holds of Casey+Stacey and Red+Green,
       and no event has Casey+Stacey as agent and Red+Green lifted; (10)
       is not K.CUM.
   (d) Ours.  The converse of what (a) gives fails: the event-based form
       can hold where the starred 2-place relation over the basic
       extensions does not (one event with two agents of its parts and an
       undivided theme). *)
Definition lexical_cumulativity_statement : Prop :=
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (ag V : D -> E -> Prop),
     K.CUM j k ag -> K.CUM j k V ->
     forall x y,
       star2 j j (fun x y => exists e, ag x e /\ V y e) x y <->
       exists e, ag x e /\ V y e) /\
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (N1 N2 : D -> Prop) (ag V : D -> E -> Prop) x y e x' y' e',
     lf12b j k N1 N2 ag V x y e -> lf12b j k N1 N2 ag V x' y' e' ->
     lf12b j k N1 N2 ag V (j x x') (j y y') (k e e')) /\
  (pstar (fun x y => exists e, agent10 x e /\ lift9 y e)
         (Casey +' Stacey) (Red +' Green) /\
   ~ (exists e, agent10 (Casey +' Stacey) e /\ lift9 (Red +' Green) e) /\
   ~ K.CUM Pos.lor Pos.lor agent10) /\
  (let ag := rel [(1, 1); (2, 2)] in
   let V := rel [(4, 3)] in
   (exists e, pstar ag 3 e /\ pstar V 4 e) /\
   ~ pstar (fun x y => exists e, ag x e /\ V y e) 3 4).

(* (11a) and (11b), p. 12, as printed (in the paper's order). *)
Definition lift11 : list (positive * positive) :=
  [(Red, e1); (Red, e2); (Red, e3); (Green, e4); (Red, e1 +' e2);
   (Red, e1 +' e3); (Red +' Green, e1 +' e4); (Red, e2 +' e3);
   (Red +' Green, e2 +' e4); (Red +' Green, e3 +' e4);
   (Red, e1 +' e2 +' e3); (Red +' Green, e1 +' e2 +' e4);
   (Red +' Green, e1 +' e3 +' e4); (Red +' Green, e2 +' e3 +' e4);
   (Red +' Green, e1 +' e2 +' e3 +' e4)].
Definition agent11 : list (positive * positive) :=
  [(Casey, e1); (Stacey, e2); (Stacey, e3); (Casey +' Stacey, e4);
   (Casey +' Stacey, e1 +' e2); (Casey +' Stacey, e1 +' e3);
   (Casey +' Stacey, e1 +' e4); (Stacey, e2 +' e3);
   (Casey +' Stacey, e2 +' e4); (Casey +' Stacey, e3 +' e4);
   (Casey +' Stacey, e1 +' e2 +' e3); (Casey +' Stacey, e1 +' e2 +' e4);
   (Casey +' Stacey, e1 +' e3 +' e4); (Casey +' Stacey, e2 +' e3 +' e4);
   (Casey +' Stacey, e1 +' e2 +' e3 +' e4)].

(* Ours.  P. 14 counts "atomic pairs" of a starred extension without
   defining them.  Reading used: a pair of the extension with no other
   pair of the extension below it (componentwise). *)
Definition min_pair (T : positive -> positive -> Prop) (x e : positive) :=
  T x e /\
  forall x' e', T x' e' -> part x' x -> part e' e -> x' = x /\ e' = e.
(* The other reading: an atom of the domain of pairs. *)
Definition ppart (p q : positive * positive) : Prop :=
  part (fst p) (fst q) /\ part (snd p) (snd q).

(* Statement 3.  Section 3, pp. 11-14: the worked example.
   (a), (b) The stars of (9) and (10) are exactly the fifteen pairs of
       (11a) and of (11b).
   (c) (12c): e1+e2+e3+e4, Casey+Stacey, Red+Green verify (12b),
       cardinalities included.
   (d) P. 13: (13a) is verified by exactly e1+e2, e1+e3 and e1+e2+e3, and
       (13b) by exactly e4.
   (e) P. 13: e2+e3 has Stacey as agent and two proper subevents that are
       liftings of Red by Stacey; Casey's only lifting of Red is e1.
   (f) Pp. 13-14: e4 is the one event in which Green alone was lifted;
       its agent is Casey+Stacey and it has no subevent in which Green
       was lifted by Casey or by Stacey.
   (g) P. 14, (14): fourteen events in which Red was lifted, eleven
       liftings whose agent is Casey+Stacey; each event in which Red was
       lifted has e1, e2 or e3 as a part.
   (h) P. 14: exactly three atomic pairs connect Red to a lifting and
       exactly one connects Casey+Stacey to one, with min_pair.  Read as
       atoms of the domain of pairs, no pair with Casey+Stacey is atomic. *)
Definition table1_statement : Prop :=
  (forall y e, pstar lift9 y e <-> In (y, e) lift11) /\
  (forall x e, pstar agent10 x e <-> In (x, e) agent11) /\
  (L.FinStar Pos.lor child (Casey +' Stacey) /\
   Card part (Casey +' Stacey) 2 /\
   pstar agent10 (Casey +' Stacey) (e1 +' e2 +' e3 +' e4) /\
   L.FinStar Pos.lor box (Red +' Green) /\
   Card part (Red +' Green) 2 /\
   pstar lift9 (Red +' Green) (e1 +' e2 +' e3 +' e4)) /\
  ((forall e, pstar agent10 (Casey +' Stacey) e /\ pstar lift9 Red e <->
              In e [e1 +' e2; e1 +' e3; e1 +' e2 +' e3]) /\
   (forall e, pstar agent10 (Casey +' Stacey) e /\ pstar lift9 Green e <->
              e = e4)) /\
  (pstar agent10 Stacey (e2 +' e3) /\
   M.Proper part e2 (e2 +' e3) /\ M.Proper part e3 (e2 +' e3) /\
   e2 <> e3 /\
   pstar agent10 Stacey e2 /\ pstar lift9 Red e2 /\
   pstar agent10 Stacey e3 /\ pstar lift9 Red e3 /\
   (forall e, pstar agent10 Casey e /\ pstar lift9 Red e <-> e = e1)) /\
  ((forall e, pstar lift9 Green e <-> e = e4) /\
   forall e, part e e4 -> pstar lift9 Green e ->
             ~ pstar agent10 Casey e /\ ~ pstar agent10 Stacey e) /\
  (Count (fun e => exists y, pstar lift9 y e /\ part Red y) 14 /\
   Count (fun e => pstar agent10 (Casey +' Stacey) e) 11 /\
   (forall e, (exists y, pstar lift9 y e /\ part Red y) ->
              part e1 e \/ part e2 e \/ part e3 e)) /\
  (Count (min_pair (pstar lift9) Red) 3 /\
   Count (min_pair (pstar agent10) (Casey +' Stacey)) 1 /\
   (forall e, ~ M.Atomic ppart (Casey +' Stacey, e))).

(* ------------------------------------------------------------------ *)
(* Part C.  Phrasal cumulativity and distributive readings (section 4). *)
(* ------------------------------------------------------------------ *)

Section Phrasal.
Context {D E : Type} (R : D -> D -> Prop) (j : D -> D -> D)
        (k : E -> E -> E).

(* (19a), p. 16, without its outer star: the sister of the subject,
   \x \e Ey [*box(y) & /y/ = 2 & *lift(y)(e) & *agent(x)(e)]. *)
Definition vp19 (N2 : D -> Prop) (V ag : D -> E -> Prop) (x : D) (e : E) :=
  exists y, L.FinStar j N2 y /\ Card R y 2 /\ star2 j k V y e /\
            star2 j k ag x e.

(* (12a), p. 13: lexical cumulativity only. *)
Definition lex12 (N1 N2 : D -> Prop) (V ag : D -> E -> Prop) : Prop :=
  exists e x, L.FinStar j N1 x /\ Card R x 2 /\ vp19 N2 V ag x e.

(* (18a), p. 16, with (19a): the subject's sister is starred. *)
Definition phr18a (N1 N2 : D -> Prop) (V ag : D -> E -> Prop) : Prop :=
  exists e x, L.FinStar j N1 x /\ Card R x 2 /\
              star2 j k (vp19 N2 V ag) x e.

(* Ours.  A distributive scenario for a relation P between individuals
   and events (p. 16: "each one of two boys lifted two boxes"): x and e
   are the sums of a non-empty list of pairs, each an atomic individual
   with an event of its own that P relates it to. *)
Definition Dist (P : D -> E -> Prop) (x : D) (e : E) : Prop :=
  exists (p : D * E) (l : list (D * E)),
    Forall (fun q => M.Atomic R (fst q) /\ P (fst q) (snd q)) (p :: l) /\
    fold_left (psum j k) l p = (x, e).
End Phrasal.

(* A scenario for p. 16, "each one of two boys lifted two boxes.  Such
   events might involve up to four boxes": Casey lifts two boxes in one
   lifting, Stacey two others in another (ours). *)
Definition boxesA := set [4; 8; 16; 32].
Definition liftA := rel [(4 +' 8, 1); (16 +' 32, 2)].
Definition agentA := rel [(Casey, 1); (Stacey, 2)].

(* Statement 4.  Section 4, pp. 16-17, (15), (18), (19): distributive
   interpretations come from starring the plural DP's sister predicate.
   (a) The starred predicate covers what the unstarred one covers and
       every distributive scenario.
   (b) So (12a) entails (18a): "18(a) and (b) still cover all the
       scenarios we discussed before" (p. 17).
   (c) The phrasal star is needed: in the four-box scenario the scenario
       is distributive, (18a) is true and (12a) is false.
   (d) The star does not impose distribution to atoms: in Table 1 the
       unstarred sister predicate holds of Casey+Stacey and e1+...+e4,
       and no distributive scenario for Casey+Stacey exists. *)
Definition distributive_statement : Prop :=
  (forall (D E : Type) (R : D -> D -> Prop) (j : D -> D -> D)
          (k : E -> E -> E) (P : D -> E -> Prop) x e,
     P x e \/ Dist R j k P x e -> star2 j k P x e) /\
  (forall (D E : Type) (R : D -> D -> Prop) (j : D -> D -> D)
          (k : E -> E -> E) (N1 N2 : D -> Prop) (V ag : D -> E -> Prop),
     lex12 R j k N1 N2 V ag -> phr18a R j k N1 N2 V ag) /\
  (Dist part Pos.lor Pos.lor (vp19 part Pos.lor Pos.lor boxesA liftA agentA)
        (Casey +' Stacey) (1 +' 2) /\
   phr18a part Pos.lor Pos.lor child boxesA liftA agentA /\
   ~ lex12 part Pos.lor Pos.lor child boxesA liftA agentA) /\
  (vp19 part Pos.lor Pos.lor box lift9 agent10
        (Casey +' Stacey) (e1 +' e2 +' e3 +' e4) /\
   forall e, ~ Dist part Pos.lor Pos.lor
                 (vp19 part Pos.lor Pos.lor box lift9 agent10)
                 (Casey +' Stacey) e).

(* ------------------------------------------------------------------ *)
(* Part D.  Singular indefinites do not distribute (section 5).        *)
(* ------------------------------------------------------------------ *)

(* (24a) = (25c), pp. 20-21: \e Ex [ball(x) & *bounce(x)(e)].  V stands
   for the already cumulative verb denotation. *)
Definition vp24a {D E : Type} (N : D -> Prop) (V : D -> E -> Prop) (e : E) :=
  exists x, N x /\ V x e.

(* (37), p. 36: \P \e [e = sigma e' [P(e') & e' < e]].  The paper reads
   sigma as the supremum, "if it exists" (p. 22).  We use the Atlas
   M.LUB and ask for at least one such e' (ours: without a null element
   the empty set has no sum). *)
Definition jeweils37 {E : Type} (S : E -> E -> Prop) (P : E -> Prop) (e : E) :=
  (exists e', P e' /\ M.Proper S e' e) /\
  M.LUB S (fun e' => P e' /\ M.Proper S e' e) e.

(* (28a), p. 23: \P \e [P(e) & e = sigma e' [P(e') & e' < e]]. *)
Definition iter28a {E : Type} (S : E -> E -> Prop) (P : E -> Prop) (e : E) :=
  P e /\ jeweils37 S P e.

(* (23b), p. 20, as a scenario (ours): ball 1 is bounced in events 1 and
   2, ball 2 in event 4. *)
Definition ball := set [1; 2].
Definition bounce := rel [(1, 1); (1, 2); (2, 4)].
(* A scenario that breaks the paper's "minimal events" (ours): event 3 =
   1 + 2 is also listed as a bouncing of ball 1 alone. *)
Definition bounceX := rel [(1, 1); (2, 2); (1, 3)].

(* Statement 5.  Section 5, pp. 20-24, (23)-(25), (28a), (29); (37) p. 36.
   (a) P. 21: (25c) "can describe an iterated event made up of events
       which themselves have the property (25c)": two bouncings of the
       same ball sum to a bouncing of that ball.
   (b) P. 21: "whenever 25(c) is true of an event e and a subevent e' of
       e, the ball in e' is bound to be the same as the ball in e".  The
       paper derives this from events being "minimal" (prose, p. 21).
       Our rendering of that premise is the Atlas K.UP (an event has one
       theme) for the cumulative verb denotation; with it, and singular
       nouns true of atoms only, the claim holds.
   (c) Without K.UP the claim fails (bounceX), all else being as in (b).
   (d) The premises of (b) can be met: the model domain is ordered with
       binary joins, the balls are atoms, and *bounce satisfies K.UP.
   (e) (24a) against (24b), p. 20: (24a) holds of 1+2 (one ball, twice)
       and not of 1+4 (two balls); its star (24b) holds of 1+4.
   (f) (28a) applied to (24a), as in (29): true of 1+2, false of the
       single bouncing 1 and of 1+4.  (37), which lacks the conjunct
       P(e), is true of 1+4. *)
Definition single_ball_statement : Prop :=
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (N : D -> Prop) (bnc : D -> E -> Prop) x e e',
     j x x = x -> N x -> star2 j k bnc x e -> star2 j k bnc x e' ->
     N x /\ star2 j k bnc x (k e e')) /\
  (forall (D E : Type) (R : D -> D -> Prop) (S : E -> E -> Prop)
          (j : D -> D -> D) (k : E -> E -> E)
          (N : D -> Prop) (V : D -> E -> Prop),
     M.Joins R j -> M.Order S -> M.Joins S k ->
     K.CUM j k V -> K.UP V -> (forall x, N x -> M.Atomic R x) ->
     forall e e' x x',
       S e' e -> N x -> V x e -> N x' -> V x' e' -> x' = x) /\
  (K.CUM Pos.lor Pos.lor (pstar bounceX) /\
   (forall x, ball x -> M.Atomic part x) /\
   part 2 3 /\ ball 1 /\ pstar bounceX 1 3 /\ ball 2 /\ pstar bounceX 2 2 /\
   ~ K.UP (pstar bounceX)) /\
  (M.Order part /\ M.Joins part Pos.lor /\
   (forall x, ball x -> M.Atomic part x) /\ K.UP (pstar bounce)) /\
  (vp24a ball (pstar bounce) (1 +' 2) /\
   ~ vp24a ball (pstar bounce) (1 +' 4) /\
   L.FinStar Pos.lor (vp24a ball (pstar bounce)) (1 +' 4)) /\
  (iter28a part (vp24a ball (pstar bounce)) (1 +' 2) /\
   ~ iter28a part (vp24a ball (pstar bounce)) 1 /\
   ~ iter28a part (vp24a ball (pstar bounce)) (1 +' 4) /\
   jeweils37 part (vp24a ball (pstar bounce)) (1 +' 4)).

(* ------------------------------------------------------------------ *)
(* Part E.  Two examples of section 6.                                 *)
(* ------------------------------------------------------------------ *)

Section Teachers.
Context {D E : Type} (j : D -> D -> D) (k : E -> E -> E)
        (bm : D -> Prop) (agent gave goal : D -> E -> Prop).

(* (30), p. 30, without its outer star:
   \y \e Ez [bad-mark(z) & *gave(z)(e) & *goal(y)(e)]. *)
Definition inner30 (y : D) (e : E) : Prop :=
  exists z, bm z /\ star2 j k gave z e /\ star2 j k goal y e.

(* (32), p. 31: *agent(x)(e) & [starred (30)](y)(e). *)
Definition lf32 (x y : D) (e : E) : Prop :=
  star2 j k agent x e /\ star2 j k inner30 y e.

(* P. 30: Beck and Sauerland's 2-place relation
   \x \y Ez [bad-mark(z) & gave-to(y)(z)(x)].  Ours: gave-to is read off
   the basic event relations. *)
Definition bs (x y : D) : Prop :=
  exists z e, bm z /\ agent x e /\ gave z e /\ goal y e.
End Teachers.

(* A small version of the scenario of p. 30, "each of the students got a
   bad mark from only one of the teachers" (ours: two teachers 1, 2;
   three students 4, 8, 16; three marks 32, 64, 128; three givings). *)
Definition bmT := set [32; 64; 128].
Definition agentT := rel [(1, 1); (1, 2); (2, 4)].
Definition gaveT := rel [(32, 1); (64, 2); (128, 4)].
Definition goalT := rel [(4, 1); (8, 2); (16, 4)].

(* Statement 6.  Section 6, pp. 30-31, second (29)-(32).
   (a) Whenever the starred 2-place relation of Beck and Sauerland holds
       of x and y, some event verifies (32): the reading is derived
       "without pluralizing more than one non-event argument at a time".
   (b) In the scenario the starred 2-place relation holds of the two
       teachers and the three students, and (32) holds of the sum event.
   (c) The star on (30) is needed and "blocks lambda-conversion"
       (footnote 30): the unstarred (30) is false of the three students
       and the sum event, and with lexical cumulativity alone no event
       and no bad mark verify the sentence. *)
Definition teachers_statement : Prop :=
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (bm : D -> Prop) (agent gave goal : D -> E -> Prop) x y,
     star2 j j (bs bm agent gave goal) x y ->
     exists e, lf32 j k bm agent gave goal x y e) /\
  (pstar (bs bmT agentT gaveT goalT) (1 +' 2) (4 +' 8 +' 16) /\
   lf32 Pos.lor Pos.lor bmT agentT gaveT goalT
        (1 +' 2) (4 +' 8 +' 16) (1 +' 2 +' 4)) /\
  (~ inner30 Pos.lor Pos.lor bmT gaveT goalT (4 +' 8 +' 16) (1 +' 2 +' 4) /\
   ~ (exists e z, bmT z /\ pstar agentT (1 +' 2) e /\ pstar gaveT z e /\
                  pstar goalT (4 +' 8 +' 16) e)).

(* (34a), p. 32: \x \e [*agent(x)(e) & Ey [wheel(y) & *hold(y)(e)]]. *)
Definition vp34a {D E : Type} (j : D -> D -> D) (k : E -> E -> E)
    (wheel : D -> Prop) (agent hold : D -> E -> Prop) (x : D) (e : E) :=
  star2 j k agent x e /\ exists y, wheel y /\ star2 j k hold y e.

(* Figure 5, p. 31: boys 1, 2, 4; wheels 8, 16.  "Most naturally
   conceptualized as a single event" (p. 32): one event, 1. *)
Definition wheel5 := set [8; 16].
Definition agent5 := rel [(1 +' 2 +' 4, 1)].
Definition hold5 := rel [(8 +' 16, 1)].
(* The event-less reconstruction, p. 32: the unstarred VP is true of
   Boy1+Boy2 and of Boy2+Boy3. *)
Definition hw5 := set [1 +' 2; 2 +' 4].
(* Figure 6, p. 32: the two subevents admitted (events 1 and 2). *)
Definition agent6 := rel [(1 +' 2, 1); (2 +' 4, 2)].
Definition hold6 := rel [(8, 1); (16, 2)].
(* Figure 7, p. 34: four pairs of children, four wheels, four events. *)
Definition wheel7 := set [256; 512; 1024; 2048].
Definition agent7 := rel [(1 +' 2, 1); (4 +' 8, 2); (16 +' 32, 4); (64 +' 128, 8)].
Definition hold7 := rel [(256, 1); (512, 2); (1024, 4); (2048, 8)].

(* Statement 7.  Section 6, pp. 31-34, (33), (34), Figures 5-7.
   (a) At an atomic event the star on a relation between individuals and
       events adds only sums of individuals that the unstarred relation
       already relates to that same event.
   (b) Ours.  Whatever the events are: if (34a) relates x1 to some event
       and x2 to some event, (34b) relates x1+x2 to some event.
   (c) Figure 5 with one event: the event-less starred VP is true of the
       three boys (Winter's objection, p. 32); the event is atomic;
       (34a) holds of nothing, so (34b) is false of the three boys and
       the event, and also no event verifies "Boy1 and Boy2 are holding a
       wheel".
   (d) Figure 6: with the two subevents (34b) holds of the three boys.
   (e) Figure 7: (34b) holds of the eight children and the sum of the
       four events.  They are not the sum of two pairs satisfying (34a),
       which is how the condition is worded on p. 32. *)
Definition winter_statement : Prop :=
  (forall (D E : Type) (S : E -> E -> Prop) (j : D -> D -> D)
          (k : E -> E -> E) (P : D -> E -> Prop) (e : E),
     M.Order S -> M.Joins S k -> M.Atomic S e ->
     forall x, star2 j k P x e <-> L.FinStar j (fun x => P x e) x) /\
  (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
          (P : D -> E -> Prop) x1 x2,
     (exists e, P x1 e) -> (exists e, P x2 e) ->
     exists e, star2 j k P (j x1 x2) e) /\
  (L.FinStar Pos.lor hw5 (1 +' 2 +' 4) /\
   M.Atomic part 1 /\
   (forall x e, ~ vp34a Pos.lor Pos.lor wheel5 agent5 hold5 x e) /\
   ~ pstar (vp34a Pos.lor Pos.lor wheel5 agent5 hold5) (1 +' 2 +' 4) 1 /\
   ~ (exists e, vp34a Pos.lor Pos.lor wheel5 agent5 hold5 (1 +' 2) e)) /\
  (vp34a Pos.lor Pos.lor wheel5 agent6 hold6 (1 +' 2) 1 /\
   vp34a Pos.lor Pos.lor wheel5 agent6 hold6 (2 +' 4) 2 /\
   pstar (vp34a Pos.lor Pos.lor wheel5 agent6 hold6) (1 +' 2 +' 4) (1 +' 2)) /\
  (pstar (vp34a Pos.lor Pos.lor wheel7 agent7 hold7) 255 15 /\
   ~ (exists x1 x2 f1 f2,
        vp34a Pos.lor Pos.lor wheel7 agent7 hold7 x1 f1 /\
        vp34a Pos.lor Pos.lor wheel7 agent7 hold7 x2 f2 /\
        x1 +' x2 = 255 /\ f1 +' f2 = 15)).

(* ------------------------------------------------------------------ *)
(* Part F.  Bridge to the Atlas Davidson core.                         *)
(* ------------------------------------------------------------------ *)

(* Ours.  The Atlas Dv.reading takes one relation between an agent, an
   object and an event, and a list of event modifiers; its header says it
   has no neo-Davidsonian decomposition.  The paper's logical forms are
   the instance in which that relation is a conjunction of two thematic
   relations. *)
Definition nd_action {D E : Type} (ag V : D -> E -> Prop) (x y : D) (e : E) :=
  ag x e /\ V y e.

(* Ours: "is a single (atomic) event" and "took place in the hall"
   (events e1, e2, e3 of Table 1 and their sums). *)
Definition single (e : positive) : Prop := M.Atomic part e.
Definition hall : positive -> Prop := L.FinStar Pos.lor (set [e1; e2; e3]).

(* Statement 8 (ours).  Bridge to atlas/pilots/Davidson1967.v.
   (a) The event-closed form Ee [ag(x)(e) & V(y)(e)] is the Atlas reading
       of nd_action with no modifiers.
   (b) Preserved: if the action relation is cumulative in its three
       places and every modifier is closed under sum (K.ClosedSum), the
       Atlas reading is closed under sum of agents and of objects.  Two
       cumulative thematic relations (K.CUM) give such an action.
   (c) Separating example, Table 1: with the modifier "single", which is
       not closed under sum, Casey lifted Red and Stacey lifted Red, and
       Casey+Stacey did not.
   (d) The premises can be met, Table 1: "hall" is closed under sum, and
       the reading with it holds of Casey, of Stacey and of their sum. *)
Definition davidson_bridge_statement : Prop :=
  (forall (D E : Type) (ag V : D -> E -> Prop) x y,
     (exists e, ag x e /\ V y e) <->
     Dv.reading D E (nd_action ag V) x y []) /\
  ((forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
           (action : D -> D -> E -> Prop) (mods : list (E -> Prop)),
      (forall x y e x' y' e', action x y e -> action x' y' e' ->
                              action (j x x') (j y y') (k e e')) ->
      Forall (K.ClosedSum k) mods ->
      forall x y x' y',
        Dv.reading D E action x y mods -> Dv.reading D E action x' y' mods ->
        Dv.reading D E action (j x x') (j y y') mods) /\
   (forall (D E : Type) (j : D -> D -> D) (k : E -> E -> E)
           (ag V : D -> E -> Prop),
      K.CUM j k ag -> K.CUM j k V ->
      forall x y e x' y' e', nd_action ag V x y e -> nd_action ag V x' y' e' ->
                             nd_action ag V (j x x') (j y y') (k e e'))) /\
  (let act := nd_action (pstar agent10) (pstar lift9) in
   Dv.reading positive positive act Casey Red [single] /\
   Dv.reading positive positive act Stacey Red [single] /\
   ~ Dv.reading positive positive act (Casey +' Stacey) Red [single] /\
   ~ K.ClosedSum Pos.lor single) /\
  (let act := nd_action (pstar agent10) (pstar lift9) in
   K.ClosedSum Pos.lor hall /\
   Dv.reading positive positive act Casey Red [hall] /\
   Dv.reading positive positive act Stacey Red [hall] /\
   Dv.reading positive positive act (Casey +' Stacey) Red [hall]).
