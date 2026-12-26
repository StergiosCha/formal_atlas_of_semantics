(* PostsupSpec.v -- statements only.  Proofs are in PostsupProofs.v.

   Source: R. Henderson (2014), "Dependent indefinites and their
   post-suppositions", Semantics and Pragmatics 7, Article 6, pp. 1-58.
   The journal numbers pages 6:1 to 6:58; "p. 27" below means 6:27.
   Examples and definitions are cited by the paper's numbers.  The formal
   pages (pp. 16-46 and Appendix A, pp. 52-54) were read from the PDF page
   images.

   Atlas core reused (pinned at bbd0721):
     atlas/mtt_ranta/Numerals_IC.v   at_least, exactly (the numeral relative
                                     to an identity criterion), S5_downward,
                                     S6_monotone

   Everything marked "ours" is not in the paper.

   Choices of representation (ours), each a place where this file is
   narrower than the paper:
     R1  One domain of entities for individuals and events (the paper has
         two sorts, p. 19 and p. 52).  The part-of relation and the atoms
         are given by the model; the paper takes the nonempty subsets of a
         set of atoms (p. 19, p. 52).  The finite models below list only the
         sums an example needs.
     R2  Relation symbols are unary or binary (the paper: n-ary, (38)).
         Cumulative closure of relations (footnote 6, p. 21) is not built
         in; a model supplies the relation it wants.
     R3  Sets of assignments are predicates; "G = H" is read as having the
         same members.  Index sets of post-suppositions are lists read as
         finite sets; "zeta = zeta'" is read as having the same members.
     R4  The overline of (57)/(136) applies to basic conditions only
         (relations, the cardinality tests, r-part).  The paper allows any
         test in the sense of (124).  Every overlined formula the paper
         prints is a basic condition.  With this restriction the clause
         (137b), which evaluates the tests in the index, needs no recursion
         through the index.
     R5  A flat conjunction of the paper is parsed to the right. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Require mtt_ranta.Numerals_IC.

Module NI := mtt_ranta.Numerals_IC.

(* ------------------------------------------------------------------ *)
(* Part A.  The plural logic (section 3.1 and Appendix A).             *)
(* ------------------------------------------------------------------ *)

Definition var := nat.

(* Models, p. 19 and p. 52, with R1 and R2. *)
Record model : Type := mkModel {
  ent : Type;
  atomic : ent -> Prop;
  part_of : ent -> ent -> Prop;
  rel1 : nat -> ent -> Prop;
  rel2 : nat -> ent -> ent -> Prop }.

(* Basic conditions: (38)-(43), p. 20; (92), p. 40; (125)-(130), p. 53. *)
Inductive cond : Type :=
| CRel1 (r : nat) (x : var)        (* R(x), (38) *)
| CRel2 (r : nat) (x y : var)      (* R(x,y), (38) *)
| CEvEq (x : var) (n : nat)        (* x = n, evaluation level, (42) *)
| CEvGt (x : var) (n : nat)        (* x > n, evaluation level, (43) *)
| CDom (x : var) (n : nat)         (* one(x), two(x), ...: domain level, (39)-(40) *)
| CRpart (x y : var).              (* r-part(x,y), (92) *)

(* Formulas: (44), (45), (50), (51), (57); Appendix A (131)-(137). *)
Inductive form : Type :=
| FCond (c : cond)
| FRand (x : var)                  (* [x], (45) *)
| FAnd (f g : form)                (* (44), (131) *)
| FOr (f g : form)                 (* (132) *)
| FMax (x : var) (f : form)        (* max^x, (50), (134) *)
| FMax2 (x y : var) (f : form)     (* max^{x,y}, footnote 20 p. 40, (135) *)
| FPost (c : cond)                 (* the overline, (57), (136); R4 *)
| FDelta (f : form).               (* delta, (51), (81), (137) *)

(* Index sets, R3. *)
Definition ixeq (z z' : list cond) : Prop := forall c, In c z <-> In c z'.

Section Logic.
Variable M : model.

Definition asg : Type := var -> ent M.
Definition aset : Type := asg -> Prop.
Definition seteq (G H : aset) : Prop := forall g, G g <-> H g.
Definition inh (G : aset) : Prop := exists g, G g.
Definition sing (g : asg) : aset := fun g' => g' = g.
Definition upd (g : asg) (x : var) (d : ent M) : asg :=
  fun v => if Nat.eqb v x then d else g v.

(* (41), p. 20; (120), p. 53: G(x). *)
Definition vals (G : aset) (x : var) : ent M -> Prop :=
  fun d => exists g, G g /\ g x = d.

(* (121): cardinality, stated without a counting function (ours):
   at least n, and exactly n. *)
Definition card_ge (X : ent M -> Prop) (n : nat) : Prop :=
  exists l : list (ent M), length l = n /\ NoDup l /\ Forall X l.
Definition card_eq (X : ent M -> Prop) (n : nat) : Prop :=
  card_ge X n /\ ~ card_ge X (S n).

(* Proper inclusion, as used in (50). *)
Definition psub (X Y : ent M -> Prop) : Prop :=
  (forall d, X d -> Y d) /\ ~ (forall d, Y d -> X d).

(* (122), p. 53: atoms_G(x), the atoms below the sum of G(x).  Stated
   without the sum: an atom is below a sum iff it is below a summand, as
   in the paper's domains of sets (ours). *)
Definition atomsG (G : aset) (x : var) : ent M -> Prop :=
  fun d => atomic M d /\ exists v, vals G x v /\ part_of M d v.

(* (91), p. 40; (123), p. 53: parts_G(x). *)
Definition parts (G : aset) (x : var) : ent M -> Prop :=
  fun d => (card_ge (vals G x) 2 /\ vals G x d) \/
           (~ card_ge (vals G x) 2 /\ atomsG G x d).

(* What a basic condition requires of a set of assignments: the third
   conjunct of (125)-(130).  (128)-(129) are printed without the index and
   are read like (125).  In (130) "x in parts_G(y)" is read as: every
   value of x in G is in parts_G(y) (ours). *)
Definition holds (c : cond) (H : aset) : Prop :=
  match c with
  | CRel1 r x => forall h, H h -> rel1 M r (h x)
  | CRel2 r x y => forall h, H h -> rel2 M r (h x) (h y)
  | CEvEq x n => card_eq (vals H x) n
  | CEvGt x n => card_ge (vals H x) (S n)
  | CDom x n => forall h, H h ->
      card_eq (fun d => part_of M d (h x) /\ atomic M d) n
  | CRpart x y => forall h, H h -> parts H y (h x)
  end.

(* (45), p. 20; (119), p. 53: G[x]H. *)
Definition rassign (x : var) (G H : aset) : Prop :=
  (forall g, G g -> exists h, H h /\ forall v, v <> x -> g v = h v) /\
  (forall h, H h -> exists g, G g /\ forall v, v <> x -> g v = h v).

(* Appendix A, (125)-(137), pp. 53-54: satisfaction relative to sets of
   assignments indexed with sets of post-suppositions.
   In (137) the function F is total here and used on G only. *)
Fixpoint sem (f : form) (G : aset) (z : list cond) (H : aset)
             (z' : list cond) {struct f} : Prop :=
  match f with
  | FCond c => seteq G H /\ ixeq z z' /\ holds c H
  | FRand x => rassign x G H /\ ixeq z z'
  | FAnd f1 f2 => exists K z1, sem f1 G z K z1 /\ sem f2 K z1 H z'
  | FOr f1 f2 =>
      seteq G H /\ ixeq z z' /\
      exists K z1, sem f1 G z K z1 \/ sem f2 G z K z1
  | FMax x f1 =>
      let step := fun H0 : aset =>
        exists K z1, (rassign x G K /\ ixeq z z1) /\ sem f1 K z1 H0 z' in
      step H /\ ~ exists H', psub (vals H x) (vals H' x) /\ step H'
  | FMax2 x y f1 =>
      let step := fun H0 : aset =>
        exists K z1, (rassign x G K /\ ixeq z z1) /\
        exists K' z2, (rassign y K K' /\ ixeq z1 z2) /\ sem f1 K' z2 H0 z' in
      step H /\
      ~ exists H', (psub (vals H x) (vals H' x) \/
                    psub (vals H y) (vals H' y)) /\ step H'
  | FPost c => seteq G H /\ ixeq z' (c :: z)
  | FDelta f1 =>
      ixeq z z' /\
      exists (F : asg -> aset) (P : list cond),
        (forall h, H h <-> exists g, G g /\ F g h) /\
        (forall g, G g -> sem f1 (sing g) z (F g) (P ++ z)) /\
        Forall (fun c => holds c H) P
  end.

(* (58), p. 27; (138), p. 54: truth. *)
Definition true_at (f : form) (G : aset) : Prop :=
  exists (H : aset) (P : list cond),
    sem f G [] H P /\ Forall (fun c => holds c H) P.

(* Ours.  The post-suppositions a formula passes on to its context, and
   all the post-suppositions that occur in it. *)
Fixpoint posts (f : form) : list cond :=
  match f with
  | FPost c => [c]
  | FAnd f1 f2 => posts f2 ++ posts f1
  | FMax _ f1 => posts f1
  | FMax2 _ _ f1 => posts f1
  | _ => []
  end.

Fixpoint allposts (f : form) : list cond :=
  match f with
  | FPost c => [c]
  | FAnd f1 f2 => allposts f1 ++ allposts f2
  | FOr f1 f2 => allposts f1 ++ allposts f2
  | FMax _ f1 => allposts f1
  | FMax2 _ _ f1 => allposts f1
  | FDelta f1 => allposts f1
  | _ => []
  end.

Definition plain (f : form) : Prop := allposts f = [].

(* Ours.  Satisfaction without the index.  On formulas without an
   overline the clauses are (38)-(51) of section 3.1, pp. 20-23 (the last
   conjunct of the delta clause is then a condition on the empty list).
   An overlined condition does nothing; delta checks, at its own output,
   the post-suppositions its scope passes on. *)
Fixpoint ai (f : form) (G H : aset) {struct f} : Prop :=
  match f with
  | FCond c => seteq G H /\ holds c H
  | FRand x => rassign x G H
  | FAnd f1 f2 => exists K, ai f1 G K /\ ai f2 K H
  | FOr f1 f2 => seteq G H /\ exists K, ai f1 G K \/ ai f2 G K
  | FMax x f1 =>
      let step := fun H0 : aset => exists K, rassign x G K /\ ai f1 K H0 in
      step H /\ ~ exists H', psub (vals H x) (vals H' x) /\ step H'
  | FMax2 x y f1 =>
      let step := fun H0 : aset =>
        exists K, rassign x G K /\ exists K', rassign y K K' /\ ai f1 K' H0 in
      step H /\
      ~ exists H', (psub (vals H x) (vals H' x) \/
                    psub (vals H y) (vals H' y)) /\ step H'
  | FPost c => seteq G H
  | FDelta f1 =>
      exists F : asg -> aset,
        (forall h, H h <-> exists g, G g /\ F g h) /\
        (forall g, G g -> ai f1 (sing g) (F g)) /\
        Forall (fun c => holds c H) (posts f1)
  end.

(* (124), p. 53, for formulas without the index (ours): a test changes
   nothing. *)
Definition is_test (f : form) : Prop := forall G H, ai f G H -> seteq G H.

(* Ours, after p. 25: "For presuppositions, it must be interpreted
   relative to the input context, that is, before the at-issue content."
   The paper gives no clause. *)
Definition presup_true (c : cond) (f : form) (G : aset) : Prop :=
  holds c G /\ true_at f G.

(* Theta-roles are functions from events to individuals, p. 21. *)
Definition functional (r : nat) : Prop :=
  forall a b b', rel2 M r a b -> rel2 M r a b' -> b = b'.

End Logic.

(* The conditions the paper says are interpreted distributively over the
   assignments of a set: relations, (38) and footnote 16 p. 32, and the
   domain-level cardinality tests, (39) and p. 37. *)
Definition distributive (c : cond) : Prop :=
  match c with
  | CRel1 _ _ | CRel2 _ _ _ | CDom _ _ => True
  | _ => False
  end.

(* A run of conditions before a formula (R5). *)
Fixpoint conds (cs : list cond) (rest : form) : form :=
  match cs with
  | [] => rest
  | c :: t => FAnd (FCond c) (conds t rest)
  end.

(* ------------------------------------------------------------------ *)
(* Part B.  Post-suppositions in general.                              *)
(* ------------------------------------------------------------------ *)

(* Statement 1 (ours; it makes precise footnote 11, p. 27, and the prose
   under (58) and (61), pp. 27-28: the output "is a possible output for
   the at-issue content", post-suppositions "get passed into the indexed
   set of tests", and those in the scope of delta "are discharged",
   pp. 36-37).
   (a) If no post-supposition occurs twice in f, none of them is already
       in the incoming index, and the input is inhabited, then the indexed
       relation of Appendix A holds exactly when the index-free relation
       holds and the outgoing index is the incoming one plus posts f.
   (b) Hence truth (138) is: some output of the index-free relation
       satisfies posts f.
   (c) Without the first hypothesis (a) fails: as printed, (137b) lets a
       post-supposition in the scope of delta go unchecked at delta's
       output when the same test is already in the index.
   (d) Without an inhabited input (b) fails: at the empty set of
       assignments (137b) is met by the empty set of tests. *)
Definition index_elimination_statement : Prop :=
  (forall (M : model) (f : form), NoDup (allposts f) ->
     forall (G H : aset M) (z z' : list cond),
       inh M G -> (forall c, In c (allposts f) -> ~ In c z) ->
       (sem M f G z H z' <-> ai M f G H /\ ixeq z' (posts f ++ z))) /\
  (forall (M : model) (f : form) (G : aset M),
     NoDup (allposts f) -> inh M G ->
     (true_at M f G <->
      exists H, ai M f G H /\ Forall (fun c => holds M c H) (posts f))) /\
  (exists (M : model) (f : form) (G : aset M),
     inh M G /\ true_at M f G /\
     ~ exists H, ai M f G H /\ Forall (fun c => holds M c H) (posts f)) /\
  (exists (M : model) (f : form),
     NoDup (allposts f) /\ true_at M f (fun _ => False) /\
     ~ exists H, ai M f (fun _ => False) H /\
                 Forall (fun c => holds M c H) (posts f)).

(* The schema of (65), (68)-(70), p. 29: "Each of the students hugged
   [slot] dog".  x = 0, y = 1, e = 2; STUDENT, DOG, HUG are the unary
   symbols 0, 1, 2; AG and TH the binary symbols 0 and 1. *)
Definition vx : var := 0.
Definition vy : var := 1.
Definition ve : var := 2.
Definition STUDENT : nat := 0.
Definition DOG : nat := 1.
Definition HUG : nat := 2.
Definition AG : nat := 0.
Definition TH : nat := 1.

(* Default existential closure of the event argument, with its last
   theta-role: [e] /\ e = 1 /\ T /\ th(e,x).  (47)-(48), p. 21. *)
Definition closure_tail (e : var) (T : list cond) (th : nat) (x : var) : form :=
  FAnd (FRand e) (FAnd (FCond (CEvEq e 1)) (conds T (FCond (CRel2 th e x)))).

Definition hug_max : form :=
  FMax vx (FAnd (FCond (CDom vx 1)) (FCond (CRel1 STUDENT vx))).
Definition hug_rest : form :=
  conds [CDom vy 1; CRel1 DOG vy]
        (closure_tail ve [CRel1 HUG ve; CRel2 AG ve vx] TH vy).
Definition each_hug (slot : form) : form :=
  FAnd hug_max (FDelta (FAnd (FRand vy) (FAnd slot hug_rest))).

Definition dependent : form := FPost (CEvGt vy 1).  (* (64), p. 28; (69) *)
Definition plain_indef : form := FCond (CEvEq vy 1). (* (63), p. 28 *)
Definition local_test : form := FCond (CEvGt vy 1).  (* p. 30: "interpreted locally" *)

(* (70), p. 29. *)
Definition hug70 : form :=
  FAnd hug_max (FAnd (FDelta (FAnd (FRand vy) hug_rest)) (FCond (CEvGt vy 1))).

(* Statement 2.  P. 28: a post-suppositional formula "gets something like
   obligatory widest scope"; p. 29: "(69) is equivalent to (70), where
   y > 1 takes widest scope"; p. 37: within delta the post-suppositions
   "must be satisfied relative to the output" of delta.
   For formulas A, B, R without an overline, a condition c and an
   inhabited input:
   (a) outside delta, an overlined c is the plain test c placed last;
   (b) inside delta, it is the plain test c placed right after delta;
   (c) the instance: (69) and (70) are true in the same contexts. *)
Definition widest_scope_statement : Prop :=
  forall (M : model) (G : aset M), inh M G ->
  (forall (A B R : form) (c : cond), plain A -> plain B -> plain R ->
     (true_at M (FAnd B (FAnd (FPost c) R)) G <->
      true_at M (FAnd B (FAnd R (FCond c))) G) /\
     (true_at M (FAnd A (FDelta (FAnd B (FAnd (FPost c) R)))) G <->
      true_at M (FAnd A (FAnd (FDelta (FAnd B R)) (FCond c))) G)) /\
  (true_at M (each_hug dependent) G <-> true_at M hug70 G).

(* Statement 3 (ours, after p. 37: "the post-suppositions of modified
   numerals, which are domain-level cardinality tests like (39), can be
   satisfied relative to each h in H").  When the delay does not matter:
   for a distributive condition c followed in the scope of delta by a
   test T, the overlined c and the plain test c in the same place give
   the same truth conditions.  The evaluation-level tests are not
   distributive; statement 6 (a) and (e) separate the two for y > 1. *)
Definition distributive_delay_statement : Prop :=
  forall (M : model) (A B T : form) (c : cond) (G : aset M),
    plain A -> plain B -> plain T -> is_test M T -> distributive c ->
    inh M G ->
    (true_at M (FAnd A (FDelta (FAnd B (FAnd (FPost c) T)))) G <->
     true_at M (FAnd A (FDelta (FAnd B (FAnd (FCond c) T)))) G).

(* ------------------------------------------------------------------ *)
(* Part C.  Licensing.                                                 *)
(* ------------------------------------------------------------------ *)

(* The schema of (73)-(74), p. 32: a dependent indefinite with no
   licensor.  A introduces x; C are its restrictor conditions. *)
Definition unlicensed (A : form) (x : var) (C : list cond) (e : var)
                      (T : list cond) (th : nat) : form :=
  FAnd A (FAnd (FPost (CEvGt x 1)) (conds C (closure_tail e T th x))).

(* The schema of (69) with y > 1 "interpreted locally, that is, in the
   scope of the distributivity operator", p. 30. *)
Definition local_delta (A : form) (y : var) (C : list cond) (e : var)
                       (T : list cond) (th : nat) : form :=
  FAnd A (FDelta (FAnd (FRand y)
           (FAnd (FCond (CEvGt y 1)) (conds C (closure_tail e T th y))))).

(* Statement 4.  Pp. 31-33: "a theta dependency linking the event and
   dependent indefinite always fails to hold"; "no exhaustive theta-role
   function can hold between e and x because there can be no functional
   dependency between e and x" (p. 32).
   (a) If the theta-role is a function, the schema (74) is true in no
       inhabited context of any model.
   (b) Under the same hypothesis the local reading of (69) is true in no
       inhabited context.  P. 30 glosses the local reading as "we would
       incorrectly require each student to hug at least two dogs".
   (c) The hypothesis is needed: with a theta-role that is not a function
       an instance of (74) is true. *)
Definition theta_blocks_plurality_statement : Prop :=
  (forall (M : model) (A : form) (x : var) (C : list cond) (e : var)
          (T : list cond) (th : nat) (G : aset M),
     plain A -> functional M th -> inh M G ->
     ~ true_at M (unlicensed A x C e T th) G) /\
  (forall (M : model) (A : form) (y : var) (C : list cond) (e : var)
          (T : list cond) (th : nat) (G : aset M),
     plain A -> functional M th -> y <> e -> inh M G ->
     ~ true_at M (local_delta A y C e T th) G) /\
  (exists (M : model) (G : aset M),
     inh M G /\
     true_at M (unlicensed (FRand 0) 0 [CRel1 0 0] 1 [CRel1 1 1] 0) G).

(* one(x) /\ R(x), for a value. *)
Definition one_and (M : model) (r : nat) (a : ent M) : Prop :=
  card_eq M (fun d => part_of M d a /\ atomic M d) 1 /\ rel1 M r a.

(* Student a hugged dog b in event ev. *)
Definition hugs (M : model) (a ev b : ent M) : Prop :=
  one_and M STUDENT a /\ one_and M DOG b /\ rel1 M HUG ev /\
  rel2 M AG ev a /\ rel2 M TH ev b.

(* Statement 5.  Licensing by a distributive universal: (65), (68)-(71),
   pp. 29-31.  In any model and any inhabited context:
   (a) if a dog and a hugging can be named for each student, and two
       students get different dogs, (69) is true ("covariation, but not
       total covariation", p. 31);
   (b) if (69) is true, two different dogs were each hugged by a student
       ("False if they all hugged the same dog", (65));
   (c) the plain indefinite (63) needs no second dog;
   (d) ours: with (45) and (50) as printed, the universal is false when
       nothing satisfies its restrictor.
   (a) names the witnesses by functions; turning "each student hugged
   some dog" into such functions is a choice principle and is not
   assumed. *)
Definition delta_licensing_statement : Prop :=
  forall (M : model) (G : aset M), inh M G ->
  (forall dogf evf : ent M -> ent M,
     (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
     (exists a1 a2, one_and M STUDENT a1 /\ one_and M STUDENT a2 /\
                    dogf a1 <> dogf a2) ->
     true_at M (each_hug dependent) G) /\
  (true_at M (each_hug dependent) G ->
     exists a1 e1 b1 a2 e2 b2,
       hugs M a1 e1 b1 /\ hugs M a2 e2 b2 /\ b1 <> b2) /\
  (forall dogf evf : ent M -> ent M,
     (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
     (exists a, one_and M STUDENT a) ->
     true_at M (each_hug plain_indef) G) /\
  ((forall a, ~ one_and M STUDENT a) ->
     ~ true_at M (each_hug plain_indef) G).

(* The paper's scenarios for (65): three students, three dogs, three
   huggings; every entity is an atom. *)
Inductive hent : Type :=
| St1 | St2 | St3 | Dg1 | Dg2 | Dg3 | Hg1 | Hg2 | Hg3.

Definition hug_model (th : hent -> hent -> Prop) : model :=
  mkModel hent (fun _ => True) (fun a b => a = b)
    (fun r d => match r with
                | 0 => d = St1 \/ d = St2 \/ d = St3
                | 1 => d = Dg1 \/ d = Dg2 \/ d = Dg3
                | 2 => d = Hg1 \/ d = Hg2 \/ d = Hg3
                | _ => False
                end)
    (fun r a b => match r with
                  | 0 => (a = Hg1 /\ b = St1) \/ (a = Hg2 /\ b = St2) \/
                         (a = Hg3 /\ b = St3)
                  | 1 => th a b
                  | _ => False
                  end).

(* The figure on p. 30: each student hugged a different dog. *)
Definition M_own : model :=
  hug_model (fun a b => (a = Hg1 /\ b = Dg1) \/ (a = Hg2 /\ b = Dg2) \/
                        (a = Hg3 /\ b = Dg3)).
(* (71), p. 31: they all hugged the same dog. *)
Definition M_same : model :=
  hug_model (fun a b => (a = Hg1 \/ a = Hg2 \/ a = Hg3) /\ b = Dg1).
(* P. 31: two students hugged the same dog, the third another. *)
Definition M_two : model :=
  hug_model (fun a b => (a = Hg1 /\ b = Dg1) \/ (a = Hg2 /\ b = Dg1) \/
                        (a = Hg3 /\ b = Dg2)).

Definition g0 : var -> hent := fun _ => St1.
(* A context in which y already has two values. *)
Definition G2 : (var -> hent) -> Prop :=
  fun g => g = g0 \/ g = upd M_same g0 vy Dg2.

(* Statement 6.  The paper's examples, checked in the three models, in
   every inhabited context unless a context is named.
   (a) (69) is true when each student hugged a different dog (p. 30).
   (b) (69) is false when they all hugged the same dog ((65); (71)).
   (c) (69) is true when only two different dogs were hugged (p. 31).
   (d) The plain indefinite (63) is true when they all hugged the same dog.
   (e) The local reading of y > 1 is false in the model of (a) (p. 30).
   (f) The plain indefinite, evaluation singular under delta, is
       evaluation plural after the universal: (35), p. 16; p. 24.
   (g) Ours, after p. 25: a presupposed y > 1 is a different thing.  It
       fails in a context with one assignment in the model of (a), and it
       holds in the context G2 in the model of (b), where (69) is false. *)
Definition hug_examples_statement : Prop :=
  (forall G : aset M_own, inh M_own G -> true_at M_own (each_hug dependent) G) /\
  (forall G : aset M_same, inh M_same G ->
     ~ true_at M_same (each_hug dependent) G) /\
  (forall G : aset M_two, inh M_two G -> true_at M_two (each_hug dependent) G) /\
  (forall G : aset M_same, inh M_same G ->
     true_at M_same (each_hug plain_indef) G) /\
  (forall G : aset M_own, inh M_own G ->
     ~ true_at M_own (each_hug local_test) G) /\
  (forall G : aset M_own, inh M_own G ->
     true_at M_own (FAnd (each_hug plain_indef) (FCond (CEvGt vy 1))) G) /\
  (~ presup_true M_own (CEvGt vy 1) (each_hug plain_indef) (sing M_own g0) /\
   presup_true M_same (CEvGt vy 1) (each_hug plain_indef) G2 /\
   ~ true_at M_same (each_hug dependent) G2).

(* The pluractional -la', (91)-(93), p. 40:
   max^{e',x'}(e' > n /\ r-part(e',e) /\ r-part(x',x)) /\ TH(e',x'). *)
Definition la (n : nat) (e x e' x' : var) (th : nat) : form :=
  FAnd (FMax2 e' x' (conds [CEvGt e' n; CRpart e' e] (FCond (CRpart x' x))))
       (FCond (CRel2 th e' x')).

(* (102)-(104), p. 44: "I kept flipping tortillas one by one".
   x = 0, e = 1, e' = 2, x' = 3; TORTILLA and FLIP are the unary symbols
   0 and 1; TH is the binary symbol 0.  The threshold n of (93) is left
   to the context by the paper; it is 1 here (ours). *)
Definition tx : var := 0.
Definition te : var := 1.
Definition te' : var := 2.
Definition tx' : var := 3.
Definition TORT : nat := 0.
Definition FLIP : nat := 1.
Definition TTH : nat := 0.

Definition flip_la : form :=
  FAnd (FRand tx) (FAnd (FPost (CEvGt tx 1))
    (conds [CDom tx 1; CRel1 TORT tx]
       (FAnd (FRand te) (FAnd (FCond (CEvEq te 1))
          (conds [CRel1 FLIP te] (la 1 te tx te' tx' TTH)))))).

(* The same sentence without -la': the schema (74). *)
Definition flip_bare : form :=
  unlicensed (FRand tx) tx [CDom tx 1; CRel1 TORT tx] te [CRel1 FLIP te] TTH.

(* Three tortillas, three flippings and the sum of the three flippings. *)
Inductive tent : Type := To1 | To2 | To3 | Fl1 | Fl2 | Fl3 | Fl123.

Definition tort_model (flip : tent -> Prop) (th : tent -> tent -> Prop) : model :=
  mkModel tent (fun d => d <> Fl123)
    (fun a b => a = b \/ (b = Fl123 /\ (a = Fl1 \/ a = Fl2 \/ a = Fl3)))
    (fun r d => match r with
                | 0 => d = To1 \/ d = To2 \/ d = To3
                | 1 => flip d
                | _ => False
                end)
    (fun r a b => match r with 0 => th a b | _ => False end).

(* (104): each flipping has its own tortilla. *)
Definition M_flip : model :=
  tort_model (fun d => d = Fl1 \/ d = Fl2 \/ d = Fl3 \/ d = Fl123)
             (fun a b => (a = Fl1 /\ b = To1) \/ (a = Fl2 /\ b = To2) \/
                         (a = Fl3 /\ b = To3)).
(* "Only one flipping", p. 44. *)
Definition M_oneflip : model :=
  tort_model (fun d => d = Fl1) (fun a b => a = Fl1 /\ b = To1).
(* "The same tortilla is flipped repeatedly", p. 44. *)
Definition M_sametort : model :=
  tort_model (fun d => d = Fl1 \/ d = Fl2 \/ d = Fl3 \/ d = Fl123)
             (fun a b => (a = Fl1 \/ a = Fl2 \/ a = Fl3) /\ b = To1).

(* Statement 7.  Licensing by the pluractional: (102)-(104), p. 44.
   "False if there is only one flipping or if the same tortilla is
   flipped repeatedly."  In every inhabited context:
   (a) (103) is true in the model of (104);
   (b) it is false with one flipping;
   (c) it is false when every flipping is of the same tortilla;
   (d) without -la' the sentence is false in the model of (104): the
       pattern of (72)-(74), p. 32. *)
Definition pluractional_example_statement : Prop :=
  (forall G : aset M_flip, inh M_flip G -> true_at M_flip flip_la G) /\
  (forall G : aset M_oneflip, inh M_oneflip G -> ~ true_at M_oneflip flip_la G) /\
  (forall G : aset M_sametort, inh M_sametort G ->
     ~ true_at M_sametort flip_la G) /\
  (forall G : aset M_flip, inh M_flip G -> ~ true_at M_flip flip_bare G).

(* ------------------------------------------------------------------ *)
(* Part D.  Bridge to the Atlas numerals.                              *)
(* ------------------------------------------------------------------ *)

(* The value of x, as a map from the assignments of H. *)
Definition value_at {M : model} (H : aset M) (x : var) : {h | H h} -> ent M :=
  fun h => proj1_sig h x.

(* The atoms below an entity. *)
Definition atoms_under {M : model} (a : ent M) : Type :=
  {d : ent M | part_of M d a /\ atomic M d}.

(* The matrix (37), p. 17: three assignments; x (variable 0) holds three
   atoms, y (variable 1) holds one non-atomic entity.  entity_4 is the sum
   of two atoms (ours). *)
Inductive fent : Type := En1 | En2 | En3 | En4 | At1 | At2.

Definition fig_model : model :=
  mkModel fent (fun d => d <> En4)
    (fun a b => a = b \/ (b = En4 /\ (a = At1 \/ a = At2)))
    (fun _ _ => False) (fun _ _ _ => False).

Definition fig_row (d : fent) : var -> fent :=
  fun v => match v with 0 => d | _ => En4 end.

Definition fig_H : aset fig_model :=
  fun h => h = fig_row En1 \/ h = fig_row En2 \/ h = fig_row En3.

(* Statement 8.  Bridge to atlas/mtt_ranta/Numerals_IC.v.  The paper's
   two levels of cardinality, pp. 18-20 and Figure 1 p. 19, are one Atlas
   numeral with two choices of what is counted.
   (a) Preserved.  x > n and x = n at the evaluation level are the Atlas
       "at least n+1" and "exactly n" on the assignments of H, counted by
       the value of x under identity.  one(x), two(x), ... at the domain
       level are the Atlas "exactly n" on the atoms below each value.
   (b) Used: through the Atlas theorems S5_downward and S6_monotone,
       x > n+1 in H gives x > n in every larger set of assignments.
   (c) The hypotheses met, and the two levels separated, on (37): the
       Atlas numeral counts three by the values of x and exactly one by
       the values of y; one(x) holds and two(y) holds.
   (d) Separating example for the criterion: counted by identity of
       assignments there are two, while x = 1. *)
Definition numeral_bridge_statement : Prop :=
  (forall (M : model) (H : aset M) (x : var) (n : nat),
     (holds M (CEvGt x n) H <->
      NI.at_least (S n) (value_at H x) (@eq (ent M)) (fun _ => True)) /\
     (holds M (CEvEq x n) H <->
      NI.exactly n (value_at H x) (@eq (ent M)) (fun _ => True)) /\
     (holds M (CDom x n) H <->
      forall h, H h ->
        NI.exactly n (fun d : atoms_under (h x) => proj1_sig d)
                   (@eq (ent M)) (fun _ => True))) /\
  (forall (M : model) (H H' : aset M) (x : var) (n : nat),
     (forall h, H h -> H' h) ->
     holds M (CEvGt x (S n)) H -> holds M (CEvGt x n) H') /\
  (NI.at_least 3 (value_at fig_H 0) (@eq fent) (fun _ => True) /\
   NI.exactly 1 (value_at fig_H 1) (@eq fent) (fun _ => True) /\
   holds fig_model (CDom 0 1) fig_H /\ holds fig_model (CDom 1 2) fig_H) /\
  (exists H : aset fig_model,
     NI.at_least 2 (fun h : {h | H h} => proj1_sig h)
                (@eq (var -> fent)) (fun _ => True) /\
     holds fig_model (CEvEq 0 1) H).
