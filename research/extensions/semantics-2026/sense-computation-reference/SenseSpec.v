(* SenseSpec.v -- statements only.  Proofs are in SenseProofs.v.

   Source: R. Muskens (2005), "Sense and the Computation of Reference",
   Linguistics and Philosophy 28, 473-504.  The copy read is the author's
   32-page version ("To appear in Linguistics and Philosophy").  Page
   numbers below are the pages 1-32 of that copy, not the journal's;
   displays are cited by the paper's own numbers (1)-(39).  The paper has
   no numbered definitions, propositions or theorems: its claims are made
   in the running text and are cited here by page.

   Atlas core reused (pinned at bbd0721):
     atlas/montague/PTQ.v   Intension, extension, d_every, d_a, d_no, star,
                            box, every_man_walks, emlaw_surface,
                            emlaw_inverse, and the theorems
                            inverse_entails_surface, readings_distinct.

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Arith Bool.
Import ListNotations.
Require montague.PTQ.

(* ------------------------------------------------------------------ *)
(* Part A.  The language T_LF (section 4, Table 2 and p. 9).           *)
(* ------------------------------------------------------------------ *)

(* Table 2, p. 9: the sans serif constants used in the paper's examples.
   Each schema of (16) stands for all words of its kind (p. 16); we fix
   the words that occur in (3), (7), (10), (17) and the figures.  "the" is listed in
   Table 2 but has no postulate in (11) or (16) and is left out. *)
Inductive pred1 : Type :=
  planet | man | woman | unicorn | boy | girl | walk | talk | run
  | woodchuck | groundhog.
Inductive pred2 : Type := love | kiss.
Inductive name : Type := mary | hesperus | john.
Inductive att : Type := believe | know | aware | try | wish.

(* Ours: closed T_LF terms of type p (p. 9) are represented by their
   beta-normal eta-long forms.  L is the type of what fills an argument
   slot of type e.  With L = nat the slots hold de Bruijn indices: index 0
   is the variable bound last.  Every, An ("a"), No and Nm (a name, of
   type (ep)p) bind one variable in each of their arguments. *)
Inductive tm (L : Type) : Type :=
| Not (a : tm L) | And (a b : tm L) | Or (a b : tm L) | If (a b : tm L)
| Every (N B : tm L) | An (N B : tm L) | No (N B : tm L)
| Nm (m : name) (B : tm L)
| Nec (a : tm L) | Pos (a : tm L)
| Is (x y : L) | P2 (p : pred2) (x y : L) | P1 (p : pred1) (x : L)
| Att (v : att) (c : tm L) (x : L).
Arguments Not {L} a.       Arguments And {L} a b.     Arguments Or {L} a b.
Arguments If {L} a b.      Arguments Every {L} N B.   Arguments An {L} N B.
Arguments No {L} N B.      Arguments Nm {L} m B.      Arguments Nec {L} a.
Arguments Pos {L} a.       Arguments Is {L} x y.      Arguments P2 {L} p x y.
Arguments P1 {L} p x.      Arguments Att {L} v c x.

Definition lf : Type := tm nat.

(* Ours: the objects of type p.  The paper takes propositions as primitive
   (p. 14) and proposes to read them as queries (p. 20).  Here a
   proposition is an LF term whose free variables have been replaced by
   entities: Bd k is a variable still bound inside the term, Ent x an entity. *)
Inductive arg (E : Type) : Type := Bd (k : nat) | Ent (x : E).
Arguments Bd {E} k.  Arguments Ent {E} x.
Definition sense (E : Type) : Type := tm (arg E).

Definition scons {E : Type} (x : E) (z : nat -> E) : nat -> E :=
  fun k => match k with 0 => x | S k' => z k' end.
Notation "x .: z" := (scons x z) (at level 55, right associativity).

Definition ileaf {E : Type} (k : nat) (z : nat -> E) (x : nat) : arg E :=
  if x <? k then Bd x else Ent (z (x - k)).

(* inst k z t: the proposition expressed by t when its free variables
   (indices from k upwards) stand for the entities z 0, z 1, ... *)
Fixpoint inst {E : Type} (k : nat) (z : nat -> E) (t : lf) : sense E :=
  match t with
  | Not a => Not (inst k z a)
  | And a b => And (inst k z a) (inst k z b)
  | Or a b => Or (inst k z a) (inst k z b)
  | If a b => If (inst k z a) (inst k z b)
  | Every N B => Every (inst (S k) z N) (inst (S k) z B)
  | An N B => An (inst (S k) z N) (inst (S k) z B)
  | No N B => No (inst (S k) z N) (inst (S k) z B)
  | Nm m B => Nm m (inst (S k) z B)
  | Nec a => Nec (inst k z a)
  | Pos a => Pos (inst k z a)
  | Is x y => Is (ileaf k z x) (ileaf k z y)
  | P2 p x y => P2 p (ileaf k z x) (ileaf k z y)
  | P1 p x => P1 p (ileaf k z x)
  | Att v c x => Att v (inst k z c) (ileaf k z x)
  end.

(* scoped n t: every free variable of t is among the last n bound. *)
Fixpoint scoped (n : nat) (t : lf) : Prop :=
  match t with
  | Not a | Nec a | Pos a => scoped n a
  | And a b | Or a b | If a b => scoped n a /\ scoped n b
  | Every N B | An N B | No N B => scoped (S n) N /\ scoped (S n) B
  | Nm _ B => scoped (S n) B
  | Is x y | P2 _ x y => x < n /\ y < n
  | P1 _ x => x < n
  | Att _ c x => scoped n c /\ x < n
  end.

(* occurs k t: the variable with index k occurs free in t. *)
Fixpoint occurs (k : nat) (t : lf) : Prop :=
  match t with
  | Not a | Nec a | Pos a => occurs k a
  | And a b | Or a b | If a b => occurs k a \/ occurs k b
  | Every N B | An N B | No N B => occurs (S k) N \/ occurs (S k) B
  | Nm _ B => occurs (S k) B
  | Is x y | P2 _ x y => x = k \/ y = k
  | P1 _ x => x = k
  | Att _ c x => occurs k c \/ x = k
  end.

(* ------------------------------------------------------------------ *)
(* Part B.  Interpretations, the function r of (11), the program (16). *)
(* ------------------------------------------------------------------ *)

(* Table 2, p. 9: the italic constants.  Names of type e, predicates of
   type e(st) and e(e(st)), acc of type s(st), attitudes of type
   p(e(st)): an attitude takes a proposition, not a set of worlds. *)
Record interp (E W : Type) : Type := mk_interp {
  v_name : name -> E;
  v_p1 : pred1 -> E -> W -> Prop;
  v_p2 : pred2 -> E -> E -> W -> Prop;
  acc : W -> W -> Prop;
  v_att : att -> sense E -> E -> W -> Prop }.
Arguments v_name {E W} _ _.   Arguments v_p1 {E W} _ _ _ _.
Arguments v_p2 {E W} _ _ _ _ _.  Arguments acc {E W} _ _ _.
Arguments v_att {E W} _ _ _ _ _.

(* (11) a-n, pp. 9-10: the classical value.  z assigns entities to the
   free variables. *)
Fixpoint r {E W : Type} (I : interp E W) (t : lf) (z : nat -> E) (i : W)
  {struct t} : Prop :=
  match t with
  | Not a => ~ r I a z i
  | And a b => r I a z i /\ r I b z i
  | Or a b => r I a z i \/ r I b z i
  | If a b => r I a z i -> r I b z i
  | Every N B => forall x, r I N (x .: z) i -> r I B (x .: z) i
  | An N B => exists x, r I N (x .: z) i /\ r I B (x .: z) i
  | No N B => ~ exists x, r I N (x .: z) i /\ r I B (x .: z) i
  | Nm m B => r I B (v_name I m .: z) i
  | Nec a => forall j, acc I i j -> r I a z j
  | Pos a => exists j, acc I i j /\ r I a z j
  | Is x y => z x = z y
  | P2 p x y => v_p2 I p (z x) (z y) i
  | P1 p x => v_p1 I p (z x) i
  | Att v c x => v_att I v (inst 0 z c) (z x) i
  end.

(* (16) a-n, p. 16: the logic program.  D I s n t R reads d^n(t, R): t
   has n abstracted variables and R is of type e^n(st).  Ours: R is a
   Rocq function, so D is truth of the atom d^n(t, R) in the least model
   of the clauses over I; resolution and unification, (18)-(24), are not
   formalised.

   s = true is the program as printed:
     (16k), (16l): x and y must be instantiated to different variables
       (p. 16), so x <> y;
     (16n): d^{n+1}(\z.believe (R z), \z.believe (R z)) with z of length
       n: the subject is the variable bound last and does not occur in
       the complement.
   s = false (ours) drops both conditions: (16n) is read on the pattern of
   (16l), with the subject anywhere among the abstracted variables.
   As in (16n), the complement of an attitude is not evaluated. *)
Inductive D {E W : Type} (I : interp E W) (s : bool) :
  nat -> lf -> ((nat -> E) -> W -> Prop) -> Prop :=
| D_not : forall n a R, D I s n a R -> D I s n (Not a) (fun z i => ~ R z i)
| D_and : forall n a b R R', D I s n a R -> D I s n b R' ->
    D I s n (And a b) (fun z i => R z i /\ R' z i)
| D_or : forall n a b R R', D I s n a R -> D I s n b R' ->
    D I s n (Or a b) (fun z i => R z i \/ R' z i)
| D_if : forall n a b R R', D I s n a R -> D I s n b R' ->
    D I s n (If a b) (fun z i => R z i -> R' z i)
| D_every : forall n N B R R', D I s (S n) B R -> D I s (S n) N R' ->
    D I s n (Every N B) (fun z i => forall x, R' (x .: z) i -> R (x .: z) i)
| D_an : forall n N B R R', D I s (S n) B R -> D I s (S n) N R' ->
    D I s n (An N B) (fun z i => exists x, R' (x .: z) i /\ R (x .: z) i)
| D_no : forall n N B R R', D I s (S n) B R -> D I s (S n) N R' ->
    D I s n (No N B) (fun z i => ~ exists x, R' (x .: z) i /\ R (x .: z) i)
| D_nm : forall n m B R, D I s (S n) B R ->
    D I s n (Nm m B) (fun z i => exists x, x = v_name I m /\ R (x .: z) i)
| D_nec : forall n a R, D I s n a R ->
    D I s n (Nec a) (fun z i => forall j, acc I i j -> R z j)
| D_pos : forall n a R, D I s n a R ->
    D I s n (Pos a) (fun z i => exists j, acc I i j /\ R z j)
| D_is : forall n x y, x < n -> y < n -> (s = true -> x <> y) ->
    D I s n (Is x y) (fun z _ => z x = z y)
| D_p2 : forall n p x y, x < n -> y < n -> (s = true -> x <> y) ->
    D I s n (P2 p x y) (fun z i => v_p2 I p (z x) (z y) i)
| D_p1 : forall n p x, x < n ->
    D I s n (P1 p x) (fun z i => v_p1 I p (z x) i)
| D_att : forall n v c x, scoped n c -> x < n ->
    (s = true -> x = 0 /\ ~ occurs 0 c) ->
    D I s n (Att v c x) (fun z i => v_att I v (inst 0 z c) (z x) i).

(* The paper's examples.  (10) pp. 8-9, (17) p. 17, Figure 2 p. 22. *)
Definition a_woman_walks : lf := An (P1 woman 0) (P1 walk 0).       (* (10a) *)
Definition no_man_talks : lf := No (P1 man 0) (P1 talk 0).          (* (10b) *)
Definition t10d : lf := If a_woman_walks no_man_talks.
Definition t10e : lf :=
  If (An (P1 man 0) (P1 talk 0)) (No (P1 woman 0) (P1 walk 0)).
Definition t10f : lf := Nm mary (Att aware t10d 0).
Definition t10g : lf := Nm mary (Att aware t10e 0).
Definition t10h : lf :=
  An (P1 woman 0) (Nm mary (Att aware (If (P1 walk 1) no_man_talks) 0)).
Definition t10i : lf := Nm mary (Att try (P1 run 0) 0).
Definition t17 : lf := An (P1 girl 0) (Every (P1 boy 0) (P2 kiss 0 1)).
Definition tfig2 : lf :=
  An (P1 man 0) (Nec (Every (P1 unicorn 0) (P2 kiss 0 1))).
(* (7a), (7b), p. 7, are "john believes" applied to these two; section 2
   writes "all" for the determiner that Table 2 calls "every". *)
Definition all_ww : lf := Every (P1 woodchuck 0) (P1 woodchuck 0).
Definition all_wg : lf := Every (P1 woodchuck 0) (P1 groundhog 0).
(* Ours: "a man loves himself", (a man)(\x.love x x). *)
Definition t_refl : lf := An (P1 man 0) (P2 love 0 0).

(* Statement 1.  Section 6, p. 20: for every closed T_LF term a value
   can be computed, and it is equivalent to every value that (16) yields
   for that term; the same is said again on p. 22.  (14), p. 15.  And
   what p. 20 leaves implicit when (25) repeats the last line of (12):
   the value computed is the classical value (11).
   (a) Every term with its free variables among n has a value under the
       program read with s = false.
   (b) Under either reading, a term with a value is scoped, its value is
       the value r of (11) at every assignment and world, and
   (c) the value depends only on the n abstracted variables (p. 17).
   (d) (14): the value is unique. *)
Definition program_correct_statement : Prop :=
  forall (E W : Type) (I : interp E W),
  (forall n t, scoped n t -> exists R, D I false n t R) /\
  (forall s n t R, D I s n t R ->
     scoped n t /\ forall z i, R z i <-> r I t z i) /\
  (forall s n t R, D I s n t R ->
     forall z z', (forall k, k < n -> z k = z' k) ->
     forall i, R z i <-> R z' i) /\
  (forall s n t R R', D I s n t R -> D I s n t R' -> R = R').

(* Statement 2.  The program as printed, p. 16, on the paper's examples.
   (a) What the printed program derives, the liberal one derives.
   (b) Figure 1 and (25), pp. 20-21; (17), p. 17; Figure 2, p. 22; and
       (10h), p. 9, where the proposition handed to "aware" is about the
       entity x and is not evaluated (as in (5), (6), p. 6): all are
       derived by the printed program with the values the paper gives.
   (c) (10i), p. 9, "mary \x((try(run x)) x)", is a closed T_LF term of
       type p and has no value under the printed program: the subject of
       "try" occurs in its complement.  The liberal reading gives the
       expected value.
   (d) Ours: likewise (a man)(\x.love x x), because (16l) asks for two
       different variables. *)
Definition printed_program_statement : Prop :=
  forall (E W : Type) (I : interp E W),
  let p1 := v_p1 I in let p2 := v_p2 I in
  (forall n t R, D I true n t R -> D I false n t R) /\
  D I true 0 t10d
    (fun _ i => (exists x, p1 woman x i /\ p1 walk x i) ->
                ~ exists x, p1 man x i /\ p1 talk x i) /\
  D I true 0 t17
    (fun _ i => exists x, p1 girl x i /\
                forall y, p1 boy y i -> p2 kiss y x i) /\
  D I true 0 tfig2
    (fun _ i => exists x, p1 man x i /\
                forall j, acc I i j ->
                forall y, p1 unicorn y j -> p2 kiss y x j) /\
  D I true 0 t10h
    (fun _ i => exists x, p1 woman x i /\
                exists y, y = v_name I mary /\
                  v_att I aware
                    (If (P1 walk (Ent x)) (No (P1 man (Bd 0)) (P1 talk (Bd 0))))
                    y i) /\
  (~ exists R, D I true 0 t10i R) /\
  D I false 0 t10i
    (fun _ i => exists x, x = v_name I mary /\
                v_att I try (P1 run (Ent x)) x i) /\
  (~ exists R, D I true 0 t_refl R) /\
  D I false 0 t_refl (fun _ i => exists x, p1 man x i /\ p2 love x x i).

(* ------------------------------------------------------------------ *)
(* Part C.  Identity of senses.                                        *)
(* ------------------------------------------------------------------ *)

(* Pp. 20-22.  The denotation of a closed T_LF term is identified with
   its query, and senses are the same when their algorithms are (p. 2).
   The paper gives two criteria for queries.  With control, subgoals are
   computed left to right, and the conjunctions of A, B and of B, A can
   be told apart (p. 22).  Without control their queries are equivalent
   and the two propositions are identified (p. 22).  With control we take
   identity of terms.  Ours: qeq, identity up to the order of the two
   subgoals of "and", is the least congruence that swaps conjuncts.  The
   paper decides only the case of "and". *)
Inductive qeq {L : Type} : tm L -> tm L -> Prop :=
| q_swap : forall a b, qeq (And a b) (And b a)
| q_refl : forall t, qeq t t
| q_sym : forall t u, qeq t u -> qeq u t
| q_trans : forall t u v, qeq t u -> qeq u v -> qeq t v
| q_not : forall a a', qeq a a' -> qeq (Not a) (Not a')
| q_and : forall a a' b b', qeq a a' -> qeq b b' -> qeq (And a b) (And a' b')
| q_or : forall a a' b b', qeq a a' -> qeq b b' -> qeq (Or a b) (Or a' b')
| q_if : forall a a' b b', qeq a a' -> qeq b b' -> qeq (If a b) (If a' b')
| q_every : forall a a' b b', qeq a a' -> qeq b b' ->
    qeq (Every a b) (Every a' b')
| q_an : forall a a' b b', qeq a a' -> qeq b b' -> qeq (An a b) (An a' b')
| q_no : forall a a' b b', qeq a a' -> qeq b b' -> qeq (No a b) (No a' b')
| q_nm : forall m a a', qeq a a' -> qeq (Nm m a) (Nm m a')
| q_nec : forall a a', qeq a a' -> qeq (Nec a) (Nec a')
| q_pos : forall a a', qeq a a' -> qeq (Pos a) (Pos a')
| q_att : forall v x a a', qeq a a' -> qeq (Att v a x) (Att v a' x).

(* Statement 3.  Hyperintensionality.
   (a) P. 10: (10d) and (10e) have the same truth conditions.  Stated for
       the pattern: "if an N1 V1, no N2 V2" and "if an N2 V2, no N1 V1"
       have the same classical value in every interpretation.
   (b) P. 10: (10d) and (10e) may consistently be taken to be different
       propositions.
   (c) (26), p. 21: "not not Phi" and Phi are not the same sense.
   (d) Ours.  Rocq's logic is not classical, the paper's is.  That "not
       not Phi" and Phi have the same value in every interpretation is
       equivalent to double negation elimination for all propositions.
   (e) (27), pp. 21-22: with control the two conjunctions differ, without
       control they are identified.
   (f) Ours: the criterion without control still separates (26) and the
       pair (10d), (10e). *)
Definition hyperintensional_statement : Prop :=
  (forall (E W : Type) (I : interp E W) (n1 v1 n2 v2 : lf) z i,
     r I (If (An n1 v1) (No n2 v2)) z i <->
     r I (If (An n2 v2) (No n1 v1)) z i) /\
  t10d <> t10e /\
  (forall t : lf, Not (Not t) <> t) /\
  ((forall (E W : Type) (I : interp E W) (t : lf) z i,
      r I (Not (Not t)) z i <-> r I t z i) <->
   (forall P : Prop, ~ ~ P -> P)) /\
  (forall a b : lf, a <> b -> And a b <> And b a /\ qeq (And a b) (And b a)) /\
  (forall t : lf, ~ qeq (Not (Not t)) t) /\
  ~ qeq t10d t10e.

(* ------------------------------------------------------------------ *)
(* Part D.  Attitudes.                                                 *)
(* ------------------------------------------------------------------ *)

(* Ours: the attitudes of I do not tell apart propositions whose queries
   are identical without control. *)
Definition respects {E W : Type} (I : interp E W) : Prop :=
  forall v (c c' : sense E) x i,
    qeq c c' -> (v_att I v c x i <-> v_att I v c' x i).

(* Statement 4.  Attitudes are relations to senses.
   (a) (13), p. 10: the equivalence of (10f) and (10g) is not derivable.
       There is an interpretation and a world where (10f) holds and (10g)
       does not, although (10d) and (10e) have the same value everywhere
       (statement 3a).  The interpretation can be taken to respect qeq.
   (b) Ours, after p. 22: if the attitudes respect qeq, terms with
       identical queries have the same value in every context, attitude
       contexts included.
   (c) Ours: without that hypothesis (b) fails.
   (d) (3), (7), pp. 5-7: in an interpretation where woodchucks and
       groundhogs are the same at every world (3b), "all woodchucks are
       woodchucks" and "all woodchucks are groundhogs" have the same
       value, and
   (e) in some such interpretation (7a) holds and (7b) does not. *)
Definition attitudes_statement : Prop :=
  (exists (E W : Type) (I : interp E W) z w,
     respects I /\ r I t10f z w /\ ~ r I t10g z w) /\
  (forall (E W : Type) (I : interp E W), respects I ->
     forall t u : lf, qeq t u -> forall z i, r I t z i <-> r I u z i) /\
  (exists (E W : Type) (I : interp E W) (t u : lf) z i,
     qeq t u /\ r I t z i /\ ~ r I u z i) /\
  (forall (E W : Type) (I : interp E W),
     (forall x i, v_p1 I woodchuck x i <-> v_p1 I groundhog x i) ->
     forall z i, r I all_ww z i <-> r I all_wg z i) /\
  (exists (E W : Type) (I : interp E W) z w,
     (forall x i, v_p1 I woodchuck x i <-> v_p1 I groundhog x i) /\
     r I (Nm john (Att believe all_ww 0)) z w /\
     ~ r I (Nm john (Att believe all_wg 0)) z w).

(* ------------------------------------------------------------------ *)
(* Part E.  Entailment between propositions.                           *)
(* ------------------------------------------------------------------ *)

(* (28), p. 23, clause 1: MP |= exists tau. d(X, tau). *)
Definition determined (t : lf) : Prop :=
  forall (E W : Type) (I : interp E W), exists R, D I false 0 t R.

(* (28), p. 23: G strictly entails b given the meaning postulates (16),
   read with s = false. *)
Definition strictly_entail (G : list lf) (b : lf) : Prop :=
  (forall x, In x (b :: G) -> determined x) /\
  forall (E W : Type) (I : interp E W) Rb z w,
    D I false 0 b Rb ->
    (forall x, In x G -> forall Rx, D I false 0 x Rx -> Rx z w) ->
    Rb z w.

(* Statement 5.  Section 5, p. 12: entailment between propositions is
   reflexive and transitive and need not be antisymmetric, and with and,
   or, if and not the domain of type p is a Boolean prelattice.  Stated
   for strict entailment (28).
   (a), (b) Reflexive on closed terms; transitive.
   (c) P. 10: (10d) and (10e) co-entail and are different terms.
   (d)-(f) "and" is a meet, "or" a join, "if" the residual of "and".
   (g) Two premises entail what their conjunction entails.
   (h) Ours: the Boolean law for "not" is proved from excluded middle,
       taken as a hypothesis (see statement 3d). *)
Definition entailment_statement : Prop :=
  (forall a, scoped 0 a -> strictly_entail [a] a) /\
  (forall a b c, strictly_entail [a] b -> strictly_entail [b] c ->
     strictly_entail [a] c) /\
  (strictly_entail [t10d] t10e /\ strictly_entail [t10e] t10d /\
   t10d <> t10e) /\
  (forall a b c, strictly_entail [c] (And a b) <->
     strictly_entail [c] a /\ strictly_entail [c] b) /\
  (forall a b c, strictly_entail [Or a b] c <->
     strictly_entail [a] c /\ strictly_entail [b] c) /\
  (forall a b c, strictly_entail [And c a] b <->
     strictly_entail [c] (If a b)) /\
  (forall a b c, strictly_entail [a; b] c <-> strictly_entail [And a b] c) /\
  ((forall P : Prop, P \/ ~ P) ->
   forall a, scoped 0 a -> strictly_entail [Not (Not a)] a).

(* ------------------------------------------------------------------ *)
(* Part F.  Section 7: truth, demonstratives, circular propositions.   *)
(* ------------------------------------------------------------------ *)

(* Ours: the part of a model that section 7 talks about.  cP is the
   domain of type p; the operations interpret not, and, or, if, true,
   false and a hypothetical "denotes" (p. 29); c_ant is ant (p. 26); c_d
   is d.  Demonstratives are elements of cP. *)
Record cmodel (W : Type) : Type := mk_cmodel {
  cP : Type;
  c_not : cP -> cP;
  c_and : cP -> cP -> cP;
  c_or : cP -> cP -> cP;
  c_if : cP -> cP -> cP;
  c_true : cP -> cP;
  c_false : cP -> cP;
  c_denotes : cP -> cP;
  c_ant : cP -> cP -> Prop;
  c_d : cP -> (W -> Prop) -> Prop }.
Arguments cP {W} _.            Arguments c_not {W} _ _.
Arguments c_and {W} _ _ _.     Arguments c_or {W} _ _ _.
Arguments c_if {W} _ _ _.      Arguments c_true {W} _ _.
Arguments c_false {W} _ _.     Arguments c_denotes {W} _ _.
Arguments c_ant {W} _ _ _.     Arguments c_d {W} _ _ _.

(* Ours: identity of objects of type st is taken pointwise, so that no
   extensionality axiom is needed. *)
Definition st_eq {W : Type} (t t' : W -> Prop) : Prop := forall i, t i <-> t' i.

(* (14), p. 15. *)
Definition post14 {W : Type} (M : cmodel W) : Prop :=
  forall p t t', c_d M p t -> c_d M p t' -> st_eq t t'.

(* (16) a-d with n = 0, p. 16. *)
Definition post16 {W : Type} (M : cmodel W) : Prop :=
  (forall p t, c_d M p t -> c_d M (c_not M p) (fun i => ~ t i)) /\
  (forall p q t u, c_d M p t -> c_d M q u ->
     c_d M (c_and M p q) (fun i => t i /\ u i)) /\
  (forall p q t u, c_d M p t -> c_d M q u ->
     c_d M (c_or M p q) (fun i => t i \/ u i)) /\
  (forall p q t u, c_d M p t -> c_d M q u ->
     c_d M (c_if M p q) (fun i => t i -> u i)).

(* (29) a-f, p. 24. *)
Definition post29 {W : Type} (M : cmodel W) : Prop :=
  (forall p q, c_d M p (fun _ => False) -> c_d M (c_and M p q) (fun _ => False)) /\
  (forall p q, c_d M q (fun _ => False) -> c_d M (c_and M p q) (fun _ => False)) /\
  (forall p q, c_d M p (fun _ => True) -> c_d M (c_or M p q) (fun _ => True)) /\
  (forall p q, c_d M q (fun _ => True) -> c_d M (c_or M p q) (fun _ => True)) /\
  (forall p q, c_d M p (fun _ => False) -> c_d M (c_if M p q) (fun _ => True)) /\
  (forall p q, c_d M q (fun _ => True) -> c_d M (c_if M p q) (fun _ => True)).

(* (33) a, b, p. 26. *)
Definition post33 {W : Type} (M : cmodel W) : Prop :=
  (forall p t, c_d M p t -> c_d M (c_true M p) t) /\
  (forall p t, c_d M p t -> c_d M (c_false M p) (fun i => ~ t i)).

(* (34) a, b, p. 26, for every demonstrative. *)
Definition post34 {W : Type} (M : cmodel W) : Prop :=
  forall q p t, c_ant M q p -> c_d M p t -> c_d M q t.

(* P. 29: the property required of "denotes". *)
Definition post_denotes {W : Type} (M : cmodel W) : Prop :=
  (forall p, (exists t, c_d M p t) -> c_d M (c_denotes M p) (fun _ => True)) /\
  (forall p, ~ (exists t, c_d M p t) -> c_d M (c_denotes M p) (fun _ => False)).

(* Statement 6.  Section 7, pp. 26-28.
   (a) (32) and Figure 4: if "that" has antecedent p, then "true that"
       determines what p determines, and nothing else.
   (b) (35), p. 28: adding to the database for the Liar the fact that
       it determines the set of all worlds conflicts with (14).  More
       generally, in a model of (14),
       (33), (34) and (35b) with at least one world, the Liar determines
       no set of worlds.
   (c) Ours: with no world, (b) fails.
   (d) (37), p. 28: the Liar cycle determines no set of worlds.
   (e) (36), p. 28: for the Truth-teller, d(true this, T) can be added,
       or d(true this, F), or neither. *)
Definition circular_statement : Prop :=
  (forall (W : Type) (M : cmodel W), post14 M -> post33 M -> post34 M ->
     forall that p t, c_ant M that p -> c_d M p t ->
       c_d M (c_true M that) t /\
       forall t', c_d M (c_true M that) t' -> st_eq t t') /\
  (forall (W : Type) (M : cmodel W), inhabited W ->
     post14 M -> post33 M -> post34 M ->
     forall this, c_ant M this (c_false M this) ->
       ~ exists t, c_d M (c_false M this) t) /\
  (exists (M : cmodel Empty_set) this,
     post14 M /\ post33 M /\ post34 M /\
     c_ant M this (c_false M this) /\
     c_d M (c_false M this) (fun _ => True)) /\
  (forall (W : Type) (M : cmodel W), inhabited W ->
     post14 M -> post33 M -> post34 M ->
     forall that0 that1,
       c_ant M that0 (c_false M that1) -> c_ant M that1 (c_true M that0) ->
       ~ exists t, c_d M (c_true M that0) t) /\
  (exists (M : cmodel unit) this,
     post14 M /\ post16 M /\ post29 M /\ post33 M /\ post34 M /\
     c_ant M this (c_true M this) /\
     c_d M (c_true M this) (fun _ => True)) /\
  (exists (M : cmodel unit) this,
     post14 M /\ post16 M /\ post29 M /\ post33 M /\ post34 M /\
     c_ant M this (c_true M this) /\
     c_d M (c_true M this) (fun _ => False)) /\
  (exists (M : cmodel unit) this,
     post14 M /\ post16 M /\ post29 M /\ post33 M /\ post34 M /\
     c_ant M this (c_true M this) /\
     ~ exists t, c_d M (c_true M this) t).

(* Statement 7.  (39), p. 29: the paper concludes that the system can
   have no term "denotes" with the required property, given (29e).
   (a) In any model of the postulates, if this1 does not denote then
       (39a) denotes.  This is one half of what p. 29 says of every model
       of (39b): that (39a) denotes exactly when this1 does not.
   (b) Ours.  The contradiction follows when two converses are added:
       this1 determines only what its antecedent determines (the converse
       of (34a) for this1), and (39a) determines a set only through
       (16d), (29e) or (29f).
   (c) Ours.  Without the first converse there is a model of (14), (16)
       a-d, (29), (33), (34), (39b), (39c) and the property of
       "denotes"; in it the second converse holds, this1 denotes and
       (39a) does not. *)
Definition denotes_statement : Prop :=
  (forall (W : Type) (M : cmodel W) this1 this2,
     let L := c_if M (c_denotes M this1) (c_false M this2) in
     post29 M -> post_denotes M ->
     ~ (exists t, c_d M this1 t) -> exists t, c_d M L t) /\
  (forall (W : Type) (M : cmodel W) this1 this2,
     let L := c_if M (c_denotes M this1) (c_false M this2) in
     inhabited W ->
     post14 M -> post29 M -> post33 M -> post34 M -> post_denotes M ->
     c_ant M this2 (c_false M this2) ->
     c_ant M this1 L ->
     (forall t, c_d M this1 t -> c_d M L t) ->
     (forall t, c_d M L t ->
        (exists t2, c_d M (c_false M this2) t2) \/
        (exists t1, c_d M (c_denotes M this1) t1 /\ forall i, ~ t1 i)) ->
     False) /\
  (exists (M : cmodel unit) this1 this2,
     let L := c_if M (c_denotes M this1) (c_false M this2) in
     post14 M /\ post16 M /\ post29 M /\ post33 M /\ post34 M /\
     post_denotes M /\
     c_ant M this2 (c_false M this2) /\
     c_ant M this1 L /\
     (forall t, c_d M L t ->
        (exists t2, c_d M (c_false M this2) t2) \/
        (exists t1, c_d M (c_denotes M this1) t1 /\ forall i, ~ t1 i)) /\
     (exists t, c_d M this1 t) /\
     ~ (exists t, c_d M L t)).

(* ------------------------------------------------------------------ *)
(* Part G.  Bridge to the Atlas: atlas/montague/PTQ.v.                 *)
(* ------------------------------------------------------------------ *)

(* t determines the Atlas intension p. *)
Definition determines {E W : Type} (I : interp E W) (t : lf)
  (p : PTQ.Intension W Prop) : Prop :=
  exists R, D I false 0 t R /\ forall z i, R z i <-> PTQ.extension W p i.

(* "every man loves a woman", the two scopings of PTQ.v, Part 3. *)
Definition t_surface : lf :=
  Every (P1 man 0) (An (P1 woman 0) (P2 love 1 0)).
Definition t_inverse : lf :=
  An (P1 woman 0) (Every (P1 man 0) (P2 love 0 1)).

(* Statement 8 (ours).  The sets of worlds that senses determine are
   Atlas intensions, and senses are finer.
   Preserved:
   (a)-(d) The value the program gives to "every", "a", "no" and a name
       is the Atlas determiner d_every, d_a, d_no, or the Atlas star,
       applied at each index to the values of the parts.
   (e) When acc is total the value of "necessarily" is the Atlas box.
   (f) The Atlas box is narrower than (11h): for some acc they differ.
   (g) The senses of the two scopings determine the Atlas intensions
       built from every_man_walks, emlaw_surface and emlaw_inverse, so
   (h) by inverse_entails_surface and readings_distinct of PTQ.v the
       inverse sense strictly entails the surface sense and not
       conversely.
   Separating example:
   (i) (10d) and (10e) are different senses and determine the same Atlas
       intensions in every interpretation.
   Not onto (p. 20: some terms of type st are the value of no term):
   (j) in some interpretation some Atlas intension is determined by no
       sense. *)
Definition ptq_bridge_statement : Prop :=
  (forall (E W : Type) (I : interp E W) n N B0 R,
     D I false n (Every N B0) R ->
     exists RN RB, D I false (S n) N RN /\ D I false (S n) B0 RB /\
       forall z i, R z i <->
         PTQ.d_every E (fun x => RN (x .: z) i) (fun x => RB (x .: z) i)) /\
  (forall (E W : Type) (I : interp E W) n N B0 R,
     D I false n (An N B0) R ->
     exists RN RB, D I false (S n) N RN /\ D I false (S n) B0 RB /\
       forall z i, R z i <->
         PTQ.d_a E (fun x => RN (x .: z) i) (fun x => RB (x .: z) i)) /\
  (forall (E W : Type) (I : interp E W) n N B0 R,
     D I false n (No N B0) R ->
     exists RN RB, D I false (S n) N RN /\ D I false (S n) B0 RB /\
       forall z i, R z i <->
         PTQ.d_no E (fun x => RN (x .: z) i) (fun x => RB (x .: z) i)) /\
  (forall (E W : Type) (I : interp E W) n m B0 R,
     D I false n (Nm m B0) R ->
     exists RB, D I false (S n) B0 RB /\
       forall z i, R z i <->
         PTQ.star E (v_name I m) (fun x => RB (x .: z) i)) /\
  (forall (E W : Type) (I : interp E W), (forall i j, acc I i j) ->
     forall n a R, D I false n (Nec a) R ->
     exists Ra, D I false n a Ra /\
       forall z i, R z i <-> PTQ.box W (Ra z) i) /\
  (exists (E W : Type) (I : interp E W) a R Ra z i,
     D I false 0 (Nec a) R /\ D I false 0 a Ra /\
     R z i /\ ~ PTQ.box W (Ra z) i) /\
  (forall (E W : Type) (I : interp E W),
     let mn := fun i x => v_p1 I man x i in
     let wm := fun i x => v_p1 I woman x i in
     let wk := fun i x => v_p1 I walk x i in
     let lv := fun i x y => v_p2 I love x y i in
     determines I (Every (P1 man 0) (P1 walk 0))
       (fun i => PTQ.every_man_walks E (mn i) (wk i)) /\
     determines I t_surface
       (fun i => PTQ.emlaw_surface E (mn i) (wm i) (lv i)) /\
     determines I t_inverse
       (fun i => PTQ.emlaw_inverse E (mn i) (wm i) (lv i))) /\
  (strictly_entail [t_inverse] t_surface /\
   ~ strictly_entail [t_surface] t_inverse) /\
  (t10d <> t10e /\
   forall (E W : Type) (I : interp E W) p,
     determines I t10d p <-> determines I t10e p) /\
  (exists (E W : Type) (I : interp E W) (p : PTQ.Intension W Prop),
     forall t, ~ determines I t p).
