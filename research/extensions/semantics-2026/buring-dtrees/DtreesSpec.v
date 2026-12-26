(* DtreesSpec.v -- statements only.  Proofs are in DtreesProofs.v.

   Source: D. Buring (2003), "On D-Trees, Beans, and B-Accents",
   Linguistics and Philosophy 26:511-545.  The local copy is the author's
   manuscript dated 21 December 2000, 23 pages; ALL PAGE NUMBERS BELOW ARE
   MANUSCRIPT PAGES 1-23, read from the page images.

   Atlas files reused (pinned at bbd0721):
     atlas/inquisitive/Questions_Partitions.v  question, is_question,
                                               entails, whether, who, offers
     atlas/model_theoretic/Focus_Alternatives.v  FM, feta, fapp, Fmark

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Bool Arith.
Import ListNotations.
Require Questions_Partitions.
Require Focus_Alternatives.

Module QP := Questions_Partitions.
Module FA := Focus_Alternatives.

(* ------------------------------------------------------------------ *)
(* Part A.  Phrase markers, CT-values, focus values.                   *)
(* ------------------------------------------------------------------ *)

Inductive ty : Type := TE | TT | Arr (a b : ty).

Section Defs.
Variables E W : Type.

(* Propositions are truth values at worlds (ours: boolean). *)
Definition prp : Type := W -> bool.
Fixpoint den (a : ty) : Type :=
  match a with TE => E | TT => prp | Arr a b => den a -> den b end.

(* P. 4: a Move is a phrase marker with CT- and F-marking.  Marks are
   unary nodes carrying the set C of alternatives.  C = full gives (52a,b),
   p. 19-20; a smaller C is "some alternative to it", (11) step 2, p. 6.
   The composition + of (51) is function application (ours).  Linear order
   is not represented; CT-values do not depend on it. *)
Inductive phr : ty -> Type :=
| Lex : forall a, den a -> phr a
| App : forall a b, phr (Arr a b) -> phr a -> phr b
| Foc : forall a, (den a -> Prop) -> phr a -> phr a
| Top : forall a, (den a -> Prop) -> phr a -> phr a.

Definition full {A : Type} : A -> Prop := fun _ => True.
Definition sameset {A : Type} (S T : A -> Prop) : Prop := forall x, S x <-> T x.

(* The ordinary value, (51) p. 19. *)
Fixpoint ord {a} (A : phr a) : den a :=
  match A with
  | Lex _ d => d
  | App _ _ f x => (ord f) (ord x)
  | Foc _ _ A => ord A
  | Top _ _ A => ord A
  end.

(* The CT-value, (52) pp. 19-20: a set of sets.
   MISMATCH: (52a) as printed gives an F-marked A the value D_type(A), a
   set of meanings and not a set of sets of meanings, although p. 19 puts
   CT-values in the power set of the power set.  We read it as the
   singleton {D_type(A)}, which is what (12b) needs. *)
Fixpoint ct {a} (A : phr a) : (den a -> Prop) -> Prop :=
  match A with
  | Lex _ d => fun S => sameset S (eq d)
  | App _ _ f x => fun S => exists B C, ct f B /\ ct x C /\
      sameset S (fun r => exists b c, B b /\ C c /\ r = b c)
  | Foc _ C _ => fun S => sameset S C
  | Top _ C _ => fun S => exists x, C x /\ sameset S (eq x)
  end.

(* The same phrase in the Atlas Focus monad (Charlow's Def 5.6), CT treated
   as a focus, as Roberts does according to p. 7, (18). *)
Fixpoint atl {a} (A : phr a) : FA.FM (den a) :=
  match A with
  | Lex _ d => FA.feta d
  | App _ _ f x => FA.fapp (atl f) (atl x)
  | Foc _ C A => FA.Fmark (fun _ => C) (ord A)
  | Top _ C A => FA.Fmark (fun _ => C) (ord A)
  end.

(* No CT-mark outside an F-marked constituent; (52a) does not look inside. *)
Fixpoint no_ct {a} (A : phr a) : Prop :=
  match A with
  | Lex _ _ => True
  | App _ _ f x => no_ct f /\ no_ct x
  | Foc _ _ _ => True
  | Top _ _ _ => False
  end.
Fixpoint has_ct {a} (A : phr a) : Prop :=
  match A with
  | Lex _ _ => False
  | App _ _ f x => has_ct f \/ has_ct x
  | Foc _ _ A => has_ct A
  | Top _ _ _ => True
  end.

(* A question meaning is a set of propositions, (12b) p. 6, (58) p. 21.
   Sameness of questions is up to pointwise equality of propositions
   (ours; it avoids functional extensionality). *)
Definition hq : Type := prp -> Prop.
Definition peqv (p q : prp) : Prop := forall w, p w = q w.
Definition qeq (Q R : hq) : Prop :=
  (forall p, Q p -> exists q, R q /\ peqv p q) /\
  (forall q, R q -> exists p, Q p /\ peqv p q).
(* [[Q]]o is an element of [[M]]ct, clause ii of (14), p. 7. *)
Definition inct (Q : hq) (M : phr TT) : Prop := exists S, ct M S /\ qeq Q S.

(* ------------------------------------------------------------------ *)
(* Part B.  D-trees, section 3 and appendix 12.2.                      *)
(* ------------------------------------------------------------------ *)

(* A question move is given by its meaning only (ours): marks inside
   questions play no part in the CT-condition. *)
Inductive move : Type := Ass (M : phr TT) | Ques (Q : hq).
(* (53) p. 20; the boolean is EXPLICIT. *)
Inductive dtree : Type := Node (ex : bool) (m : move) (ts : list dtree).

(* A node is named by its path from the root. *)
Definition path : Type := list nat.
Fixpoint sub_at (D : dtree) (r : path) : option dtree :=
  match r with
  | [] => Some D
  | i :: r' => match D with Node _ _ ts =>
      match nth_error ts i with Some D' => sub_at D' r' | None => None end end
  end.
Definition ass (D : dtree) (r : path) (M : phr TT) : Prop :=
  exists ex ts, sub_at D r = Some (Node ex (Ass M) ts).
Definition ques (D : dtree) (r : path) (Q : hq) : Prop :=
  exists ex ts, sub_at D r = Some (Node ex (Ques Q) ts).
Definition explicit (D : dtree) (r : path) : Prop :=
  exists m ts, sub_at D r = Some (Node true m ts).

(* (58) p. 21. *)
Definition iqud (D : dtree) (r : path) (Q : hq) : Prop :=
  exists q i, r = q ++ [i] /\ ques D q Q.

(* (14) i, p. 7: s is, or is a sister of, the question that immediately
   dominates r. *)
Definition cand (D : dtree) (r s : path) : Prop :=
  exists q i, r = q ++ [i] /\ (exists Q, ques D q Q) /\
    (s = q \/ exists c j k, q = c ++ [j] /\ s = c ++ [k]).
Definition good (D : dtree) (r : path) (M : phr TT) (s : path) (Q : hq) : Prop :=
  cand D r s /\ ques D s Q /\ inct Q M.

(* "CT in M indicates a strategy in D", three readings.
   ind0: (14) p. 7 as printed, "there is a set Q' of questions such that
         for each Q in Q' ...".
   ind1: (31b) p. 12 and (65) p. 21, "moves Q1, ..., Qn", with n >= 1.
   ind2: ours, after pp. 8-9 ("Is there such a strategy in (20)?  No!";
         "there are other questions in a local strategy"): two questions
         with different meanings. *)
Definition ind0 (D : dtree) (r : path) (M : phr TT) : Prop :=
  exists P : path -> Prop, forall s, P s -> exists Q, good D r M s Q.
Definition ind1 (D : dtree) (r : path) (M : phr TT) : Prop :=
  exists s Q, good D r M s Q.
Definition ind2 (D : dtree) (r : path) (M : phr TT) : Prop :=
  exists s1 Q1 s2 Q2, good D r M s1 Q1 /\ good D r M s2 Q2 /\ ~ qeq Q1 Q2.

(* (54) p. 20. *)
Definition prec (r s : path) : Prop :=
  (exists i t, s = r ++ i :: t) \/
  (exists c i j t u, i < j /\ r = c ++ i :: t /\ s = c ++ j :: u).
(* (56) p. 20, as the set of worlds left.  MISMATCH: (56b) as printed says
   "[[M]]o in S iff M is an assertive move in D and M' precedes M"; we read
   "[[M']]o in S iff M' is an assertive move ...". *)
Definition cg (icg : W -> Prop) (D : dtree) (r : path) (w : W) : Prop :=
  icg w /\ forall s M, prec s r -> ass D s M -> ord M w = true.

(* J entails p or W-p. *)
Definition settled (J : W -> Prop) (p : prp) : Prop :=
  (forall w, J w -> p w = true) \/ (forall w, J w -> p w = false).
Definition tr (p : prp) : W -> Prop := fun w => p w = true.

(* (57) p. 21. *)
Definition informative (icg : W -> Prop) (D : dtree) (r : path) : Prop :=
  (forall M, ass D r M -> ~ settled (cg icg D r) (ord M)) /\
  (forall Q, ques D r Q -> exists p, Q p /\ ~ settled (cg icg D r) p).

(* (59) p. 21 rests on (60), a "change in probabilistic weight" which
   footnote 3, p. 5, leaves unspelt.  Used here instead: the stricter
   notion the same footnote attributes to Roberts, to entail a partial
   answer.  An "answer to Q" in (59b) is taken to be a possible member of
   Q (ours); without "possible" the clause would be idle. *)
Definition answers (p : prp) (Q : hq) : Prop := exists q, Q q /\ settled (tr p) q.
Definition relevant (D : dtree) (r : path) : Prop :=
  r = [] \/ exists Q, iqud D r Q /\
    (forall M, ass D r M -> answers (ord M) Q) /\
    (forall Q', ques D r Q' -> exists p, Q' p /\ (exists w, p w = true) /\ answers p Q).

(* (61) p. 21: complete answer. *)
Definition complete (p : prp) (Q : hq) : Prop := forall q, Q q -> settled (tr p) q.
(* (45) p. 16 and (61) p. 21 as printed: "If M is a complete answer to Q,
   Q immediately dominates M", for all questions Q of the tree. *)
Definition min_printed (D : dtree) : Prop :=
  forall r M q Q, ass D r M -> ques D q Q -> complete (ord M) Q ->
    exists i, r = q ++ [i].
(* Ours: the same, only for the questions Q that dominate M. *)
Definition hi_att (D : dtree) : Prop :=
  forall r M q Q, ass D r M -> ques D q Q -> (exists i t, r = q ++ i :: t) ->
    complete (ord M) Q -> exists i, r = q ++ [i].

(* (64) p. 21, for explicit moves by (53g) p. 20, in the reading ind2. *)
Definition ct_cond (D : dtree) : Prop :=
  forall r M, explicit D r -> ass D r M -> has_ct M -> ind2 D r M.

(* (53) p. 20 without the Givenness Condition, with hi_att. *)
Definition wf (icg : W -> Prop) (D : dtree) : Prop :=
  (forall r D', sub_at D r = Some D' -> informative icg D r /\ relevant D r) /\
  hi_att D /\ ct_cond D.

(* Ours: from a set of propositions to an Atlas question. *)
Definition part (Q : hq) : QP.question W := fun i j => forall p, Q p -> p i = p j.

(* The beans sentences.  ate y x: x ate y. *)
Section Beans.
Variable ate : E -> E -> prp.
Definition vp (o : phr TE) : phr (Arr TE TT) := App TE (Arr TE TT) (Lex (Arr TE (Arr TE TT)) ate) o.
(* (12) p. 6: x_CT ate y_F.   (16) p. 7: x_F ate y_CT. *)
Definition CF (x y : E) : phr TT := App TE TT (vp (Foc TE full (Lex TE y))) (Top TE full (Lex TE x)).
Definition FC (x y : E) : phr TT := App TE TT (vp (Top TE full (Lex TE y))) (Foc TE full (Lex TE x)).
Definition what_did (x : E) : hq := fun p => exists y, p = ate y x.
Definition who_ate (y : E) : hq := fun p => exists x, p = ate y x.
Definition who_what : hq := fun p => exists x y, p = ate y x.
(* Different pairs give different propositions (ours). *)
Definition ate_inj : Prop :=
  forall x y x' y', peqv (ate y x) (ate y' x') -> x = x' /\ y = y'.
End Beans.

(* The shape of (15), (17), (21): a root question with two subquestions,
   one answer each. *)
Definition two (Q Q1 : hq) (A1 : phr TT) (Q2 : hq) (A2 : phr TT) : dtree :=
  Node true (Ques Q)
    [Node true (Ques Q1) [Node true (Ass A1) []];
     Node true (Ques Q2) [Node true (Ass A2) []]].
Definition pair_tree (Q : hq) (A : phr TT) : dtree :=
  Node true (Ques Q) [Node true (Ass A) []].

End Defs.

Arguments ord {E W a} A.
Arguments ct {E W a} A _.
Arguments atl {E W a} A.
Arguments no_ct {E W a} A.
Arguments has_ct {E W a} A.
Arguments Lex {E W} a _.
Arguments App {E W} a b _ _.
Arguments Foc {E W} a _ _.
Arguments Top {E W} a _ _.
Arguments peqv {W} p q.
Arguments qeq {W} Q R.
Arguments inct {E W} Q M.
Arguments Ass {E W} M.
Arguments Ques {E W} Q.
Arguments Node {E W} ex m ts.
Arguments sub_at {E W} D r.
Arguments ass {E W} D r M.
Arguments ques {E W} D r Q.
Arguments explicit {E W} D r.
Arguments iqud {E W} D r Q.
Arguments cand {E W} D r s.
Arguments good {E W} D r M s Q.
Arguments ind0 {E W} D r M.
Arguments ind1 {E W} D r M.
Arguments ind2 {E W} D r M.
Arguments cg {E W} icg D r w.
Arguments settled {W} J p.
Arguments tr {W} p _.
Arguments informative {E W} icg D r.
Arguments answers {W} p Q.
Arguments relevant {E W} D r.
Arguments complete {W} p Q.
Arguments min_printed {E W} D.
Arguments hi_att {E W} D.
Arguments ct_cond {E W} D.
Arguments wf {E W} icg D.
Arguments part {W} Q _ _.
Arguments CF {E W} ate x y.
Arguments FC {E W} ate x y.
Arguments what_did {E W} ate x _.
Arguments who_ate {E W} ate y _.
Arguments who_what {E W} ate _.
Arguments ate_inj {E W} ate.
Arguments two {E W} Q Q1 A1 Q2 A2.
Arguments pair_tree {E W} Q A.

(* ------------------------------------------------------------------ *)
(* Part C.  Models (ours).                                             *)
(* ------------------------------------------------------------------ *)

(* A world says who ate what. *)
Inductive ent : Type := Fred | Mary | Beans | Eggplant.
Definition bw : Type := ent -> ent -> bool.
Definition eats (y x : ent) : prp bw := fun w => w x y.

(* (20)-(21) p. 8: the pair (20) is explicit, the rest is implicit. *)
Definition tree21 : dtree ent bw :=
  Node false (Ques (who_what eats))
    [Node true (Ques (what_did eats Fred)) [Node true (Ass (CF eats Fred Beans)) []];
     Node false (Ques (what_did eats Mary)) []].
(* Ours: "What did Fred eat?  FRED_F ate the BEANS_CT", with implicit
   sisters "Who ate the beans?" and "Who ate the eggplant?". *)
Definition tree_mixed : dtree ent bw :=
  Node false (Ques (who_what eats))
    [Node true (Ques (what_did eats Fred)) [Node true (Ass (FC eats Fred Beans)) []];
     Node false (Ques (who_ate eats Beans)) [];
     Node false (Ques (who_ate eats Eggplant)) []].

(* Abstracts (section 9) and politicians (footnote 10): the individuals
   0, ..., N-1; a world says which are accepted, or corrupt. *)
Definition nw : Type := nat -> bool.
Definition hold : den nat nw (Arr TE TT) := fun x w => w x.
Definition detT : ty := Arr (Arr TE TT) TT.
Definition cnt (N : nat) (w : nw) : nat := length (filter w (seq 0 N)).
Definition d_all (N : nat) : den nat nw detT := fun P w => forallb (fun x => P x w) (seq 0 N).
Definition d_some (N : nat) : den nat nw detT := fun P w => existsb (fun x => P x w) (seq 0 N).
Definition d_most (N : nat) : den nat nw detT :=
  fun P w => N <? 2 * length (filter (fun x => P x w) (seq 0 N)).
Definition how_many (N : nat) : hq nw := fun p => exists n, p = fun w => cnt N w =? n.
Definition neg {W : Type} : prp W -> prp W := fun p w => negb (p w).
(* (39) p. 15: a polar question as a singleton; footnote 9: as {p, W-p}. *)
Definition polar1 {W} (p : prp W) : hq W := eq p.
Definition polar2 {W} (p : prp W) : hq W := fun q => q = p \/ q = neg p.

(* (40), (43), (44), pp. 15-16.  Only the content of the answers matters
   for (45), so they are given without marks. *)
Definition sq (N : nat) (d : den nat nw detT) (l : list (dtree nat nw)) : dtree nat nw :=
  Node true (Ques (polar1 (d hold))) l.
Definition an (N : nat) (d : den nat nw detT) : dtree nat nw :=
  Node true (Ass (Lex TT (d hold))) [].
Definition tree40 (N : nat) : dtree nat nw :=
  Node true (Ques (how_many N))
    [sq N (d_some N) [an N (d_some N)]; sq N (d_most N) [an N (d_most N)]].
Definition tree43 (N : nat) : dtree nat nw :=
  Node true (Ques (how_many N))
    [sq N (d_some N) [an N (d_some N)]; sq N (d_most N) [an N (d_most N)];
     sq N (d_all N) [an N (d_all N)]].
Definition tree44 (N : nat) : dtree nat nw :=
  Node true (Ques (how_many N))
    [sq N (d_some N) [an N (d_some N)]; sq N (d_most N) [an N (d_most N)];
     sq N (d_all N) []; an N (d_all N)].

(* Footnote 10, p. 16.  Alternatives to a focused negation or finite verb:
   yes and no (ours, after footnote 9). *)
Definition yn : den nat nw (Arr TT TT) -> Prop := fun f => f = (fun p => p) \/ f = neg.
Definition ALL_CT (N : nat) : phr nat nw detT := Top detT full (Lex detT (d_all N)).
Definition ynP : den nat nw (Arr (Arr TE TT) (Arr TE TT)) -> Prop :=
  fun f => f = (fun P => P) \/ f = (fun P x => neg (P x)).
(* (i) "ALLE_CT Politiker sind NICHT_F korrupt", not > all. *)
Definition not_all (N : nat) : phr nat nw TT :=
  App TT TT (Foc (Arr TT TT) yn (Lex (Arr TT TT) neg))
    (App (Arr TE TT) TT (ALL_CT N) (Lex (Arr TE TT) hold)).
(* (i), all > not. *)
Definition all_not (N : nat) : phr nat nw TT :=
  App (Arr TE TT) TT (ALL_CT N)
    (App (Arr TE TT) (Arr TE TT)
       (Foc (Arr (Arr TE TT) (Arr TE TT)) ynP
          (Lex (Arr (Arr TE TT) (Arr TE TT)) (fun P x => neg (P x))))
       (Lex (Arr TE TT) hold)).
(* (ii) "ALLE_CT Politiker SIND_F korrupt". *)
Definition all_are (N : nat) : phr nat nw TT :=
  App TT TT (Foc (Arr TT TT) yn (Lex (Arr TT TT) (fun p => p)))
    (App (Arr TE TT) TT (ALL_CT N) (Lex (Arr TE TT) hold)).

(* ------------------------------------------------------------------ *)
(* Part D.  The eight statements.                                      *)
(* ------------------------------------------------------------------ *)

(* Statement 1.  Appendix 12.1, p. 19: the CT-value is "a conservative
   extension" of the focus value; p. 8: the propositions in a CT-value are
   those of Roberts' focal value (18), partitioned.  The focus value is the
   alternative set of the Atlas Focus monad.
   (a) the ordinary value is the Atlas regular value;
   (b) the union of the CT-value is the Atlas alternative set;
   (c) without CT, the CT-value is the singleton of that set. *)
Definition ct_focus_statement : Prop :=
  forall (E W : Type) (a : ty) (M : phr E W a),
    fst (atl M) = ord M /\
    (forall x, snd (atl M) x <-> exists S, ct M S /\ S x) /\
    (no_ct M -> forall S, ct M S <-> sameset S (snd (atl M))).

(* Statement 2.  (12b) p. 6, (16) p. 7, (18) p. 7, (19) p. 8, and (39c)
   p. 15 (a sole CT gives polar questions as singletons).  Both beans
   sentences have the alternative set (18) in the Atlas monad. *)
Definition beans_values_statement : Prop :=
  forall (E W : Type) (ate : E -> E -> prp W) (can : E -> prp W) (x y : E),
    (forall S, ct (CF ate x y) S <-> exists x', sameset S (what_did ate x')) /\
    (forall S, ct (FC ate x y) S <-> exists y', sameset S (who_ate ate y')) /\
    sameset (snd (atl (CF ate x y))) (who_what ate) /\
    sameset (snd (atl (FC ate x y))) (who_what ate) /\
    (forall S, ct (App TE TT (Lex (Arr TE TT) can) (Top TE full (Lex TE x))) S <->
               exists x', sameset S (polar1 (can x'))).

(* Statement 3.  P. 7: "the questions in (17) are not in the CT-value in
   (12b), and those in (15) are not in the CT-value in (16)".
   (a) If different pairs give different propositions, the two CT-values
       share a question exactly when there is only one entity.
   (b) Without that assumption the claim can fail with two entities.
   (c) The assumption holds in the model with four entities. *)
Definition exchange_statement : Prop :=
  (forall (E W : Type) (ate : E -> E -> prp W) (x y : E), ate_inj ate ->
     ((exists Q, inct Q (CF ate x y) /\ inct Q (FC ate x y)) <->
      forall u v : E, u = v)) /\
  (exists ate : bool -> bool -> prp bool,
     inct (what_did ate true) (FC ate true false) /\
     inct (who_ate ate false) (CF ate true false)) /\
  ate_inj eats.

(* Statement 4.  CT-congruence on the paper's examples, in every model
   where different pairs give different propositions.
   (15), (17) p. 7: each pattern fits its own strategy and not the other.
   (20) p. 8: the bare pair satisfies (31b) already with n = 1, although
   the text says there is no strategy in it; it fails the reading with two
   questions.   (23a), (24a) pp. 9-10: no congruence directly under "Who
   ate what?". *)
Definition congruence_statement : Prop :=
  forall (E W : Type) (ate : E -> E -> prp W) (f m b e : E),
    ate_inj ate -> f <> m -> b <> e ->
    (* (15) *)
    (let D := two (who_what ate) (what_did ate f) (CF ate f b) (what_did ate m) (CF ate m e) in
     ind2 D [0; 0] (CF ate f b) /\ ind2 D [1; 0] (CF ate m e)) /\
    (* (17) *)
    (let D := two (who_what ate) (who_ate ate b) (FC ate f b) (who_ate ate e) (FC ate m e) in
     ind2 D [0; 0] (FC ate f b) /\ ind2 D [1; 0] (FC ate m e)) /\
    (* exchanged *)
    ~ ind1 (two (who_what ate) (what_did ate f) (FC ate f b) (what_did ate m) (FC ate m e))
        [0; 0] (FC ate f b) /\
    ~ ind1 (two (who_what ate) (who_ate ate b) (CF ate f b) (who_ate ate e) (CF ate m e))
        [0; 0] (CF ate f b) /\
    (* (20) *)
    (let D := pair_tree (what_did ate f) (CF ate f b) in
     ind1 D [0] (CF ate f b) /\ ~ ind2 D [0] (CF ate f b)) /\
    (* (23a) *)
    ~ ind1 (pair_tree (who_what ate) (CF ate f b)) [0] (CF ate f b).

(* Statement 5.  What the CT-condition does and does not require.
   (a) (14) p. 7 as printed holds of every move: take the empty set.
   (b) P. 9: "there are other questions of the form What did X eat?".  In
       the reading ind2, FRED_CT ate the BEANS_F needs in its strategy a
       question about someone other than Fred (decidable identity assumed).
   (c) (20) with (26) p. 10: the pair is the explicit part of a well-formed
       tree, and what the others ate is left open there, so "other people
       did not eat beans" is no part of the requirement (p. 9).
   (d) Ours.  "What did Fred eat?  FRED_F ate the BEANS_CT", which p. 2
       calls inappropriate, is also the explicit part of a well-formed
       tree, though the dominating question is not in the CT-value: (14),
       (31b) and (65) do not ask that it be one of the questions Q1..Qn. *)
Definition other_questions_statement : Prop :=
  (forall (E W : Type) (D : dtree E W) r M, ind0 D r M) /\
  (forall (E W : Type) (ate : E -> E -> prp W) (D : dtree E W) r x y,
     (forall u v : E, u = v \/ u <> v) ->
     ind2 D r (CF ate x y) ->
     exists x' s Q, x' <> x /\ cand D r s /\ ques D s Q /\ qeq Q (what_did ate x')) /\
  (wf (fun _ => True) tree21 /\
   (forall r, explicit tree21 r <-> r = [0] \/ r = [0; 0]) /\
   ~ settled (cg (fun _ => True) tree21 [1]) (eats Beans Mary)) /\
  (wf (fun _ => True) tree_mixed /\
   (forall r, explicit tree_mixed r <-> r = [0] \/ r = [0; 0]) /\
   ~ inct (what_did eats Fred) (FC eats Fred Beans)).

(* Statement 6 (ours; bridge to Questions_Partitions.v).  The questions of
   a CT-value as Atlas questions, and the subquestion relation of a
   strategy as Atlas question entailment.
   (a) every member of a CT-value gives an Atlas question, which the
       question given by the focus value entails; that question is the
       intersection of the members;
   (b) "What did x eat?" is the Atlas constituent question "who" over a
       list of all entities;
   (c) the entailment is proper: "What did Fred eat?" does not entail "Who
       ate what?";
   (d) footnote 9 p. 15: {p} and {p, W-p} give the Atlas whether-question;
       so do {W-p}, which is a different set.  The passage to partitions
       loses information, and CT-congruence is stated on sets. *)
Definition ct_questions_statement : Prop :=
  (forall (E W : Type) (M : phr E W TT),
     (forall S, ct M S ->
        QP.is_question W (part S) /\ QP.entails W (part (snd (atl M))) (part S)) /\
     (forall i j, part (snd (atl M)) i j <-> forall S, ct M S -> part S i j)) /\
  (forall (E W : Type) (ate : E -> E -> prp W) (dom : list E) (x : E),
     (forall y, In y dom) ->
     forall i j, part (what_did ate x) i j <->
                 QP.who W dom (fun w y => ate y x w) i j) /\
  ~ QP.entails bw (part (what_did eats Fred)) (part (who_what eats)) /\
  (forall (W : Type) (p : prp W) (w0 : W),
     (forall i j, part (polar1 p) i j <-> QP.whether W p i j) /\
     (forall i j, part (polar2 p) i j <-> QP.whether W p i j) /\
     (forall i j, part (polar1 (neg p)) i j <-> QP.whether W p i j) /\
     ~ qeq (polar1 p) (polar1 (neg p))).

(* Statement 7.  Complete answers and highest attachment, section 9.
   (a) ours, bridge: for a possible proposition, "complete answer" (61) is
       the Atlas "offers an answer";
   (b) ours: a proposition is a complete answer to the focus value exactly
       when it is one to every question in the CT-value;
   (c) (45)/(61) as printed: no assertion is a complete answer to two
       questions of the same tree;
   (d) with three or more abstracts: as printed the principle excludes (43)
       but also (44) and (40); restricted to dominating questions it
       excludes (43) and admits (44) and (40);
   (e) p. 16 says A1, A2 and A3-3 are not complete answers to "How many".
       "Most" is one when there are at most two abstracts.  "One abstract
       was rejected" is not one if it means "at least one" (and there are
       two or more abstracts), and is one if it means "exactly one". *)
Definition attachment_statement : Prop :=
  (forall (W : Type) (p : prp W) (Q : hq W), (exists w, p w = true) ->
     (complete p Q <-> QP.offers W (tr p) (part Q))) /\
  (forall (E W : Type) (M : phr E W TT) (p : prp W),
     complete p (snd (atl M)) <-> forall S, ct M S -> complete p S) /\
  (forall (E W : Type) (D : dtree E W) r M q1 Q1 q2 Q2,
     min_printed D -> ass D r M -> ques D q1 Q1 -> ques D q2 Q2 ->
     complete (ord M) Q1 -> complete (ord M) Q2 -> q1 = q2) /\
  (forall N, 3 <= N ->
     ~ min_printed (tree43 N) /\ ~ min_printed (tree44 N) /\ ~ min_printed (tree40 N) /\
     ~ hi_att (tree43 N) /\ hi_att (tree44 N) /\ hi_att (tree40 N)) /\
  (forall N,
     (complete (d_most N hold) (how_many N) <-> N <= 2) /\
     (complete (fun w => 1 <=? N - cnt N w) (how_many N) <-> N <= 1) /\
     complete (fun w => N - cnt N w =? 1) (how_many N)).

(* Statement 8.  Footnote 10, p. 16, the scope inversion data, with two or
   more politicians and the principle in the form hi_att.
   (a) In no tree rooted in "How many politicians are corrupt?" can (i) on
       the reading all > not, or (ii), carry CT.
   (b) (i) on the reading not > all can, in a well-formed tree.
   (c) What is left open: after all > not every question "Are X politicians
       corrupt?" whose answer depends on the number of corrupt politicians
       is settled; after not > all "Are some politicians corrupt?" is not.
   (d) Not > all fails to be a complete answer only if there are two or
       more politicians.
   (e) (52a) read with the full domain D_<t,t> as alternatives to the
       focused negation (or finite verb) makes every member of the CT-value
       the set of all propositions, for any model; then no polar question
       about a contingent p is in it, in either form of footnote 9.  So
       (41) p. 15 and the claim that (i), (ii) indicate "Are X politicians
       corrupt?" need the smaller set used in (a)-(b), or (11) step 1. *)
Definition scope_inversion_statement : Prop :=
  (forall N, 2 <= N ->
     (forall (D : dtree nat nw) r, ques D [] (how_many N) -> hi_att D ->
        (ass D r (all_not N) -> ~ ind1 D r (all_not N)) /\
        (ass D r (all_are N) -> ~ ind1 D r (all_are N))) /\
     (exists (D : dtree nat nw) r,
        wf (fun _ => True) D /\ ques D [] (how_many N) /\
        explicit D r /\ ass D r (not_all N)) /\
     ~ settled (tr (ord (not_all N))) (d_some N hold)) /\
  (forall N (k : nat -> bool), settled (tr (ord (all_not N))) (fun w => k (cnt N w))) /\
  (forall N, complete (ord (not_all N)) (how_many N) <-> N <= 1) /\
  (forall (E W : Type) (g : den E W (Arr TT TT)) (X : den E W (Arr (Arr TE TT) TT))
          (P : den E W (Arr TE TT)),
     let M := App TT TT (Foc (Arr TT TT) full (Lex (Arr TT TT) g))
                (App (Arr TE TT) TT (Top (Arr (Arr TE TT) TT) full (Lex (Arr (Arr TE TT) TT) X))
                   (Lex (Arr TE TT) P)) in
     (forall S, ct M S -> forall p, S p) /\
     (forall p : prp W, (exists w, p w = true) -> (exists w, p w = false) ->
        ~ inct (polar1 p) M /\ ~ inct (polar2 p) M)).
