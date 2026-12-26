(* ModalsSpec.v -- statements only.  Proofs are in ModalsProofs.v.

   Source: A. R. Deal (2011), "Modals Without Scales", Language 87:559-585.
   The local copy is the author's draft dated October 6, 2010 (41 pages).
   ALL PAGE NUMBERS BELOW ARE THOSE OF THE DRAFT, not of Language.  Examples
   are cited by the draft's numbers.

   Atlas cores reused (pinned at bbd0721), each as defined there:
     atlas/pragmatics/Horn1984.v              q_content (scalar inference)
     atlas/model_theoretic/GQ_Properties.v    some, every, dual, at_least,
                                              more_than_half, sub, MonUpQ,
                                              MonDownQ
     atlas/model_theoretic/Counterfactuals.v  would, strict

   Everything marked "ours" is not in the paper.  The paper has no formal
   definitions beyond the symbols on pp. 5-6, 22-23 and Table 1 (p. 36). *)

From Coq Require Import List Bool Arith.
Import ListNotations.
Require Horn1984.
Require GQ_Properties.
Require Counterfactuals.

Module H := Horn1984.
Module GQ := GQ_Properties.
Module CF := Counterfactuals.

(* ------------------------------------------------------------------ *)
(* Part A.  The modals.                                                *)
(* ------------------------------------------------------------------ *)

(* Pp. 5-6: possibility is "exists w. phi_w", necessity its dual "forall w.
   phi_w".  Ours: the worlds form a finite list E, propositions are
   boolean, and the domain is the set R w accessible from w.  The modals
   are the Atlas determiners "some" and "every" with R w as restrictor. *)
Definition can {W : Type} (E : list W) (R : W -> W -> bool) (phi : W -> bool)
  : W -> bool := fun w => GQ.some E (R w) phi.
Definition must {W : Type} (E : list W) (R : W -> W -> bool) (phi : W -> bool)
  : W -> bool := fun w => GQ.every E (R w) phi.

(* Statement 1.  Pp. 5-6, the equivalence of "possible" with "not necessary
   not", in both directions, with "must" the Atlas dual of "can".  Last
   clause (ours): necessity entails possibility at w exactly when some world
   is accessible from w.  Pp. 9 and 21 use the entailment without stating
   the condition. *)
Definition modal_square_statement : Prop :=
  forall (W : Type) (E : list W) (R : W -> W -> bool) (w : W),
    (forall phi, can E R phi w = true <->
       exists v, In v E /\ R w v = true /\ phi v = true) /\
    (forall phi, must E R phi w = true <->
       forall v, In v E -> R w v = true -> phi v = true) /\
    (forall phi, can E R phi w = negb (must E R (GQ.compl phi) w)) /\
    (forall phi, must E R phi w = GQ.dual (GQ.some E (R w)) phi) /\
    ((forall phi, must E R phi w = true -> can E R phi w = true) <->
     exists v, In v E /\ R w v = true).

(* ------------------------------------------------------------------ *)
(* Part B.  Scales and implicature.                                    *)
(* ------------------------------------------------------------------ *)

(* P. 2: "asymmetric relation of logical strength".  D lists the situations
   considered; entailment is the Atlas inclusion "sub" over D. *)
Definition stronger {S : Type} (D : list S) (q p : S -> bool) : Prop :=
  GQ.sub D q p /\ ~ GQ.sub D p q.

(* Ours, after p. 2: a sentence p uttered against the alternatives alts is
   taken with Horn's q_content (Atlas) for every strictly stronger
   alternative.  With none, only p itself is left. *)
Definition strengthened {S : Type} (D : list S) (alts : list (S -> bool))
    (p : S -> bool) (x : S) : Prop :=
  p x = true /\
  forall q, In q alts -> stronger D q p -> H.q_content (p x = true) (q x = true).

(* P. 2-3: the imagined English-exists and English-forall.  Twenty students;
   in situation k the first k of them passed. *)
Definition students : list nat := seq 0 20.
Definition rates : list nat := seq 0 21.
Definition some_passed (k : nat) : bool :=
  GQ.some students GQ.full (fun x => x <? k).
Definition all_passed (k : nat) : bool :=
  GQ.every students GQ.full (fun x => x <? k).
Definition not_some (k : nat) : bool := negb (some_passed k).
Definition not_all (k : nat) : bool := negb (all_passed k).

(* Statement 2: the bridge to Horn1984.q_content.
   (a) preserved: with the scale <w,s> and s strictly stronger, uttering w
       gives exactly q_content w s;
   (b) with the one-member scale <w>, uttering w gives w and nothing more;
   (c) separating: the situations where the two differ are exactly those
       where s holds;
   (d) instance, pp. 2-3 with the paper's own pass rates: 50% and 100% for
       "some", 0% for "it's false that some", 95% and 0% for "it's false
       that all", without a scale and with one. *)
Definition scale_bridge_statement : Prop :=
  (forall (S : Type) (D : list S) (w s : S -> bool) (x : S),
     (stronger D s w ->
        (strengthened D [w; s] w x <-> H.q_content (w x = true) (s x = true))) /\
     (strengthened D [w] w x <-> w x = true) /\
     (stronger D s w -> In x D ->
        ((strengthened D [w] w x /\ ~ strengthened D [w; s] w x) <-> s x = true))) /\
  (stronger rates all_passed some_passed /\
   strengthened rates [some_passed] some_passed 10 /\
   strengthened rates [some_passed] some_passed 20 /\
   strengthened rates [some_passed; all_passed] some_passed 10 /\
   ~ strengthened rates [some_passed; all_passed] some_passed 20 /\
   (forall k, In k rates -> (not_some k = true <-> k = 0)) /\
   strengthened rates [not_all] not_all 19 /\
   strengthened rates [not_all] not_all 0 /\
   strengthened rates [not_all; not_some] not_all 19 /\
   ~ strengthened rates [not_all; not_some] not_all 0).

(* ------------------------------------------------------------------ *)
(* Part C.  Contexts and Table 1.                                      *)
(* ------------------------------------------------------------------ *)

(* Ours: a sentence frame with a gap for a predicate on A, true or false in
   situations B.  Upward (downward) entailing on DA, DB: at every situation
   the gap is an Atlas mon-up (mon-down) quantifier. *)
Definition frame (A B : Type) : Type := (A -> bool) -> (B -> bool).
Definition UE {A B : Type} (DA : list A) (DB : list B) (C : frame A B) : Prop :=
  forall b, In b DB -> GQ.MonUpQ DA (fun p => C p b).
Definition DE {A B : Type} (DA : list A) (DB : list B) (C : frame A B) : Prop :=
  forall b, In b DB -> GQ.MonDownQ DA (fun p => C p b).

(* Statement 3.  Table 1, p. 36, and pp. 5, 21, for any weaker w and
   stronger s and any frame C.
   UE: the w-sentence is true wherever the s-sentence is; alone on its scale
     it carries no implicature; with s as scale-mate, and if C keeps the two
     apart, it gets Horn's q_content and so excludes the s-situations; the
     s-sentence never gets an implicature.
   DE: the mirror image ("SI for necessity in DE context").
   Ours: the condition that C keeps w and s apart; without it neither
     sentence gets an implicature, scale or no scale. *)
Definition table1_statement : Prop :=
  forall (A B : Type) (DA : list A) (DB : list B) (C : frame A B)
         (w s : A -> bool),
  GQ.sub DA s w ->
  (UE DA DB C ->
     GQ.sub DB (C s) (C w) /\
     forall b, In b DB ->
       (strengthened DB [C w] (C w) b <-> C w b = true) /\
       (strengthened DB [C w; C s] (C s) b <-> C s b = true) /\
       (~ GQ.sub DB (C w) (C s) ->
          (strengthened DB [C w; C s] (C w) b <->
             H.q_content (C w b = true) (C s b = true))) /\
       (GQ.sub DB (C w) (C s) ->
          (strengthened DB [C w; C s] (C w) b <-> C w b = true))) /\
  (DE DA DB C ->
     GQ.sub DB (C w) (C s) /\
     forall b, In b DB ->
       (strengthened DB [C s] (C s) b <-> C s b = true) /\
       (strengthened DB [C w; C s] (C w) b <-> C w b = true) /\
       (~ GQ.sub DB (C s) (C w) ->
          (strengthened DB [C w; C s] (C s) b <->
             H.q_content (C s b = true) (C w b = true))) /\
       (GQ.sub DB (C s) (C w) ->
          (strengthened DB [C w; C s] (C s) b <-> C s b = true))).

(* Ours.  The paper mentions the view that one form "can mean some or mean
   all" (p. 3) but never spells out an ambiguity analysis.  Here a form is
   given by its list of readings and is usable where one of them is true. *)
Definition some_reading {B : Type} (rs : list (B -> bool)) (b : B) : Prop :=
  exists r, In r rs /\ r b = true.

(* Statement 4 (ours; the diagnostic of pp. 5 and 35).  A form with only the
   weak meaning and a form ambiguous between w and s are usable in the same
   situations of every UE frame.  In a DE frame the ambiguous form is usable
   exactly where the s-sentence is true, so the two analyses differ exactly
   where the s-sentence is true and the w-sentence is false. *)
Definition ambiguity_test_statement : Prop :=
  forall (A B : Type) (DA : list A) (DB : list B) (C : frame A B)
         (w s : A -> bool),
  GQ.sub DA s w ->
  (UE DA DB C -> forall b, In b DB ->
     (some_reading [C w; C s] b <-> some_reading [C w] b)) /\
  (DE DA DB C -> forall b, In b DB ->
     (some_reading [C w; C s] b <-> C s b = true) /\
     ((some_reading [C w; C s] b /\ ~ some_reading [C w] b) <->
      (C s b = true /\ C w b = false))).

(* ------------------------------------------------------------------ *)
(* Part D.  The paper's environments and examples.  Models are ours.   *)
(* ------------------------------------------------------------------ *)

(* Three worlds, a reflexive accessibility relation, one prejacent phi.
   At 0 phi is necessary, at 1 possible and not necessary, at 2 impossible. *)
Definition worlds : list nat := [0; 1; 2].
Definition acc (w v : nat) : bool :=
  match w, v with
  | 0, 0 => true | 1, 0 => true | 1, 1 => true | 2, 2 => true | _, _ => false
  end.
Definition phi0 (w : nat) : bool := w =? 0.
Definition may0 : nat -> bool := can worlds acc phi0.
Definition need0 : nat -> bool := must worlds acc phi0.

(* The cooler, (54)-(55), p. 24.  Foods 0, 1 are eaten in every accessible
   world, foods 2, 3 (junk) only in one.  A situation is a set of things
   thrown away. *)
Definition foods : list nat := [0; 1; 2; 3].
Definition eaten (v x : nat) : bool := (v =? 1) || (x <? 2).
Definition could_eat (x : nat) : bool :=
  can [0; 1] (fun _ _ => true) (fun v => eaten v x) 0.
Definition should_eat (x : nat) : bool :=
  must [0; 1] (fun _ _ => true) (fun v => eaten v x) 0.
Definition thrown_healthy (x : nat) : bool := x <? 2.
Definition thrown_mixed (x : nat) : bool := (x =? 0) || (x =? 2).
Definition throwings : list (nat -> bool) := [thrown_healthy; thrown_mixed].

(* The frames.  "A lot" is read as "at least n" (ours; p. 24 calls it an
   existential quantifier). *)
Definition plain : frame nat nat := fun p w => p w.
Definition a_lot (n : nat) : frame nat (nat -> bool) :=
  fun r t => GQ.at_least foods n r t.
Definition everything : frame nat (nat -> bool) :=
  fun r t => GQ.every foods r t.
Definition negated : frame nat nat := fun p w => negb (p w).
(* Conditionals as strict over a fixed horizon h (Atlas "strict"); p. 27
   leaves the choice of a downward-entailing analysis open and points to
   von Fintel (2001).  The situations are horizons. *)
Definition then_ {W : Type} (ant : W -> bool) : frame W (list W) :=
  fun p h => CF.strict W h ant p.
Definition if_ {W : Type} (con : W -> bool) : frame W (list W) :=
  fun p h => CF.strict W h p con.

(* In situation b the s-sentence is true; the w-sentence describes b when w
   has no scale-mate and does not when s is its scale-mate. *)
Definition flexible_at {A B : Type} (DB : list B) (C : frame A B)
    (w s : A -> bool) (b : B) : Prop :=
  C s b = true /\ strengthened DB [C w] (C w) b /\
  ~ strengthened DB [C w; C s] (C w) b.

(* In situation b the s-sentence is true, a form meaning only w is not
   usable, and a form ambiguous between w and s would be. *)
Definition rigid_at {A B : Type} (C : frame A B) (w s : A -> bool) (b : B)
  : Prop :=
  C s b = true /\ ~ some_reading [C w] b /\ some_reading [C w; C s] b.

(* Statement 5.  Upward entailing environments.
   General: the restrictor of "at least n" and the consequent of a strict
     conditional are UE (pp. 23, 26).
   Examples: unembedded, as in (5) p. 7; restrictor of "a lot", (54b) p. 24;
     consequent, (60) p. 25.
   Ours: if "a lot of" is read as "more than half of", its restrictor is not
     UE and the necessity sentence of (54) can be true with the possibility
     sentence false. *)
Definition upward_statement : Prop :=
  (forall (A : Type) (D : list A) (n : nat) (DB : list (A -> bool)),
     UE D DB (fun r t => GQ.at_least D n r t)) /\
  (forall (W : Type) (D : list W) (ant : W -> bool) (DB : list (list W)),
     (forall h, In h DB -> incl h D) -> UE D DB (then_ ant)) /\
  flexible_at worlds plain may0 need0 0 /\
  flexible_at throwings (a_lot 2) could_eat should_eat thrown_healthy /\
  flexible_at [[0]; [1]] (then_ (fun _ => true)) may0 need0 [0] /\
  (GQ.more_than_half foods should_eat thrown_healthy = true /\
   GQ.more_than_half foods could_eat thrown_healthy = false).

(* Statement 6.  Downward entailing environments, section 3, pp. 21-27.
   General: negation, the restrictor of "every" and the antecedent of a
     strict conditional are DE.
   Examples: (52) p. 23, (55b) p. 24, (62b) p. 26 (in the last, the
     prejacent and the consequent are the same proposition, as in (62)).
   Ours: with the Atlas closest-worlds conditional "would" the antecedent is
     not DE, and "if can p, q" can be true with "if must p, q" false, so
     there the possibility sentence is not the stronger one.  Pp. 26-27
     raise the problem and defer the solution to a strict analysis. *)
Definition distance (i j : nat) : nat := (i - j) + (j - i).
Definition downward_statement : Prop :=
  (forall (A : Type) (D : list A), DE D D (fun p x => negb (p x))) /\
  (forall (A : Type) (D : list A) (DB : list (A -> bool)),
     DE D DB (fun r t => GQ.every D r t)) /\
  (forall (W : Type) (D : list W) (con : W -> bool) (DB : list (list W)),
     (forall h, In h DB -> incl h D) -> DE D DB (if_ con)) /\
  rigid_at negated may0 need0 1 /\
  rigid_at everything could_eat should_eat thrown_healthy /\
  rigid_at (if_ phi0) may0 need0 [0; 1] /\
  (CF.would nat worlds distance 2 may0 (fun w => w =? 1) = true /\
   CF.would nat worlds distance 2 need0 (fun w => w =? 1) = false /\
   ~ DE worlds [2]
       (fun p i => CF.would nat worlds distance i p (fun w => w =? 1))).

(* ------------------------------------------------------------------ *)
(* Part E.  Universal modals with domain restriction.                  *)
(* ------------------------------------------------------------------ *)

(* Ours, after pp. 34-35: a nonempty part of the accessible worlds. *)
Definition subdomain {W : Type} (E : list W) (R : W -> W -> bool) (w : W)
    (S : W -> bool) : Prop :=
  GQ.sub E S (R w) /\ exists v, In v E /\ S v = true.

(* Statement 7.  Pp. 34-35, the analysis of St'at'imcets modals (Rullmann et
   al. 2008) as universals over a contextually shrunk domain.
   (a) p. 34: shrinking the domain weakens the universal claim;
   (b) some choice of nonempty subdomain makes the universal claim true
       exactly when the o'qa sentence is true: no difference when unembedded;
   (c) p. 35, "we expect this flexibility to persist" in DE contexts: under
       negation some choice makes the sentence true exactly when the
       necessity claim is false, while negated o'qa needs the possibility
       claim to be false; the two differ in a model;
   (d) ours: if the subdomain may be empty, (b) fails; p. 35 says that what
       holds throughout S1 holds of some members of S2 without excluding an
       empty S1. *)
Definition domain_restriction_statement : Prop :=
  (forall (W : Type) (E : list W) (S1 S2 phi : W -> bool),
     GQ.sub E S1 S2 -> GQ.every E S2 phi = true -> GQ.every E S1 phi = true) /\
  (forall (W : Type) (E : list W) (R : W -> W -> bool) (phi : W -> bool) (w : W),
     ((exists S, subdomain E R w S /\ GQ.every E S phi = true) <->
      can E R phi w = true) /\
     ((exists S, subdomain E R w S /\ GQ.every E S phi = false) <->
      must E R phi w = false)) /\
  ((exists S, subdomain worlds acc 1 S /\ GQ.every worlds S phi0 = false) /\
   negb (may0 1) = false) /\
  (exists S, GQ.sub worlds S (acc 2) /\ GQ.every worlds S phi0 = true /\
     may0 2 = false).

(* ------------------------------------------------------------------ *)
(* Part F.  Expressive power and the scope of negation.                *)
(* ------------------------------------------------------------------ *)

(* Ours: a modal language with "can" as its only modal. *)
Inductive form : Type :=
| At : nat -> form
| Not : form -> form
| And : form -> form -> form
| Or : form -> form -> form
| Can : form -> form.

Fixpoint eval {W : Type} (E : list W) (R : W -> W -> bool)
    (V : nat -> W -> bool) (f : form) (w : W) : bool :=
  match f with
  | At n => V n w
  | Not g => negb (eval E R V g w)
  | And g h => eval E R V g w && eval E R V h w
  | Or g h => eval E R V g w || eval E R V h w
  | Can g => can E R (eval E R V g) w
  end.

(* P. 23: "negation must scope over the verb".  The modal is a suffix on the
   verb, so no negation occurs below "can". *)
Fixpoint neg_free (f : form) : bool :=
  match f with
  | At _ => true
  | Not _ => false
  | And g h | Or g h => neg_free g && neg_free h
  | Can g => neg_free g
  end.
Fixpoint neg_above (f : form) : bool :=
  match f with
  | At _ => true
  | Not g => neg_above g
  | And g h | Or g h => neg_above g && neg_above h
  | Can g => neg_free g
  end.

(* Statement 8.  P. 6 ("restrictions on the scope of negation which render
   impossible any such equivalence") and p. 23.
   (a) p. 6: with negation below "can", necessity is expressible;
   (b) one model, reflexive and transitive, with two worlds that no sentence
       with negation only above "can" tells apart, and only one of which
       makes "must p" true;
   (c) so no such sentence is equivalent to "must p", or to "not must p",
       on reflexive models. *)
Definition negation_scope_statement : Prop :=
  (forall (W : Type) (E : list W) R V (w : W),
     eval E R V (Not (Can (Not (At 0)))) w = must E R (V 0) w) /\
  (exists (W : Type) (E : list W) (R : W -> W -> bool) (V : nat -> W -> bool)
          (a b : W),
     (forall v, R v v = true) /\
     (forall u v x, R u v = true -> R v x = true -> R u x = true) /\
     In a E /\ In b E /\
     (forall f, neg_above f = true -> eval E R V f a = eval E R V f b) /\
     must E R (V 0) a = true /\ must E R (V 0) b = false) /\
  (forall f, neg_above f = true ->
     ~ (forall (W : Type) (E : list W) (R : W -> W -> bool) V (w : W),
          (forall v, R v v = true) -> In w E ->
          eval E R V f w = must E R (V 0) w) /\
     ~ (forall (W : Type) (E : list W) (R : W -> W -> bool) V (w : W),
          (forall v, R v v = true) -> In w E ->
          eval E R V f w = negb (must E R (V 0) w))).
