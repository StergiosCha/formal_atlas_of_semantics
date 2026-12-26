(* InqLogicSpec.v -- statements only.  Proofs are in InqLogicProofs.v.

   Source: I. Ciardelli and F. Roelofsen (2011), "Inquisitive Logic",
   Journal of Philosophical Logic 40:55-94.  Page numbers are those of the
   local copy (author manuscript, 33 pages); items are cited by the
   paper's own numbers.

   Atlas core reused (pinned at bbd0721):
     atlas/inquisitive/InqB.v   form, state, support, ctruth, assertion,
                                equiv, valid_in, entails, valid, ent,
                                canonW, canonV, axiom, deriv, subst,
                                Counter.p, Counter.q
   InqB.v already proves the paper's Props 2.4-2.6, 2.12, 2.18-2.25,
   3.2-3.4, 3.6, 3.7, 3.9 (per model), 3.10, Remark 3.8 and the soundness
   half of Cor 3.35.  None of that is repeated here.

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Bool.
Import ListNotations.
Require Import InqB.

(* ------------------------------------------------------------------ *)
(* Part A.  The paper's one model and the Atlas's many models.         *)
(* ------------------------------------------------------------------ *)

(* The proposition letters occurring in a formula (P_phi, p. 4). *)
Fixpoint atoms {Atom : Type} (f : form Atom) : list Atom :=
  match f with
  | FAtom p  => [p]
  | FBot     => []
  | FAnd g h => atoms g ++ atoms h
  | FOr  g h => atoms g ++ atoms h
  | FImp g h => atoms g ++ atoms h
  end.

(* Ours.  Two states, possibly of different models, are similar for f
   when each world of one has a world of the other that agrees with it on
   the letters of f.  A state s and its restriction to P (Def 2.7, p. 4)
   are similar for every f whose letters are in P. *)
Definition similar {Atom W1 W2 : Type}
    (V1 : W1 -> Atom -> bool) (V2 : W2 -> Atom -> bool)
    (f : form Atom) (s : state W1) (t : state W2) : Prop :=
  (forall w, s w -> exists v, t v /\
       forall p, In p (atoms f) -> V1 w p = V2 v p) /\
  (forall v, t v -> exists w, s w /\
       forall p, In p (atoms f) -> V1 w p = V2 v p).

(* Statement 1 (bridge).  Defs 2.1-2.3 p. 3, Prop 2.8 p. 4, Defs 3.1 and
   3.5 pp. 9-10.
   The paper has one model: an index is a set of letters, a state a set
   of indices.  The Atlas has support in any model with a Boolean
   valuation, and its valid and ent quantify over all models.  The
   Atlas's canonW/canonV is the paper's model with indices as Boolean
   valuations.
   (a) Over that model the Atlas clauses are the five clauses of Def 2.3.
       This part holds by unfolding; it is recorded to state the match.
       Differences: a state is a predicate, so "s is empty" replaces
       "s = emptyset" in the clause for bottom, and an index is a
       function into bool, not an arbitrary subset.
   (b) Ours, generalising Prop 2.8: similar states support the same
       formula.
   (c) The Atlas valid is the paper's validity (support by every state of
       the one model), and likewise for entailment from any set.
   (d) Separating example: validity in one fixed model is not the
       paper's validity.  In a one-world model ?p is supported by every
       state; it is not valid. *)
Definition support_canonical_statement : Prop :=
  (forall (Atom : Type) (s : state (canonW Atom)) (p : Atom)
          (g h : form Atom),
     (support (canonV Atom) s (FAtom p) <-> forall w, s w -> w p = true) /\
     (support (canonV Atom) s FBot <-> forall w, ~ s w) /\
     (support (canonV Atom) s (FAnd g h) <->
        support (canonV Atom) s g /\ support (canonV Atom) s h) /\
     (support (canonV Atom) s (FOr g h) <->
        support (canonV Atom) s g \/ support (canonV Atom) s h) /\
     (support (canonV Atom) s (FImp g h) <->
        forall t : state (canonW Atom), (forall w, t w -> s w) ->
          support (canonV Atom) t g -> support (canonV Atom) t h)) /\
  (forall (Atom : Type) (M N : model Atom) (f : form Atom)
          (s : state (Wm M)) (t : state (Wm N)),
     similar (Vm M) (Vm N) f s t ->
     (support (Vm M) s f <-> support (Vm N) t f)) /\
  (forall (Atom : Type) (f : form Atom),
     valid f <-> valid_in (canonV Atom) f) /\
  (forall (Atom : Type) (Theta : form Atom -> Prop) (f : form Atom),
     ent Theta f <-> entails (canonV Atom) Theta f) /\
  (exists M : model bool,
     valid_in (Vm M) (Quest Counter.p) /\ ~ valid (Quest Counter.p)).

(* ------------------------------------------------------------------ *)
(* Part B.  Assertions, the normal form, the disjunction property.     *)
(* ------------------------------------------------------------------ *)

(* Cor 3.17, p. 13: "a formula containing only conjunctions and
   negations".  Read strictly: built from letters by conjunction and
   negation, with bottom only inside a negation. *)
Inductive negconj {Atom : Type} : form Atom -> Prop :=
| nc_atom : forall p, negconj (FAtom p)
| nc_and  : forall f g, negconj f -> negconj g -> negconj (FAnd f g)
| nc_neg  : forall f, negconj f -> negconj (Neg f).

(* Statement 2.  Which formulas are assertions.
   (a) Prop 2.24 (1 <=> 2), pp. 7-8: f is an assertion exactly when the
       union of any family of states supporting f supports f.
   (b) Cor 3.17, p. 13: f is an assertion exactly when it is equivalent
       to a formula built from letters by conjunction and negation.
       Stated with the assumption that there is at least one letter.
   (c) Without a letter, (b) fails on the strict reading: bottom is an
       assertion and there is no such formula at all. *)
Definition assertions_statement : Prop :=
  (forall (W Atom : Type) (V : W -> Atom -> bool) (f : form Atom),
     assertion V f <->
     (forall S : state W -> Prop,
        (forall s, S s -> support V s f) ->
        support V (fun w => exists s, S s /\ s w) f)) /\
  (forall (W Atom : Type) (V : W -> Atom -> bool) (p0 : Atom)
          (f : form Atom),
     assertion V f <-> exists g, negconj g /\ equiv V f g) /\
  (forall (W : Type) (V : W -> Empty_set -> bool),
     assertion V FBot /\ forall g : form Empty_set, ~ negconj g).

(* Finite disjunction and conjunction.  The paper writes them without
   brackets; nesting to the right is ours.  The empty cases are never
   reached by dnt below. *)
Fixpoint bigor {Atom : Type} (l : list (form Atom)) : form Atom :=
  match l with
  | [] => FBot
  | x :: l' => match l' with [] => x | _ => FOr x (bigor l') end
  end.

Fixpoint bigand {Atom : Type} (l : list (form Atom)) : form Atom :=
  match l with
  | [] => FImp FBot FBot
  | x :: l' => match l' with [] => x | _ => FAnd x (bigand l') end
  end.

(* All ways of choosing, for each element of xs, an element of ys: the
   index tuples k_1,...,k_n of Def 3.13(5). *)
Fixpoint choices {A B : Type} (xs : list A) (ys : list B)
    : list (list (A * B)) :=
  match xs with
  | [] => [[]]
  | x :: xs' => flat_map (fun y => map (cons (x, y)) (choices xs' ys)) ys
  end.

(* Def 3.13, p. 12.  dnl f lists the formulas nu_1,...,nu_k with
   dnt(f) = ~nu_1 \/ ... \/ ~nu_k. *)
Fixpoint dnl {Atom : Type} (f : form Atom) : list (form Atom) :=
  match f with
  | FAtom p  => [Neg (FAtom p)]
  | FBot     => [Neg FBot]
  | FOr g h  => dnl g ++ dnl h
  | FAnd g h =>
      map (fun xy => FOr (fst xy) (snd xy)) (list_prod (dnl g) (dnl h))
  | FImp g h =>
      map (fun c => Neg (bigand (map (fun xy => FImp (snd xy) (fst xy)) c)))
          (choices (dnl g) (dnl h))
  end.

Definition dnt {Atom : Type} (f : form Atom) : form Atom :=
  bigor (map (fun x => Neg x) (dnl f)).

(* "A disjunction of negations" (Cor 3.15 p. 12; "disjunctive-negative",
   p. 23). *)
Inductive disj_neg {Atom : Type} : form Atom -> Prop :=
| dn_neg : forall f, disj_neg (Neg f)
| dn_or  : forall f g, disj_neg f -> disj_neg g -> disj_neg (FOr f g).

(* Statement 3.  Prop 3.14 and Cor 3.15, p. 12: dnt(f) is a disjunction of
   negations and every state of every model supports f exactly when it
   supports dnt(f).
   Checked instances of Def 3.13 on letters: clauses 1-5, and the
   conditional question p -> ?q of Example 2.16 (p. 6), whose translation
   has two disjuncts. *)
Definition dnt_normal_form_statement : Prop :=
  (forall (Atom : Type) (f : form Atom),
     disj_neg (dnt f) /\
     forall (M : model Atom) (s : state (Wm M)),
       support (Vm M) s f <-> support (Vm M) s (dnt f)) /\
  (forall (Atom : Type) (p q : Atom),
     dnt (FAtom p) = Bang (FAtom p) /\
     dnt (@FBot Atom) = Bang FBot /\
     dnt (FOr (FAtom p) (FAtom q)) = FOr (Bang (FAtom p)) (Bang (FAtom q)) /\
     dnt (FAnd (FAtom p) (FAtom q)) =
       Neg (FOr (Neg (FAtom p)) (Neg (FAtom q))) /\
     dnt (FImp (FAtom p) (FAtom q)) =
       Bang (FImp (Neg (FAtom q)) (Neg (FAtom p))) /\
     length (dnl (FImp (FAtom p) (Quest (FAtom q)))) = 2).

(* Statement 4.  Prop 3.9, p. 10: InqL has the disjunction property.
   InqB.v proves it inside one model; here it is for the Atlas valid,
   which quantifies over all models.
   (b) The same for a disjunction of any length.
   (c) Limit (ours): it is a property of validity, not of entailment:
       p \/ q entails p \/ q and entails neither p nor q. *)
Definition disjunction_property_statement : Prop :=
  (forall (Atom : Type) (f g : form Atom),
     valid (FOr f g) -> valid f \/ valid g) /\
  (forall (Atom : Type) (l : list (form Atom)),
     valid (bigor l) -> exists x, In x l /\ valid x) /\
  (ent (fun x => x = FOr Counter.p Counter.q) (FOr Counter.p Counter.q) /\
   ~ ent (fun x => x = FOr Counter.p Counter.q) Counter.p /\
   ~ ent (fun x => x = FOr Counter.p Counter.q) Counter.q).

(* ------------------------------------------------------------------ *)
(* Part C.  The proof systems.                                         *)
(* ------------------------------------------------------------------ *)

(* Ours.  Natural deduction for intuitionistic logic over a set ax of
   extra axioms.  The paper's systems (Appendix A, pp. 31-32) are
   Hilbert-style with modus ponens; statement 5 relates the two. *)
Inductive nd {Atom : Type} (ax : form Atom -> Prop)
    : list (form Atom) -> form Atom -> Prop :=
| nd_ax    : forall G f, ax f -> nd ax G f
| nd_hyp   : forall G f, In f G -> nd ax G f
| nd_botE  : forall G f, nd ax G FBot -> nd ax G f
| nd_andI  : forall G f g, nd ax G f -> nd ax G g -> nd ax G (FAnd f g)
| nd_andE1 : forall G f g, nd ax G (FAnd f g) -> nd ax G f
| nd_andE2 : forall G f g, nd ax G (FAnd f g) -> nd ax G g
| nd_orI1  : forall G f g, nd ax G f -> nd ax G (FOr f g)
| nd_orI2  : forall G f g, nd ax G g -> nd ax G (FOr f g)
| nd_orE   : forall G f g h,
    nd ax G (FOr f g) -> nd ax (f :: G) h -> nd ax (g :: G) h -> nd ax G h
| nd_impI  : forall G f g, nd ax (f :: G) g -> nd ax G (FImp f g)
| nd_impE  : forall G f g, nd ax G (FImp f g) -> nd ax G f -> nd ax G g.

(* A.1, p. 31: intuitionistic logic, no extra axiom. *)
Definition IPL {Atom : Type} : form Atom -> Prop := fun _ => False.

(* A.3, p. 32, and p. 18: the Kreisel-Putnam scheme. *)
Inductive KPax {Atom : Type} : form Atom -> Prop :=
| kp_ax : forall f g h,
    KPax (FImp (FImp (Neg f) (FOr g h))
               (FOr (FImp (Neg f) g) (FImp (Neg f) h))).

(* A.2, p. 32, and p. 17: the schemes ND_k, one for each k >= 1. *)
Inductive NDax {Atom : Type} : form Atom -> Prop :=
| ndk_ax : forall f (ys : list (form Atom)), ys <> [] ->
    NDax (FImp (FImp (Neg f) (bigor (map (fun y => Neg y) ys)))
               (bigor (map (fun y => FImp (Neg f) (Neg y)) ys))).

(* A.4 and A.5, p. 32: double negation for letters only. *)
Inductive DNat {Atom : Type} : form Atom -> Prop :=
| dn_ax : forall p, DNat (FImp (Bang (FAtom p)) (FAtom p)).

Definition KPn {Atom : Type} (f : form Atom) : Prop := KPax f \/ DNat f.
Definition NDn {Atom : Type} (f : form Atom) : Prop := NDax f \/ DNat f.

(* Statement 5 (bridge).  Soundness; Thm 5.5 "soundness direction",
   p. 22; A.1-A.5.
   (a) Our natural deduction over KP and atomic double negation derives
       from a finite list of premises exactly what the Atlas's Hilbert
       system deriv (its axiom is A.5) derives.
   (b) Over any set of valid axioms, what is derivable from G is entailed
       by G in the Atlas sense.
   (c) The hypothesis of (b) is met by both axiom sets of the paper.
   (d) Every instance of ND_k is derivable from KP alone (p. 18: KP lies
       above ND). *)
Definition nd_sound_statement : Prop :=
  (forall (Atom : Type) (G : list (form Atom)) (f : form Atom),
     nd KPn G f <-> deriv (fun g => In g G) f) /\
  (forall (Atom : Type) (ax : form Atom -> Prop),
     (forall f, ax f -> valid f) ->
     forall (G : list (form Atom)) (f : form Atom),
       nd ax G f -> ent (fun g => In g G) f) /\
  (forall (Atom : Type) (f : form Atom),
     (KPn f -> valid f) /\ (NDn f -> valid f)) /\
  (forall (Atom : Type) (f : form Atom), NDax f -> nd KPax [] f).

(* Statement 6.  Completeness: Thm 3.32 (first half), Prop 3.33,
   Thm 3.34 and Cor 3.35 (pp. 17-18), and Thm 5.5 (p. 22) for finite sets
   of premises.  Identity of letters is assumed decidable; this is a
   hypothesis of the statement, not an axiom.
   (a) Ours, the form in which the paper's argument is used: any axiom
       set that derives the ND_k instances and atomic double negation
       derives from a finite G everything G entails.  (The paper assumes
       an intermediate logic above ND with the disjunction property; the
       disjunction property is what it uses for the other inclusion,
       which here is statement 5(b).)
   (b)-(d) Entailment from a finite list is derivability in ND^n, in
       KP^n, and in the Atlas's deriv. *)
Definition completeness_statement : Prop :=
  forall (Atom : Type), (forall a b : Atom, {a = b} + {a <> b}) ->
  (forall ax : form Atom -> Prop,
     (forall f, NDn f -> nd ax [] f) ->
     forall (G : list (form Atom)) (f : form Atom),
       ent (fun g => In g G) f -> nd ax G f) /\
  (forall (G : list (form Atom)) (f : form Atom),
     ent (fun g => In g G) f <-> nd NDn G f) /\
  (forall (G : list (form Atom)) (f : form Atom),
     ent (fun g => In g G) f <-> nd KPn G f) /\
  (forall (G : list (form Atom)) (f : form Atom),
     ent (fun g => In g G) f <-> deriv (fun g => In g G) f).

(* Uniform substitution of formulas for letters (p. 14), and the
   formula f^n in which every letter is replaced by its negation
   (Notation, p. 15). *)
Fixpoint sub {Atom : Type} (sg : Atom -> form Atom) (f : form Atom)
    : form Atom :=
  match f with
  | FAtom p  => sg p
  | FBot     => FBot
  | FAnd g h => FAnd (sub sg g) (sub sg h)
  | FOr  g h => FOr  (sub sg g) (sub sg h)
  | FImp g h => FImp (sub sg g) (sub sg h)
  end.

Definition negvar {Atom : Type} (f : form Atom) : form Atom :=
  sub (fun p => Neg (FAtom p)) f.

(* Statement 7.  Substitution and the negative variant.
   (a) KP is closed under uniform substitution (it is an intermediate
       logic, p. 14).
   (b) Def 3.22 and Prop 3.31, pp. 15-16, for the logic KP: f is
       derivable with atomic double negation exactly when f^n is
       derivable without it.
   (c) Def 4.1, p. 18: every theorem of KP is schematically valid, that
       is, all its substitution instances are valid.  (The paper proves
       more: the schematically valid formulas are exactly Medvedev's
       logic, Thm 4.4.  That is not formalised.)
   (d) The Atlas's one-letter subst is an instance of sub.
   (e) Remark 3.8, p. 10, for the proof system: ~~p -> p is derivable in
       KP^n and its instance with p \/ q for p is not; and ~~p -> p is not
       derivable in KP, so KP^n is properly larger than KP. *)
Definition negative_variant_statement : Prop :=
  (forall (Atom : Type) (sg : Atom -> form Atom)
          (G : list (form Atom)) (f : form Atom),
     nd KPax G f -> nd KPax (map (sub sg) G) (sub sg f)) /\
  (forall (Atom : Type) (f : form Atom),
     nd KPn [] f <-> nd KPax [] (negvar f)) /\
  (forall (Atom : Type) (sg : Atom -> form Atom) (f : form Atom),
     nd KPax [] f -> valid (sub sg f)) /\
  (forall (p : bool) (g f : form bool),
     subst p g f = sub (fun q => if Bool.eqb p q then g else FAtom q) f) /\
  (nd KPn [] (FImp (Bang Counter.p) Counter.p) /\
   ~ nd KPn [] (subst true (FOr Counter.p Counter.q)
                      (FImp (Bang Counter.p) Counter.p)) /\
   ~ nd KPax [] (FImp (Bang Counter.p) Counter.p)).

(* Statement 8.  Section 6, pp. 23-24, at the level of validity.
   Identity of letters is assumed decidable, as in statement 6.
   (a) "IPL coincides with CPL as far as negations are concerned" (p. 17,
       citing Chagrov and Zakharyaschev): ~f is intuitionistically
       derivable exactly when f is false under every valuation.
   (b) The remark after Prop 6.2, p. 24: a disjunction of negations is
       valid in inquisitive semantics exactly when it is derivable in
       intuitionistic logic.
   (c) Cor 6.3 for validity: f is valid exactly when dnt(f) is derivable
       in intuitionistic logic.
   (d) Separating example (p. 14): ~~p -> p is valid and not derivable in
       intuitionistic logic; its translation is derivable. *)
Definition dnt_translation_statement : Prop :=
  (forall (Atom : Type), (forall a b : Atom, {a = b} + {a <> b}) ->
     (forall f : form Atom,
        (forall w : Atom -> bool, ctruth (canonV Atom) w f = false) <->
        nd IPL [] (Neg f)) /\
     (forall f : form Atom, disj_neg f -> (valid f <-> nd IPL [] f)) /\
     (forall f : form Atom, valid f <-> nd IPL [] (dnt f))) /\
  (valid (FImp (Bang Counter.p) Counter.p) /\
   ~ nd IPL [] (FImp (Bang Counter.p) Counter.p) /\
   nd IPL [] (dnt (FImp (Bang Counter.p) Counter.p))).
