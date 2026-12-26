(* DmgSpec.v -- definitions and statements only.  Proofs are in DmgProofs.v.

   Source: J. Groenendijk and M. Stokhof (1990), "Dynamic Montague Grammar",
   in L. Kalman and L. Polos (eds), Proceedings of the Second Symposion on
   Logic and Language, Eotvos Lorand Press, pp. 3-48.  Page numbers below
   are those printed at the foot of the pages of the UvA-DARE typescript
   (1 to 34); definitions, facts and examples are cited by the paper's own
   numbers.

   Atlas files reused (pinned at bbd0721):
     deep/montague_core/ILSyntax.v   ity: the types of IL, which Definition 1
                                     takes over unchanged for DIL
     atlas/montague/PTQ.v            Intension; the determiners d_a, d_every,
                                     d_no and the PTQ sentences built from them

   Everything marked "ours" is not in the paper.

   Three choices made throughout, all ours:
   (1) Truth values are Prop, where Definition 3 (p. 6) has {0,1}.  No axiom
       is added.  Where a fact of the paper needs two-valued reasoning the
       needed instance is a hypothesis of the statement (DNE below, or the
       stability of one predicate).
   (2) Variables and lambda-abstraction are those of Rocq, so an expression
       of type a denotes a function from states to the domain of a
       (Definition 4, with the assignment g left to Rocq).
   (3) "Equivalent" (p. 7: |= alpha = beta) is stated pointwise, with iff at
       type t.  Identity of functions and of propositions is never used. *)

From Coq Require Import List Arith.
Import ListNotations.
From MontagueProof Require Import ILSyntax.
Require montague.PTQ.

Module P := montague.PTQ.

(* Ours: double negation elimination, as an explicit hypothesis. *)
Definition DNE : Prop := forall A : Prop, ~ ~ A -> A.

(* ------------------------------------------------------------------ *)
(* Part A.  Models (section 3, pp. 5-7).                               *)
(* ------------------------------------------------------------------ *)

(* A model <D, S, F> restricted to what the state switchers need: the
   states, and the value F(d)(s) of each discourse marker in each state.
   distinct is Postulate 1 (p. 6).  supd_same and supd_other are Postulate 2
   (p. 6) with the state it says exists given by a function: supd s d x is
   the paper's <d <- x>s.  The function is ours; so is dm_dec, the decidable
   identity of discourse markers, which the paper uses silently when it
   distinguishes d from d' (Fact 3.2, p. 8). *)
Record frame (D DM : Type) : Type := {
  St : Type;
  sval : DM -> St -> D;
  supd : St -> DM -> D -> St;
  dm_dec : forall d d' : DM, {d = d'} + {d <> d'};
  distinct : forall s s' : St, (forall d, sval d s = sval d s') -> s = s';
  supd_same : forall s d x, sval d (supd s d x) = x;
  supd_other : forall s d d' x, d' <> d -> sval d' (supd s d x) = sval d' s
}.
Arguments St {D DM} _.
Arguments sval {D DM} _ _ _.
Arguments supd {D DM} _ _ _ _.
Arguments dm_dec {D DM} _ _ _.
Arguments distinct {D DM} _ _ _ _.
Arguments supd_same {D DM} _ _ _ _.
Arguments supd_other {D DM} _ _ _ _ _ _.

(* Definition 1 (p. 5): "the types of DIL are the same as those of IL".
   The type grammar is the Atlas ity: ie, it, iarr a b, intens a.
   Definition 3 (p. 6): domains.  <s,a> is the Atlas PTQ Intension over the
   states. *)
Fixpoint tdom {D DM : Type} (F : frame D DM) (a : ity) : Type :=
  match a with
  | ie => D
  | it => Prop
  | iarr a b => tdom F a -> tdom F b
  | intens a => P.Intension (St F) (tdom F a)
  end.

(* The interpretation of an expression of type a, as a function of the
   state (Definition 4, p. 6). *)
Definition mng {D DM : Type} (F : frame D DM) (a : ity) : Type :=
  P.Intension (St F) (tdom F a).

(* ------------------------------------------------------------------ *)
(* Part B.  A first-order fragment of DIL with state switchers.        *)
(* Ours as a fragment: Definition 2 (p. 5) without application at      *)
(* higher types, lambda and the cap operator.  Terms are variables of  *)
(* type e, discourse markers and constants of type e; atoms are        *)
(* constants applied to terms; "fdown p" is the cup operator applied   *)
(* to a variable p of type <s,t>.                                      *)
(* ------------------------------------------------------------------ *)

Inductive tm (DM C : Type) : Type :=
| tvar (x : nat)
| tdm (d : DM)
| tcon (c : C).
Arguments tvar {DM C} x.
Arguments tdm {DM C} d.
Arguments tcon {DM C} c.

Inductive fm (DM Pr C : Type) : Type :=
| fatom (R : Pr) (ts : list (tm DM C))
| feq (t u : tm DM C)
| fnot (phi : fm DM Pr C)
| fand (phi psi : fm DM Pr C)
| for_ (phi psi : fm DM Pr C)
| fimp (phi psi : fm DM Pr C)
| fex (x : nat) (phi : fm DM Pr C)
| fall (x : nat) (phi : fm DM Pr C)
| fsw (alpha : tm DM C) (d : DM) (phi : fm DM Pr C)   (* {alpha/d}phi *)
| fdown (p : nat).                                    (* cup p *)
Arguments fatom {DM Pr C} R ts.
Arguments feq {DM Pr C} t u.
Arguments fnot {DM Pr C} phi.
Arguments fand {DM Pr C} phi psi.
Arguments for_ {DM Pr C} phi psi.
Arguments fimp {DM Pr C} phi psi.
Arguments fex {DM Pr C} x phi.
Arguments fall {DM Pr C} x phi.
Arguments fsw {DM Pr C} alpha d phi.
Arguments fdown {DM Pr C} p.

(* g[x/a] *)
Definition gupd {D : Type} (g : nat -> D) (x : nat) (a : D) : nat -> D :=
  fun y => if Nat.eq_dec y x then a else g y.

(* Definition 4, clauses 1 and 2 (p. 6). *)
Definition tden {D DM C : Type} (F : frame D DM) (IC : C -> D)
           (g : nat -> D) (s : St F) (t : tm DM C) : D :=
  match t with
  | tvar x => g x
  | tdm d => sval F d s
  | tcon c => IC c
  end.

(* Definition 4, clauses 3 to 6, 8 and 10 (pp. 6-7).  pi assigns a
   proposition to each variable of type <s,t>. *)
Fixpoint fden {D DM Pr C : Type} (F : frame D DM)
         (IP : Pr -> list D -> Prop) (IC : C -> D)
         (phi : fm DM Pr C) (g : nat -> D) (pi : nat -> St F -> Prop)
         (s : St F) {struct phi} : Prop :=
  match phi with
  | fatom R ts => IP R (map (tden F IC g s) ts)
  | feq t u => tden F IC g s t = tden F IC g s u
  | fnot phi => ~ fden F IP IC phi g pi s
  | fand phi psi => fden F IP IC phi g pi s /\ fden F IP IC psi g pi s
  | for_ phi psi => fden F IP IC phi g pi s \/ fden F IP IC psi g pi s
  | fimp phi psi => fden F IP IC phi g pi s -> fden F IP IC psi g pi s
  | fex x phi => exists a : D, fden F IP IC phi (gupd g x a) pi s
  | fall x phi => forall a : D, fden F IP IC phi (gupd g x a) pi s
  | fsw alpha d phi => fden F IP IC phi g pi (supd F s d (tden F IC g s alpha))
  | fdown p => pi p s
  end.

(* The substitution [alpha/d] on terms (p. 7). *)
Definition tsub {D DM C : Type} (F : frame D DM)
           (alpha : tm DM C) (d : DM) (t : tm DM C) : tm DM C :=
  match t with
  | tdm d' => if dm_dec F d' d then alpha else t
  | _ => t
  end.

(* Moving one state switcher inwards (p. 8, the paragraph after Fact 3):
   it substitutes in atoms and identities (Fact 3.1, 3.2, 3.6), passes
   the connectives and quantifiers (3.4, 3.5), and strands in front of
   the cup operator or of another stranded switcher (3.9). *)
Fixpoint push {D DM Pr C : Type} (F : frame D DM)
         (alpha : tm DM C) (d : DM) (phi : fm DM Pr C) : fm DM Pr C :=
  match phi with
  | fatom R ts => fatom R (map (tsub F alpha d) ts)
  | feq t u => feq (tsub F alpha d t) (tsub F alpha d u)
  | fnot phi => fnot (push F alpha d phi)
  | fand phi psi => fand (push F alpha d phi) (push F alpha d psi)
  | for_ phi psi => for_ (push F alpha d phi) (push F alpha d psi)
  | fimp phi psi => fimp (push F alpha d phi) (push F alpha d psi)
  | fex x phi => fex x (push F alpha d phi)
  | fall x phi => fall x (push F alpha d phi)
  | fsw beta d' phi => fsw alpha d (fsw beta d' phi)
  | fdown p => fsw alpha d (fdown p)
  end.

(* Resolving all state switchers, innermost first. *)
Fixpoint resolve {D DM Pr C : Type} (F : frame D DM)
         (phi : fm DM Pr C) : fm DM Pr C :=
  match phi with
  | fatom R ts => fatom R ts
  | feq t u => feq t u
  | fnot phi => fnot (resolve F phi)
  | fand phi psi => fand (resolve F phi) (resolve F psi)
  | for_ phi psi => for_ (resolve F phi) (resolve F psi)
  | fimp phi psi => fimp (resolve F phi) (resolve F psi)
  | fex x phi => fex x (resolve F phi)
  | fall x phi => fall x (resolve F phi)
  | fsw alpha d phi => push F alpha d (resolve F phi)
  | fdown p => fdown p
  end.

(* The variables bound in a formula. *)
Fixpoint bv {DM Pr C : Type} (phi : fm DM Pr C) : list nat :=
  match phi with
  | fnot phi => bv phi
  | fand phi psi | for_ phi psi | fimp phi psi => bv phi ++ bv psi
  | fex x phi | fall x phi => x :: bv phi
  | fsw _ _ phi => bv phi
  | _ => []
  end.

(* "provided no binding problems occur" (p. 8; the side condition of
   Fact 3.5): no switcher {x/d} stands over a quantifier that binds x.
   The exact form of the condition is ours. *)
Fixpoint ok {DM Pr C : Type} (phi : fm DM Pr C) : Prop :=
  match phi with
  | fnot phi => ok phi
  | fand phi psi | for_ phi psi | fimp phi psi => ok phi /\ ok psi
  | fex _ phi | fall _ phi => ok phi
  | fsw alpha _ phi => (forall x, alpha = tvar x -> ~ In x (bv phi)) /\ ok phi
  | _ => True
  end.

(* A stack of switchers on a cup-formula, and the formulas in which every
   switcher is in such a stack: the three end cases of p. 8. *)
Fixpoint stack {DM Pr C : Type} (phi : fm DM Pr C) : Prop :=
  match phi with
  | fdown _ => True
  | fsw _ _ phi => stack phi
  | _ => False
  end.
Fixpoint stranded {DM Pr C : Type} (phi : fm DM Pr C) : Prop :=
  match phi with
  | fnot phi => stranded phi
  | fand phi psi | for_ phi psi | fimp phi psi => stranded phi /\ stranded psi
  | fex _ phi | fall _ phi => stranded phi
  | fsw _ _ phi => stack phi
  | _ => True
  end.

(* Definition 5 (p. 7) within the fragment: no discourse marker, no cup,
   no state switcher. *)
Definition tice {DM C : Type} (t : tm DM C) : Prop :=
  match t with tdm _ => False | _ => True end.
Fixpoint ice {DM Pr C : Type} (phi : fm DM Pr C) : Prop :=
  match phi with
  | fatom _ ts => forall t, In t ts -> tice t
  | feq t u => tice t /\ tice u
  | fnot phi => ice phi
  | fand phi psi | for_ phi psi | fimp phi psi => ice phi /\ ice psi
  | fex _ phi | fall _ phi => ice phi
  | fsw _ _ _ => False
  | fdown _ => False
  end.

(* Statement 1.  State switchers (section 3, pp. 6-8).
   (a) p. 6: the state that differs from s at most in the value of d is
       unique.
   (b) Facts 1 and 2 (p. 7) in the fragment: a switcher in front of an
       intensionally closed formula does nothing.
   (c) Fact 3.1, 3.2, 3.4, 3.5, 3.6 and the paragraph after it (p. 8), as
       one theorem: when no binding problem occurs, resolving the state
       switchers gives an equivalent formula in which every remaining
       switcher is stranded in front of the cup operator.
   (d), (e) Two reductions the paper prints: p. 23, and p. 26 (which needs
       the two discourse markers to differ).
   (f), (g) Fact 3.9 and the example of p. 8: {alpha/d} in front of cup p
       can be dropped for every p exactly when alpha already has the value
       of d in the state at hand; and that can fail.
   (h) Ours: without the side condition of Fact 3.5 the equivalence fails.
   Fact 3.3, 3.7 and 3.8 (application, lambda, cap) lie outside the
   fragment; with choice (2) above they hold by computation and are not
   stated. *)
Definition switcher_laws_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM) (s s' : St F) (d : DM) (x : D),
     sval F d s' = x ->
     (forall d', d' <> d -> sval F d' s' = sval F d' s) ->
     s' = supd F s d x) /\
  (forall (D DM Pr C : Type) (F : frame D DM)
          (IP : Pr -> list D -> Prop) (IC : C -> D) (phi : fm DM Pr C),
     ice phi ->
     forall (alpha : tm DM C) (d : DM) g pi s,
       fden F IP IC (fsw alpha d phi) g pi s <-> fden F IP IC phi g pi s) /\
  (forall (D DM Pr C : Type) (F : frame D DM)
          (IP : Pr -> list D -> Prop) (IC : C -> D) (phi : fm DM Pr C),
     ok phi ->
     stranded (resolve F phi) /\
     forall g pi s,
       fden F IP IC (resolve F phi) g pi s <-> fden F IP IC phi g pi s) /\
  (forall (D DM Pr C : Type) (F : frame D DM) (man walk : Pr) (d : DM),
     resolve F
       (fex 0 (fsw (tvar 0) d
          (fand (fatom man [tdm d])
             (fand (fatom walk [tdm d]) (fdown 0))))) =
     (fex 0 (fand (fatom man [tvar 0])
               (fand (fatom walk [tvar 0])
                  (fsw (tvar 0) d (fdown 0)))) : fm DM Pr C)) /\
  (forall (D DM Pr C : Type) (F : frame D DM)
          (farmer donkey own beat : Pr) (d1 d2 : DM),
     d1 <> d2 ->
     resolve F
       (fall 0 (fall 1 (fsw (tvar 0) d1 (fsw (tvar 1) d2
          (fimp (fand (fatom farmer [tdm d1])
                   (fand (fatom donkey [tdm d2])
                      (fatom own [tdm d2; tdm d1])))
                (fatom beat [tdm d2; tdm d1])))))) =
     (fall 0 (fall 1
          (fimp (fand (fatom farmer [tvar 0])
                   (fand (fatom donkey [tvar 1])
                      (fatom own [tvar 1; tvar 0])))
                (fatom beat [tvar 1; tvar 0]))) : fm DM Pr C)) /\
  (forall (D DM Pr C : Type) (F : frame D DM)
          (IP : Pr -> list D -> Prop) (IC : C -> D)
          (alpha : tm DM C) (d : DM) g s,
     (forall pi, fden F IP IC (fsw alpha d (fdown 0)) g pi s <->
                 fden F IP IC (fdown 0) g pi s) <->
     tden F IC g s alpha = sval F d s) /\
  (exists (D DM : Type) (F : frame D DM) (s : St F) (d : DM) (x : D),
     sval F d s <> x) /\
  (exists (D DM : Type) (F : frame D DM)
          (IP : unit -> list D -> Prop) (IC : unit -> D)
          (phi : fm DM unit unit) (d : DM) g pi s,
     ~ (fden F IP IC (fsw (tvar 0) d (fex 0 phi)) g pi s <->
        fden F IP IC (fex 0 (fsw (tvar 0) d phi)) g pi s)).

(* ------------------------------------------------------------------ *)
(* Part C.  The dynamic operators (section 5, pp. 16-18, and           *)
(* section 7, pp. 29-32).                                              *)
(* ------------------------------------------------------------------ *)

Section Operators.
Context {D DM : Type} (F : frame D DM).

(* Type <<s,t>,t> as a function of the state: the meaning of a sentence,
   "a relation between states and propositions" (p. 10). *)
Definition dprop : Type := St F -> (St F -> Prop) -> Prop.

(* Equivalence at type <<s,t>,t>, pointwise (choice (3)). *)
Definition deq (Phi Psi : dprop) : Prop := forall s p, Phi s p <-> Psi s p.

(* Definition 6 (p. 16): up phi = lambda p [phi and cup p]. *)
Definition upa (phi : St F -> Prop) : dprop := fun s p => phi s /\ p s.

(* Definition 7 (p. 16): down Phi = Phi(cap true). *)
Definition dn (Phi : dprop) : St F -> Prop := fun s => Phi s (fun _ => True).

(* Definition 8 (p. 17): static negation. *)
Definition nots (Phi : dprop) : dprop := upa (fun s => ~ dn Phi s).

(* Definition 9 (p. 17): Phi ; Psi = lambda p [Phi(cap(Psi(p)))]. *)
Definition dseq (Phi Psi : dprop) : dprop :=
  fun s p => Phi s (fun s' => Psi s' p).

(* Definition 10 (p. 17): E d Phi = lambda p exists x {x/d}(Phi(p)). *)
Definition Ed (d : DM) (Phi : dprop) : dprop :=
  fun s p => exists x : D, Phi (supd F s d x) p.

(* Definitions 11, 12, 13 (pp. 17-18). *)
Definition imps (Phi Psi : dprop) : dprop := nots (dseq Phi (nots Psi)).
Definition ors (Phi Psi : dprop) : dprop := nots (dseq (nots Phi) (nots Psi)).
Definition Ads (d : DM) (Phi : dprop) : dprop := nots (Ed d (nots Phi)).

(* Section 7.  Definition 20 (p. 29), 21 (p. 29), 22 (p. 31), 23 (p. 32),
   24 (p. 32). *)
Definition Add (d : DM) (Phi : dprop) : dprop :=
  fun s p => forall x : D, Phi (supd F s d x) p.
Definition notd (Phi : dprop) : dprop := fun s p => ~ Phi s p.
Definition impd (Phi Psi : dprop) : dprop := notd (dseq Phi (notd Psi)).
Definition either (Phi Psi : dprop) : dprop :=
  notd (dseq (notd Phi) (notd Psi)).
Definition ord (Phi Psi : dprop) : dprop := fun s p => Phi s p \/ Psi s p.

(* p. 17: "up down Phi", the static closure of Phi.  Ours as a predicate:
   Phi is static when it is its own static closure. *)
Definition static (Phi : dprop) : Prop := deq Phi (upa (dn Phi)).

(* Definition 16 (p. 19): upward monotonicity. *)
Definition mono (Phi : dprop) : Prop :=
  forall s (p q : St F -> Prop), (forall s', p s' -> q s') -> Phi s p -> Phi s q.

(* Definition 14 (p. 18): DIL1.  Ours: any formula of type t is allowed
   as an atom, where the paper has first-order atoms over constants and
   discourse markers. *)
Inductive dil1 : Type :=
| A1 (phi : St F -> Prop)
| N1 (Phi : dil1)
| E1 (d : DM) (Phi : dil1)
| U1 (d : DM) (Phi : dil1)
| C1 (Phi Psi : dil1)
| I1 (Phi Psi : dil1)
| O1 (Phi Psi : dil1).

Fixpoint den1 (Phi : dil1) : dprop :=
  match Phi with
  | A1 phi => upa phi
  | N1 Phi => nots (den1 Phi)
  | E1 d Phi => Ed d (den1 Phi)
  | U1 d Phi => Ads d (den1 Phi)
  | C1 Phi Psi => dseq (den1 Phi) (den1 Psi)
  | I1 Phi Psi => imps (den1 Phi) (den1 Psi)
  | O1 Phi Psi => ors (den1 Phi) (den1 Psi)
  end.

End Operators.
Arguments A1 {D DM F} phi.
Arguments N1 {D DM F} Phi.
Arguments E1 {D DM F} d Phi.
Arguments U1 {D DM F} d Phi.
Arguments C1 {D DM F} Phi Psi.
Arguments I1 {D DM F} Phi Psi.
Arguments O1 {D DM F} Phi Psi.
Arguments den1 {D DM F} Phi.

(* Statement 2.  The arrows (section 5, pp. 16-18).
   (a) Fact 6, which is Fact 9.1.
   (b) The paper's example (p. 16): for Phi = lambda p [phi and {x/d} cup p],
       down Phi is phi and up down Phi is up phi.
   (c) ... and up phi is not Phi: up down Phi is not Phi in general.
   (d) Fact 9.2 and 9.3.
   (e) Fact 9.4 and 9.5.  Over Prop each holds for all phi, psi exactly
       when double negation elimination does (ours; the paper is
       two-valued).
   (f) p. 17: not not Phi is up down Phi, and down not not Phi is down Phi,
       when down Phi is stable under double negation. *)
Definition arrows_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM) (phi : St F -> Prop) s,
     dn F (upa F phi) s <-> phi s) /\
  (forall (D DM : Type) (F : frame D DM) (phi : St F -> Prop) (d : DM) (x : D),
     let Phi : dprop F := fun s p => phi s /\ p (supd F s d x) in
     (forall s, dn F Phi s <-> phi s) /\
     deq F (upa F (dn F Phi)) (upa F phi)) /\
  (exists (D DM : Type) (F : frame D DM) (phi : St F -> Prop) (d : DM) (x : D),
     ~ deq F (upa F phi) (fun s p => phi s /\ p (supd F s d x))) /\
  (forall (D DM : Type) (F : frame D DM) (phi psi : St F -> Prop),
     deq F (nots F (upa F phi)) (upa F (fun s => ~ phi s)) /\
     deq F (dseq F (upa F phi) (upa F psi)) (upa F (fun s => phi s /\ psi s))) /\
  (forall (D DM : Type) (F : frame D DM),
     inhabited (St F) ->
     ((forall phi psi : St F -> Prop,
         deq F (imps F (upa F phi) (upa F psi))
               (upa F (fun s => phi s -> psi s))) <-> DNE) /\
     ((forall phi psi : St F -> Prop,
         deq F (ors F (upa F phi) (upa F psi))
               (upa F (fun s => phi s \/ psi s))) <-> DNE)) /\
  (forall (D DM : Type) (F : frame D DM) (Phi : dprop F),
     (forall s, ~ ~ dn F Phi s -> dn F Phi s) ->
     deq F (nots F (nots F Phi)) (upa F (dn F Phi)) /\
     forall s, dn F (nots F (nots F Phi)) s <-> dn F Phi s).

(* Statement 3.  Dynamic conjunction and binding (section 5, pp. 17-18).
   (a) p. 17: dynamic conjunction is associative.
   (b) Fact 7.
   (c) Fact 8, the donkey equivalence.
   (d), (e) p. 18: down E d not Phi and down not A d Phi are the same; one
       half holds outright, the other under DNE.
   (f) Ours, on one frame: dynamic conjunction is not commutative (p. 17);
       the static closure of the existential does not bind what follows
       (the contrast of (2) and (3), p. 2); and E d not Phi is not
       not A d Phi (p. 18).
   With choice (2), (a) and (b) hold by computation, as the paper says
   ("it immediately follows"). *)
Definition binding_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM) (Phi Psi Ups : dprop F) (d : DM),
     deq F (dseq F (dseq F Phi Psi) Ups) (dseq F Phi (dseq F Psi Ups)) /\
     deq F (dseq F (Ed F d Phi) Psi) (Ed F d (dseq F Phi Psi)) /\
     deq F (imps F (Ed F d Phi) Psi) (Ads F d (imps F Phi Psi)) /\
     (forall s, dn F (Ed F d (nots F Phi)) s -> dn F (nots F (Ads F d Phi)) s)) /\
  (DNE ->
   forall (D DM : Type) (F : frame D DM) (Phi : dprop F) (d : DM) s,
     dn F (nots F (Ads F d Phi)) s -> dn F (Ed F d (nots F Phi)) s) /\
  (exists (D DM : Type) (F : frame D DM) (d : DM) (man talk : D -> Prop),
     let Phi := Ed F d (upa F (fun s => man (sval F d s))) in
     let Psi := upa F (fun s => talk (sval F d s)) in
     ~ deq F (dseq F Phi Psi) (dseq F Psi Phi) /\
     ~ deq F (dseq F (upa F (dn F Phi)) Psi) (upa F (dn F (dseq F Phi Psi))) /\
     ~ deq F (Ed F d (nots F Psi)) (nots F (Ads F d Psi))).

(* Statement 4.  Which operators are externally static, and DIL1
   (section 5, pp. 17-20; section 7, p. 30).
   (a) p. 18: negation, implication, disjunction and the universal
       quantifier of Definitions 8, 11, 12, 13 are static.
   (b) Ours, what "not externally dynamic" (p. 18) comes to: after a
       static Phi the next sentence is evaluated in the input state.
   (c) Fact 10 and Fact 11 (pp. 19-20) for every expression of DIL1, with
       M[[Phi]] s read as the set of s' whose singleton is in [[Phi]] s; the
       empty proposition is never in [[Phi]] s.
   (d) p. 30: for Phi in DIL1, down [Phi ; Psi] entails down Phi.
   (e) p. 20, displayed: Phi |=dyn Psi iff Phi |=mi [Phi ; up down Psi],
       within one frame.
   (f) The dynamic existential and dynamic conjunction are not static. *)
Definition static_ops_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM),
     (forall (Phi Psi : dprop F) (d : DM),
        static F (nots F Phi) /\ static F (imps F Phi Psi) /\
        static F (ors F Phi Psi) /\ static F (Ads F d Phi)) /\
     (forall Phi Psi : dprop F,
        static F Phi ->
        deq F (dseq F Phi Psi) (fun s p => dn F Phi s /\ Psi s p)) /\
     (forall Phi : dil1 F,
        mono F (den1 Phi) /\
        (forall s p, den1 Phi s p <->
                     exists s', den1 Phi s (fun t => t = s') /\ p s') /\
        (forall s, ~ den1 Phi s (fun _ => False))) /\
     (forall (Phi : dil1 F) (Psi : dprop F) s,
        dn F (dseq F (den1 Phi) Psi) s -> dn F (den1 Phi) s) /\
     (forall Phi Psi : dil1 F,
        (forall s s', den1 Phi s (fun t => t = s') ->
                      exists p, den1 Psi s' p) <->
        (forall s p, den1 Phi s p ->
                     dseq F (den1 Phi) (upa F (dn F (den1 Psi))) s p))) /\
  (exists (D DM : Type) (F : frame D DM) (d : DM) (phi : St F -> Prop),
     ~ static F (Ed F d (upa F phi)) /\
     ~ static F (dseq F (Ed F d (upa F phi)) (upa F phi))).

(* ------------------------------------------------------------------ *)
(* Part D.  The fragment (section 6, pp. 20-22).                       *)
(* ------------------------------------------------------------------ *)

(* Categories: S, CN, IV and A/B (p. 20). *)
Inductive cat : Type := cS | cCN | cIV | cSl (A B : cat).
Notation cNP := (cSl cS cIV).
Notation cDet := (cSl cNP cCN).
Notation cTV := (cSl cIV cNP).

(* Definition 17 (p. 21): the category to type assignment f. *)
Definition tS : ity := iarr (intens it) it.
Fixpoint ftype (c : cat) : ity :=
  match c with
  | cS => tS
  | cCN => iarr ie tS
  | cIV => iarr ie tS
  | cSl A B => iarr (intens (ftype B)) (ftype A)
  end.

Section Fragment.
Context {D DM : Type} (F : frame D DM).

(* Definition 18 (p. 21).  1, 2: man, walk. *)
Definition cn (N : D -> Prop) : mng F (ftype cCN) :=
  fun s x => upa F (fun _ => N x) s.
Definition iv (V : D -> Prop) : mng F (ftype cIV) :=
  fun s x => upa F (fun _ => V x) s.
(* 3: love ~> lambda PP lambda x [cup PP (cap lambda y up love(y)(x))].
   R y x is the paper's R(y)(x): x stands in R to y. *)
Definition tv (R : D -> D -> Prop) : mng F (ftype cTV) :=
  fun s NP x => NP s (fun s' y => upa F (fun _ => R y x) s').
(* 4, 5, 6: a_i, every_i, no_i. *)
Definition det_a (d : DM) : mng F (ftype cDet) :=
  fun s Pp Q =>
    Ed F d (dseq F (fun s' => Pp s' (sval F d s'))
                   (fun s' => Q s' (sval F d s'))) s.
Definition det_every (d : DM) : mng F (ftype cDet) :=
  fun s Pp Q =>
    Ads F d (imps F (fun s' => Pp s' (sval F d s'))
                    (fun s' => Q s' (sval F d s'))) s.
Definition det_no (d : DM) : mng F (ftype cDet) :=
  fun s Pp Q =>
    Ads F d (imps F (fun s' => Pp s' (sval F d s'))
                    (nots F (fun s' => Q s' (sval F d s')))) s.
(* 7, 8: he_i, John_i ~> lambda Q [{j/d_i} cup Q (d_i)]. *)
Definition he (d : DM) : mng F (ftype cNP) :=
  fun s Q => Q s (sval F d s).
Definition john (j : D) (d : DM) : mng F (ftype cNP) :=
  fun s Q => Q (supd F s d j) (sval F d (supd F s d j)).

(* p. 21: functional application, alpha'(cap beta'). *)
Definition fa {A B : cat} (alpha : mng F (ftype (cSl A B)))
           (beta : mng F (ftype B)) : mng F (ftype A) :=
  fun s => alpha s beta.

(* Definition 19.3 (p. 22): restrictive relative clauses,
   lambda x [alpha'(x) ; beta'].  Ours: the sentence beta, which contains
   the variable x, is given as a function of x. *)
Definition relcl (alpha : mng F (ftype cCN)) (beta : D -> dprop F)
  : mng F (ftype cCN) :=
  fun s x => dseq F (fun s' => alpha s' x) (beta x) s.
(* Definition 19.1, 19.2, 19.4 are dseq, imps and nots. *)

(* The sentences of pp. 22-26, built by the rules. *)
(* A_i man walks. *)
Definition s_a (N V : D -> Prop) (d : DM) : dprop F :=
  fa (fa (det_a d) (cn N)) (iv V).
(* Every_i man walks.  No_i man walks. *)
Definition s_every (N V : D -> Prop) (d : DM) : dprop F :=
  fa (fa (det_every d) (cn N)) (iv V).
Definition s_no (N V : D -> Prop) (d : DM) : dprop F :=
  fa (fa (det_no d) (cn N)) (iv V).
(* He_i talks.  John_i walks. *)
Definition s_he (V : D -> Prop) (d : DM) : dprop F :=
  fa (he d) (iv V).
Definition s_john (j : D) (V : D -> Prop) (d : DM) : dprop F :=
  fa (john j d) (iv V).
(* Every_i man who walks talks (p. 25). *)
Definition s_every_who (N V W : D -> Prop) (d : DM) : dprop F :=
  fa (fa (det_every d) (relcl (cn N) (fun x s => iv V s x))) (iv W).
(* Every_1 farmer who owns a_2 donkey beats it_2 (p. 25). *)
Definition s_donkey (farmer donkey : D -> Prop) (own beat : D -> D -> Prop)
           (d1 d2 : DM) : dprop F :=
  fa (fa (det_every d1)
         (relcl (cn farmer)
                (fun x s => fa (tv own) (fa (det_a d2) (cn donkey)) s x)))
     (fa (tv beat) (he d2)).
(* Every_1 man loves a_2 woman (ours; the sentence of the Atlas PTQ.v). *)
Definition s_every_tv_a (N M : D -> Prop) (R : D -> D -> Prop)
           (d1 d2 : DM) : dprop F :=
  fa (fa (det_every d1) (cn N)) (fa (tv R) (fa (det_a d2) (cn M))).

End Fragment.

(* Statement 5.  The worked examples (section 6, pp. 22-26).  Each
   translation is built by the rules of Definitions 18 and 19 and is
   equivalent to the reduced formula the paper prints.
   (a), (b) A_1 man walks (p. 23) and its truth conditional content.
   (c) A_1 man walks. He_1 talks (p. 24).
   (d) If a_1 man walks, he_1 talks (p. 24), in the form with the negated
       existential.
   (e) The same in the universal form of p. 25, when "talk" is stable
       under double negation (ours as a hypothesis).
   (f) (37), pp. 24-25: in "If a man walks, he talks. He waves" the last
       pronoun is not bound; it takes the value d_1 has in the input state.
   (g) Every_1 man who walks talks reduces to the same formula (p. 25).
   (h) The donkey sentence with the negated existential (ours as a
       form), and (i) with the formula of p. 26; both need the two
       indices to be different, and (i) needs "beat" stable.
   (j) Ours: with one index for both terms the donkey sentence does not
       get the truth conditions of p. 26. *)
Definition examples_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM)
          (man walk talk wave farmer donkey : D -> Prop)
          (own beat : D -> D -> Prop) (d1 d2 : DM),
     let AMW := s_a F man walk d1 in
     let HT := s_he F talk d1 in
     deq F AMW (fun s p => exists x, man x /\ walk x /\ p (supd F s d1 x)) /\
     (forall s, dn F AMW s <-> exists x, man x /\ walk x) /\
     deq F (dseq F AMW HT)
         (fun s q => exists x, man x /\ walk x /\ talk x /\ q (supd F s d1 x)) /\
     deq F (imps F AMW HT)
         (fun s p => ~ (exists x, man x /\ walk x /\ ~ talk x) /\ p s) /\
     ((forall x, ~ ~ talk x -> talk x) ->
      deq F (imps F AMW HT)
          (fun s p => (forall x, man x /\ walk x -> talk x) /\ p s)) /\
     deq F (dseq F (imps F AMW HT) (s_he F wave d1))
         (fun s p => ~ (exists x, man x /\ walk x /\ ~ talk x) /\
                     wave (sval F d1 s) /\ p s) /\
     deq F (s_every_who F man walk talk d1) (imps F AMW HT) /\
     (d1 <> d2 ->
      deq F (s_donkey F farmer donkey own beat d1 d2)
          (fun s p => ~ (exists x y, farmer x /\ donkey y /\ own y x /\
                                     ~ beat y x) /\ p s)) /\
     (d1 <> d2 ->
      (forall x y, ~ ~ beat y x -> beat y x) ->
      deq F (s_donkey F farmer donkey own beat d1 d2)
          (fun s p => (forall x y, farmer x /\ donkey y /\ own y x ->
                                   beat y x) /\ p s))) /\
  (exists (D DM : Type) (F : frame D DM) (farmer donkey : D -> Prop)
          (own beat : D -> D -> Prop) (d : DM),
     (forall x y, ~ ~ beat y x -> beat y x) /\
     ~ deq F (s_donkey F farmer donkey own beat d d)
         (fun s p => (forall x y, farmer x /\ donkey y /\ own y x ->
                                  beat y x) /\ p s)).

(* Statement 6.  Bridge to the Atlas PTQ core (atlas/montague/PTQ.v).
   The paper: the static meaning of MG "is retained in DMG, but as a
   secondary one, which can be derived from the primary notion, which is
   essentially richer" (p. 9); "the ordinary first-order translation ...
   can be deduced from this translation" (p. 23).
   (a) Preserved: the truth conditional content of the DMG translations
       of five sentences is, in every state, the Atlas PTQ sentence.
       "every" needs the nuclear scope to be stable (ours as a
       hypothesis).  PTQ's love x y is "x loves y"; the paper's
       love(y)(x) has the object first.
   (b) Separating: two DMG meanings with the PTQ truth conditions of
       "a man walks" that differ once "He talks" follows.
   (c) The hypotheses of (a) can be met, in a model where the surface
       reading holds and the inverse reading does not. *)
Definition ptq_bridge_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM) (man woman walk : D -> Prop)
          (love : D -> D -> Prop) (j : D) (d1 d2 : DM) (s : St F),
     (dn F (s_a F man walk d1) s <-> P.a_man_walks D man walk) /\
     (dn F (s_no F man walk d1) s <-> P.d_no D man walk) /\
     (dn F (s_john F j walk d1) s <-> P.john_walks D walk j) /\
     ((forall x, ~ ~ walk x -> walk x) ->
      (dn F (s_every F man walk d1) s <-> P.every_man_walks D man walk)) /\
     ((forall x, ~ ~ P.d_a D woman (fun y => love x y) ->
                 P.d_a D woman (fun y => love x y)) ->
      (dn F (s_every_tv_a F man woman (fun y x => love x y) d1 d2) s <->
       P.emlaw_surface D man woman love))) /\
  (exists (D DM : Type) (F : frame D DM) (man walk talk : D -> Prop) (d : DM),
     let Phi := s_a F man walk d in
     let Phi' := upa F (dn F Phi) in
     (forall s, dn F Phi s <-> P.a_man_walks D man walk) /\
     (forall s, dn F Phi' s <-> P.a_man_walks D man walk) /\
     exists s, dn F (dseq F Phi (s_he F talk d)) s /\
               ~ dn F (dseq F Phi' (s_he F talk d)) s) /\
  (exists (D : Type) (man woman walk : D -> Prop) (love : D -> D -> Prop),
     (forall x, ~ ~ walk x -> walk x) /\
     (forall x, ~ ~ P.d_a D woman (fun y => love x y) ->
                P.d_a D woman (fun y => love x y)) /\
     P.emlaw_surface D man woman love /\
     ~ P.emlaw_inverse D man woman love).

(* Statement 7.  Extending the dynamics (section 7, pp. 29-32).
   (a) Facts 15, 16, 19, 20, 21, 23 (both equations) and 25, and one half
       of Fact 14 read as the paper reads it (p. 29: the static closure of
       the dynamic universal quantifier is the quantifier of Definition 13).
       With choice (2), Facts 15, 16, 19, 20, 21 and 25 hold by computation.
   (b) Under DNE: the other half of Fact 14, Fact 17 and Fact 18.
   (c) Ours: Fact 17 for all Phi, on a frame with a state, gives DNE back.
   (d) p. 29: with the dynamic universal quantifier the meaning is still
       upward monotonic but is no longer given by a relation between
       states ("its generators are [not] always singleton-sets").
   (e) p. 30: dynamic negation is not an update: down [not Phi ; Psi] can
       hold where down not Phi fails. *)
Definition extended_dynamics_statement : Prop :=
  (forall (D DM : Type) (F : frame D DM) (Phi Psi Ups : dprop F) (d : DM),
     deq F (dseq F (Add F d Phi) Psi) (Add F d (dseq F Phi Psi)) /\
     deq F (upa F (dn F (notd F Phi))) (nots F Phi) /\
     deq F (dseq F (notd F Phi) Psi) (notd F (dseq F Phi Psi)) /\
     deq F (dseq F (impd F Phi Psi) Ups) (impd F Phi (dseq F Psi Ups)) /\
     deq F (dseq F (Add F d (impd F Phi Psi)) Ups)
           (Add F d (impd F Phi (dseq F Psi Ups))) /\
     deq F (either F (notd F (Ed F d Phi)) Psi) (impd F (Ed F d Phi) Psi) /\
     deq F (impd F (Ed F d Phi) Psi) (Add F d (impd F Phi Psi)) /\
     deq F (dseq F (ord F Phi Psi) Ups)
           (ord F (dseq F Phi Ups) (dseq F Psi Ups)) /\
     (forall s p, upa F (dn F (Add F d Phi)) s p -> Ads F d Phi s p)) /\
  (DNE ->
   forall (D DM : Type) (F : frame D DM) (Phi : dprop F) (d : DM),
     deq F (upa F (dn F (Add F d Phi))) (Ads F d Phi) /\
     deq F (notd F (notd F Phi)) Phi /\
     deq F (Ed F d (notd F Phi)) (notd F (Add F d Phi))) /\
  (forall (D DM : Type) (F : frame D DM),
     inhabited (St F) ->
     (forall Phi : dprop F, deq F (notd F (notd F Phi)) Phi) -> DNE) /\
  (exists (D DM : Type) (F : frame D DM) (d : DM),
     mono F (Add F d (upa F (fun _ => True))) /\
     ~ exists R : St F -> St F -> Prop,
         forall s p, Add F d (upa F (fun _ => True)) s p <->
                     exists s', R s s' /\ p s') /\
  (exists (D DM : Type) (F : frame D DM) (Phi Psi : dil1 F) (s : St F),
     dn F (dseq F (notd F (den1 Phi)) (den1 Psi)) s /\
     ~ dn F (notd F (den1 Phi)) s).
