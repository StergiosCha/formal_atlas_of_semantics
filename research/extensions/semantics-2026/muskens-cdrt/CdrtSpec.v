(* CdrtSpec.v -- definitions and statements only.  Proofs are in
   CdrtProofs.v.  The bridge to the Atlas DRT file is in CdrtBridge.v.

   Source: R. Muskens (1996), "Combining Montague Semantics and Discourse
   Representation", Linguistics and Philosophy 19:143-186.  Page numbers
   are those of the copy in the papers folder (the author's version, pages
   1 to 39), not the journal's.  Items are cited by the paper's own labels.

   Atlas core reused here (pinned at bbd0721):
     atlas/montague/PTQ.v   d_every, d_a, d_no, star, john_walks,
                            every_man_walks, a_man_walks, emlaw_surface,
                            emlaw_inverse

   Representation (ours).  The paper's boxes are abbreviations of terms of
   a many-sorted type logic.  Here boxes and conditions are a syntax
   (needed for accessibility and for the weakest-precondition calculus,
   which are defined on the form of a box), and ABB1-ABB4 are the function
   that sends a box to its relation between states.  A model of the Logic
   of Change is a record ("frame"); AX1-AX4 are properties of a frame, so
   that a frame can fail one of them.  Lambda terms of the paper are Rocq
   functions.  Everything marked "ours" is not in the paper. *)

From Coq Require Import List Arith.
Import ListNotations.
Require montague.PTQ.

(* Helpers for the nested syntax (ours). *)
Fixpoint allc {A : Type} (p : A -> Prop) (l : list A) : Prop :=
  match l with [] => True | x :: t => p x /\ allc p t end.
Fixpoint anyc {A : Type} (p : A -> Prop) (l : list A) : Prop :=
  match l with [] => False | x :: t => p x \/ anyc p t end.

(* x_n := d in an assignment. *)
Definition upd {A : Type} (a : nat -> A) (n : nat) (x : A) : nat -> A :=
  fun m => if Nat.eqb m n then x else a m.

Section Signature.

(* Individual constants (names) and relation constants.  II.1 p. 5. *)
Variables name rel : Type.

(* Discourse referents.  III.1 p. 11 and Table 1 p. 12: unspecific
   referents u_1, u_2, ... and one specific referent per name. *)
Inductive dref : Type :=
| U  (n : nat)
| Nm (c : name).

(* SYN1-SYN4, pp. 5 and 7.  A relation constant takes a list of referents
   (arities are not checked; ours).  Only unspecific referents can be
   declared in the universe of a box. *)
Inductive cond : Type :=
| CRel  (r : rel) (ds : list dref)
| CIs   (d1 d2 : dref)
| CNot  (K : box)
| CDisj (K1 K2 : box)
| CImpl (K1 K2 : box)
with box : Type :=
| BBox (us : list nat) (cs : list cond)
| BSeq (K1 K2 : box).

(* A first-order model <D, I>, II.1 p. 5.  The domain is not required to
   be inhabited (ours). *)
Record fom : Type := {
  dom : Type;
  cst : name -> dom;
  itp : rel -> list dom -> Prop
}.

(* A model of the Logic of Change, III.1 pp. 11-13: states (type s),
   registers (type pi), the constant V of type pi(se), the predicate VAR,
   and the registers that the discourse referents denote. *)
Record frame : Type := {
  fpart :> fom;
  St  : Type;
  Rg  : Type;
  V   : Rg -> St -> dom fpart;
  VAR : Rg -> Prop;
  reg : dref -> Rg
}.

Section Frame.
Variable F : frame.

Definition ureg (n : nat) : Rg F := reg F (U n).

(* i[d1 ... dn]j, p. 12: every register other than d1 ... dn has the same
   occupant in i and in j. *)
Definition differ (ds : list (Rg F)) (i j : St F) : Prop :=
  forall v : Rg F, (forall d, In d ds -> d <> v) -> V F v i = V F v j.

(* AX1-AX4, p. 13. *)
Definition AX1 : Prop :=
  forall (i : St F) (v : Rg F) (x : dom F),
    VAR F v -> exists j, differ [v] i j /\ V F v j = x.
Definition AX2 : Prop := forall n, VAR F (ureg n).
Definition AX3 : Prop := forall n m, n <> m -> ureg n <> ureg m.
Definition AX4 : Prop := forall (c : name) (i : St F), V F (reg F (Nm c)) i = cst F c.
Definition AX : Prop := AX1 /\ AX2 /\ AX3 /\ AX4.

(* V(d)(i). *)
Definition val (d : dref) (i : St F) : dom F := V F (reg F d) i.

(* ABB1-ABB4, p. 14.  Conditions are sets of states, boxes are relations
   between states. *)
Fixpoint csem (c : cond) (i : St F) {struct c} : Prop :=
  match c with
  | CRel r ds   => itp F r (map (fun d => val d i) ds)
  | CIs d1 d2   => val d1 i = val d2 i
  | CNot K      => ~ exists j, bsem K i j
  | CDisj K1 K2 => exists j, bsem K1 i j \/ bsem K2 i j
  | CImpl K1 K2 => forall j, bsem K1 i j -> exists k, bsem K2 j k
  end
with bsem (K : box) (i j : St F) {struct K} : Prop :=
  match K with
  | BBox us cs => differ (map ureg us) i j /\ allc (fun c => csem c j) cs
  | BSeq K1 K2 => exists k, bsem K1 i k /\ bsem K2 k j
  end.

(* Truth of a box in a state, p. 15. *)
Definition btrue (K : box) (i : St F) : Prop := exists j, bsem K i j.

(* The state i as an assignment: x_n gets V(u_n)(i).  This is the
   operation written (.)^i in the appendix, p. 36. *)
Definition asg (i : St F) : nat -> dom F := fun n => V F (ureg n) i.

(* The values of u_1 ... u_n in j. *)
Definition vals (us : list nat) (j : St F) : list (dom F) :=
  map (fun n => V F (ureg n) j) us.

(* Ours.  The paper's logic is classical.  The one place where its proofs
   use this is clause TR=> of the calculus (step (iv), p. 36).  "Stable"
   is the instance needed: the truth of a box in a state may be concluded
   from its double negation. *)
Definition stable : Prop :=
  forall (K : box) (i : St F), ~ ~ btrue K i -> btrue K i.

(* Ours.  A second instance of classical reasoning, needed for the
   Merging Lemma only: it is decidable whether a register is the one that
   u_n names.  It holds in the frames of total assignments. *)
Definition regdec : Prop :=
  forall (n : nat) (v : Rg F), ureg n = v \/ ureg n <> v.

(* Two boxes denote the same relation between states. *)
Definition req (K K' : box) : Prop := forall i j, bsem K i j <-> bsem K' i j.

End Frame.

(* Ours.  The semantics SEM1-SEM4 of II.1, pp. 5 and 7, is the frame whose
   states are the total assignments ("embeddings") of a first-order
   model and whose registers are the discourse referents themselves. *)
Definition std_frame (M : fom) : frame :=
  {| fpart := M;
     St := nat -> dom M;
     Rg := dref;
     V := fun d i => match d with U n => i n | Nm c => cst M c end;
     VAR := fun d => exists n, d = U n;
     reg := fun d => d |}.

(* ------------------------------------------------------------------ *)
(* Predicate logic, the target of the calculus of III.6.               *)
(* ------------------------------------------------------------------ *)

Inductive term : Type :=
| TVar (n : nat)
| TCst (c : name).

Inductive fol : Type :=
| FTop
| FRel (r : rel) (ts : list term)
| FEq  (t1 t2 : term)
| FNot (f : fol)
| FAnd (f g : fol)
| FOr  (f g : fol)
| FEx  (n : nat) (f : fol).

Definition tsem (M : fom) (a : nat -> dom M) (t : term) : dom M :=
  match t with TVar n => a n | TCst c => cst M c end.

Fixpoint fsem (M : fom) (a : nat -> dom M) (f : fol) : Prop :=
  match f with
  | FTop      => True
  | FRel r ts => itp M r (map (tsem M a) ts)
  | FEq t1 t2 => tsem M a t1 = tsem M a t2
  | FNot f    => ~ fsem M a f
  | FAnd f g  => fsem M a f /\ fsem M a g
  | FOr f g   => fsem M a f \/ fsem M a g
  | FEx n f   => exists x, fsem M (upd a n x) f
  end.

(* x_k is free in f. *)
Fixpoint fv (f : fol) (k : nat) : Prop :=
  match f with
  | FTop      => False
  | FRel r ts => In (TVar k) ts
  | FEq t1 t2 => t1 = TVar k \/ t2 = TVar k
  | FNot f    => fv f k
  | FAnd f g  => fv f k \/ fv g k
  | FOr f g   => fv f k \/ fv g k
  | FEx n f   => n <> k /\ fv f k
  end.
Definition closed (f : fol) : Prop := forall k, ~ fv f k.

(* The function "dagger", p. 27: u_n to x_n, a specific referent to its
   individual constant. *)
Definition dag (d : dref) : term :=
  match d with U n => TVar n | Nm c => TCst c end.

Fixpoint exs (us : list nat) (f : fol) : fol :=
  match us with [] => f | u :: t => FEx u (exs t f) end.

(* TR_A, TR_not, TR_or, TR_=>, WP_[], WP_; , pp. 27-28. *)
Fixpoint tr (c : cond) : fol :=
  match c with
  | CRel r ds   => FRel r (map dag ds)
  | CIs d1 d2   => FEq (dag d1) (dag d2)
  | CNot K      => FNot (wp K FTop)
  | CDisj K1 K2 => FOr (wp K1 FTop) (wp K2 FTop)
  | CImpl K1 K2 => FNot (wp K1 (FNot (wp K2 FTop)))
  end
with wp (K : box) (chi : fol) {struct K} : fol :=
  match K with
  | BBox us cs => exs us (fold_right (fun c acc => FAnd (tr c) acc) chi cs)
  | BSeq K1 K2 => wp K1 (wp K2 chi)
  end.

(* ------------------------------------------------------------------ *)
(* Occurrence, accessibility, proper boxes.  III.5, pp. 25-26.         *)
(* ------------------------------------------------------------------ *)

(* u_n occurs somewhere in the condition or box, a declaration in a
   universe included (ours: the paper does not define "occurs"). *)
Fixpoint occC (u : nat) (c : cond) : Prop :=
  match c with
  | CRel r ds   => In (U u) ds
  | CIs d1 d2   => d1 = U u \/ d2 = U u
  | CNot K      => occB u K
  | CDisj K1 K2 => occB u K1 \/ occB u K2
  | CImpl K1 K2 => occB u K1 \/ occB u K2
  end
with occB (u : nat) (K : box) : Prop :=
  match K with
  | BBox us cs => In u us \/ anyc (occC u) cs
  | BSeq K1 K2 => occB u K1 \/ occB u K2
  end.

(* adr(K), p. 25. *)
Fixpoint adr (K : box) : list nat :=
  match K with
  | BBox us _  => us
  | BSeq K1 K2 => adr K1 ++ adr K2
  end.

(* acc, rules (i)-(vi), pp. 25-26.  The paper defines acc(u, K) for a
   given occurrence of u in an atomic condition of K.  "accB u K A" says:
   u has an occurrence in an atomic condition of K, and for that
   occurrence acc(u, K) is the set A.  One derivation is one occurrence. *)
Inductive accC : nat -> cond -> list nat -> Prop :=
| acc_rel  : forall u r ds, In (U u) ds -> accC u (CRel r ds) []
| acc_is   : forall u d1 d2, d1 = U u \/ d2 = U u -> accC u (CIs d1 d2) []
| acc_not  : forall u K A, accB u K A -> accC u (CNot K) A
| acc_or1  : forall u K1 K2 A, accB u K1 A -> accC u (CDisj K1 K2) A
| acc_or2  : forall u K1 K2 A, accB u K2 A -> accC u (CDisj K1 K2) A
| acc_imp1 : forall u K1 K2 A, accB u K1 A -> accC u (CImpl K1 K2) A
| acc_imp2 : forall u K1 K2 A, accB u K2 A -> accC u (CImpl K1 K2) (A ++ adr K1)
with accB : nat -> box -> list nat -> Prop :=
| acc_box  : forall u us cs c A,
    In c cs -> accC u c A -> accB u (BBox us cs) (A ++ us)
| acc_seq1 : forall u K1 K2 A, accB u K1 A -> accB u (BSeq K1 K2) A
| acc_seq2 : forall u K1 K2 A, accB u K2 A -> accB u (BSeq K1 K2) (A ++ adr K1).

(* p. 26: an occurrence of u is free if u is not in acc(u, .); a proper
   DRS contains no free referents. *)
Definition freeC (u : nat) (c : cond) : Prop := exists A, accC u c A /\ ~ In u A.
Definition freeB (u : nat) (K : box) : Prop := exists A, accB u K A /\ ~ In u A.
Definition proper (K : box) : Prop := forall u, ~ freeB u K.

(* No condition of the form K1 => K2 anywhere (ours). *)
Fixpoint nimpC (c : cond) : Prop :=
  match c with
  | CRel _ _    => True
  | CIs _ _     => True
  | CNot K      => nimpB K
  | CDisj K1 K2 => nimpB K1 /\ nimpB K2
  | CImpl _ _   => False
  end
with nimpB (K : box) : Prop :=
  match K with
  | BBox _ cs  => allc nimpC cs
  | BSeq K1 K2 => nimpB K1 /\ nimpB K2
  end.

(* ------------------------------------------------------------------ *)
(* The fragment: T0, p. 21, and the NP case of "and", p. 31.           *)
(* Types [], [pi], [[pi]] of Table 2, p. 20.  Variables of type pi are *)
(* Rocq variables ranging over discourse referents (ours).  The paper  *)
(* writes K ; K' ; K'' without brackets; we bracket to the left.       *)
(* ------------------------------------------------------------------ *)

Definition dpred : Type := dref -> box.
Definition dquant : Type := dpred -> box.

Definition t_a (n : nat) : dpred -> dpred -> box :=
  fun P' P => BSeq (BSeq (BBox [n] []) (P' (U n))) (P (U n)).
Definition t_no (n : nat) : dpred -> dpred -> box :=
  fun P' P => BBox [] [CNot (BSeq (BSeq (BBox [n] []) (P' (U n))) (P (U n)))].
Definition t_every (n : nat) : dpred -> dpred -> box :=
  fun P' P => BBox [] [CImpl (BSeq (BBox [n] []) (P' (U n))) (P (U n))].
Definition t_name (c : name) : dquant := fun P => P (Nm c).
(* he_n, she_n, it_n: d is dr(ant(he_n)). *)
Definition t_pro (d : dref) : dquant := fun P => P d.
(* The trace e_n: v is the variable v_n. *)
Definition t_trace (v : dref) : dquant := fun P => P v.
Definition t_who : dpred -> dpred -> dpred := fun P' P v => BSeq (P v) (P' v).
Definition t_cn (r : rel) : dpred := fun v => BBox [] [CRel r [v]].
Definition t_iv (r : rel) : dpred := fun v => BBox [] [CRel r [v]].
Definition t_tv (r : rel) : dquant -> dpred :=
  fun Q v => Q (fun v' => BBox [] [CRel r [v; v']]).
Definition t_doesnt : dpred -> dquant -> box := fun P Q => BBox [] [CNot (Q P)].
Definition t_if : box -> box -> box := fun p q => BBox [] [CImpl p q].
(* "and" on noun phrases, p. 32. *)
Definition t_and_np : dquant -> dquant -> dquant := fun Q' Q P => BSeq (Q' P) (Q P).

End Signature.

Arguments U {name} n.
Arguments Nm {name} c.
Arguments CRel {name rel} r ds.
Arguments CIs {name rel} d1 d2.
Arguments CNot {name rel} K.
Arguments CDisj {name rel} K1 K2.
Arguments CImpl {name rel} K1 K2.
Arguments BBox {name rel} us cs.
Arguments BSeq {name rel} K1 K2.
Arguments dom {name rel} f.
Arguments cst {name rel} f c.
Arguments itp {name rel} f r l.
Arguments fpart {name rel} f.
Arguments St {name rel} f.
Arguments Rg {name rel} f.
Arguments V {name rel} f r s.
Arguments VAR {name rel} f r.
Arguments reg {name rel} f d.
Arguments ureg {name rel} F n.
Arguments differ {name rel} F ds i j.
Arguments AX1 {name rel} F.
Arguments AX2 {name rel} F.
Arguments AX3 {name rel} F.
Arguments AX4 {name rel} F.
Arguments AX {name rel} F.
Arguments val {name rel} F d i.
Arguments csem {name rel} F c i.
Arguments bsem {name rel} F K i j.
Arguments btrue {name rel} F K i.
Arguments asg {name rel} F i n.
Arguments vals {name rel} F us j.
Arguments stable {name rel} F.
Arguments regdec {name rel} F.
Arguments req {name rel} F K K'.
Arguments std_frame {name rel} M.
Arguments TVar {name} n.
Arguments TCst {name} c.
Arguments FTop {name rel}.
Arguments FRel {name rel} r ts.
Arguments FEq {name rel} t1 t2.
Arguments FNot {name rel} f.
Arguments FAnd {name rel} f g.
Arguments FOr {name rel} f g.
Arguments FEx {name rel} n f.
Arguments tsem {name rel} M a t.
Arguments fsem {name rel} M a f.
Arguments fv {name rel} f k.
Arguments closed {name rel} f.
Arguments dag {name} d.
Arguments exs {name rel} us f.
Arguments tr {name rel} c.
Arguments wp {name rel} K chi.
Arguments occC {name rel} u c.
Arguments occB {name rel} u K.
Arguments adr {name rel} K.
Arguments accC {name rel} _ _ _.
Arguments accB {name rel} _ _ _.
Arguments freeC {name rel} u c.
Arguments freeB {name rel} u K.
Arguments proper {name rel} K.
Arguments nimpC {name rel} c.
Arguments nimpB {name rel} K.
Arguments t_a {name rel} n _ _.
Arguments t_no {name rel} n _ _.
Arguments t_every {name rel} n _ _.
Arguments t_name {name rel} c _.
Arguments t_pro {name rel} d _.
Arguments t_trace {name rel} v _.
Arguments t_who {name rel} _ _ _.
Arguments t_cn {name rel} r _.
Arguments t_iv {name rel} r _.
Arguments t_tv {name rel} r _ _.
Arguments t_doesnt {name rel} _ _.
Arguments t_if {name rel} _ _.
Arguments t_and_np {name rel} _ _ _.

(* Entailment on boxes and on formulas, p. 29. *)
Definition drt_entails {name rel : Type} (Ks : list (box name rel)) (K : box name rel) : Prop :=
  forall F : frame name rel, AX F ->
  forall i : St F, (forall K', In K' Ks -> btrue F K' i) -> btrue F K i.
Definition fo_entails {name rel : Type} (fs : list (fol name rel)) (f : fol name rel) : Prop :=
  forall (M : fom name rel) (a : nat -> dom M),
    (forall g, In g fs -> fsem M a g) -> fsem M a f.

(* ------------------------------------------------------------------ *)
(* The paper's examples.                                               *)
(* ------------------------------------------------------------------ *)

Inductive xr : Type :=
| Rman | Rwoman | Radores | Rabhors | Rbores | Rignores
| Rfarmer | Rdrinks | Rstinks | Rdonkey | Rowns
| Rgirl | Rwalk | Rtalk | Rboy | Rloves | Radmires.
Inductive xn : Type := Nbill | Nsue | Njohn.

Definition xcond : Type := cond xn xr.
Definition xbox : Type := box xn xr.
Definition xfol : Type := fol xn xr.
Definition u (n : nat) : dref xn := U n.
Definition c1 (r : xr) (d : dref xn) : xcond := CRel r [d].
Definition c2 (r : xr) (d d' : dref xn) : xcond := CRel r [d; d'].
Definition f1 (r : xr) (t : term xn) : xfol := FRel r [t].
Definition f2 (r : xr) (t t' : term xn) : xfol := FRel r [t; t'].
Definition x (n : nat) : term xn := TVar n.

(* (3) p. 4 = (20) p. 14, with u for x. *)
Definition K20 : xbox :=
  BBox [1; 2] [c1 Rman (u 1); c1 Rwoman (u 2); c2 Radores (u 1) (u 2); c2 Rabhors (u 2) (u 1)].
(* (10), (11), (12) p. 7. *)
Definition K10 : xbox :=
  BBox [1; 2] [c1 Rman (u 1); c1 Rwoman (u 2); c2 Radores (u 1) (u 2)].
Definition K11 : xbox := BBox [] [c2 Rabhors (u 2) (u 1)].
(* (28) p. 17 decorated by T0-T4 as in (39) p. 22 and (13) p. 8:
   "A1 man adores a2 woman.  She2 abhors him1." *)
Definition K28c : xbox :=
  BSeq (t_a 1 (t_cn Rman) (t_tv Radores (t_a 2 (t_cn Rwoman))))
       (t_pro (u 2) (t_tv Rabhors (t_pro (u 1)))).
(* (6) p. 4, with u for x. *)
Definition K6 : xbox :=
  BBox [] [CImpl (BBox [1; 2] [c1 Rman (u 1); c1 Rwoman (u 2); c2 Rbores (u 1) (u 2)])
                 (BBox [] [c2 Rignores (u 2) (u 1)])].
(* (4) p. 4 decorated by T0-T2: "If a1 man bores a2 woman she2 ignores him1". *)
Definition K4c : xbox :=
  t_if (t_a 1 (t_cn Rman) (t_tv Rbores (t_a 2 (t_cn Rwoman))))
       (t_pro (u 2) (t_tv Rignores (t_pro (u 1)))).
(* (43) p. 25: the box at the top node, and the tree's lexical entries
   composed without the reductions. *)
Definition K43 : xbox :=
  BBox [] [CImpl (BBox [1] [c1 Rfarmer (u 1); c1 Rdrinks (u 1)]) (BBox [] [c1 Rstinks (u 1)])].
Definition K43c : xbox :=
  t_if (t_a 1 (t_cn Rfarmer) (t_iv Rdrinks)) (t_pro (u 1) (t_iv Rstinks)).
(* The box of the first derivation on p. 28: K28p as printed in the text
   ("u6 abhors u1"), K28d as in the second line of the derivation
   ("u2 abhors u6"), and the formula printed as the result, with the
   conjunct T that WP_[] produces and the paper leaves out. *)
Definition K28p : xbox :=
  BBox [6; 2] [c1 Rman (u 6); c1 Rwoman (u 2); c2 Radores (u 6) (u 2); c2 Rabhors (u 6) (u 1)].
Definition K28d : xbox :=
  BBox [6; 2] [c1 Rman (u 6); c1 Rwoman (u 2); c2 Radores (u 6) (u 2); c2 Rabhors (u 2) (u 6)].
Definition F28 : xfol :=
  FEx 6 (FEx 2 (FAnd (f1 Rman (x 6)) (FAnd (f1 Rwoman (x 2))
    (FAnd (f2 Radores (x 6) (x 2)) (FAnd (f2 Rabhors (x 2) (x 6)) FTop))))).
(* The result of the second derivation on p. 28, again with the two
   conjuncts T. *)
Definition F6 : xfol :=
  FAnd (FNot (FEx 1 (FEx 2 (FAnd (f1 Rman (x 1)) (FAnd (f1 Rwoman (x 2))
    (FAnd (f2 Rbores (x 1) (x 2)) (FNot (FAnd (f2 Rignores (x 2) (x 1)) FTop)))))))) FTop.
(* (45), (47) p. 26. *)
Definition K45 : xbox := BBox [] [CNot (BBox [1] [c1 Rgirl (u 1); c1 Rwalk (u 1)])].
Definition K47 : xbox :=
  BBox [] [CNot (BBox [1] [c1 Rgirl (u 1); c1 Rwalk (u 1)]);
           CImpl (BBox [] [c1 Rtalk (u 1)]) (BBox [] [c1 Rtalk (u 1)])].
(* (64), (65) pp. 33-34. *)
Definition K64 : xbox :=
  BBox [2] [CNot (BBox [1] [c1 Rgirl (u 1); c2 Radmires (Nm Njohn) (u 1)]);
            c1 Rboy (u 2); c2 Rloves (u 2) (u 1); c2 Radmires (Nm Njohn) (u 2)].
Definition F65 : xfol :=
  FEx 2 (FAnd (FNot (FEx 1 (FAnd (f1 Rgirl (x 1)) (FAnd (f2 Radmires (TCst Njohn) (x 1)) FTop))))
        (FAnd (f1 Rboy (x 2)) (FAnd (f2 Rloves (x 2) (x 1))
        (FAnd (f2 Radmires (TCst Njohn) (x 2)) FTop)))).
(* (66), (67) p. 34: the sentence composed by T0, T2 and "and"; the box
   (67); and the box that merging would give if its proviso were dropped. *)
Definition K66c : xbox :=
  t_and_np (t_name Nbill) (t_name Nsue) (t_tv Rowns (t_a 3 (t_cn Rdonkey))).
Definition K67 : xbox :=
  BSeq (BBox [3] [c1 Rdonkey (u 3); c2 Rowns (Nm Nbill) (u 3)])
       (BBox [3] [c1 Rdonkey (u 3); c2 Rowns (Nm Nsue) (u 3)]).
Definition K67m : xbox :=
  BBox [3; 3] [c1 Rdonkey (u 3); c2 Rowns (Nm Nbill) (u 3);
               c1 Rdonkey (u 3); c2 Rowns (Nm Nsue) (u 3)].

(* ================================================================== *)
(* Statements                                                          *)
(* ================================================================== *)

(* Statement 1.  III.1, AX1-AX4, p. 13.
   (a) Ours: the axioms have a model over every first-order model, namely
       the frame of total assignments.
   (b)-(e) Ours: what each axiom is for.  For each axiom there is a frame
       in which the other three hold and in which the conclusion of
       Proposition 2 (p. 29) fails for a box whose wp formula is closed.
       The box of (b)-(d) says "there are two different things". *)
Definition ax_model_statement : Prop :=
  forall name rel : Type,
  let K2 : box name rel := BBox [1; 2] [CNot (BBox [] [CIs (U 1) (U 2)])] in
  (forall M : fom name rel, AX (std_frame M)) /\
  closed (wp K2 FTop) /\
  (exists (F : frame name rel) (a : nat -> dom F) (i : St F),
     AX2 F /\ AX3 F /\ AX4 F /\ fsem F a (wp K2 FTop) /\ ~ btrue F K2 i) /\
  (exists (F : frame name rel) (a : nat -> dom F) (i : St F),
     AX1 F /\ AX3 F /\ AX4 F /\ fsem F a (wp K2 FTop) /\ ~ btrue F K2 i) /\
  (exists (F : frame name rel) (a : nat -> dom F) (i : St F),
     AX1 F /\ AX2 F /\ AX4 F /\ fsem F a (wp K2 FTop) /\ ~ btrue F K2 i) /\
  (forall (c : name) (r : rel),
     let K4 : box name rel := BBox [] [CRel r [Nm c]] in
     closed (wp K4 FTop) /\
     exists (F : frame name rel) (a : nat -> dom F) (i : St F),
       AX1 F /\ AX2 F /\ AX3 F /\ fsem F a (wp K4 FTop) /\ ~ btrue F K4 i).

(* Statement 2.  Unselective Binding Lemma, III.1 p. 13.  The formula phi
   with x1 ... xn free is a property of n-tuples of entities.
   (a) The lemma.  "NoDup us" (ours) says that u1 ... un are pairwise
       different referents; the paper says "distinct" of x1 ... xn only.
   (b) For one referent AX1 and AX2 are enough, as the paper says of the
       proof.
   (c) For two referents AX3 is needed as well: a frame with AX1, AX2 and
       AX4 where the lemma fails.
   (d) Not for a specific referent (the lemma says "unspecific").
   (e) Not for the same referent listed twice.
   (f) Not if phi contains j (the lemma says "does not contain j"). *)
Definition unselective_binding_statement : Prop :=
  forall name rel : Type,
  (forall F : frame name rel, AX1 F -> AX2 F -> AX3 F ->
   forall us : list nat, NoDup us ->
   forall (i : St F) (phi : list (dom F) -> Prop),
     (exists j, differ F (map (ureg F) us) i j /\ phi (vals F us j)) <->
     (exists xs, length xs = length us /\ phi xs)) /\
  (forall F : frame name rel, AX1 F -> AX2 F ->
   forall (n : nat) (i : St F) (phi : dom F -> Prop),
     (exists j, differ F [ureg F n] i j /\ phi (V F (ureg F n) j)) <->
     (exists y, phi y)) /\
  (exists (F : frame name rel) (i : St F) (phi : list (dom F) -> Prop),
     AX1 F /\ AX2 F /\ AX4 F /\
     (exists xs, length xs = 2 /\ phi xs) /\
     ~ (exists j, differ F (map (ureg F) [1; 2]) i j /\ phi (vals F [1; 2] j))) /\
  (forall c : name,
   exists (F : frame name rel) (i : St F) (phi : dom F -> Prop),
     AX F /\ (exists y, phi y) /\
     ~ (exists j, differ F [reg F (Nm c)] i j /\ phi (V F (reg F (Nm c)) j))) /\
  (exists (F : frame name rel) (i : St F) (phi : list (dom F) -> Prop),
     AX F /\ (exists xs, length xs = 2 /\ phi xs) /\
     ~ (exists j, differ F (map (ureg F) [1; 1]) i j /\ phi (vals F [1; 1] j))) /\
  (exists (F : frame name rel) (i : St F) (phi : St F -> dom F -> Prop),
     AX F /\ (forall j, exists y, phi j y) /\
     ~ (exists j, differ F [ureg F 1] i j /\ phi j (V F (ureg F 1) j))).

(* Statement 3, as first written.  NOT PROVED.  Clause (a) asks for more
   than plain Rocq gives: to split a transition of the merged box at an
   intermediate state one has to decide, for an arbitrary register,
   whether it is one of the registers named in the first universe.  The
   statement is kept unchanged; the corrected clauses are in
   "merging_dec_part" (3') below, where the other clauses reappear
   and are proved.

   Merging Lemma, II.2 p. 8, and p. 15 for the reading in
   type logic ("still valid under the new interpretation").
   (a) The lemma, in every frame with AX1-AX4.
   (b) Without the proviso: (66)-(68), p. 34.  The composed sentence
       denotes the relation of (67); (67) has the truth conditions (68);
       the box that merging would give does not, in some model.
   (c) Ours: AX1 is used.  A frame with AX2-AX4 where the proviso holds
       and the two boxes denote different relations. *)
Definition merging_statement : Prop :=
  (forall (name rel : Type) (F : frame name rel), AX F ->
   forall (us us' : list nat) (cs cs' : list (cond name rel)),
     (forall n c, In n us' -> In c cs -> ~ occC n c) ->
     req F (BSeq (BBox us cs) (BBox us' cs')) (BBox (us ++ us') (cs ++ cs'))) /\
  (forall F : frame xn xr, AX F ->
     req F K66c K67 /\
     forall i : St F,
       btrue F K67 i <->
       (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nbill; y]) /\
       (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nsue; y])) /\
  (exists (F : frame xn xr) (i : St F), AX F /\ btrue F K67 i /\ ~ btrue F K67m i) /\
  (forall name rel : Type,
   exists (F : frame name rel) (us us' : list nat) (cs cs' : list (cond name rel)),
     AX2 F /\ AX3 F /\ AX4 F /\
     (forall n c, In n us' -> In c cs -> ~ occC n c) /\
     ~ req F (BSeq (BBox us cs) (BBox us' cs')) (BBox (us ++ us') (cs ++ cs'))).

(* Statement 3' (added after proving began; see the note above).
   (a) The Merging Lemma in a frame with AX1-AX4: with "regdec" the two
       boxes denote the same relation; without it every transition of the
       sequence is a transition of the merge, and the two boxes are true
       in the same states.
   (b) If the second box declares nothing the lemma holds in every frame.
   (c) "regdec" holds in the frames of total assignments, and in every
       frame under excluded middle.
   (d), (e), (f) The remaining clauses of statement 3; in (f) the frame
       also has "regdec". *)
Definition merging_dec_part : Prop :=
  (forall (name rel : Type) (F : frame name rel), AX F ->
   forall (us us' : list nat) (cs cs' : list (cond name rel)),
     (forall n c, In n us' -> In c cs -> ~ occC n c) ->
     (regdec F ->
      req F (BSeq (BBox us cs) (BBox us' cs')) (BBox (us ++ us') (cs ++ cs'))) /\
     (forall i j, bsem F (BSeq (BBox us cs) (BBox us' cs')) i j ->
                  bsem F (BBox (us ++ us') (cs ++ cs')) i j) /\
     (forall i, btrue F (BSeq (BBox us cs) (BBox us' cs')) i <->
                btrue F (BBox (us ++ us') (cs ++ cs')) i)) /\
  (forall (name rel : Type) (F : frame name rel)
          (us : list nat) (cs cs' : list (cond name rel)),
     req F (BSeq (BBox us cs) (BBox [] cs')) (BBox us (cs ++ cs'))) /\
  ((forall (name rel : Type) (M : fom name rel), regdec (std_frame M)) /\
   ((forall P : Prop, P \/ ~ P) ->
    forall (name rel : Type) (F : frame name rel), regdec F)) /\
  (forall F : frame xn xr, AX F ->
     req F K66c K67 /\
     forall i : St F,
       btrue F K67 i <->
       (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nbill; y]) /\
       (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nsue; y])) /\
  (exists (F : frame xn xr) (i : St F), AX F /\ btrue F K67 i /\ ~ btrue F K67m i) /\
  (forall name rel : Type,
   exists (F : frame name rel) (us us' : list nat) (cs cs' : list (cond name rel)),
     AX2 F /\ AX3 F /\ AX4 F /\ regdec F /\
     (forall n c, In n us' -> In c cs -> ~ occC n c) /\
     ~ req F (BSeq (BBox us cs) (BBox us' cs')) (BBox (us ++ us') (cs ++ cs'))).

(* Statement 4.  The weakest-precondition calculus, III.6 pp. 27-29 and
   the appendix, pp. 36-37.
   (a) Appendix (a) and (b), p. 36, for every condition, box and formula
       chi, hold in a frame with AX1-AX4 exactly when the frame is stable.
   (b) For conditions and boxes without "=>" they hold in every frame
       with AX1-AX4.
   (c) Proposition 2, p. 29.
   (d) Proposition 2 fails for a box whose wp formula is open.  The box
       has no "=>", so by (b) stability plays no part in the failure.
   (e) Stability can be met without assumptions (a frame with one
       entity), and holds of every frame under double-negation
       elimination.
   (f) Proposition 3, p. 29, with double-negation elimination as an
       explicit hypothesis. *)
Definition wp_calculus_statement : Prop :=
  forall name rel : Type,
  (forall F : frame name rel, AX F ->
     (stable F <->
      ((forall (c : cond name rel) (i : St F), fsem F (asg F i) (tr c) <-> csem F c i) /\
       (forall (K : box name rel) (chi : fol name rel) (i : St F),
          fsem F (asg F i) (wp K chi) <-> exists j, bsem F K i j /\ fsem F (asg F j) chi)))) /\
  (forall F : frame name rel, AX F ->
     (forall (c : cond name rel) (i : St F), nimpC c ->
        (fsem F (asg F i) (tr c) <-> csem F c i)) /\
     (forall (K : box name rel) (chi : fol name rel) (i : St F), nimpB K ->
        (fsem F (asg F i) (wp K chi) <-> exists j, bsem F K i j /\ fsem F (asg F j) chi))) /\
  (forall F : frame name rel, AX F -> stable F ->
   forall K : box name rel, closed (wp K FTop) ->
   forall (a : nat -> dom F) (i : St F), fsem F a (wp K FTop) <-> btrue F K i) /\
  (exists (F : frame name rel) (a : nat -> dom F) (i : St F),
     AX F /\
     let K : box name rel := BBox [] [CIs (U 1) (U 2)] in
     nimpB K /\ fsem F a (wp K FTop) /\ ~ btrue F K i) /\
  ((exists F : frame name rel, AX F /\ stable F) /\
   ((forall P : Prop, ~ ~ P -> P) -> forall F : frame name rel, stable F)) /\
  ((forall P : Prop, ~ ~ P -> P) ->
   forall (Ks : list (box name rel)) (K : box name rel),
     drt_entails Ks K <-> fo_entails (map (fun K' => wp K' FTop) Ks) (wp K FTop)).

(* Statement 5.  Accessibility and proper boxes, III.5 pp. 25-26, and
   Proposition 1, p. 28.
   (a), (b) The two claims from which the paper derives Proposition 1.
   (c) Proposition 1.
   (d) p. 27: for a proper box the choice of the state is immaterial.
       (Stability comes in because we go through Proposition 2, as the
       paper does.)
   (e) Not so for a box that is not proper (and has no "=>").
   (f) (45) and (47), p. 26: the same relation in every frame, one proper,
       the other not.
   (g) (64), (65), pp. 33-34: u1 is free in (64), the calculus gives (65),
       and x1 is free in it. *)
Definition proper_boxes_statement : Prop :=
  (forall name rel : Type,
   (forall (c : cond name rel) (k : nat), freeC k c <-> fv (tr c) k) /\
   (forall (K : box name rel) (chi : fol name rel) (k : nat),
      fv (wp K chi) k <-> freeB k K \/ (fv chi k /\ ~ In k (adr K))) /\
   (forall K : box name rel, proper K <-> closed (wp K FTop)) /\
   (forall F : frame name rel, AX F -> stable F ->
    forall K : box name rel, proper K ->
    forall i i' : St F, btrue F K i <-> btrue F K i') /\
   (exists (F : frame name rel) (i i' : St F),
      AX F /\
      let K : box name rel := BBox [] [CIs (U 1) (U 2)] in
      nimpB K /\ btrue F K i /\ ~ btrue F K i')) /\
  ((forall F : frame xn xr, req F K45 K47) /\ proper K45 /\ ~ proper K47) /\
  (freeB 1 K64 /\ wp K64 FTop = F65 /\ fv F65 1).

(* Statement 6, as first written.  NOT PROVED.  The second and third
   "req" clauses of the first conjunct ((c) and (f) below) go through the
   Merging Lemma for a box that declares a referent, and so meet the
   same obstacle as statement 3.  The statement is kept unchanged; the
   corrected clauses are in "examples_dec_part" below.

   The worked examples.
   (a) (20)-(24), pp. 14-15: "A man adores a woman.  She abhors him."
       The box (20) is true in a state iff (24).
   (b) (12) and (3), pp. 7-8: sequencing (10) and (11) gives the relation
       of (3).
   (c) (28), (39), (13), pp. 8, 17, 22: the lexical translations composed
       along the tree give the relation of (20).
   (d) The first derivation of p. 28: the calculus gives the printed
       result for the box of the derivation's second line, and not for
       the box as printed in the text above it.
   (e) The second derivation of p. 28: the calculus gives the printed
       formula.
   (f) (4), (6), (8), pp. 4 and 6: "If a man bores a woman she ignores
       him."  The lexical translations composed along the tree give the
       relation of (6), and (6) is true in a state iff (8).
   (g) (43), p. 25: the composed translation gives the relation of the
       box printed at the top node. *)
Definition examples_statement : Prop :=
  (forall F : frame xn xr, AX F ->
   (forall i : St F,
      btrue F K20 i <->
      exists y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\
                    itp F Radores [y1; y2] /\ itp F Rabhors [y2; y1]) /\
   req F (BSeq K10 K11) K20 /\
   req F K28c K20 /\
   req F K4c K6 /\
   (forall i : St F,
      btrue F K6 i <->
      forall y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\ itp F Rbores [y1; y2] ->
                    itp F Rignores [y2; y1]) /\
   req F K43c K43) /\
  (wp K28d FTop = F28 /\ wp K28p FTop <> F28) /\
  wp K6 FTop = F6.

(* Statement 6' (added after proving began).  The worked examples, with
   clauses (c) and (f) corrected; the other clauses are those of
   statement 6.
   (a) (20)-(24), pp. 14-15: "A man adores a woman.  She abhors him."
       The box (20) is true in a state iff (24).
   (b) (12) and (3), pp. 7-8: sequencing (10) and (11) gives the relation
       of (3).
   (c) (28), (39), (13), pp. 8, 17, 22: the lexical translations composed
       along the tree give the relation of (20) if the frame has "regdec"
       (see statement 3'), and in any case the truth conditions (24).
   (d) The first derivation of p. 28: the calculus gives the printed
       result for the box of the derivation's second line, and not for
       the box as printed in the text above it.
   (e) The second derivation of p. 28: the calculus gives the printed
       formula.
   (f) (4), (6), (8), pp. 4 and 6: "If a man bores a woman she ignores
       him."  The lexical translations composed along the tree give the
       relation of (6) if the frame has "regdec", and in any case the
       truth conditions (8); (6) is true in a state iff (8).
   (g) (43), p. 25: the composed translation gives the relation of the
       box printed at the top node. *)
Definition examples_dec_part : Prop :=
  (forall F : frame xn xr, AX F ->
   (forall i : St F,
      btrue F K20 i <->
      exists y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\
                    itp F Radores [y1; y2] /\ itp F Rabhors [y2; y1]) /\
   req F (BSeq K10 K11) K20 /\
   ((regdec F -> req F K28c K20) /\
    (forall i : St F,
       btrue F K28c i <->
       exists y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\
                     itp F Radores [y1; y2] /\ itp F Rabhors [y2; y1])) /\
   ((regdec F -> req F K4c K6) /\
    (forall i : St F,
       btrue F K4c i <->
       forall y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\ itp F Rbores [y1; y2] ->
                     itp F Rignores [y2; y1])) /\
   (forall i : St F,
      btrue F K6 i <->
      forall y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\ itp F Rbores [y1; y2] ->
                    itp F Rignores [y2; y1]) /\
   req F K43c K43) /\
  (wp K28d FTop = F28 /\ wp K28p FTop <> F28) /\
  wp K6 FTop = F6.

(* The corrected statement: 3' and 6' together.  It replaces statements
   3 and 6, which are not proved as first written. *)
Definition corrected_statement : Prop := merging_dec_part /\ examples_dec_part.

(* Statement 7.  Bridge to the Atlas file PTQ.v (ours; the paper says in
   III.4, p. 24, that discourse referents take over one of the two tasks
   of Montague's quantifying-in).
   (a) Preserved: in every frame with AX1-AX4 and every state, the
       sentences without pronouns get the truth conditions of PTQ.v:
       a name, every, a, no; "every man loves a woman" in situ is PTQ's
       surface reading and, with the object quantified in by T4, PTQ's
       inverse reading.  The two indices have to differ.
   (b) Separating example 1: with the same index on both determiners the
       in-situ sentence does not have the surface reading in some model.
   (c) Separating example 2: the PTQ truth conditions do not fix the box.
       "A1 man walks" and the test [ | K or K] made from its box K are
       true in the same states, in every frame, but only the first binds
       "he1 talks".
   The hypothesis AX can be met by statement 1(a). *)
Definition ptq_bridge_statement : Prop :=
  (forall (name rel : Type) (F : frame name rel), AX F ->
   forall (man woman walk love : rel) (john : name) (n m : nat) (i : St F),
     let E := dom F in
     let man' : E -> Prop := fun y => itp F man [y] in
     let woman' : E -> Prop := fun y => itp F woman [y] in
     let walk' : E -> Prop := fun y => itp F walk [y] in
     let love' : E -> E -> Prop := fun y z => itp F love [y; z] in
     (btrue F (t_name john (t_iv walk)) i <-> PTQ.john_walks E walk' (cst F john)) /\
     (btrue F (t_every n (t_cn man) (t_iv walk)) i <-> PTQ.every_man_walks E man' walk') /\
     (btrue F (t_a n (t_cn man) (t_iv walk)) i <-> PTQ.a_man_walks E man' walk') /\
     (btrue F (t_no n (t_cn man) (t_iv walk)) i <-> PTQ.d_no E man' walk') /\
     (n <> m ->
      (btrue F (t_every n (t_cn man) (t_tv love (t_a m (t_cn woman)))) i <->
       PTQ.emlaw_surface E man' woman' love')) /\
     (n <> m ->
      (btrue F (t_a m (t_cn woman)
                  (fun v => t_every n (t_cn man) (t_tv love (t_trace v)))) i <->
       PTQ.emlaw_inverse E man' woman' love'))) /\
  (exists (F : frame xn xr) (i : St F),
     AX F /\
     PTQ.emlaw_surface (dom F) (fun y => itp F Rman [y]) (fun y => itp F Rwoman [y])
                       (fun y z => itp F Rloves [y; z]) /\
     ~ btrue F (t_every 1 (t_cn Rman) (t_tv Rloves (t_a 1 (t_cn Rwoman)))) i) /\
  (let K : xbox := t_a 1 (t_cn Rman) (t_iv Rwalk) in
   let K' : xbox := BBox [] [CDisj K K] in
   let he_talks : xbox := t_pro (u 1) (t_iv Rtalk) in
   (forall (F : frame xn xr) (i : St F), btrue F K i <-> btrue F K' i) /\
   exists (F : frame xn xr) (i : St F),
     AX F /\ btrue F (BSeq K he_talks) i /\ ~ btrue F (BSeq K' he_talks) i).
