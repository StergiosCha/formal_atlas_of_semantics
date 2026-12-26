(* HedgesSpec.v -- statements only.  Proofs are in HedgesProofs.v.

   Source: G. Lakoff (1973), "Hedges: A Study in Meaning Criteria and the
   Logic of Fuzzy Concepts", Journal of Philosophical Logic 2:458-508.
   Page numbers are those of the journal; items are cited by section and
   number.  The paper restarts its numbering in every section, and section
   4 has two items numbered (3), pp. 478 and 479.

   Atlas core reused (pinned at bbd0721):
     atlas/pilots/Rosch1978.v   at_least, best, ConstructedBirds, cue_ratio

   Everything marked "ours" is not in the paper.  The paper takes values in
   the real interval [0,1]; here they are exact rationals, and equality of
   values is Qeq (==). *)

From Coq Require Import List Bool QArith Qminmax.
Import ListNotations.
Require pilots.Rosch1978.
Open Scope Q_scope.

Module R := pilots.Rosch1978.
Module Birds := R.Typicality.ConstructedBirds.

Definition half : Q := 1 # 2.
Definition unit (q : Q) : Prop := 0 <= q /\ q <= 1.

(* ------------------------------------------------------------------ *)
(* Part A.  Fuzzy propositional logic (FPL), section 2.                *)
(* ------------------------------------------------------------------ *)

Inductive form : Type :=
| Var : nat -> form
| Neg : form -> form
| And : form -> form -> form
| Or  : form -> form -> form
| Imp : form -> form -> form.

(* The conditional of (2), p. 464: value 1 iff |P| <= |Q|.  The other value
   is 0, as p. 470 ("to have values zero and one") and p. 496 say. *)
Definition imp_fpl (p q : Q) : Q := if Qle_bool p q then 1 else 0.

(* (2) p. 464. *)
Fixpoint value (v : nat -> Q) (f : form) : Q :=
  match f with
  | Var n => v n
  | Neg a => 1 - value v a
  | And a b => Qmin (value v a) (value v b)
  | Or a b => Qmax (value v a) (value v b)
  | Imp a b => imp_fpl (value v a) (value v b)
  end.

(* A model assigns values in [0,1] to the propositional variables, p. 463. *)
Definition model (v : nat -> Q) : Prop := forall n, unit (v n).
Definition valid (f : form) : Prop := forall v, model v -> value v f == 1.
(* (3) p. 464. *)
Definition ent (f g : form) : Prop := forall v, model v -> value v f <= value v g.

(* The paper does not define its double arrow; ours: both conditionals. *)
Definition Iff (a b : form) : form := And (Imp a b) (Imp b a).

(* Ordinary two-valued logic, for the comparison on p. 466. *)
Fixpoint beval (b : nat -> bool) (f : form) : bool :=
  match f with
  | Var n => b n
  | Neg a => negb (beval b a)
  | And a c => beval b a && beval b c
  | Or a c => beval b a || beval b c
  | Imp a c => implb (beval b a) (beval b c)
  end.
Definition b2q (b : bool) : Q := if b then 1 else 0.

(* (5) p. 466, left column, in the paper's order. *)
Definition not_valid_list (P Q R : form) : list form :=
  [ Or P (Neg P);
    Imp P (Imp Q P);
    Imp (Neg P) (Imp P Q);
    Iff (Imp (And P Q) R) (Imp P (Imp Q R));
    Imp (Imp P (And Q (Neg Q))) (Neg P);
    Imp (And P (Neg P)) Q;
    Imp Q (Or P (Neg P)) ].

(* (5) p. 466, right column, in the paper's order.  The laws given there by
   name only (De Morgan, associative, distributive, commutative) are written
   out by us, each for both connectives. *)
Definition valid_list (P Q R : form) : list form :=
  [ Imp P P;
    Imp (Imp P (Imp Q R)) (Imp (Imp P Q) (Imp P R));
    Imp (Imp (Neg P) (Neg Q)) (Imp Q P);
    Iff (Neg (Neg P)) P;
    Imp (And P (Neg P)) P;
    Imp (And (Imp P Q) (Neg Q)) (Neg P);
    Imp (Imp P Q) (Imp (Imp Q R) (Imp P R));
    Iff (Neg (And P Q)) (Or (Neg P) (Neg Q));
    Iff (Neg (Or P Q)) (And (Neg P) (Neg Q));
    Iff (And P (And Q R)) (And (And P Q) R);
    Iff (Or P (Or Q R)) (Or (Or P Q) R);
    Iff (And P (Or Q R)) (Or (And P Q) (And P R));
    Iff (Or P (And Q R)) (And (Or P Q) (Or P R));
    Iff (And P Q) (And Q P);
    Iff (Or P Q) (Or Q P) ].

(* Statement 1.  Section 2, (5) p. 466 and the text below it; p. 487.
   (a) Every law in the right column is valid, for all formulas.
   (b) Every law in the left column is a two-valued tautology and is not
       valid in FPL, already for three distinct variables.
   (c) On the values 0 and 1 FPL is ordinary propositional logic, so what is
       valid in FPL is a two-valued tautology.
   (d) P and not-P is never above 0.5 (p. 487), and is not always 0 (p. 465). *)
Definition fpl_laws_statement : Prop :=
  (forall P Q R, Forall valid (valid_list P Q R)) /\
  Forall (fun f => (forall b, beval b f = true) /\ ~ valid f)
         (not_valid_list (Var 0) (Var 1) (Var 2)) /\
  ((forall b f, value (fun n => b2q (b n)) f == b2q (beval b f)) /\
   (forall f, valid f -> forall b, beval b f = true)) /\
  ((forall P v, model v -> value v (And P (Neg P)) <= half) /\
   exists v, model v /\ 0 < value v (And (Var 0) (Neg (Var 0)))).

(* ------------------------------------------------------------------ *)
(* Part B.  Entailment and degree of entailment.                       *)
(* ------------------------------------------------------------------ *)

(* Appendix I, (5) and (7), p. 496.  In (7) the closing bar of |Q| is
   missing in print; read as 1 - |P| + |Q|. *)
Definition imp_goedel (p q : Q) : Q := if Qle_bool p q then 1 else q.
Definition imp_luk (p q : Q) : Q := if Qle_bool p q then 1 else 1 - p + q.

(* (16) p. 470 and Appendix I (9) p. 497: the conditional never falls below
   alpha in any valuation.  W is any set of valuations. *)
Definition ent_deg {W : Type} (I : Q -> Q -> Q) (alpha : Q) (P Q : W -> QArith_base.Q) : Prop :=
  forall w, alpha <= I (P w) (Q w).

(* (17)-(18) p. 470: x flies once its birdiness reaches 0.7.  Our reading:
   "flies" has value 1 from 0.7 on and 0 below.  A valuation is a degree of
   birdiness in [0,1]. *)
Definition birdiness (w : {b : Q | unit b}) : Q := proj1_sig w.
Definition flies (w : {b : Q | unit b}) : Q :=
  if Qle_bool (7 # 10) (birdiness w) then 1 else 0.

(* Statement 2.
   (a) p. 464: P entails Q iff the conditional is valid.
   (b) (4) p. 465: modus ponens preserves degree of truth.
   (c) Ours: with a side premise (a) fails; A and B entails A, but A does not
       entail "if B then A".
   (d) Ours: with the FPL conditional every positive degree of entailment is
       plain entailment.
   (e) Ours: what degree alpha amounts to for the conditionals of Goedel and
       Lukasiewicz.  The second is the error bound of p. 497.
   (f) Ours, on (17)-(18) p. 470: under the reading of "flies" above, being a
       bird entails flying to no positive degree by the FPL and Goedel
       conditionals, and to degree at most 0.3, not 0.7, by Lukasiewicz's. *)
Definition entailment_statement : Prop :=
  (forall P Q, ent P Q <-> valid (Imp P Q)) /\
  (forall P Q v alpha, model v ->
     alpha <= value v P -> value v (Imp P Q) == 1 -> alpha <= value v Q) /\
  (ent (And (Var 0) (Var 1)) (Var 0) /\ ~ ent (Var 0) (Imp (Var 1) (Var 0))) /\
  (forall (W : Type) (P Q : W -> QArith_base.Q) alpha, 0 < alpha -> alpha <= 1 ->
     (ent_deg imp_fpl alpha P Q <-> forall w, P w <= Q w)) /\
  (forall (W : Type) (P Q : W -> QArith_base.Q) alpha, 0 <= alpha -> alpha <= 1 ->
     (ent_deg imp_goedel alpha P Q <-> forall w, Qmin alpha (P w) <= Q w) /\
     (ent_deg imp_luk alpha P Q <-> forall w, 1 - Q w <= (1 - alpha) + (1 - P w))) /\
  ((forall alpha, 0 < alpha ->
      ~ ent_deg imp_fpl alpha birdiness flies /\
      ~ ent_deg imp_goedel alpha birdiness flies) /\
   (forall alpha, ent_deg imp_luk alpha birdiness flies <-> alpha <= 3 # 10)).

(* ------------------------------------------------------------------ *)
(* Part C.  Zadeh functions, section 4, pp. 480-481.                   *)
(* ------------------------------------------------------------------ *)

Definition neg (m : Q) : Q := 1 - m.
(* (4) p. 480: concentration. *)
Definition con (m : Q) : Q := m * m.
(* (4) p. 480: contrast intensification, the two clauses as printed. *)
Definition int_low_printed (m : Q) : Q := 2 * m.
Definition int_high (m : Q) : Q := 1 - 2 * ((1 - m) * (1 - m)).
(* (5b) p. 481: MULT(CON(F)), that is 2 * m^2, for the lower half. *)
Definition int_low (m : Q) : Q := 2 * con m.
(* INT with the lower clause of (5b) and the upper clause of (4). *)
Definition int (m : Q) : Q := if Qle_bool m half then int_low m else int_high m.
(* (5a) p. 481: DIL as NEG(CON(NEG(F))). *)
Definition dil5 (m : Q) : Q := neg (con (neg m)).

Fixpoint iter (n : nat) (f : Q -> Q) (m : Q) : Q :=
  match n with O => m | S k => f (iter k f m) end.

(* Statement 3.
   (a) (4) p. 480 as printed: at 0.5, where both clauses apply, they give 1
       and 0.5; the lower clause raises low values, against "lowers lower
       values" (p. 480), and it is not the function of (5b) on (0, 0.5].
   (b) With the clause of (5b): the clauses agree at 0.5, low values go down
       and high values go up, values stay in [0,1], and (5c) p. 481 holds.
   (c) CON lowers all values strictly between 0 and 1 and keeps 0 and 1,
       and only those (pp. 480, 488, 490).
   (d) Iterated CON goes to 0 below 1 (p. 483).
   (e) (5a) p. 481 against (4) p. 480.  Both raise the values strictly
       between 0 and 1, but if d is the square root of m, d is the value (5a)
       gives only at m = 0 and m = 1.  This is over the rationals; over the
       reals there is one more point, ((sqrt 5 - 1)/2)^2, about 0.38. *)
Definition zadeh_statement : Prop :=
  (int_low_printed half == 1 /\ int_high half == half /\
   (forall m, 0 < m -> m <= half ->
      m < int_low_printed m /\ ~ int_low_printed m == int_low m)) /\
  (int_low half == int_high half /\
   (forall m, 0 < m -> m < half -> int m < m) /\
   (forall m, half < m -> m < 1 -> m < int m) /\
   (forall m, unit m -> unit (int m)) /\
   (forall m, half <= m -> m <= 1 -> int m == neg (2 * con (neg m)))) /\
  ((forall m, 0 < m -> m < 1 -> con m < m) /\
   (forall m, con m == m <-> m == 0 \/ m == 1)) /\
  (forall m eps, 0 <= m -> m < 1 -> 0 < eps ->
     exists n, forall k, (n <= k)%nat -> iter k con m < eps) /\
  ((forall m, 0 < m -> m < 1 -> m < dil5 m) /\
   (forall m d, 0 < m -> m < 1 -> 0 <= d -> d * d == m -> m < d) /\
   (forall m d, 0 <= d -> d * d == m -> (d == dil5 m <-> m == 0 \/ m == 1))).

(* ------------------------------------------------------------------ *)
(* Part D.  Hedges on absolute values, (6) p. 482.                     *)
(* ------------------------------------------------------------------ *)

(* Ours: the properties of DIL that the paper's remarks on "sort of" need.
   DIL is a parameter because (4) and (5a) give different functions. *)
Definition dilation (dil : Q -> Q) : Prop :=
  (forall m n, unit m -> unit n -> m <= n -> dil m <= dil n) /\
  (forall m, unit m -> unit (dil m) /\ m <= dil m) /\
  dil 0 == 0 /\ dil 1 == 1.

Definition very (m : Q) : Q := con m.
Definition sort_of (dil : Q -> Q) (m : Q) : Q :=
  Qmin (int (dil m)) (int (dil (neg m))).
Definition pretty (m : Q) : Q := Qmin (int m) (neg (int (con m))).
Definition rather1 (m : Q) : Q := int (con m).
Definition rather2 (m : Q) : Q := Qmin (int (con m)) (neg (con m)).

(* Figures 1 (p. 462) and 4 (p. 464): height in inches, TALL, VERY TALL.
   Figure 1 stops at 6'3"; the value 1 at 6'5" is from p. 462, "if he is over
   6'3", then he is tall, period".  The text of p. 465 gives VERY TALL 0.3 at
   5'11", where Figure 4 has 0.5; the figure is followed here. *)
Definition figures_1_4 : list (Q * Q * Q) :=
  [ (63, 0, 0); (65, 1 # 10, 0); (67, 3 # 10, 1 # 10); (69, 55 # 100, 2 # 10);
    (71, 8 # 10, 5 # 10); (73, 95 # 100, 8 # 10); (75, 1, 9 # 10); (77, 1, 1) ].

(* Statement 4.
   (a) The class of dilations is not empty: (5a) gives one.
   (b) p. 471, for any dilation: "sort of F" is 0 where F is 0 and where F is
       1, is greatest where F is 0.5, and is at least 0.5 there.  Ours: by
       (6) it has the same value on F and on not-F.
   (c) p. 471, "uniformly raising values in the low to mid range": holds up to
       0.25 when DIL is the square root of (4), and fails for low values when
       DIL is the function of (5a).
   (d) p. 465: "very F" entails F.  Ours: so does the second version of
       "rather"; the first version, "pretty" and "sort of" do not.
   (e) pp. 464-465: in Figures 1 and 4 VERY TALL is at most TALL throughout.
   (f) pp. 488-489: if VERY TALL is CON(f(h - c)), and f reaches 1 at h0,
       stays at 1 at h0 + c, and is not 1 at h0 - c, no function of the value
       of TALL gives VERY TALL.  The same for the numbers of the Figures. *)
Definition hedges_statement : Prop :=
  dilation dil5 /\
  (forall dil, dilation dil ->
     sort_of dil 0 == 0 /\ sort_of dil 1 == 0 /\ half <= sort_of dil half /\
     forall m, unit m -> sort_of dil m <= sort_of dil half /\
                         sort_of dil (neg m) == sort_of dil m) /\
  ((forall m d d', 0 < m -> m <= 1 # 4 ->
      0 <= d -> d * d == m -> 0 <= d' -> d' * d' == neg m ->
      m < Qmin (int d) (int d')) /\
   (forall m, 0 < m -> m <= 1 # 10 -> sort_of dil5 m < m)) /\
  ((forall m, unit m -> very m <= m /\ rather2 m <= m) /\
   (exists m, unit m /\ m < rather1 m) /\
   (exists m, unit m /\ m < pretty m) /\
   (exists m, unit m /\ m < sort_of dil5 m)) /\
  Forall (fun r => snd r <= snd (fst r)) figures_1_4 /\
  ((forall (f : Q -> Q) h0 c,
      (forall a b, a == b -> f a == f b) ->
      f h0 == 1 -> f (h0 + c) == 1 -> 0 <= f (h0 - c) -> ~ f (h0 - c) == 1 ->
      ~ exists g : Q -> Q, (forall a b, a == b -> g a == g b) /\
                           forall h, con (f (h - c)) == g (f h)) /\
   ~ exists g : Q -> Q, Forall (fun r => snd r == g (snd (fst r))) figures_1_4).

(* ------------------------------------------------------------------ *)
(* Part E.  Vector values and meaning criteria, sections 3 and 4.      *)
(* ------------------------------------------------------------------ *)

(* (16) p. 477: the four types of criteria. *)
Inductive crit : Type := Definitional | Primary | Secondary | Characteristic.
Definition crit_eqb (a b : crit) : bool :=
  match a, b with
  | Definitional, Definitional | Primary, Primary
  | Secondary, Secondary | Characteristic, Characteristic => true
  | _, _ => false
  end.

(* First (3) p. 478: the vector value of a predicate at an individual, one
   degree per meaning component.  The type of each component is stored with
   it (ours; the paper leaves def, prim, sec and char as given functions). *)
Definition vec := list (crit * Q).
Definition good (v : vec) : Prop := Forall (fun c => unit (snd c)) v.

(* p. 479: def, prim, sec and char each form the intersection of the
   components they pick out.  An empty intersection is 1 (ours). *)
Fixpoint pick (c : crit) (v : vec) : Q :=
  match v with
  | [] => 1
  | (k, d) :: t => if crit_eqb c k then Qmin d (pick c t) else pick c t
  end.
Definition def_ (v : vec) := pick Definitional v.
Definition prim (v : vec) := pick Primary v.
Definition sec_ (v : vec) := pick Secondary v.
Definition char (v : vec) := pick Characteristic v.

(* Second (3) p. 479. *)
Definition tech (v : vec) : Q := Qmin (def_ v) (neg (prim v)).
Definition strict (v : vec) : Q := Qmin (def_ v) (prim v).
Definition loose (v : vec) : Q := Qmin (sec_ v) (neg (Qmin (def_ v) (prim v))).
Definition regular (v : vec) : Q :=
  Qmin (char v) (neg (Qmin (Qmin (def_ v) (prim v)) (sec_ v))).

(* Ours: "regular" with a union where (3) prints an intersection, after the
   wording of (17) p. 478: the other criteria "are insufficient to establish
   any degree of category membership". *)
Definition regular_u (v : vec) : Q :=
  Qmin (char v) (neg (Qmax (Qmax (def_ v) (prim v)) (sec_ v))).

(* The examples.  The kinds of criteria are from pp. 473-476; the 0/1 degrees
   are ours, chosen after the paper's descriptions. *)
(* (10) p. 475: a Quaker by definition, without the religious and ethical
   views characteristic of Quakers. *)
Definition nixon_quaker : vec := [(Definitional, 1); (Primary, 0); (Primary, 0)].
(* (11) p. 475: owns cattle stocks; does not meet all the primary criteria. *)
Definition reagan_rancher : vec := [(Definitional, 1); (Primary, 0); (Primary, 1)].
(* (13a) pp. 475-476: gives live birth, breathes air. *)
Definition whale_mammal : vec := [(Definitional, 1); (Primary, 1); (Primary, 1)].
(* (13b), (15) pp. 475-476: not a fish by the first two types of criteria;
   general appearance, lives in water; swims well and is at home in water. *)
Definition whale_fish : vec :=
  [(Definitional, 0); (Primary, 0); (Secondary, 1); (Secondary, 1); (Characteristic, 1)].
(* (6), (14) pp. 473, 476: a human being who swims well. *)
Definition swimmer_fish : vec :=
  [(Definitional, 0); (Primary, 0); (Secondary, 0); (Characteristic, 1)].

(* Statement 5, FIRST VERSION: FALSE.  Kept as written before the proofs.
   The last conjunct of part (c) fails; HedgesProofs.v proves the negation
   (criteria_first_version_false).  The corrected statement follows.
   (a) When each hedged sentence is absolutely true; this is what
       distinguishes the four hedges.
   (b) The examples get the paper's values: (10), (11), (13), (15a), (6b),
       and "loosely speaking, Harry is a fish" (14b) is false.
   (c) "Strictly speaking" excludes the other three: the two are never both
       above 0.5.  So by (3) the pair (9a, b) p. 475, "a whale is technically
       a mammal" and "strictly speaking a whale is a mammal", cannot both be
       more true than false.
   (d) As printed, "regular" does not exclude "loosely speaking": both are 1
       for the whale and "fish", although p. 476 calls (15b) "a whale is a
       regular fish" odd.  With the union, "regular" excludes "loosely
       speaking" and "technically", (15b) is 0 and (6b) is still 1. *)
Definition criteria_statement : Prop :=
  (forall v, good v ->
     (tech v == 1 <-> def_ v == 1 /\ prim v == 0) /\
     (strict v == 1 <-> def_ v == 1 /\ prim v == 1) /\
     (loose v == 1 <-> sec_ v == 1 /\ (def_ v == 0 \/ prim v == 0)) /\
     (regular v == 1 <->
        char v == 1 /\ (def_ v == 0 \/ prim v == 0 \/ sec_ v == 0)) /\
     (regular_u v == 1 <->
        char v == 1 /\ def_ v == 0 /\ prim v == 0 /\ sec_ v == 0)) /\
  ((tech nixon_quaker == 1 /\ strict nixon_quaker == 0) /\
   (tech reagan_rancher == 1 /\ strict reagan_rancher == 0) /\
   (strict whale_mammal == 1 /\ loose whale_fish == 1 /\ strict whale_fish == 0) /\
   (regular swimmer_fish == 1 /\ loose swimmer_fish == 0)) /\
  (forall v, Qmin (tech v) (strict v) <= half /\
             Qmin (loose v) (strict v) <= half /\
             Qmin (regular v) (strict v) <= half) /\
  ((regular whale_fish == 1 /\ loose whale_fish == 1) /\
   (forall v, Qmin (regular_u v) (loose v) <= half /\
              Qmin (regular_u v) (tech v) <= half /\
              regular_u v <= regular v) /\
   regular_u whale_fish == 0 /\ regular_u swimmer_fish == 1).

(* Ours: meets the definitional and primary criteria for "fish" and swims
   well, but misses a secondary property such as the usual appearance. *)
Definition odd_fish : vec :=
  [(Definitional, 1); (Primary, 1); (Secondary, 0); (Characteristic, 1)].

(* Statement 5, corrected after the first proof attempt.  Changed: in (c) the
   conjunct on "regular" is gone; in (d) the two conjuncts on odd_fish and
   the one on regular_u with "strictly speaking" are new.
   (a) When each hedged sentence is absolutely true; this is what
       distinguishes the four hedges.
   (b) The examples get the paper's values: (10), (11), (13), (15a), (6b),
       and "loosely speaking, Harry is a fish" (14b) is false.
   (c) "Strictly speaking" excludes "technically" and "loosely speaking": the
       two are never both above 0.5.  So by (3) the pair (9a, b) p. 475, "a
       whale is technically a mammal" and "strictly speaking a whale is a
       mammal", cannot both be more true than false.
   (d) As printed, "regular" excludes neither "loosely speaking" nor "strictly
       speaking".  "Regular" and "loosely speaking" are both 1 for the whale
       and "fish", although p. 476 calls (15b) "a whale is a regular fish" odd;
       "regular" and "strictly speaking" are both 1 for something that meets
       the definitional and primary criteria and misses a secondary one,
       although p. 474 says "regular" would not be said of a literal member.
       With the union, "regular" excludes the other three, (15b) is 0 and (6b)
       is still 1. *)
Definition criteria_corrected_statement : Prop :=
  (forall v, good v ->
     (tech v == 1 <-> def_ v == 1 /\ prim v == 0) /\
     (strict v == 1 <-> def_ v == 1 /\ prim v == 1) /\
     (loose v == 1 <-> sec_ v == 1 /\ (def_ v == 0 \/ prim v == 0)) /\
     (regular v == 1 <->
        char v == 1 /\ (def_ v == 0 \/ prim v == 0 \/ sec_ v == 0)) /\
     (regular_u v == 1 <->
        char v == 1 /\ def_ v == 0 /\ prim v == 0 /\ sec_ v == 0)) /\
  ((tech nixon_quaker == 1 /\ strict nixon_quaker == 0) /\
   (tech reagan_rancher == 1 /\ strict reagan_rancher == 0) /\
   (strict whale_mammal == 1 /\ loose whale_fish == 1 /\ strict whale_fish == 0) /\
   (regular swimmer_fish == 1 /\ loose swimmer_fish == 0)) /\
  (forall v, Qmin (tech v) (strict v) <= half /\
             Qmin (loose v) (strict v) <= half) /\
  ((regular whale_fish == 1 /\ loose whale_fish == 1) /\
   (regular odd_fish == 1 /\ strict odd_fish == 1) /\
   (forall v, Qmin (regular_u v) (loose v) <= half /\
              Qmin (regular_u v) (tech v) <= half /\
              Qmin (regular_u v) (strict v) <= half /\
              regular_u v <= regular v) /\
   regular_u whale_fish == 0 /\ regular_u swimmer_fish == 1).

(* ------------------------------------------------------------------ *)
(* Part F.  Quantifiers and necessity, section 2, (6)-(7) p. 467.      *)
(* ------------------------------------------------------------------ *)

(* (6) p. 467: minimum and maximum over the universe.  Note 3, p. 507, says
   greatest lower and least upper bounds are meant in general; here the
   universe is finite and not empty, an element x and a list l. *)
Definition all_ {X : Type} (x : X) (l : list X) (F : X -> Q) : Q :=
  fold_right (fun y q => Qmin (F y) q) (F x) l.
Definition ex_ {X : Type} (x : X) (l : list X) (F : X -> Q) : Q :=
  fold_right (fun y q => Qmax (F y) q) (F x) l.

(* Statement 6.  By (7) p. 467 the box is the same minimum, over the worlds
   accessible from the given one, so (b) and (c) are about it as well.
   (a) The universal entails every instance and each instance the
       existential, and both values are reached.
   (b) The universal is at least alpha iff F never falls below alpha.
   (c) As printed, p. 467: the box has the value alpha, 0 < alpha < 1, "just
       in case" P never falls below alpha.  From right to left this fails.
   (d) Ours: negation turns one quantifier into the other.
   (e) Ours: "very" can be moved across the universal; "sort of" cannot. *)
Definition quantifiers_statement : Prop :=
  (forall (X : Type) (x : X) (l : list X) (F : X -> Q),
     (forall y, In y (x :: l) -> all_ x l F <= F y /\ F y <= ex_ x l F) /\
     (exists y, In y (x :: l) /\ all_ x l F == F y) /\
     (exists y, In y (x :: l) /\ ex_ x l F == F y) /\
     (forall alpha, alpha <= all_ x l F <-> forall y, In y (x :: l) -> alpha <= F y) /\
     neg (all_ x l F) == ex_ x l (fun y => neg (F y)) /\
     ((forall y, unit (F y)) -> very (all_ x l F) == all_ x l (fun y => very (F y)))) /\
  (exists (F : bool -> Q) alpha, 0 < alpha /\ alpha < 1 /\ (forall y, unit (F y)) /\
     (forall y, In y [true; false] -> alpha <= F y) /\ ~ all_ true [false] F == alpha) /\
  (exists F : bool -> Q, (forall y, unit (F y)) /\
     ~ sort_of dil5 (all_ true [false] F) ==
       all_ true [false] (fun y => sort_of dil5 (F y))).

(* ------------------------------------------------------------------ *)
(* Part G.  Presupposition, section 2 pp. 468-469, Appendix II.        *)
(* ------------------------------------------------------------------ *)

(* (10) p. 468, in FPL. *)
Definition presupposes (P Q : form) : Prop := ent P Q /\ ent (Neg P) Q.

(* (14) p. 469 and Appendix II (1) p. 499: truth, falsity and nonsense
   values, with sum 1; negation exchanges the first two. *)
Record triple : Type := T3 { tv : Q; fv : Q; nv : Q }.
Definition proper3 (p : triple) : Prop :=
  0 <= tv p /\ 0 <= fv p /\ 0 <= nv p /\ tv p + fv p + nv p == 1.
Definition neg3 (p : triple) : triple := T3 (fv p) (tv p) (nv p).
(* (10) at one model, for a P with a triple and a Q with truth value q.
   Entailment compares truth values (our reading of p. 469). *)
Definition presup3 (p : triple) (q : Q) : Prop := tv p <= q /\ tv (neg3 p) <= q.

(* Statement 7.
   (a) (11) p. 468: in FPL, P presupposes Q only if Q never falls below 0.5.
       The notion is not empty: P presupposes "P or not P".
   (b) p. 469, "no conditions are placed on its value": every value q of Q is
       possible, and p. 501's nonsense value 1 - q for P is always enough.
   (c) Ours: what remains.  P must have nonsense value at least 1 - 2q, and
       that bound is reached; so where P makes perfect sense, Q is again at
       least 0.5, and if nonsense is all or nothing (p. 500), a Q below 0.5
       makes P complete nonsense. *)
Definition presupposition_statement : Prop :=
  ((forall P Q, presupposes P Q -> forall v, model v -> half <= value v Q) /\
   (forall P, presupposes P (Or P (Neg P)))) /\
  ((forall q, unit q -> exists p, proper3 p /\ nv p == 1 - q) /\
   (forall p q, proper3 p -> nv p == 1 - q -> presup3 p q)) /\
  ((forall p q, proper3 p -> presup3 p q -> 1 - 2 * q <= nv p) /\
   (forall q, 0 <= q -> q <= half ->
      exists p, proper3 p /\ presup3 p q /\ nv p == 1 - 2 * q) /\
   (forall p q, proper3 p -> presup3 p q -> nv p == 0 -> half <= q) /\
   (forall p q, proper3 p -> presup3 p q -> nv p == 0 \/ nv p == 1 ->
      q < half -> nv p == 1)).

(* ------------------------------------------------------------------ *)
(* Part H.  Bridge to the Atlas file on Rosch (1978).                  *)
(* ------------------------------------------------------------------ *)

(* Ours: a rank of Rosch1978.v with greatest rank at most M, as a degree of
   membership.  The Atlas file has ranks and no degrees in [0,1]. *)
Definition degree {A : Type} (rank : A -> nat) (M : nat) (x : A) : Q :=
  inject_Z (Z.of_nat (rank x)) / inject_Z (Z.of_nat M).
Definition by_degree {A : Type} (m : A -> Q) (x y : A) : Prop := m y <= m x.

(* Statement 8 (ours; the paper's data are (1) p. 459 and (1) p. 471).
   (a) Preserved: the degrees lie in [0,1], and both the degree and "very"
       applied to it have the Atlas order at_least and the same best members.
   (b) Separating: for the Atlas birds "sort of" is 0 for the robin, 7/8 for
       the penguin and 0 for the rock, as in (1a, c, e) p. 471 (with the rock
       in the place of the cow); so it does not keep the order, and its best
       member is the penguin and not the robin.  The Atlas membership test,
       with two values, does not tell the two birds apart (p. 471).
   (c) The Atlas cue ratio is a fuzzy set of cues in [0,1].  If one category is
       included in another on the sample, "very" of the first ratio is at most
       the second ratio: the fuzzy entailment (3) p. 464.
   (d) The hypotheses of (a) and (c) are met by the Atlas examples. *)
Definition rosch_bridge_statement : Prop :=
  (forall (A : Type) (rank : A -> nat) (M : nat),
     (0 < M)%nat -> (forall x, (rank x <= M)%nat) ->
     (forall x, unit (degree rank M x)) /\
     (forall x y, R.Typicality.at_least A rank x y <-> by_degree (degree rank M) x y) /\
     (forall x y, R.Typicality.at_least A rank x y <->
                  by_degree (fun z => very (degree rank M z)) x y) /\
     (forall member x,
        R.Typicality.best A member (R.Typicality.at_least A rank) x <->
        R.Typicality.best A member (by_degree (fun z => very (degree rank M z))) x)) /\
  (let sortof_bird := fun x => sort_of dil5 (degree Birds.rank 2 x) in
   sortof_bird Birds.robin == 0 /\ sortof_bird Birds.penguin == 7 # 8 /\
   sortof_bird Birds.rock == 0 /\
   R.Typicality.best Birds.item Birds.bird (by_degree sortof_bird) Birds.penguin /\
   ~ R.Typicality.best Birds.item Birds.bird (by_degree sortof_bird) Birds.robin /\
   R.Typicality.best Birds.item Birds.bird
     (R.Typicality.at_least Birds.item Birds.rank) Birds.robin /\
   Birds.bird Birds.robin = Birds.bird Birds.penguin) /\
  (forall (A : Type) (sample : list A) (small large cue : A -> bool),
     R.Frequency.included_on A sample small large ->
     0 < R.Frequency.count A sample cue ->
     unit (R.Frequency.cue_ratio A sample small cue) /\
     unit (R.Frequency.cue_ratio A sample large cue) /\
     very (R.Frequency.cue_ratio A sample small cue) <=
       R.Frequency.cue_ratio A sample large cue) /\
  ((forall x, (Birds.rank x <= 2)%nat) /\
   R.Frequency.included_on _ R.ConstructedCategories.sample
     R.ConstructedCategories.chair R.ConstructedCategories.furniture /\
   0 < R.Frequency.count _ R.ConstructedCategories.sample
         R.ConstructedCategories.support).
