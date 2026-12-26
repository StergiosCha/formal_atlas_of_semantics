(* ========================================================================== *)
(*  CcgSpec.v: definitions and statements only, no proofs                     *)
(*                                                                            *)
(*  Source: M. Steedman and J. Baldridge (2011), Combinatory Categorial       *)
(*  Grammar, in R. Borsley and K. Borjars (eds.), Non-Transformational        *)
(*  Syntax.  Page numbers are those printed in the 62-page manuscript PDF.    *)
(*  Atlas files, pinned at bbd0721 and used as defined there:                 *)
(*    type_logical/Lambek.v           formula, sem, env, Deriv, denote,       *)
(*                                    derivable                               *)
(*    type_logical/Lambek_Count.v     count                                   *)
(*    type_logical/Lambek_Decision.v  derivable_b (used in the proofs)        *)
(*  "Ours" marks what the paper does not print.                               *)
(* ========================================================================== *)

Require Import List Bool Arith ZArith.
Require Import Lambek Lambek_Count.
Import ListNotations.

(* ---------- Categories, section 3.1, pp. 6-9 ------------------------------ *)

(* Primitive categories, p. 6.  Case and SUB features as in (71), p. 30.
   VP is kept primitive, as (15), (69) and (71) write it (ours). *)
Inductive atom : Type := aNP | aNom | aDat | aAcc | aPP | aN | aS | aSub | aVP.

(* The four slash types, p. 8: star, cross, diamond, dot. *)
Inductive mode : Type := Star | Cross | Dia | Dot.

(* Figure 1, p. 9.  [sub n m]: a slash of type n may be used where a rule asks
   for type m.  Star is the supertype of all, dot is below all. *)
Definition sub (n m : mode) : bool :=
  match n, m with
  | _, Star => true | Dot, _ => true
  | Cross, Cross => true | Dia, Dia => true
  | _, _ => false
  end.

(* "Result leftmost" notation, p. 8.  Fw m X Y is X/Y, Bw m X Y is X\Y, with
   slash type m. *)
Inductive cat : Type :=
| At : atom -> cat
| Fw : mode -> cat -> cat -> cat
| Bw : mode -> cat -> cat -> cat.
Coercion At : atom >-> cat.

(* A plain slash abbreviates the dot type, p. 9. *)
Notation "X // Y" := (Fw Dot X Y) (at level 40, left associativity).
Notation "X \\ Y" := (Bw Dot X Y) (at level 40, left associativity).

(* Into the Atlas formulas: slash types are forgotten, and X\Y ("result
   leftmost") becomes the Lambek type Y\X (fn. 6, p. 8).  Ours. *)
Fixpoint erase (c : cat) : formula atom :=
  match c with
  | At a => at_ a
  | Fw _ X Y => sl (erase X) (erase Y)
  | Bw _ X Y => bs (erase Y) (erase X)
  end.

(* Categorial Type Transparency, p. 6: the semantic type is determined by the
   category.  It is the Atlas type homomorphism [Lambek.sem].  Sentences denote
   propositions (ours; the paper leaves logical forms uninterpreted). *)
Definition interp (E : Type) (a : atom) : Type :=
  match a with
  | aS | aSub => Prop
  | aN | aVP => E -> Prop
  | _ => E
  end.
Definition csem (E : Type) (c : cat) : Type := Lambek.sem (interp E) (erase c).

(* ---------- Binary rules -------------------------------------------------- *)

(* [printed]: the slash types on the rules restrict their inputs.
   [unrestricted]: the same rules with the slash types ignored (ours). *)
Inductive regime : Type := printed | unrestricted.
Definition ok (g : regime) (n m : mode) : bool :=
  match g with printed => sub n m | unrestricted => true end.

(* Result slashes copy the input slashes, as (14), p. 13, spells out for >B.
   FB2x is the rule written ">B2x" in derivation (73), p. 30.  The paper gives
   no schema for it beyond "generalization along the lines of (16)" (p. 16), so
   its slash types here are ours.  Substitution rules are "not discussed here"
   (p. 14; "ignored here", fn. 5, p. 7) and are not in this list. *)
Inductive bin (g : regime) : cat -> cat -> cat -> Type :=
| FA : forall i X Y, ok g i Star = true ->              (* (5a), (8a)  >    *)
    bin g (Fw i X Y) Y X
| BA : forall i X Y, ok g i Star = true ->              (* (5b), (8b)  <    *)
    bin g Y (Bw i X Y) X
| FB : forall i j X Y Z, ok g i Dia = true -> ok g j Dia = true ->
    bin g (Fw i X Y) (Fw j Y Z) (Fw j X Z)              (* (13a) >B, p. 12  *)
| BB : forall i j X Y Z, ok g i Dia = true -> ok g j Dia = true ->
    bin g (Bw j Y Z) (Bw i X Y) (Bw j X Z)              (* (13b) <B, p. 12  *)
| FBx : forall i j X Y Z, ok g i Cross = true -> ok g j Cross = true ->
    bin g (Fw i X Y) (Bw j Y Z) (Bw j X Z)              (* (26a) >Bx, p. 16 *)
| BBx : forall i j X Y Z, ok g i Cross = true -> ok g j Cross = true ->
    bin g (Fw j Y Z) (Bw i X Y) (Fw j X Z)              (* (26b) <Bx, p. 16 *)
| FB2 : forall i j k X Y W Z,
    ok g i Dia = true -> ok g j Dia = true -> ok g k Dia = true ->
    bin g (Fw i X Y) (Fw j (Fw k Y W) Z) (Fw j (Fw k X W) Z)  (* (16) p. 13 *)
| FB2x : forall i j k X Y W Z,
    ok g i Cross = true -> ok g j Cross = true -> ok g k Cross = true ->
    bin g (Fw i X Y) (Fw j (Bw k Y W) Z) (Fw j (Bw k X W) Z). (* (73) p. 30 *)

Definition crossed {g a b c} (r : bin g a b c) : bool :=
  match r with FBx _ _ _ _ _ _ _ _ | BBx _ _ _ _ _ _ _ _
             | FB2x _ _ _ _ _ _ _ _ _ _ _ => true | _ => false end.

(* The printed semantics: (8) p. 11, (13) p. 12, (16) p. 13, (26) p. 16. *)
Definition bin_sem (E : Type) {g a b c} (r : bin g a b c) :
  csem E a -> csem E b -> csem E c :=
  match r in bin _ a b c return csem E a -> csem E b -> csem E c with
  | FA _ _ _ _ _ => fun f a => f a
  | BA _ _ _ _ _ => fun a f => f a
  | FB _ _ _ _ _ _ _ _ => fun f g z => f (g z)
  | BB _ _ _ _ _ _ _ _ => fun g f z => f (g z)
  | FBx _ _ _ _ _ _ _ _ => fun f g z => f (g z)
  | BBx _ _ _ _ _ _ _ _ => fun g f z => f (g z)
  | FB2 _ _ _ _ _ _ _ _ _ _ _ => fun f g z w => f ((g z) w)
  | FB2x _ _ _ _ _ _ _ _ _ _ _ => fun f g z w => f ((g z) w)
  end.

(* ---------- Derivations --------------------------------------------------- *)

(* X in type raising is "restricted to primitive argument categories, NP, PP
   etc., and to primitive functors like verbs", p. 15.  We keep the first half
   only (ours): NPs and PPs raise. *)
Definition raisable (a : atom) : bool :=
  match a with aNP | aNom | aDat | aAcc | aPP => true | _ => false end.

(* A word or phrase: a category with its interpretation, as in (7), p. 11. *)
Definition sign (E : Type) : Type := {c : cat & csem E c}.
Definition sg {E} (c : cat) (m : csem E c) : sign E := existT _ c m.

(* [ccg g x G c m]: the string G has a derivation with category c and
   interpretation m.  [x = false] forbids the three crossed rules.  Type
   raising: (19) p. 14; its mirror image <T is used in (69), p. 29. *)
Inductive ccg (g : regime) (x : bool) (E : Type) :
  list (sign E) -> forall c : cat, csem E c -> Prop :=
| ccg_lex : forall c m, ccg g x E [sg c m] c m
| ccg_bin : forall G1 G2 a b c ma mb (r : bin g a b c),
    x = true \/ crossed r = false ->
    ccg g x E G1 a ma -> ccg g x E G2 b mb ->
    ccg g x E (G1 ++ G2) c (bin_sem E r ma mb)
| ccg_FT : forall G a T i (m : csem E (At a)), raisable a = true ->
    ccg g x E G (At a) m ->
    ccg g x E G (Fw i T (Bw i T (At a))) (fun f : csem E (Bw i T (At a)) => f m)
| ccg_BT : forall G a T i (m : csem E (At a)), raisable a = true ->
    ccg g x E G (At a) m ->
    ccg g x E G (Bw i T (Fw i T (At a))) (fun f : csem E (Fw i T (At a)) => f m).

(* ---------- Candidate rules and the principles, section 4, pp. 15-16 ------ *)

(* Ours: a space of rule candidates large enough to contain the disallowed
   rules (24) and (25).  A candidate combines a principal functor X|Y, on the
   left or on the right, with a subordinate Y|Zn...|Z1 and gives X|Zn...|Z1,
   where the result slashes are free.  An argument (s, Z, s') has slash s in the
   input and s' in the result; the list starts with the outermost argument. *)
Inductive dir : Type := fwd | bwd.
Definition slash : Type := (dir * mode)%type.
Definition fn (s : slash) (X Y : cat) : cat :=
  match fst s with fwd => Fw (snd s) X Y | bwd => Bw (snd s) X Y end.
Definition arg : Type := (slash * cat * slash)%type.
Fixpoint ext_in (Y : cat) (l : list arg) : cat :=
  match l with [] => Y | (s, Z, _) :: l => fn s (ext_in Y l) Z end.
Fixpoint ext_out (X : cat) (l : list arg) : cat :=
  match l with [] => X | (_, Z, s) :: l => fn s (ext_out X l) Z end.

Definition ap {E} (s : slash) {X Y} : csem E (fn s X Y) -> csem E Y -> csem E X :=
  match s with (fwd, _) => fun f => f | (bwd, _) => fun f => f end.
Definition la {E} (s : slash) {X Y} : (csem E Y -> csem E X) -> csem E (fn s X Y) :=
  match s with (fwd, _) => fun f => f | (bwd, _) => fun f => f end.

(* Composition to depth n = length l: \z1...\zn. f (g z1 ... zn). *)
Fixpoint lift {E X Y} (l : list arg) :
  (csem E Y -> csem E X) -> csem E (ext_in Y l) -> csem E (ext_out X l) :=
  match l with
  | [] => fun f => f
  | (s, Z, s') :: l => fun f g => la s' (fun z => lift l f (ap s g z))
  end.

Inductive candidate (E : Type) : bool -> slash -> list arg ->
  forall a b c : cat, (csem E a -> csem E b -> csem E c) -> Prop :=
| principal_left : forall s l X Y,
    candidate E true s l (fn s X Y) (ext_in Y l) (ext_out X l)
      (fun f g => lift l (ap s f) g)
| principal_right : forall s l X Y,
    candidate E false s l (ext_in Y l) (fn s X Y) (ext_out X l)
      (fun g f => lift l (ap s f) g).

(* (22) Consistency: the principal functor stands on the side its slash asks
   for. *)
Definition consistent (left : bool) (s : slash) : Prop :=
  fst s = if left then fwd else bwd.
(* (23) Inheritance: each argument keeps its slash, direction and type. *)
Definition inherits (l : list arg) : Prop :=
  forall s Z s', In (s, Z, s') l -> s = s'.
(* The slash types the printed rules ask for: star for application, diamond if
   all slashes point the same way, cross otherwise.  Read off (5), (13), (16)
   and (26); the uniform wording is ours. *)
Definition same_dir (d e : dir) : bool :=
  match d, e with fwd, fwd | bwd, bwd => true | _, _ => false end.
Definition wanted (s : slash) (l : list arg) : mode :=
  match l with
  | [] => Star
  | _ => if forallb (fun a : arg => same_dir (fst s) (fst (fst (fst a)))) l
         then Dia else Cross
  end.
Definition licensed (s : slash) (l : list arg) : Prop :=
  sub (snd s) (wanted s l) = true /\
  forall s1 Z s2, In (s1, Z, s2) l -> sub (snd s1) (wanted s l) = true.

(* Statement 1.  Section 4, (21)-(26), pp. 15-16, and (14), p. 13.
   (a) every printed rule, with its semantics, is a candidate that obeys
       Consistency and Inheritance;
   (b) up to one inherited argument there are no others: the principles and the
       slash types give back exactly the six rules (5), (13), (26);
   (c) the disallowed rules (24), (25a), (25b) have no instance, whatever the
       categories, even with slash types ignored;
   (d) >B has exactly the four mixtures of slash types of (14);
   (e) Adjacency (21): no constituent has an empty string.  That the two inputs
       are adjacent is built into [ccg_bin], which concatenates them. *)
Definition principles_statement : Prop :=
  (forall E a b c (r : bin printed a b c),
     exists left s l, candidate E left s l a b c (bin_sem E r)
       /\ consistent left s /\ inherits l /\ licensed s l /\ length l <= 2)
  /\ (forall E left s l a b c h, candidate E left s l a b c h ->
        consistent left s -> inherits l -> licensed s l -> length l <= 1 ->
        exists r : bin printed a b c, h = bin_sem E r)
  /\ (forall g X Y Z,
        (bin g (Bw Star X Y) Y X -> False)
        /\ (bin g (Fw Dia X Y) (Fw Dia Y Z) (Bw Dia X Z) -> False)
        /\ (bin g (Fw Dia X Y) (Fw Dia Y Z) (Fw Cross X Z) -> False))
  /\ (forall i j X Y Z c,
        inhabited (bin printed (Fw i X Y) (Fw j Y Z) c) <->
        (i = Dia \/ i = Dot) /\ (j = Dia \/ j = Dot) /\ c = Fw j X Z)
  /\ (forall g x E G c m, ccg g x E G c m -> G <> []).

(* ---------- Combinators, (18) and fn. 15, p. 14 --------------------------- *)

(* Typed terms built from B and S only. *)
Inductive cl : Type -> Type :=
| cB : forall P Q R : Type, cl ((Q -> R) -> (P -> Q) -> P -> R)
| cS : forall P Q R : Type, cl ((P -> Q -> R) -> (P -> Q) -> P -> R)
| cApp : forall P Q : Type, cl (P -> Q) -> cl P -> cl Q.
Fixpoint ev {P} (t : cl P) : P :=
  match t in cl P return P with
  | cB _ _ _ => fun f g x => f (g x)
  | cS _ _ _ => fun f g x => f x (g x)
  | cApp _ _ t u => (ev t) (ev u)
  end.
Fixpoint size {P} (t : cl P) : nat :=
  match t with cApp _ _ t u => size t + size u | _ => 1 end.

(* Statement 2.  (18): "Binary rules in CCG are those whose semantics
   corresponds to the application to the principal functor X|Y of a combinatory
   term of bounded size made up of the unary combinators B and S, plus
   application of the result to the subordinate functor".
   (a) composition to any depth n >= 1 is a term in B alone of size 2n-1: B,
       BBB, "and so on" (fn. 15);
   (b) so every printed binary rule either applies the principal functor or is
       such a term of size at most 3;
   (c) the forward substitution meaning is S (ours: no such rule is printed). *)
Fixpoint only_B {P} (t : cl P) : Prop :=
  match t with cB _ _ _ => True | cS _ _ _ => False
             | cApp _ _ t u => only_B t /\ only_B u end.
(* A rule meaning, principal functor first: plain application, or a term in B
   applied to the principal and then to the subordinate functor. *)
Inductive by_comb : forall P Q R : Type, (P -> Q -> R) -> Prop :=
| by_app : forall Q R : Type, by_comb (Q -> R) Q R (fun f a => f a)
| by_term : forall (P Q R : Type) (t : cl (P -> Q -> R)),
    only_B t -> size t <= 3 -> by_comb P Q R (ev t).
Definition functor_left {g a b c} (r : bin g a b c) : bool :=
  match r with BA _ _ _ _ _ | BB _ _ _ _ _ _ _ _ | BBx _ _ _ _ _ _ _ _ => false
             | _ => true end.
Definition combinators_statement : Prop :=
  (forall E X Y (l : list arg), l <> [] ->
     exists t : cl ((csem E Y -> csem E X) -> csem E (ext_in Y l) -> csem E (ext_out X l)),
       only_B t /\ size t = 2 * length l - 1 /\ lift l = ev t)
  /\ (forall E a b c (r : bin printed a b c),
        if functor_left r
        then by_comb (csem E a) (csem E b) (csem E c) (bin_sem E r)
        else by_comb (csem E b) (csem E a) (csem E c) (fun f g => bin_sem E r g f))
  /\ (forall E i j k X Y Z,
        exists t : cl (csem E (Fw k (Fw i X Y) Z) -> csem E (Fw j Y Z) -> csem E (Fw j X Z)),
          size t = 1 /\ ev t = fun f g z => f z (g z)).

(* ---------- Bridge to the Atlas Lambek calculus --------------------------- *)

Definition scat {E} (s : sign E) : cat := projT1 s.
Definition erased {E} (G : list (sign E)) : list (formula atom) :=
  map (fun s => erase (scat s)) G.
Fixpoint env_of {E} (G : list (sign E)) : env (interp E) (erased G) :=
  match G with
  | [] => tt
  | s :: G => (projT2 s, env_of G)
  end.

(* Statement 3 (ours; p. 16 says only that the crossed rules are not theorems).
   What is preserved: a derivation without crossed rules is an Atlas Lambek
   derivation of the erased sequent, and the Atlas [denote] gives it the
   interpretation the CCG derivation has.  This holds whether or not the slash
   types are respected.  Statement 5 meets the hypothesis; statement 6 is the
   separating example. *)
Definition lambek_bridge_statement : Prop :=
  forall g E (G : list (sign E)) c m, ccg g false E G c m ->
  exists d : Deriv true (erased G) (erase c), denote (interp E) d (env_of G) = m.

(* Statement 4.  "Such rules are not theorems of type calculi such as that of
   Lambek (1958)", p. 16.
   (a) no instance of (26a), (26b) or >B2x with primitive X, Y, Z, W is
       derivable;
   (b) that needs the restriction: (26a) has a derivable instance with
       Z = NP/NP, so the claim is about the schema, not each instance;
   (c) forward and backward crossed substitution (ours: the paper prints no
       substitution rule) are not derivable when some primitive category has a
       non-zero Atlas count in Z;
   (d) that hypothesis cannot be dropped for the backward crossed rule. *)
Definition atom_eq_dec : forall a b : atom, {a = b} + {a <> b} :=
  ltac:(decide equality).
Definition Lder (G : list cat) (c : cat) : Prop := derivable (map erase G) (erase c).
Definition not_lambek_statement : Prop :=
  (forall x y z w : atom,
      ~ Lder [x // y; y \\ z] (x \\ z)
      /\ ~ Lder [y // z; x \\ y] (x // z)
      /\ ~ Lder [x // y; (y \\ w) // z] ((x \\ w) // z))
  /\ Lder [aNP // aNP; aNP \\ (aNP // aNP)] (aNP \\ (aNP // aNP))
  /\ (forall X Y Z p, count atom_eq_dec p (erase Z) <> 0%Z ->
        ~ Lder [(X // Y) // Z; Y // Z] (X // Z)
        /\ ~ Lder [Y // Z; (X \\ Y) // Z] (X // Z))
  /\ Lder [aNP // (aNP \\ aNP); (aNP \\ aNP) // (aNP \\ aNP)] (aNP // (aNP \\ aNP)).

(* ---------- English, sections 3.2-3.4, 5.3 and 6.1 ------------------------ *)

(* The subject slash type i is a parameter; (4), p. 8, has i = Dot.  See
   statement 8 for the reason. *)
Definition IV (i : mode) : cat := Bw i aS aNP.
Definition TV (i : mode) : cat := IV i // aNP.

Section Words.
Variable E : Type.
Variable conj' : Prop -> Prop -> Prop.
Definition np (e : E) : sign E := @sg E aNP e.
(* (7), p. 11: \x\y. prove' x y *)
Definition tv (i : mode) (v : E -> E -> Prop) : sign E := @sg E (TV i) v.
(* (11), p. 12: and := (X\X)/X with star slashes.  The meaning is "omitted
   here" (fn. 12); we take the pointwise one that (15) shows for X = TV. *)
Definition andc (X : cat) (m : csem E X -> csem E X -> csem E X) : sign E :=
  @sg E (Fw Star (Bw Star X X) X) m.
Definition and_snp : sign E :=
  andc (aS // aNP) (fun (r l : E -> Prop) x => conj' (r x) (l x)).
Definition and_tv (i : mode) : sign E :=
  andc (TV i) (fun (r l : E -> E -> Prop) x y => conj' (r x y) (l x y)).
(* p. 26: think := VP/S with a diamond slash; VP is S\NP here. *)
Definition thinkc (i : mode) (t : Prop -> E -> Prop) : sign E := @sg E (Fw Dia (IV i) aS) t.
(* (64), p. 26, with the star slashes of (65b), p. 27. *)
Definition that_ : sign E :=
  @sg E (Fw Star (Bw Star aN aN) (aS // aNP))
    (fun (p n : E -> Prop) x => n x /\ p x).
Definition noun (n : E -> Prop) : sign E := @sg E aN n.
End Words.

(* Statement 5.  The strings come out with the printed category and logical
   form, for a dot or a diamond subject slash and without crossed rules:
   (15) p. 13, right node raising (20) p. 14 and (65a) p. 27, and the relative
   clause (65b) p. 27.  The logical forms for (20) and (65) are ours, composed
   from the printed ones.  (31), p. 19, Heavy NP Shift, needs a crossed rule:
   the erased string is not derivable in the Lambek calculus. *)
Definition english_statement : Prop :=
  forall (E : Type) (conj' : Prop -> Prop -> Prop) (i : mode), sub i Dia = true ->
  forall (marcel me you compl friends : E) (prove conjecture disprove : E -> E -> Prop)
         (might : (E -> Prop) -> E -> Prop) (think : Prop -> E -> Prop)
         (result : E -> Prop) (introduce : E -> E -> E -> Prop),
  ccg printed false E
    [np E marcel; tv E i conjecture; and_tv E conj' i;
     @sg E (IV i // aVP) might; @sg E (aVP // aNP) prove; np E compl]
    aS (conj' (might (prove compl) marcel) (conjecture compl marcel))
  /\ ccg printed false E
    [np E marcel; tv E i prove; and_snp E conj'; np E me; tv E i disprove; np E compl]
    aS (conj' (disprove compl me) (prove compl marcel))
  /\ ccg printed false E
    [np E me; tv E i conjecture; and_snp E conj'; np E you; thinkc E i think;
     np E marcel; tv E i prove; np E compl]
    aS (conj' (think (prove compl marcel) you) (conjecture compl me))
  /\ ccg printed false E
    [noun E result; that_ E; np E me; tv E i conjecture; and_snp E conj';
     np E you; thinkc E i think; np E marcel; tv E i prove]
    aN (fun x => result x /\ conj' (think (prove x marcel) you) (conjecture x me))
  /\ (let hnps := [@sg E (Fw i aS (IV i)) (fun p : E -> Prop => p me);
        @sg E ((IV i // aPP) // aNP) (fun x y z => introduce y x z);
        @sg E (aS \\ (aS // aPP)) (fun q : E -> Prop => q marcel);
        @sg E (aS \\ (aS // aNP)) (fun r : E -> Prop => r friends)] in
      ccg printed true E hnps aS (introduce marcel friends me)
      /\ ~ derivable (erased hnps) (erase aS)).

(* ---------- Crossing dependencies, section 6.3, pp. 29-30 ----------------- *)

Section Swiss.
Variable E : Type.
Definition nom (e : E) : sign E := @sg E aNom e.
Definition dat (e : E) : sign E := @sg E aDat e.
Definition acc (e : E) : sign E := @sg E aAcc e.
(* (71), (73): the tensed verb takes a VP, a dative or accusative NP and a
   nominative subject. *)
Definition vfin (c : atom) (v : (E -> Prop) -> csem E (At c) -> E -> Prop) : sign E :=
  @sg E (((aSub \\ aNom) \\ c) // aVP) v.
Definition vinf (v : (E -> Prop) -> E -> E -> Prop) : sign E :=
  @sg E ((aVP \\ aDat) // aVP) v.
Definition vlast (p : E -> E -> Prop) : sign E := @sg E (aVP \\ aAcc) p.
End Swiss.

Fixpoint nest {E} (l : list (((E -> Prop) -> E -> E -> Prop) * E)) (q : E -> Prop) :
  E -> Prop :=
  match l with [] => q | (v, d) :: l => v (nest l q) d end.

(* Statement 6.  (71) and (73), p. 30, and "the construction is completely
   productive", for any number of embedded verbs.  The printed derivations give
   categories only, so the logical forms are ours: the k-th noun phrase goes to
   the k-th verb.  Neither (71) nor (73) is derivable in the Atlas Lambek
   calculus, so with statement 3 no derivation can avoid a crossed rule. *)
Definition crossing_statement : Prop :=
  (forall E (mer hans huus : E) help paint,
     let G := [nom E mer; dat E hans; acc E huus; vfin E aDat help; vlast E paint] in
     ccg printed true E G aSub (help (paint huus) hans mer)
     /\ ~ derivable (erased G) (erase aSub)
     /\ forall g m, ~ ccg g false E G aSub m)
  /\ (forall E (mer chind hans huus : E) lett help paint,
     let G := [nom E mer; acc E chind; dat E hans; acc E huus;
               vfin E aAcc lett; vinf E help; vlast E paint] in
     ccg printed true E G aSub (lett (help (paint huus) hans) chind mer)
     /\ ~ derivable (erased G) (erase aSub)
     /\ forall g m, ~ ccg g false E G aSub m)
  /\ (forall E (s d a : E) v0 (l : list (((E -> Prop) -> E -> E -> Prop) * E)) p,
     ccg printed true E
       ([nom E s; dat E d] ++ map (fun q => dat E (snd q)) l ++ [acc E a]
          ++ [vfin E aDat v0] ++ map (fun q => vinf E (fst q)) l ++ [vlast E p])
       aSub (v0 (nest l (p a)) d s)).

(* ---------- Slash types and overgeneration -------------------------------- *)

(* Statement 7.  The paper's own blocked examples, with the slash type m of the
   relevant functor as a parameter.
   (a) (35)-(36), p. 19, "*I gave a book my very heavy friend", with the raised
       categories of (31).  The last noun phrase is raised over S/NP with the
       verb's slash type m, as the subscript i of (19) asks.  The printed rules derive a sentence only if m is the
       dot type, so the diamond of (35) blocks it; with slash types ignored
       it is derived for every m, with the shifted reading.
   (b) (87c)-(88), p. 35, "*Siyah geldi kedi": derived only if m allows crossed
       composition.  With slash types ignored it is always derived.
   (c) (65c), p. 27, "*The man who you think that proved completeness": the
       slash type of "that" decides whether the crossed constituent S\NP
       exists, but the relative clause itself is underivable for every m and
       even with slash types ignored, since "who" asks for S/NP. *)
Definition gave_str (E : Type) (m n : mode) (give : E -> E -> E -> Prop) (me book friend : E) :
  list (sign E) :=
  [@sg E (aS // IV Dot) (fun p : E -> Prop => p me);
   @sg E (Fw m (TV Dot) aNP) (fun x y z => give y x z);
   @sg E (aS \\ (aS // aNP)) (fun q : E -> Prop => q book);
   @sg E (Bw n aS (Fw n aS aNP)) (fun r : E -> Prop => r friend)].
Definition siyah_str (E : Type) (m : mode) (black : E -> E) (came : E -> Prop) (cat' : E) :
  list (sign E) :=
  [@sg E (Fw m aNom aNom) black; @sg E (aS \\ aNom) came; @sg E aNom cat'].
Definition think_that (E : Type) (m : mode) (t : Prop -> Prop) (vp : E -> Prop) :
  list (sign E) := [@sg E (Fw m aS aS) t; @sg E (aS \\ aNP) vp].
Definition modal_control_statement : Prop :=
  (forall E give me book friend m,
     ((exists p, ccg printed true E (gave_str E m m give me book friend) aS p) <-> m = Dot)
     /\ ccg unrestricted true E (gave_str E m m give me book friend) aS (give book friend me))
  /\ (forall E black came cat' m,
     ((exists p, ccg printed true E (siyah_str E m black came cat') aS p) <-> sub m Cross = true)
     /\ ccg unrestricted true E (siyah_str E m black came cat') aS (came (black cat')))
  /\ (forall E t vp m,
     ((exists p, ccg printed true E (think_that E m t vp) (aS \\ aNP) p) <-> sub m Cross = true)
     /\ forall g p, ~ ccg g true E (that_ E :: think_that E m t vp) (Bw Star aN aN) p).

(* RETIRED, FALSE.  First version of statement 7, kept for the record and
   refuted in CcgProofs.v.  It raised the last noun phrase over S/NP with the
   dot type whatever m is.  Then the unrestricted half of (a) fails for m other
   than dot: ignoring slash types on the rules does not identify the categories
   S/NP with different slash types. *)
Definition modal_control_v1_statement : Prop :=
  (forall E give me book friend m,
     ((exists p, ccg printed true E (gave_str E m Dot give me book friend) aS p) <-> m = Dot)
     /\ ccg unrestricted true E (gave_str E m Dot give me book friend) aS (give book friend me))
  /\ (forall E black came cat' m,
     ((exists p, ccg printed true E (siyah_str E m black came cat') aS p) <-> sub m Cross = true)
     /\ ccg unrestricted true E (siyah_str E m black came cat') aS (came (black cat')))
  /\ (forall E t vp m,
     ((exists p, ccg printed true E (think_that E m t vp) (aS \\ aNP) p) <-> sub m Cross = true)
     /\ forall g p, ~ ccg g true E (that_ E :: think_that E m t vp) (Bw Star aN aN) p).

(* Statement 8 (ours, on (4) p. 8, (19) p. 14, (26a) p. 16, (109) p. 43).
   The paper says typed slashes let English be captured "without generating
   undesired scrambled word orders" (p. 26).  With the dot slashes that (4)
   assigns to "proved" (p. 9), the printed rules derive "proved Marcel
   completeness" as a sentence with the reading of "Marcel proved
   completeness", from plain NPs and from the raised categories of (109).
   They do so exactly when the subject slash allows crossed composition; the
   string is not derivable in the Lambek calculus.  A diamond subject slash
   blocks it and, by statement 5, keeps the derivations given there. *)
Definition scrambled_order_statement : Prop :=
  forall E (prove : E -> E -> Prop) (marcel compl : E),
  ccg printed true E [tv E Dot prove; np E marcel; np E compl] aS (prove compl marcel)
  /\ ccg printed true E
      [tv E Dot prove; @sg E (aS // IV Dot) (fun f : E -> Prop => f marcel);
       @sg E (IV Dot \\ TV Dot) (fun (p : E -> E -> Prop) => p compl)]
      aS (prove compl marcel)
  /\ (forall i, (exists p, ccg printed true E [tv E i prove; np E marcel; np E compl] aS p)
                <-> sub i Cross = true)
  /\ ~ derivable (erased [tv E Dot prove; np E marcel; np E compl]) (erase aS).
