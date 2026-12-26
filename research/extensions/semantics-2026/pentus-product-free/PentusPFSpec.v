(* PentusPFSpec.v -- statements only.  Proofs are in PentusPFProofs.v.

   Source: M. Pentus (1997), "Product-Free Lambek Calculus and Context-Free
   Grammars", Journal of Symbolic Logic 62:648-660.  The copy read is the
   author's typescript of 15 pages (dated December 29, 1993; December 12,
   1995); "p. n" below is page n of that copy, not a page of the journal.
   Items are cited by the paper's own names (Lemma 2.1, 2.2, 3-10, 9.1,
   Theorem 1-2, Example 1, Definition, Remark).

   Atlas cores used as they are (pinned at bbd0721):
     atlas/type_logical/Lambek.v           formula, Deriv, derivable, conn,
                                           Fragment
     atlas/type_logical/Lambek_Count.v     count, count_ctx
     atlas/type_logical/Lambek_Decision.v  derivable_b, DecisionExamples

   The calculus.  The paper's calculus L (p. 2) has the product; its
   results are about the product-free types Tp(\,/).  The Atlas calculus
   of Lambek.v is product-free.  Both forbid empty antecedents.  The
   paper's axioms are on primitive types, the Atlas axioms on all types;
   cut is a rule of L and a flag of the Atlas.  Every statement below is
   about the Atlas relation [derivable]; statement 1(a) relates it to the
   product-free rules of p. 2.  That a product-free sequent derivable in L
   with product is derivable without product is not proved here.

   The free group on words and its lemmas come from the Atlas
   study of Pentus (1993).  Everything marked "ours" is not in the paper. *)

From Coq Require Import List Arith ZArith Lia Bool.
Import ListNotations.
Require Import Lambek.
Require Import Lambek_Count.
Require Import Lambek_Decision.
From Pentus Require Import PentusSpec PentusProofs.

(* ------------------------------------------------------------------ *)
(* Part A.  Types, lengths, counters (sections 1.1 and 3.1).           *)
(* ------------------------------------------------------------------ *)

(* Section 1.1, p. 2, restricted to Tp(\,/): axioms p -> p on primitive
   types, the four rules for \ and /, and (CUT).  The two right rules carry
   the paper's side condition "where Pi is not empty".  Sequences are
   lists; a hole "G A D" is G ++ A :: D.  The Atlas type [formula Atom] is
   the paper's Tp(\,/): [bs A B] is A\B and [sl B A] is B/A. *)
Inductive PF {Atom : Type} : list (formula Atom) -> formula Atom -> Prop :=
| pf_ax  : forall p, PF [at_ p] (at_ p)
| pf_bsR : forall P A B, PF (A :: P) B -> P <> [] -> PF P (bs A B)
| pf_slR : forall P A B, PF (P ++ [A]) B -> P <> [] -> PF P (sl B A)
| pf_bsL : forall G P D A B C,
    PF P A -> PF (G ++ B :: D) C -> PF (G ++ P ++ bs A B :: D) C
| pf_slL : forall G P D A B C,
    PF P A -> PF (G ++ B :: D) C -> PF (G ++ sl B A :: P ++ D) C
| pf_cut : forall G P D A B,
    PF P B -> PF (G ++ B :: D) A -> PF (G ++ P ++ D) A.

(* Definition, p. 2: the length ||A|| of a type is the total number of
   primitive type occurrences in it; "the length of a sequence of types is
   defined in the natural way". *)
Fixpoint len {Atom : Type} (A : formula Atom) : nat :=
  match A with
  | at_ _ => 1
  | bs A B => len A + len B
  | sl B A => len B + len A
  end.
Definition lenc {Atom : Type} (G : list (formula Atom)) : nat :=
  fold_right (fun A n => len A + n) 0 G.

(* Definition, p. 2: Var(A), the primitive types occurring in A (a list,
   with repetitions). *)
Fixpoint var {Atom : Type} (A : formula Atom) : list Atom :=
  match A with
  | at_ p => [p]
  | bs A B => var A ++ var B
  | sl B A => var B ++ var A
  end.

(* p. 3: Tp(m,q) = {A in Tp(\,/) | Var(A) included in {p1..pq} and
   ||A|| <= m}.  The set {p1..pq} is a predicate Q on primitive types;
   the paper's case is Q = "is in a given finite list". *)
Definition TpP {Atom : Type} (m : nat) (Q : Atom -> Prop) (A : formula Atom) : Prop :=
  len A <= m /\ forall p, In p (var A) -> Q p.

(* p. 3: Ls(m,q) = {Pi in Tp(m,q)+ | ||Pi|| <= 2m}. *)
Definition LsP {Atom : Type} (m : nat) (Q : Atom -> Prop) (G : list (formula Atom)) : Prop :=
  G <> [] /\ Forall (TpP m Q) G /\ lenc G <= 2 * m.

(* Section 5, p. 5 (the paper extends phi to complex types): renaming of
   primitive types. *)
Fixpoint fmap {X Y : Type} (h : X -> Y) (A : formula X) : formula Y :=
  match A with
  | at_ p => at_ (h p)
  | bs A B => bs (fmap h A) (fmap h B)
  | sl B A => sl (fmap h B) (fmap h A)
  end.

Section Counters.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).

(* Definition, p. 5: sigma_i counts the occurrences of the primitive type
   p_i in a type, and in a finite sequence of types. *)
Fixpoint sig (p : Atom) (A : formula Atom) : nat :=
  match A with
  | at_ q => if dec p q then 1 else 0
  | bs A B => sig p A + sig p B
  | sl B A => sig p B + sig p A
  end.
Definition sigc (p : Atom) (G : list (formula Atom)) : nat :=
  fold_right (fun A n => sig p A + n) 0 G.

(* Definition, p. 5: "A sequent Pi -> A is thin iff sigma_i(Pi A) <= 2 for
   any i (i.e., no primitive type occurs in the sequent more than twice)". *)
Definition thin (G : list (formula Atom)) (A : formula Atom) : Prop :=
  forall p, sigc p G + sig p A <= 2.

(* Lemma 7, p. 8, clauses (i)-(iv): [parts] is the list of pairs
   (Theta_j, E_j); E_1 ... E_r is "an interpolant for Theta in
   Phi Theta Psi -> C".  That every Theta_j is non-empty follows from (ii),
   see statement 2(b). *)
Definition is_interp (Phi Theta Psi : list (formula Atom)) (C : formula Atom)
    (parts : list (list (formula Atom) * formula Atom)) : Prop :=
  (* (i)   *) concat (map fst parts) = Theta /\
  (* (ii)  *) Forall (fun pe => derivable (fst pe) (snd pe)) parts /\
  (* (iii) *) derivable (Phi ++ map snd parts ++ Psi) C /\
  (* (iv)  *) forall p, sigc p (map snd parts) <=
                        Nat.min (sigc p Theta) (sigc p (Phi ++ Psi) + sig p C).

End Counters.

(* Definition, pp. 6-7: the free group interpretation of types and of
   finite sequences of types, as a word (not yet reduced); [winv], [norm]
   and [glen] are in PentusSpec.v. *)
Fixpoint fg {Atom : Type} (A : formula Atom) : word Atom :=
  match A with
  | at_ p => [(p, true)]
  | bs A B => winv (fg A) ++ fg B
  | sl B A => fg B ++ winv (fg A)
  end.
Definition fgc {Atom : Type} (G : list (formula Atom)) : word Atom := concat (map fg G).

(* ------------------------------------------------------------------ *)
(* Part B.  The calculus Lcut(m,q) (section 2, p. 3).                  *)
(* ------------------------------------------------------------------ *)

(* Definition, p. 3: "A sequent G -> A is an axiom of Lcut(m,q) iff A in
   Tp(m,q), G in Ls(m,q), and the sequent G -> A is derivable in the Lambek
   calculus." *)
Definition lcut_axiom {Atom : Type} (m : nat) (Q : Atom -> Prop)
    (G : list (formula Atom)) (A : formula Atom) : Prop :=
  TpP m Q A /\ LsP m Q G /\ derivable G A.

(* p. 3: "The only rule of Lcut(m,q) is (CUT)." *)
Inductive Lcut {Atom : Type} (m : nat) (Q : Atom -> Prop) :
    list (formula Atom) -> formula Atom -> Prop :=
| lc_ax : forall G A, lcut_axiom m Q G A -> Lcut m Q G A
| lc_cut : forall G P D A B,
    Lcut m Q P B -> Lcut m Q (G ++ B :: D) A -> Lcut m Q (G ++ P ++ D) A.

(* Lemma 2.1, p. 4: derivations "using only cuts whose left premise is an
   axiom". *)
Inductive LcutM {Atom : Type} (m : nat) (Q : Atom -> Prop) :
    list (formula Atom) -> formula Atom -> Prop :=
| lm_ax : forall G A, lcut_axiom m Q G A -> LcutM m Q G A
| lm_cut : forall G P D A B,
    lcut_axiom m Q P B -> LcutM m Q (G ++ B :: D) A -> LcutM m Q (G ++ P ++ D) A.

(* ------------------------------------------------------------------ *)
(* Part C.  Grammars (section 1.2, p. 3; proof of Theorem 2, p. 4).    *)
(* ------------------------------------------------------------------ *)

(* Definition, p. 3: a Lambek grammar is an alphabet T, a type D and a
   function f from T to finite sets (here lists) of product-free types;
   its language is the set of t1 ... tn for which some B1 ... Bn -> D with
   Bi in f(ti) is derivable.  Derivability is the Atlas relation. *)
Definition atlas_lang {T Atom : Type} (g : T -> list (formula Atom))
    (s : formula Atom) (ts : list T) : Prop :=
  exists Bs, Forall2 (fun t B => In B (g t)) ts Bs /\ derivable Bs s.

(* Definition, p. 3: context-free rewrite rules X => e with X a
   non-terminal and e a word over terminals ([inl t]) and non-terminals
   ([inr X]).  [R X e] says that X => e is a rule; [rewrites R e e'] says
   that e' arises from e "through some finite sequence of rewritings". *)
Inductive rewrites {T W : Type} (R : W -> list (T + W) -> Prop) :
    list (T + W) -> list (T + W) -> Prop :=
| rw_refl : forall e, rewrites R e e
| rw_step : forall e1 X e2 e e',
    R X e -> rewrites R (e1 ++ e ++ e2) e' -> rewrites R (e1 ++ inr X :: e2) e'.

(* p. 3: the language generated by the context-free grammar with start
   symbol D is G-bar intersected with T+ (non-empty words of terminals). *)
Definition cfl {T W : Type} (R : W -> list (T + W) -> Prop) (D : W) (ts : list T) : Prop :=
  ts <> [] /\ rewrites R [inr D] (map inl ts).

(* Proof of Theorem 2, p. 4: W = Tp(m,q), S = D,
     R = {B => t | t in T and B in f(t)}
         + {A => G | A in Tp(m,q), G in Ls(m,q), and L |- G -> A}.
   The non-terminals are Atlas formulas. *)
Definition lex_rule {T Atom : Type} (g : T -> list (formula Atom))
    (B : formula Atom) (e : list (T + formula Atom)) : Prop :=
  exists t, In B (g t) /\ e = [inl t].
Definition seq_rule {T Atom : Type} (m : nat) (Q : Atom -> Prop)
    (A : formula Atom) (e : list (T + formula Atom)) : Prop :=
  exists G, lcut_axiom m Q G A /\ e = map inr G.
Definition pf_rule {T Atom : Type} (g : T -> list (formula Atom)) (m : nat)
    (Q : Atom -> Prop) (X : formula Atom) (e : list (T + formula Atom)) : Prop :=
  lex_rule g X e \/ seq_rule m Q X e.

(* Ours: the rule set as a list, computed with the Atlas decision
   procedure [derivable_b] of Lambek_Decision.v.  [tp_list m qs] lists
   Tp(m,q) for the primitive types in [qs]; [ls_list m qs] lists Ls(m,q)
   (and the empty sequence, which [derivable_b] rejects). *)
Fixpoint types_upto {Atom : Type} (qs : list Atom) (n : nat) : list (formula Atom) :=
  match n with
  | 0 => []
  | S n' =>
      map at_ qs ++
      flat_map (fun A => flat_map (fun B => [bs A B; sl A B]) (types_upto qs n'))
               (types_upto qs n')
  end.
Definition tp_list {Atom : Type} (m : nat) (qs : list Atom) : list (formula Atom) :=
  filter (fun A => len A <=? m) (types_upto qs m).
Fixpoint seqs_upto {X : Type} (W : list X) (n : nat) : list (list X) :=
  match n with
  | 0 => [[]]
  | S n' => [] :: flat_map (fun x => map (cons x) (seqs_upto W n')) W
  end.
Definition ls_list {Atom : Type} (m : nat) (qs : list Atom) : list (list (formula Atom)) :=
  filter (fun G => lenc G <=? 2 * m) (seqs_upto (tp_list m qs) (2 * m)).
Definition rule_list {T Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b})
    (g : T -> list (formula Atom)) (m : nat) (alphabet : list T) (qs : list Atom)
    : list (formula Atom * list (T + formula Atom)) :=
  flat_map (fun t => map (fun B => (B, [inl t])) (g t)) alphabet ++
  flat_map (fun A => map (fun G => (A, map inr G))
                         (filter (fun G => derivable_b dec G A) (ls_list m qs)))
           (tp_list m qs).

(* ------------------------------------------------------------------ *)
(* Part D.  Examples.                                                  *)
(* ------------------------------------------------------------------ *)

(* Example 1, p. 8: [p1 (p1\p2) p3] (p3\(p2\p4)) -> p4, with the natural
   numbers 1..4 as p1..p4. *)
Definition ex1_theta : list (formula nat) := [at_ 1; bs (at_ 1) (at_ 2); at_ 3].
Definition ex1_psi : list (formula nat) := [bs (at_ 3) (bs (at_ 2) (at_ 4))].
Definition ex1_c : formula nat := at_ 4.

(* Ours: a thin sequent of types of length at most 2 whose antecedent has
   length 9. *)
Definition chain5 : list (formula nat) :=
  [at_ 1; bs (at_ 1) (at_ 2); bs (at_ 2) (at_ 3); bs (at_ 3) (at_ 4); bs (at_ 4) (at_ 5)].

(* The Atlas fragment (Lambek.v, Part 6): np, n, s. *)
Notation NPf := (at_ Fragment.NP).
Notation Nf := (at_ Fragment.N).
Notation Sf := (at_ Fragment.S).
Notation pdec := DecisionExamples.prim_eq_dec.

(* Ours: a lexicon on the Atlas fragment (types as in Lambek.v, Part 6),
   and its restriction to two words. *)
Inductive wd : Type := John | walks | every | man.
Definition lex (w : wd) : list (formula Fragment.prim) :=
  match w with
  | John => [NPf]
  | walks => [bs NPf Sf]
  | every => [sl (sl Sf (bs NPf Sf)) Nf]
  | man => [Nf]
  end.
Definition lex0 (w : wd) : list (formula Fragment.prim) :=
  match w with
  | John => [NPf]
  | walks => [bs NPf Sf]
  | _ => []
  end.
Definition rules0 : list (formula Fragment.prim * list (wd + formula Fragment.prim)) :=
  rule_list pdec lex0 2 [John; walks; every; man] [Fragment.NP; Fragment.S].

(* ------------------------------------------------------------------ *)
(* Statements.                                                         *)
(* ------------------------------------------------------------------ *)

(* Statement 1.  The calculus and its invariants: section 1.1 (p. 2),
   Lemmas 3 and 4 (p. 5), the Remark and Lemma 6 (p. 7).
   (a) Ours, bridge to the Atlas: the Atlas relation [derivable] of
       Lambek.v derives exactly the sequents of the product-free rules of
       p. 2 (atomic axioms, cut as a rule).
   (b) Lemma 3: "If a sequent Pi -> A is derivable in the Lambek calculus,
       then for any i, sigma_i(Pi A) is an even number."
   (c) Lemma 4: "For any type A, ||A|| = sum over i of sigma_i A", over
       any duplicate-free list of primitive types containing Var(A).
   (d) Remark: "For any type A, |[[A]]| <= ||A||"; the word [fg A] has
       exactly ||A|| letters.
   (e) Lemma 6: "If a sequent G -> C is derivable in the Lambek calculus,
       then [[G]] = [[C]]."
   (f) Ours, bridge to Lambek.v and Lambek_Count.v: ||A|| is the Atlas
       connective count plus one; the Atlas count is the exponent sum of
       the interpretation (so Lemma 6 gives the Atlas count invariant);
       sigma and the count differ by an even number (so the count
       invariant gives Lemma 3).
   (g) Ours, separating example: for "walks John", np\s, np -> s, the
       counters are even and the Atlas counts balanced, the interpretations
       differ, and it is not derivable.
   (h) Ours, a limit: s/(n\s) -> n has equal interpretations and is not
       derivable. *)
Definition calculus_invariants_statement : Prop :=
  (forall (Atom : Type) (G : list (formula Atom)) (A : formula Atom),
      derivable G A <-> PF G A) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (G : list (formula Atom)) (A : formula Atom) (p : Atom),
      derivable G A -> Nat.Even (sigc dec p G + sig dec p A)) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (A : formula Atom) (atoms : list Atom),
      NoDup atoms -> incl (var A) atoms ->
      len A = list_sum (map (fun p => sig dec p A) atoms)) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (A : formula Atom),
      length (fg A) = len A /\ glen dec (fg A) <= len A) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (G : list (formula Atom)) (C : formula Atom),
      derivable G C -> norm dec (fgc G) = norm dec (fg C)) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (p : Atom) (G : list (formula Atom)) (A : formula Atom),
      len A = S (conn A) /\
      count dec p A = expsum dec p (norm dec (fg A)) /\
      count_ctx dec p G = expsum dec p (norm dec (fgc G)) /\
      exists k : Z, Z.of_nat (sig dec p A) = (count dec p A + 2 * k)%Z) /\
  ((forall p, Nat.Even (sigc pdec p [bs NPf Sf; NPf] + sig pdec p Sf)) /\
   (forall p, count_ctx pdec p [bs NPf Sf; NPf] = count pdec p Sf) /\
   norm pdec (fgc [bs NPf Sf; NPf]) <> norm pdec (fg Sf) /\
   ~ derivable [bs NPf Sf; NPf] Sf) /\
  (norm pdec (fgc [sl Sf (bs Nf Sf)]) = norm pdec (fg Nf) /\
   ~ derivable [sl Sf (bs Nf Sf)] Nf).

(* Statement 2.  Interpolation: Lemma 7 and Example 1, p. 8 (proof
   pp. 8-11).
   (a) Lemma 7: if L |- Phi Theta Psi -> C then there are r >= 0, non-empty
       Theta_1 ... Theta_r and types E_1 ... E_r with (i) Theta_1 ...
       Theta_r = Theta, (ii) L |- Theta_j -> E_j, (iii) L |- Phi E_1 ... E_r
       Psi -> C, (iv) sigma_i(E_1 ... E_r) <= min(sigma_i(Theta),
       sigma_i(Phi Psi C)).
   (b) The reading of (i): every part is non-empty, and "if Theta is empty
       then r = 0".
   (c) Example 1: the sequent is derivable; p2 p3 is an interpolant for
       p1 (p1\p2) p3 with the division Theta_1 = p1 (p1\p2), Theta_2 = p3;
       "no single product-free formula is an interpolant".
   (d) Ours: the last claim of Example 1 depends on clause (iv).  The
       single type p4/(p3\(p2\p4)) satisfies (i)-(iii). *)
Definition interpolation_statement : Prop :=
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (Phi Theta Psi : list (formula Atom)) (C : formula Atom),
      derivable (Phi ++ Theta ++ Psi) C ->
      exists parts, is_interp dec Phi Theta Psi C parts) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (Phi Theta Psi : list (formula Atom)) (C : formula Atom) parts,
      is_interp dec Phi Theta Psi C parts ->
      Forall (fun pe => fst pe <> []) parts /\ (Theta = [] -> parts = [])) /\
  (derivable ([] ++ ex1_theta ++ ex1_psi) ex1_c /\
   is_interp Nat.eq_dec [] ex1_theta ex1_psi ex1_c
     [([at_ 1; bs (at_ 1) (at_ 2)], at_ 2); ([at_ 3], at_ 3)] /\
   ~ exists E, is_interp Nat.eq_dec [] ex1_theta ex1_psi ex1_c [(ex1_theta, E)]) /\
  (let E := sl (at_ 4) (bs (at_ 3) (bs (at_ 2) (at_ 4))) in
   derivable ex1_theta E /\ derivable ([] ++ [E] ++ ex1_psi) ex1_c).

(* Statement 3.  Lemma 8, p. 11: "Let the sequent Phi Theta Psi -> C be
   thin and E_1 ... E_r be an interpolant for Theta in Phi[Theta]Psi -> C,
   corresponding to the partition Theta = Theta_1 ... Theta_r.  Then
   (i) for any i <= r, the sequent Theta_i -> E_i is thin; (ii) the sequent
   Phi E_1 ... E_r Psi -> C is thin; (iii) ||E_1 ... E_r|| = |[[Theta]]|."
   (a) Lemma 8.
   (b) Instance: the sequent of Example 1 is thin, and its interpolant
       p2 p3 has length 2.
   (c) Ours: (iii) needs thinness.  p/p, p -> p is derivable and not thin;
       p/p has an interpolant in it, and no interpolant satisfies (iii). *)
Definition thin_interpolation_statement : Prop :=
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (Phi Theta Psi : list (formula Atom)) (C : formula Atom) parts,
      thin dec (Phi ++ Theta ++ Psi) C ->
      is_interp dec Phi Theta Psi C parts ->
      Forall (fun pe => thin dec (fst pe) (snd pe)) parts /\
      thin dec (Phi ++ map snd parts ++ Psi) C /\
      lenc (map snd parts) = glen dec (fgc Theta)) /\
  (thin Nat.eq_dec ([] ++ ex1_theta ++ ex1_psi) ex1_c /\
   glen Nat.eq_dec (fgc ex1_theta) = 2) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b}) (p : Atom),
      let Theta := [sl (at_ p) (at_ p)] in
      derivable ([] ++ Theta ++ [at_ p]) (at_ p) /\
      ~ thin dec ([] ++ Theta ++ [at_ p]) (at_ p) /\
      is_interp dec [] Theta [at_ p] (at_ p) [(Theta, sl (at_ p) (at_ p))] /\
      forall parts, is_interp dec [] Theta [at_ p] (at_ p) parts ->
                    lenc (map snd parts) <> glen dec (fgc Theta)).

(* Statement 4.  A property of the free group: section 6.1, p. 12.
   (a) Ours (imported from the study of the 1993 paper): [norm]
       computes the reduced word, so [glen] is the paper's |u|.
   (b) Lemma 9.1: "If u, v, w in FG, |u| < |uv|, and |uv| >= |uvw|, then
       |vw| <= max(|v|,|w|)."
   (c) Lemma 9: "If u1, ..., un in FG, n > 1, and u1 ... un = epsilon,
       then there is a number k < n such that
       |uk uk+1| <= max(|uk|,|uk+1|)."
   (d) Ours: the first hypothesis of Lemma 9.1 is needed
       (u = c^-1 b^-1, v = b, w = c). *)
Definition free_group_statement : Prop :=
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b}),
      (forall u v : word Atom, fgeq u v <-> norm dec u = norm dec v) /\
      (forall w : word Atom, reduced (norm dec w)) /\
      (forall w : word Atom, reduced w -> norm dec w = w)) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (u v w : word Atom),
      glen dec u < glen dec (u ++ v) ->
      glen dec (u ++ v) >= glen dec (u ++ v ++ w) ->
      glen dec (v ++ w) <= Nat.max (glen dec v) (glen dec w)) /\
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (us : list (word Atom)),
      length us > 1 -> norm dec (concat us) = [] ->
      exists l1 u v l2, us = l1 ++ u :: v :: l2 /\
        glen dec (u ++ v) <= Nat.max (glen dec u) (glen dec v)) /\
  (let u : word nat := [(2, false); (1, false)] in
   let v : word nat := [(1, true)] in
   let w : word nat := [(2, true)] in
   glen Nat.eq_dec (u ++ v) >= glen Nat.eq_dec (u ++ v ++ w) /\
   ~ glen Nat.eq_dec (v ++ w) <= Nat.max (glen Nat.eq_dec v) (glen Nat.eq_dec w)).

(* Statement 5.  Lemma 10, p. 12 (proof pp. 12-13): "Let A1, ..., An, C in
   Tp(m,q).  If the sequent A1 ... An -> C is derivable and thin, then
   Lcut(m,q) |- A1 ... An -> C."
   (a) Lemma 10.
   (b) Ours, instance: [chain5] -> p5 meets the hypotheses for m = 2 and is
       not an axiom of Lcut(2,q), so its Lcut-derivation uses cut. *)
Definition thin_complete_statement : Prop :=
  (forall (Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (m : nat) (Q : Atom -> Prop) (G : list (formula Atom)) (C : formula Atom),
      Forall (TpP m Q) G -> TpP m Q C -> derivable G C -> thin dec G C ->
      Lcut m Q G C) /\
  (let Q := fun _ : nat => True in
   Forall (TpP 2 Q) chain5 /\ TpP 2 Q (at_ 5) /\ derivable chain5 (at_ 5) /\
   thin Nat.eq_dec chain5 (at_ 5) /\ ~ lcut_axiom 2 Q chain5 (at_ 5) /\
   Lcut 2 Q chain5 (at_ 5)).

(* Statement 6.  The reduction to cut: Lemma 5 (pp. 5-6), Theorem 1
   (p. 3, proved on p. 13), Lemma 2.1 (p. 4).
   (a) Lemma 5, first half: every derivable sequent is the image under a
       renaming phi of a thin derivable sequent.  The new primitive types
       are lists of booleans (paths in the derivation).
   (b) Lemma 5, second half: the image under phi of an Lcut-derivation is
       an Lcut-derivation.
   (c) Theorem 1: "Let A1, ..., An, B in Tp(m,q).  If L |- A1 ... An -> B
       then Lcut(m,q) |- A1 ... An -> B."  No decidability of the primitive
       types is assumed.  The converse direction is ours.
   (d) Lemma 2.1: "If Lcut(m,q) |- Theta -> D then there is a
       Lcut(m,q)-derivation of Theta -> D using only cuts whose left
       premise is an axiom."  The converse direction is ours. *)
Definition cut_reduction_statement : Prop :=
  (forall (Atom : Type) (G : list (formula Atom)) (C : formula Atom),
      derivable G C ->
      exists (G' : list (formula (list bool))) (C' : formula (list bool))
             (h : list bool -> Atom),
        map (fmap h) G' = G /\ fmap h C' = C /\ derivable G' C' /\ thin lb_dec G' C') /\
  (forall (X Y : Type) (h : X -> Y) (m : nat) (Q : Y -> Prop)
          (G : list (formula X)) (C : formula X),
      Lcut m (fun x => Q (h x)) G C -> Lcut m Q (map (fmap h) G) (fmap h C)) /\
  (forall (Atom : Type) (m : nat) (Q : Atom -> Prop)
          (G : list (formula Atom)) (B : formula Atom),
      Lcut m Q G B <-> (Forall (TpP m Q) G /\ TpP m Q B /\ derivable G B)) /\
  (forall (Atom : Type) (m : nat) (Q : Atom -> Prop)
          (G : list (formula Atom)) (A : formula Atom),
      LcutM m Q G A <-> Lcut m Q G A).

(* Statement 7.  Grammars: Lemma 2.2 (p. 5) and Theorem 2 (p. 4): "For any
   Lambek grammar there exists a context-free grammar such that the
   languages generated by these grammars coincide."
   (a) Lemma 2.2, for any rule sets R1 (rules B => t) and R2 (rules
       A => G with G a word of non-terminals): a word of terminals derived
       from St is derived from some B1 ... Bn that is obtained from St
       with R2 only, with Bi => ti in R1.
   (b) Theorem 2 with the construction of p. 4, for a lexicon of Atlas
       formulas and the Atlas relation [derivable]: if D and all lexical
       types are in Tp(m,q), the language of the Lambek grammar is the
       language of the rule set [pf_rule g m Q] with start symbol D.
   (c) The bounds on the rules: a non-lexical rule A => G has ||A|| <= m,
       every type of G of length at most m, ||G|| <= 2m, and so at most 2m
       symbols on the right.
   (d) Ours, bridge to Lambek_Decision.v: for primitive types and an
       alphabet given as lists, [rule_list], computed with the Atlas
       decision procedure, lists exactly the rules.
   (e) Theorem 2 as stated: a finite alphabet and decidable equality of
       primitive types give a finite list of rules with the same language
       (the proof's "Evidently there are positive integers m and q"). *)
Definition grammar_statement : Prop :=
  (forall (T W : Type) (R1 R2 : W -> list (T + W) -> Prop),
      (forall B e, R1 B e -> exists t, e = [inl t]) ->
      (forall A e, R2 A e -> exists G, e = map inr G) ->
      forall (St : W) (ts : list T),
        rewrites (fun X e => R1 X e \/ R2 X e) [inr St] (map inl ts) ->
        exists Bs, rewrites R2 [inr St] (map inr Bs) /\
                   Forall2 (fun t B => R1 B [inl t]) ts Bs) /\
  (forall (T Atom : Type) (g : T -> list (formula Atom)) (s : formula Atom)
          (m : nat) (Q : Atom -> Prop),
      TpP m Q s -> (forall t B, In B (g t) -> TpP m Q B) ->
      forall ts, atlas_lang g s ts <-> cfl (pf_rule g m Q) s ts) /\
  (forall (T Atom : Type) (m : nat) (Q : Atom -> Prop) (A : formula Atom)
          (e : list (T + formula Atom)),
      seq_rule m Q A e ->
      exists G, e = map inr G /\ G <> [] /\ length G <= 2 * m /\ lenc G <= 2 * m /\
                len A <= m /\ Forall (fun B => len B <= m) G) /\
  (forall (T Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (g : T -> list (formula Atom)) (m : nat) (alphabet : list T) (qs : list Atom),
      (forall t, In t alphabet) ->
      forall X e, In (X, e) (rule_list dec g m alphabet qs) <->
                  pf_rule g m (fun p => In p qs) X e) /\
  (forall (T Atom : Type) (dec : forall a b : Atom, {a = b} + {a <> b})
          (g : T -> list (formula Atom)) (s : formula Atom) (alphabet : list T),
      (forall t, In t alphabet) ->
      exists rules : list (formula Atom * list (T + formula Atom)),
        forall ts, atlas_lang g s ts <-> cfl (fun X e => In (X, e) rules) s ts).

(* Statement 8 (ours).  Instances on the Atlas fragment np, n, s.
   (a) For the lexicon [lex], m = 4 and all primitive types: "every man
       walks" is generated by the context-free rule set and "walks John"
       is not.
   (b) Sequences as interpolants: in np, n, n\(np\s) -> s the part "np, n"
       has the interpolant np n (two parts) and no single type as
       interpolant; s => np n (n\(np\s)) is a rule of the grammar of (a).
   (c) A computed grammar: for the two-word lexicon [lex0], m = 2 and the
       primitive types np, s, the list [rules0] has 36 rules, among them
       s => np (np\s); it generates "John walks" and not "walks John". *)
Definition atlas_instances_statement : Prop :=
  (let R := pf_rule lex 4 (fun _ : Fragment.prim => True) in
   cfl R Sf [every; man; walks] /\ ~ cfl R Sf [walks; John]) /\
  (let Psi := [bs Nf (bs NPf Sf)] in
   is_interp pdec [] [NPf; Nf] Psi Sf [([NPf], NPf); ([Nf], Nf)] /\
   (~ exists E, is_interp pdec [] [NPf; Nf] Psi Sf [([NPf; Nf], E)]) /\
   seq_rule (T := wd) 4 (fun _ : Fragment.prim => True) Sf
     (map inr [NPf; Nf; bs Nf (bs NPf Sf)])) /\
  (length rules0 = 36 /\
   In (Sf, [inr NPf; inr (bs NPf Sf)]) rules0 /\
   (let R := fun X e => In (X, e) rules0 in
    cfl R Sf [John; walks] /\ ~ cfl R Sf [walks; John])).
