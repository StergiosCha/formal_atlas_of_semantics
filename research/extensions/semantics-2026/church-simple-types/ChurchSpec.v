(* ChurchSpec.v -- statements only.  Proofs are in ChurchProofs.v.

   Source: A. Church (1940), "A Formulation of the Simple Theory of Types",
   The Journal of Symbolic Logic 5(2), pp. 56-68.  Page numbers are those of
   the journal; formulas are cited by the paper's numbers.  All formulas
   were read off the page images, not off a text extraction.

   Atlas cores reused (pinned at bbd0721), from deep/montague_core/:
     Models.v         FunExt, ClassicalTruth (as explicit hypotheses)
     BooleanFinite.v  finite (finite types, as an explicit hypothesis)
     Ty2Syntax.v      wty, wtm (Ty2 types and terms)
     Ty2Models.v      wmodel, weval (Ty2 models and evaluation)

   Everything marked "ours" is not in the paper. *)

From Coq Require Import List Arith.
Import ListNotations.
From MontagueProof Require Models BooleanFinite.
From MontagueProof Require Import Ty2Syntax Ty2Models.

Notation FunExt := MontagueProof.Models.FunExt.
Notation ClassicalTruth := MontagueProof.Models.ClassicalTruth.
Notation finite := MontagueProof.BooleanFinite.finite.

(* ------------------------------------------------------------------ *)
(* Part A.  Syntax: sections 1 and 2.                                  *)
(* ------------------------------------------------------------------ *)

(* Section 1, p. 56.  Tf a b is Church's (ab): functions from b to a. *)
Inductive ty : Type := Ti | To | Tf (a b : ty).

Definition ty_eq_dec : forall a b : ty, {a = b} + {a <> b}.
Proof. decide equality. Defined.

(* alpha' abbreviates ((aa)(aa)), p. 56. *)
Definition prime (a : ty) : ty := Tf (Tf a a) (Tf a a).

(* The primitive symbols, p. 57.  A variable is a letter (a number, ours)
   with a type subscript. *)
Inductive sym : Type :=
| sLam | sOpen | sClose
| sN | sA | sPi (a : ty) | sI (a : ty) | sVar (x : nat) (a : ty).

(* Well-formed formulas as finite sequences of primitive symbols, rules
   (1) to (3), p. 57. *)
Inductive wf : list sym -> ty -> Prop :=
| wf_N : wf [sN] (Tf To To)
| wf_A : wf [sA] (Tf (Tf To To) To)
| wf_Pi : forall a, wf [sPi a] (Tf To (Tf To a))
| wf_I : forall a, wf [sI a] (Tf a (Tf To a))
| wf_var : forall x a, wf [sVar x a] a
| wf_lam : forall x b s a, wf s a ->
    wf (sOpen :: sLam :: sVar x b :: s ++ [sClose]) (Tf a b)
| wf_app : forall s t a b, wf s (Tf a b) -> wf t b ->
    wf (sOpen :: s ++ t ++ [sClose]) a.

(* Ours: the same formulas as typed trees, with named variables. *)
Inductive tm : ty -> Type :=
| V (x : nat) (a : ty) : tm a
| cN : tm (Tf To To)
| cA : tm (Tf (Tf To To) To)
| cPi (a : ty) : tm (Tf To (Tf To a))
| cI (a : ty) : tm (Tf a (Tf To a))
| L (x : nat) (b : ty) {a : ty} (M : tm a) : tm (Tf a b)
| Ap {a b : ty} (F : tm (Tf a b)) (A : tm b) : tm a.

Fixpoint spell {a} (M : tm a) : list sym :=
  match M with
  | V x a => [sVar x a]
  | cN => [sN] | cA => [sA] | cPi a => [sPi a] | cI a => [sI a]
  | L x b M => sOpen :: sLam :: sVar x b :: spell M ++ [sClose]
  | Ap F A => sOpen :: spell F ++ spell A ++ [sClose]
  end.

(* The abbreviations of p. 58, with the paper's bound letters.  Letters are
   numbered by their place in the alphabet. *)
Notation _f := 5 (only parsing).   Notation _g := 6 (only parsing).
Notation _m := 12 (only parsing).  Notation _n := 13 (only parsing).
Notation _p := 15 (only parsing).  Notation _q := 16 (only parsing).
Notation _r := 17 (only parsing).  Notation _s := 18 (only parsing).
Notation _x := 23 (only parsing).  Notation _y := 24 (only parsing).
Notation _z := 25 (only parsing).

Definition neg (A : tm To) : tm To := Ap cN A.
Definition orr (A B : tm To) : tm To := Ap (Ap cA A) B.
Definition andd (A B : tm To) : tm To := neg (orr (neg A) (neg B)).
Definition imp (A B : tm To) : tm To := orr (neg A) B.
Definition iffo (A B : tm To) : tm To := andd (imp A B) (imp B A).
Definition fora (x : nat) (a : ty) (A : tm To) : tm To := Ap (cPi a) (L x a A).
Definition exi (x : nat) (a : ty) (A : tm To) : tm To := neg (fora x a (neg A)).
Definition Q (a : ty) : tm (Tf (Tf To a) a) :=
  L _x a (L _y a (fora _f (Tf To a)
    (imp (Ap (V _f (Tf To a)) (V _x a)) (Ap (V _f (Tf To a)) (V _y a))))).
Definition eqo {a} (A B : tm a) : tm To := Ap (Ap (Q a) A) B.
Definition neqo {a} (A B : tm a) : tm To := neg (eqo A B).
Definition zero (a : ty) : tm (prime a) := L _f (Tf a a) (L _x a (V _x a)).
Definition Su (a : ty) : tm (Tf (prime a) (prime a)) :=
  L _n (prime a) (L _f (Tf a a) (L _x a
    (Ap (V _f (Tf a a)) (Ap (Ap (V _n (prime a)) (V _f (Tf a a))) (V _x a))))).
Definition suc {a} (A : tm (prime a)) : tm (prime a) := Ap (Su a) A.
Definition NN (a : ty) : tm (Tf To (prime a)) :=
  L _n (prime a) (fora _f (Tf To (prime a))
    (imp (Ap (V _f (Tf To (prime a))) (zero a))
      (imp (fora _x (prime a)
              (imp (Ap (V _f (Tf To (prime a))) (V _x (prime a)))
                   (Ap (V _f (Tf To (prime a))) (suc (V _x (prime a))))))
           (Ap (V _f (Tf To (prime a))) (V _n (prime a)))))).
Definition isN {a} (A : tm (prime a)) : tm To := Ap (NN a) A.

(* The example of p. 59: ~p > q > . pq v rs > ~ . q v s > ~p ~r. *)
Definition p59 : tm To :=
  let p := V _p To in let q := V _q To in
  let r := V _r To in let s := V _s To in
  imp (imp (neg p) q)
      (imp (orr (andd p q) (andd r s))
           (neg (imp (orr q s) (andd (neg p) (neg r))))).
(* Its full spelling, copied symbol by symbol from p. 59. *)
Definition p59_printed : list sym :=
  let O := sOpen in let C := sClose in let N := sN in let A := sA in
  let p := sVar _p To in let q := sVar _q To in
  let r := sVar _r To in let s := sVar _s To in
  [O;O;A;O;N;O;O;A;O;N;O;N;p;C;C;C;q;C;C;C;O;O;A;O;N;O;O;A;O;N;O;O;A;O;N;p;C;C;O;N;q;C;C;C;C;
   O;N;O;O;A;O;N;r;C;C;O;N;s;C;C;C;C;C;C;
   O;N;O;O;A;O;N;O;O;A;q;C;s;C;C;C;O;N;O;O;A;O;N;O;N;p;C;C;C;O;N;O;N;r;C;C;C;C;C;C;C;C].

(* Statement 1.  P. 57: "the type of a well-formed formula is that
   determined (uniquely) by these rules".  A symbol sequence has at most one
   type, and it is the spelling of exactly one tree (the second half, unique
   readability, is ours).  The example of p. 59 has the spelling printed
   there. *)
Definition unique_reading_statement : Prop :=
  (forall s a b, wf s a -> wf s b -> a = b) /\
  (forall a (M : tm a), wf (spell M) a) /\
  (forall s a, wf s a -> exists M : tm a, spell M = s /\
                 forall M' : tm a, spell M' = s -> M' = M) /\
  spell p59 = p59_printed.

(* ------------------------------------------------------------------ *)
(* Part B.  Rules of inference, axioms, proofs: sections 3 to 5.        *)
(* ------------------------------------------------------------------ *)

(* x_b is a free variable of M; x_b is a bound variable of M (p. 57: an
   occurrence inside a part of the form (Lx M) is bound, the one after the
   lambda included). *)
Fixpoint free (x : nat) (b : ty) {a} (M : tm a) : Prop :=
  match M with
  | V y c => x = y /\ b = c
  | L y c M => ~ (x = y /\ b = c) /\ free x b M
  | Ap F A => free x b F \/ free x b A
  | _ => False
  end.
Fixpoint bound (x : nat) (b : ty) {a} (M : tm a) : Prop :=
  match M with
  | L y c M => (x = y /\ b = c) \/ bound x b M
  | Ap F A => bound x b F \/ bound x b A
  | _ => False
  end.

(* "Substituting N for x throughout M", p. 60.  Naive: no renaming, and no
   test at a binder; the provisos of the rules exclude the cases where that
   would matter. *)
Fixpoint subst (x : nat) {b} (N : tm b) {a} (M : tm a) : tm a :=
  match M with
  | V y c => if Nat.eqb x y then
               match ty_eq_dec b c with
               | left e => eq_rect b tm N c e
               | right _ => V y c
               end
             else V y c
  | L y c M => L y c (subst x N M)
  | Ap F A => Ap (subst x N F) (subst x N A)
  | cN => cN | cA => cA | cPi a => cPi a | cI a => cI a
  end.

(* Rule I replaces the letter x_b by y_b throughout, also after a lambda. *)
Definition letter (x y : nat) (b : ty) (z : nat) (c : ty) : nat :=
  if Nat.eqb x z then if ty_eq_dec b c then y else z else z.
Fixpoint reletter (x y : nat) (b : ty) {a} (M : tm a) : tm a :=
  match M with
  | V z c => V (letter x y b z c) c
  | L z c M => L (letter x y b z c) c (reletter x y b M)
  | Ap F A => Ap (reletter x y b F) (reletter x y b A)
  | cN => cN | cA => cA | cPi a => cPi a | cI a => cI a
  end.

(* The proviso of Rules II and III: the bound variables of M are distinct
   both from x_b and from the free variables of N. *)
Definition apart (x : nat) {b} (N : tm b) {a} (M : tm a) : Prop :=
  forall z c, bound z c M -> ~ (z = x /\ c = b) /\ ~ free z c N.

(* One application of Rule I, II or III to one part of a formula, p. 60. *)
Inductive conv1 : forall a, tm a -> tm a -> Prop :=
| c_I : forall a (M : tm a) x y b,
    ~ free x b M -> ~ free y b M -> ~ bound y b M ->
    conv1 a M (reletter x y b M)
| c_II : forall a b x (M : tm a) (N : tm b), apart x N M ->
    conv1 a (Ap (L x b M) N) (subst x N M)
| c_III : forall a b x (M : tm a) (N : tm b), apart x N M ->
    conv1 a (subst x N M) (Ap (L x b M) N)
| c_lam : forall a b x (M M' : tm a), conv1 a M M' ->
    conv1 (Tf a b) (L x b M) (L x b M')
| c_fun : forall a b (F F' : tm (Tf a b)) A, conv1 _ F F' ->
    conv1 a (Ap F A) (Ap F' A)
| c_arg : forall a b (F : tm (Tf a b)) A A', conv1 _ A A' ->
    conv1 a (Ap F A) (Ap F A').
Arguments conv1 {a} _ _.

(* The formal axioms 1 to 11, pp. 60-61, one name for each member of a
   schema. *)
Inductive axname : Type :=
| A1 | A2 | A3 | A4 | A5 (a : ty) | A6 (a : ty) | A7 | A8
| A9 (a : ty) | A10 (a b : ty) | A11 (a : ty).

Definition ax1 p := let p := V p To in imp (orr p p) p.
Definition ax2 p q := let p := V p To in let q := V q To in imp p (orr p q).
Definition ax3 p q := let p := V p To in let q := V q To in
  imp (orr p q) (orr q p).
Definition ax4 p q r :=
  let p := V p To in let q := V q To in let r := V r To in
  imp (imp p q) (imp (orr r p) (orr r q)).
Definition ax5 a f x := let f := V f (Tf To a) in
  imp (Ap (cPi a) f) (Ap f (V x a)).
Definition ax6 a p f x := let p := V p To in let f := V f (Tf To a) in
  imp (fora x a (orr p (Ap f (V x a)))) (orr p (Ap (cPi a) f)).
Definition ax7 x y := exi x Ti (exi y Ti (neqo (V x Ti) (V y Ti))).
(* 8 is 26 at type i (p. 64); 26 is given for every type. *)
Definition ax26 a x y := let x := V x (prime a) in let y := V y (prime a) in
  imp (isN x) (imp (isN y) (imp (eqo (suc x) (suc y)) (eqo x y))).
Definition ax8 := ax26 Ti.
Definition ax9 a f x y := let f := V f (Tf To a) in let x := V x a in
  imp (Ap f x)
      (imp (fora y a (imp (Ap f (V y a)) (eqo x (V y a)))) (Ap f (Ap (cI a) f))).
Definition ax10 a b f g x := let f := V f (Tf a b) in let g := V g (Tf a b) in
  imp (fora x b (eqo (Ap f (V x b)) (Ap g (V x b)))) (eqo f g).
Definition ax11 a f x := let f := V f (Tf To a) in
  imp (Ap f (V x a)) (Ap f (Ap (cI a) f)).
(* The additional axiom of extensionality mentioned on p. 61. *)
Definition axE p q := let p := V p To in let q := V q To in
  imp (iffo p q) (eqo p q).

(* The variants of an axiom, section 5, p. 62: change letters, keep types,
   keep different variables different.  With the paper's letters this is the
   axiom itself.  Letters bound inside Q, N and S are left as printed; Rule
   I changes them. *)
Inductive variant : axname -> tm To -> Prop :=
| v1 : forall p, variant A1 (ax1 p)
| v2 : forall p q, p <> q -> variant A2 (ax2 p q)
| v3 : forall p q, p <> q -> variant A3 (ax3 p q)
| v4 : forall p q r, p <> q -> p <> r -> q <> r -> variant A4 (ax4 p q r)
| v5 : forall a f x, variant (A5 a) (ax5 a f x)
| v6 : forall a p f x, x <> p -> variant (A6 a) (ax6 a p f x)
| v7 : forall x y, x <> y -> variant A7 (ax7 x y)
| v8 : forall x y, x <> y -> variant A8 (ax8 x y)
| v9 : forall a f x y, x <> y -> variant (A9 a) (ax9 a f x y)
| v10 : forall a b f g x, f <> g -> variant (A10 a b) (ax10 a b f g x)
| v11 : forall a f x, variant (A11 a) (ax11 a f x).

(* "A proof of B on the assumption of G", p. 62, from the axioms named by
   Ax (the paper keeps track of which axioms a theorem needs, so the set is
   a parameter).  No variable free in an assumption is substituted for
   (Rule IV) or generalized upon (Rule VI). *)
Inductive proves (Ax : axname -> Prop) (G : list (tm To)) : tm To -> Prop :=
| p_ass : forall A, In A G -> proves Ax G A
| p_ax : forall n A, Ax n -> variant n A -> proves Ax G A
| p_conv : forall A B, proves Ax G A -> conv1 A B -> proves Ax G B
| p_IV : forall a x (F : tm (Tf To a)) A,
    (forall C, In C G -> ~ free x a C) -> ~ free x a F ->
    proves Ax G (Ap F (V x a)) -> proves Ax G (Ap F A)
| p_V : forall A B, proves Ax G (imp A B) -> proves Ax G A -> proves Ax G B
| p_VI : forall a x (F : tm (Tf To a)),
    (forall C, In C G -> ~ free x a C) -> ~ free x a F ->
    proves Ax G (Ap F (V x a)) -> proves Ax G (Ap (cPi a) F).

Definition every : axname -> Prop := fun _ => True.
Definition upto4 (n : axname) : Prop :=
  match n with A1 | A2 | A3 | A4 => True | _ => False end.
Definition upto6 (n : axname) : Prop :=
  match n with A1 | A2 | A3 | A4 | A5 _ | A6 _ => True | _ => False end.

(* ------------------------------------------------------------------ *)
(* Part C.  Models (ours).                                             *)
(* The paper only sketches the intended interpretation (pp. 57, 59) and *)
(* leaves the nature of the types o and i open (p. 57).  So O is any    *)
(* type with a truth predicate; function types are full Rocq function   *)
(* types.                                                              *)
(* ------------------------------------------------------------------ *)

Fixpoint D (E O : Type) (a : ty) : Type :=
  match a with Ti => E | To => O | Tf a b => D E O b -> D E O a end.

Record cmodel : Type := {
  E : Type;
  O : Type;
  holds : O -> Prop;
  mN : O -> O;
  mA : O -> O -> O;
  mPi : forall a, (D E O a -> O) -> O;
  mI : forall a, (D E O a -> O) -> D E O a;
  mN_spec : forall p, holds (mN p) <-> ~ holds p;
  mA_spec : forall p q, holds (mA p q) <-> holds p \/ holds q;
  mPi_spec : forall a f, holds (mPi a f) <-> forall x, holds (f x)
}.
Definition dom (M : cmodel) (a : ty) : Type := D (E M) (O M) a.

Definition cenv (M : cmodel) : Type := forall (x : nat) (a : ty), dom M a.
Definition upd {M} (rho : cenv M) (x : nat) (b : ty) (v : dom M b) : cenv M :=
  fun y c => if Nat.eqb x y then
               match ty_eq_dec b c with
               | left e => eq_rect b (dom M) v c e
               | right _ => rho y c
               end
             else rho y c.

Fixpoint eval (M : cmodel) {a} (A : tm a) (rho : cenv M) : dom M a :=
  match A in tm a return dom M a with
  | V x a => rho x a
  | cN => mN M
  | cA => mA M
  | cPi a => mPi M a
  | cI a => mI M a
  | L x b A => fun v => eval M A (upd rho x b v)
  | Ap F A => eval M F rho (eval M A rho)
  end.

Definition valid (M : cmodel) (A : tm To) : Prop :=
  forall rho, holds M (eval M A rho).
Definition validates (M : cmodel) (n : axname) : Prop :=
  forall A, variant n A -> valid M A.

(* Every proposition of M is true or not. *)
Definition decided (M : cmodel) : Prop := forall p, holds M p \/ ~ holds M p.
(* Every element of a domain is singled out by some function into O. *)
Definition separates (M : cmodel) : Prop :=
  forall a (x : dom M a), exists f : dom M a -> O M,
    forall y, holds M (f y) <-> y = x.
(* Every Rocq predicate on a domain is given by some function into O. *)
Definition comprehensive (M : cmodel) : Prop :=
  forall a (P : dom M a -> Prop), exists f : dom M a -> O M,
    forall y, holds M (f y) <-> P y.

(* The model with O := Prop.  It needs no axiom; sel is arbitrary. *)
Definition prop_model (E : Type)
  (sel : forall a, (D E Prop a -> Prop) -> D E Prop a) : cmodel :=
  {| E := E; O := Prop; holds := fun p => p;
     mN := fun p => ~ p; mA := fun p q => p \/ q;
     mPi := fun a f => forall x, f x; mI := sel;
     mN_spec := fun p => conj (fun h => h) (fun h => h);
     mA_spec := fun p q => conj (fun h => h) (fun h => h);
     mPi_spec := fun a f => conj (fun h => h) (fun h => h) |}.

(* The numeral k in type a' as a function: k-fold iteration. *)
Definition num (M : cmodel) (a : ty) (k : nat) : dom M (prime a) :=
  fun f x => Nat.iter k f x.

(* Choice, as a hypothesis: a selection operator on every inhabited type. *)
Definition Choice : Prop :=
  inhabited (forall A : Type, inhabited A ->
             forall P : A -> Prop, {x : A | (exists y, P y) -> P x}).

(* Statement 2.  Section 3, p. 60.  Rules I to III preserve denotation, and
   whatever is proved on assumptions from axioms valid in a model is true
   wherever the assumptions are.  Function extensionality is used under
   lambda.  Third part: without its proviso Rule II fails, by capture, in a
   model that needs no assumption. *)
Definition rules_sound_statement : Prop :=
  (FunExt -> forall M a (A B : tm a), conv1 A B ->
     forall rho, eval M A rho = eval M B rho) /\
  (FunExt -> forall M Ax G B, (forall n, Ax n -> validates M n) ->
     proves Ax G B -> forall rho,
     (forall A, In A G -> holds M (eval M A rho)) -> holds M (eval M B rho)) /\
  (exists M rho,
     let F := L _y Ti (V _x Ti) in let N := V _y Ti in
     ~ apart _x N F /\
     eval M (Ap (L _x Ti F) N) rho <> eval M (subst _x N F) rho).

(* Statement 3.  Section 4, pp. 60-61: what each axiom asks of a model.
   1 holds exactly when propositions are decided, and 2 to 6 follow; with
   O := Prop that is excluded middle.  7: not all individuals are equal
   (without excluded middle in Rocq this is weaker than exhibiting two).
   9: the constant i picks the member of every singleton.  10: function
   extensionality at the two types.  11: i is a choice operator.  8, given
   7: the numerals of type i' are distinct, which a one-one function on
   individuals that is not onto secures and a finite domain excludes.
   Last: the extra axiom of p. 61 holds exactly when equivalent
   propositions are equal. *)
Definition axioms_valid_statement : Prop :=
  (forall E sel, decided (prop_model E sel) <-> ClassicalTruth) /\
  forall M,
  (validates M A1 <-> decided M) /\
  (decided M -> forall n, upto6 n -> validates M n) /\
  (decided M -> forall a, validates M (A11 a) <->
     forall f x, holds M (f x) -> holds M (f (mI M a f))) /\
  (decided M -> separates M ->
     (validates M A7 <-> ~ forall x y : E M, x = y) /\
     (forall a, validates M (A9 a) <->
        forall f x, (forall y, holds M (f y) <-> y = x) -> mI M a f = x) /\
     (forall a b, validates M (A10 a b) <->
        forall f g : dom M b -> dom M a, (forall x, f x = g x) -> f = g) /\
     (valid M (axE _p _q) <->
        forall p q, (holds M p <-> holds M q) -> p = q)) /\
  (decided M -> comprehensive M -> validates M A7 ->
     (validates M A8 <-> forall j k, num M Ti j = num M Ti k -> j = k)) /\
  ((exists (g : E M -> E M) (z : E M),
      (forall x y, g x = g y -> x = y) /\ forall x, g x <> z) ->
     forall j k, num M Ti j = num M Ti k -> j = k) /\
  (FunExt -> finite (E M) ->
     ~ forall j k, num M Ti j = num M Ti k -> j = k).

(* Statement 4.  Section 4, pp. 61-62.  Independence of Axiom 7 (one
   individual) and of Axiom 8 (finitely many, more than one), by the
   interpretations the paper names, from ALL the other axioms.  Then, with
   excluded middle and choice: the whole system is consistent; each 9^a is
   independent of the others when 11^a is left out (the paper leaves out
   every 11 and says 9^a stays independent when 10 is added); and the extra
   extensionality axiom is not a theorem (ours). *)
Definition independence_statement : Prop :=
  FunExt ->
  ~ proves (fun n => n <> A7) [] (ax7 _x _y) /\
  ~ proves (fun n => n <> A8) [] (ax8 _x _y) /\
  (ClassicalTruth -> Choice ->
     (forall B, ~ (proves every [] B /\ proves every [] (neg B))) /\
     (forall a, ~ proves (fun n => n <> A9 a /\ n <> A11 a) []
                         (ax9 a _f _x _y)) /\
     ~ proves every [] (axE _p _q)).

(* Statement 5.  Section 6, p. 64: the formulas 26^a "are demonstrably not
   theorems (consistency assumed) in the case of type symbols a consisting
   entirely of o's with no i's".  Consistency is assumed here through the
   hypotheses that give a model. *)
Fixpoint only_o (a : ty) : Prop :=
  match a with Ti => False | To => True | Tf a b => only_o a /\ only_o b end.
Definition no_26_at_o_statement : Prop :=
  FunExt -> ClassicalTruth -> Choice ->
  forall a, only_o a -> ~ proves every [] (ax26 a _x _y).

(* Statement 6.  The deduction theorem VII, section 5, p. 62.  Stated for
   any set of axioms that contains 1 to 4 and every 6^a, which is what the
   paper's proof (p. 63) uses. *)
Definition deduction_statement : Prop :=
  forall Ax : axname -> Prop,
  (forall n, upto4 n -> Ax n) -> (forall a, Ax (A6 a)) ->
  forall G A B, proves Ax (G ++ [A]) B -> proves Ax G (imp A B).

(* The formal theorems of sections 5 and 6, pp. 63-66, with the paper's
   letters. *)
Definition th12 a := let f := V _f (Tf To a) in
  imp (fora _x a (Ap f (V _x a))) (Ap f (V _y a)).
Definition th13 a := let f := V _f (Tf To a) in
  imp (Ap f (V _y a)) (exi _x a (Ap f (V _x a))).
Definition th14 a := let f := V _f (Tf To a) in let p := V _p To in
  imp (fora _x a (imp p (Ap f (V _x a)))) (imp p (fora _x a (Ap f (V _x a)))).
Definition th15 a := let f := V _f (Tf To a) in let p := V _p To in
  imp (fora _x a (imp (Ap f (V _x a)) p)) (imp (exi _x a (Ap f (V _x a))) p).
Definition th16 a := eqo (V _x a) (V _x a).
Definition th17 a := let f := V _f (Tf To a) in
  imp (eqo (V _x a) (V _y a)) (imp (Ap f (V _x a)) (Ap f (V _y a))).
Definition th18 b a := let f := V _f (Tf b a) in
  imp (eqo (V _x a) (V _y a)) (eqo (Ap f (V _x a)) (Ap f (V _y a))).
Definition th19 a := imp (eqo (V _x a) (V _y a)) (eqo (V _y a) (V _x a)).
Definition th20 a := imp (eqo (V _x a) (V _y a))
  (imp (eqo (V _y a) (V _z a)) (eqo (V _x a) (V _z a))).
Definition th21 a b := let f := V _f (Tf a b) in
  eqo f (L _x b (Ap f (V _x b))).
Definition th22 a := isN (zero a).
Definition th23 a := let x := V _x (prime a) in imp (isN x) (isN (suc x)).
Definition th24 a := let f := V _f (Tf To (prime a)) in
  let x := V _x (prime a) in
  imp (Ap f (zero a))
    (imp (fora _x (prime a) (imp (isN x) (imp (Ap f x) (Ap f (suc x)))))
         (imp (isN x) (Ap f x))).
Definition th25 a := let x := V _x (prime a) in
  imp (isN x) (neqo (suc x) (zero a)).
Definition th27 a := exi _x a (exi _y a (neqo (V _x a) (V _y a))).
Definition th28 a := neqo (suc (V _x (prime a))) (zero a).
(* n S 0: the numeral n of type a'' brought down to type a'. *)
Definition down1 {a} (n : tm (prime (prime a))) : tm (prime a) :=
  Ap (Ap n (Su a)) (zero a).
Definition th29 a := let n := V _n (prime (prime a)) in
  imp (isN n) (isN (down1 n)).
Definition th30 a := let m := V _m (prime (prime a)) in
  let n := V _n (prime (prime a)) in
  imp (isN m) (imp (isN n) (imp (eqo (down1 m) (down1 n)) (eqo m n))).

(* Statement 7.  Pp. 61, 63-67.  9 from 1-4 and 11 (p. 61); 12 to 20, 22 to
   24 and 29 from 1-6; 21 from 1-4 and 10; 25, 27, 28 from 1-7; the
   induction theorem VIII; and 26, 30 at the types i, i', i'', ... from
   1-8.  P. 64 says 1-6 and 8 for the last; the printed proof (p. 66) uses
   28, which is proved from 27 and so from 7. *)
Definition derived_theorems_statement : Prop :=
  forall a b,
  proves (fun n => upto4 n \/ n = A11 a) [] (ax9 a _f _x _y) /\
  (proves upto6 [] (th12 a) /\ proves upto6 [] (th13 a) /\
   proves upto6 [] (th14 a) /\ proves upto6 [] (th15 a) /\
   proves upto6 [] (th16 a) /\ proves upto6 [] (th17 a) /\
   proves upto6 [] (th18 b a) /\ proves upto6 [] (th19 a) /\
   proves upto6 [] (th20 a)) /\
  proves (fun n => upto4 n \/ n = A10 a b) [] (th21 a b) /\
  (proves upto6 [] (th22 a) /\ proves upto6 [] (th23 a) /\
   proves upto6 [] (th24 a) /\ proves upto6 [] (th29 a)) /\
  (proves (fun n => upto6 n \/ n = A7) [] (th27 a) /\
   proves (fun n => upto6 n \/ n = A7) [] (th28 a) /\
   proves (fun n => upto6 n \/ n = A7) [] (th25 a)) /\
  (forall (Ax : axname -> Prop) G x (F : tm (Tf To (prime a))),
     (forall n, upto6 n -> Ax n) ->
     (forall C, In C G -> ~ free x (prime a) C) -> ~ free x (prime a) F ->
     proves Ax G (Ap F (zero a)) ->
     proves Ax (G ++ [isN (V x (prime a)); Ap F (V x (prime a))])
               (Ap F (suc (V x (prime a)))) ->
     proves Ax G (imp (isN (V x (prime a))) (Ap F (V x (prime a))))) /\
  (forall k,
     proves (fun n => upto6 n \/ n = A7 \/ n = A8) []
            (ax26 (Nat.iter k prime Ti) _x _y) /\
     proves (fun n => upto6 n \/ n = A7 \/ n = A8) []
            (th30 (Nat.iter k prime Ti))).

(* ------------------------------------------------------------------ *)
(* Part D.  Bridge to the Atlas Ty2 core (ours).                        *)
(* ------------------------------------------------------------------ *)

(* Church's types in Ty2; the type s of worlds is not used. *)
Fixpoint tt (a : ty) : wty :=
  match a with Ti => we | To => wt | Tf a b => warr (tt b) (tt a) end.

(* Ty2 constants needed: the selection operators, and one parameter for
   each free variable of Church's. *)
Inductive csym : wty -> Type :=
| sel (a : ty) : csym (warr (warr (tt a) wt) (tt a))
| par (x : nat) (a : ty) : csym (tt a).

Definition nenv (G : list wty) : Type := forall (x : nat) a, wtm csym G (tt a).
Definition nlift {G} (s : nenv G) (x : nat) (b : ty) : nenv (tt b :: G) :=
  fun y c => if Nat.eqb x y then
               match ty_eq_dec b c with
               | left e => eq_rect b (fun c => wtm csym (tt b :: G) (tt c))
                                   (WVar wz) c e
               | right _ => wweaken (s y c)
               end
             else wweaken (s y c).

(* N, A and Pi become Ty2 terms built from Ty2's own implication and
   universal quantifier; only the selection operator stays a constant. *)
Fixpoint tr {a} (A : tm a) {G} (s : nenv G) : wtm csym G (tt a) :=
  match A in tm a return wtm csym G (tt a) with
  | V x a => s x a
  | cN => WLam (wneg (WVar wz))
  | cA => WLam (WLam (WImp (wneg (WVar (wvs wz))) (WVar wz)))
  | cPi a => WLam (WAll (WApp (WVar (wvs wz)) (WVar wz)))
  | cI a => WConst (sel a)
  | L x b A => WLam (tr A (nlift s x b))
  | Ap F A => WApp (tr F s) (tr A s)
  end.
Definition embed {a} (A : tm a) : wtm csym [] (tt a) :=
  tr A (fun x a => WConst (par x a)).

(* A Ty2 model read as a model of Church's system, with O := bool.  The two
   maps between the domains are needed because the two interpretations of
   types are separate recursive definitions. *)
Fixpoint maps (E W : Type) (a : ty) :
  (D E bool a -> wdomain E W (tt a)) * (wdomain E W (tt a) -> D E bool a) :=
  match a with
  | Ti => (fun x => x, fun x => x)
  | To => (fun x => x, fun x => x)
  | Tf a b => (fun f x => fst (maps E W a) (f (snd (maps E W b) x)),
               fun g x => snd (maps E W a) (g (fst (maps E W b) x)))
  end.
Definition up {E W} a := fst (maps E W a).
Definition dn {E W} a := snd (maps E W a).

(* The model of Church's system read off a Ty2 model.  rt says that dn undoes
   up; it follows from function extensionality (statement 8a). *)
Definition church_of (W : wmodel csym)
  (rt : forall a x, dn (W := worlds W) a (up a x) = x) : cmodel :=
  {| E := windividuals W; O := bool; holds := fun b => b = true;
     mN := negb; mA := orb;
     mPi := fun a f => wforall (wquantifiers W) (tt a) (fun x => f (dn a x));
     mI := fun a f => dn a (wlexical W _ (sel a) (fun x => f (dn a x)));
     mN_spec := fun p => iff_trans (Bool.negb_true_iff p)
                           (iff_sym (Bool.not_true_iff_false p));
     mA_spec := Bool.orb_true_iff;
     mPi_spec := fun a f => iff_trans (wforall_spec _ _ _)
       (conj (fun h x => eq_ind _ (fun y => f y = true) (h (up a x)) _ (rt a x))
             (fun h x => h (dn a x))) |}.
Definition env_of (W : wmodel csym) rt : cenv (church_of W rt) :=
  fun x a => dn (W := worlds W) a (wlexical W _ (par x a)).

(* Statement 8.  (a) Every Ty2 model gives a model of Church's system, in
   which a formula and its Ty2 image have the same denotation, up to the
   maps between the domains, which are inverse to each other (typing is
   preserved by the type of embed).  (b) The image of a formula proved from
   axioms valid in that model is true in the Ty2 model.  (c) Separating
   example: the image of p == q > p = q is true in every Ty2 model, and
   p == q > p = q is not a theorem of Church's system.  (d) Instance: some
   Ty2 model makes the image of every theorem true. *)
Definition ty2_bridge_statement : Prop :=
  FunExt ->
  (forall E W a, (forall x, dn (E := E) (W := W) a (up a x) = x) /\
                 (forall y, up (E := E) (W := W) a (dn a y) = y)) /\
  (forall (W : wmodel csym) rt (rho : wenv W []),
     (forall a (A : tm a),
        weval W (embed A) rho = up a (eval (church_of W rt) A (env_of W rt))) /\
     (forall Ax B, (forall n, Ax n -> validates (church_of W rt) n) ->
        proves Ax [] B -> weval W (embed B) rho = true) /\
     weval W (embed (axE _p _q)) rho = true) /\
  (ClassicalTruth -> Choice ->
     ~ proves every [] (axE _p _q) /\
     exists W : wmodel csym, forall B, proves every [] B ->
       forall rho, weval W (embed B) rho = true).
