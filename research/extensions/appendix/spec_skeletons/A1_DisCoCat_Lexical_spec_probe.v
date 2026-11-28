(* ========================================================================== *)
(*  A1_DisCoCat_Lexical_spec_probe.v                                          *)
(*  BOUNDED FEASIBILITY PROBE for the statement skeleton                      *)
(*  A1_DisCoCat_Lexical_spec.v.  Scratch work, not a development.             *)
(* ========================================================================== *)
(*
   What this file does, and nothing more:
     (i)   evaluates the candidate statements on concrete instances;
     (ii)  tries to REFUTE each candidate with small counterexamples
           (junk-laden vectors, several dimension assignments, reductions
           with caps, degenerate dimensions);
     (iii) makes ONE short attempt at the central generic lemma A1-4
           ([meaning_in_bounds_statement]) and prints its assumptions.
   A Boolean evaluation that returns [true] is evidence on the instances
   evaluated, not a proof of the quantified statement.  The file postulates
   nothing and leaves no proof open.

   Compile, from the root of the isolated clone, after the skeleton:
       coqc -R atlas "" atlas/categorical/A1_DisCoCat_Lexical_spec_probe.v
*)

From Coq Require Import List ZArith QArith Arith Bool Lia.
Import ListNotations.
From categorical Require Import DisCoCat A1_DisCoCat_Lexical_spec.
Import DisCoCat.Examples DisCoCat.ExModel.
Import Spec.

Local Open Scope Q_scope.

(* -------------------------------------------------------------------------- *)
(*  Probe infrastructure                                                      *)
(* -------------------------------------------------------------------------- *)

Definition all_lt (k : nat) (f : nat -> bool) : bool := forallb f (seq 0 k).

(* Independent decision of type equality, built by [decide equality]. *)
Definition basic_eq_dec : forall a b : basic, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition simple_eq_dec : forall a b : Simple basic, {a = b} + {a <> b}.
Proof.
  unfold Simple; decide equality;
    solve [apply Z.eq_dec | apply basic_eq_dec].
Defined.
Definition ty_eq_decb (p q : Ty basic) : bool :=
  if list_eq_dec simple_eq_dec p q then true else false.

(* Junk: keep a vector on its first [d] rows, put [c] everywhere else. *)
Definition junk (c : Q) (d : nat) (v : nat -> nat -> Q) : nat -> nat -> Q :=
  fun i j => if Nat.ltb i d then v i j else c.
Definition junk_words {B : Type} (dim : B -> nat) (c : Q) (ws : words B)
  : words B :=
  map (fun w => (fst w, junk c (dimT dim (fst w)) (snd w))) ws.

(* Dense, non-symmetric integer test vectors with values on every row. *)
Definition tv1 : nat -> nat -> Q := fun r _ => inject_Z (Z.of_nat (r + 2)).
Definition tv2 : nat -> nat -> Q :=
  fun r _ => inject_Z (Z.of_nat (r * r + 3 * r + 1)).
Definition tv3 : nat -> nat -> Q := fun r _ => inject_Z (Z.of_nat (5 * r + 1)).

(* Further dimension assignments. *)
Definition dimA (b : basic) : nat :=       (* N = Q^2, S = Q^2 *)
  match b with Bn => 2 | Bs => 2 | Bj => 2 | Bsig => 2 end.
Definition dimB (b : basic) : nat :=       (* N = Q^3, S = Q^2 *)
  match b with Bn => 3 | Bs => 2 | Bj => 2 | Bsig => 3 end.
Definition dimC (b : basic) : nat :=       (* N = Q^2, S = Q^3 *)
  match b with Bn => 2 | Bs => 3 | Bj => 3 | Bsig => 2 end.
Definition dimD (b : basic) : nat :=       (* N = Q^1, S = Q^1 *)
  match b with Bn => 1 | Bs => 1 | Bj => 1 | Bsig => 1 end.
Definition dimZ (b : basic) : nat :=       (* degenerate: N = Q^0, S = Q^2 *)
  match b with Bn => 0 | Bs => 2 | Bj => 2 | Bsig => 0 end.
Definition dimNeg (b : basic) : nat :=     (* small enough for neg_red *)
  match b with Bn => 1 | Bs => 2 | Bj => 2 | Bsig => 1 end.

(* ========================================================================== *)
(*  (i)+(ii)  A1-1, A1-7: the Boolean type check                              *)
(* ========================================================================== *)

(* A1-7, exhaustively: basic_eqb agrees with decidable equality on all 16
   pairs. *)
Example probe_basic_eqb_exhaustive :
  forallb (fun a => forallb (fun b =>
     Bool.eqb (basic_eqb a b) (if basic_eq_dec a b then true else false))
     [Bn; Bs; Bj; Bsig]) [Bn; Bs; Bj; Bsig] = true.
Proof. vm_compute; reflexivity. Qed.

Definition sample_types : list (Ty basic) :=
  [ []; [n]; [s]; [jj]; [sg]; [radj n]; [ladj n]; [radj (radj n)];
    [ladj (ladj n)]; [n; n]; [s; n]; [n; s]; tv; iv; adjt; does; nott; likew;
    [n; s; n]; [radj n; s; radj n]; [ladj n; s; radj n];
    [n; radj n; s]; [n; radj n; s; ladj n]; [n; radj n; s; ladj n; n];
    [n; ladj n; n]; [n; ladj n; n; radj n; s];
    n :: does ++ nott ++ likew ++ [n];
    concat [nty; does; nott; likew; nty];
    concat [nty; does; nott; likew] ].

(* A1-1 on 29 x 29 = 841 pairs of types: ty_eqb agrees with the independent
   decision.  The sample includes pairs that differ only in an adjoint
   iterator and pairs that are proper prefixes of each other. *)
Example probe_ty_eqb_agrees_on_sample :
  forallb (fun p => forallb (fun q =>
     Bool.eqb (ty_eqb basic_eqb p q) (ty_eq_decb p q))
     sample_types) sample_types = true.
Proof. vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(*  (i)+(ii)  A1-2, A1-3: acceptance and rejection                            *)
(* ========================================================================== *)

Definition is_some {A : Type} (o : option A) : bool :=
  match o with Some _ => true | None => false end.

Definition sample_word_lists : list (words basic) :=
  [ [];
    [(nty, john)];
    [(nty, john); (iv, sleeps)];
    [(iv, sleeps); (nty, john)];
    [(nty, john); (tv, likes2); (nty, mary)];
    [(nty, mary); (tv, likes2); (nty, john)];
    [(tv, likes2); (nty, john); (nty, mary)];
    [(nty, john); (nty, mary); (tv, likes2)];
    [(nty, john); (tv, likes2)];
    [(tv, john); ([n; s; n], likes2); ([ladj n], mary)];
    [(nty, john); ([radj n; s], likes2); ([ladj n; n], mary)];
    [([n; radj n], john); ([s; ladj n; n], likes2)];
    [(adjt, male); (nty, john)];
    [(adjt, male); (nty, john); (iv, sleeps)];
    [(adjt, male)] ].

(* For each of the 15 word lists and each of 7 reductions: the wrapper
   answers [Some] exactly when the independent decision says the type
   sequence equals the source of the reduction. *)
Definition accept_matches {p q : Ty basic} (d : Red p q) : bool :=
  forallb (fun ws =>
     Bool.eqb (is_some (checked_meaning basic_eqb dim2 d ws))
              (ty_eq_decb (word_types ws) p)) sample_word_lists.

Example probe_accept_reject_matches_independent_decision :
  accept_matches tv_red = true /\ accept_matches tv_red_subj = true /\
  accept_matches tv_red_obj = true /\ accept_matches tv_red_alt = true /\
  accept_matches iv_red = true /\ accept_matches adj_red = true /\
  accept_matches adj_iv_red = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Note: the lists number 11 and 12 above split the SAME five simple types
   at different word boundaries (n | n^r s | n^l n  and  n n^r | s n^l n).
   They are accepted by tv_red: the check is on the concatenated type
   sequence, as in the source's p_1 ... p_n, not on word boundaries. *)
Eval vm_compute in
  (is_some (checked_meaning basic_eqb dim2 tv_red
              [(nty, john); ([radj n; s], likes2); ([ladj n; n], mary)]),
   is_some (checked_meaning basic_eqb dim2 tv_red
              [([n; radj n], john); ([s; ladj n; n], likes2)])).

(* ========================================================================== *)
(*  (ii)  A1-4, A1-5, A1-6: attempts to refute junk-independence              *)
(* ========================================================================== *)

(* For a reduction with target [q] and a well-formed list: the meaning is
   unchanged, in bounds, when every word vector is given the junk value 17
   (or -3/7) outside the bounds of its tag, and when it is clipped. *)
Definition junk_invisible {B : Type} (dim : B -> nat) {p q : Ty B}
  (d : Red p q) (ws : words B) : bool :=
  mat_eqb (dimT dim q) 1 (meaning dim d ws)
          (meaning dim d (junk_words dim 17 ws)) &&
  mat_eqb (dimT dim q) 1 (meaning dim d ws)
          (meaning dim d (junk_words dim (-3 # 7) ws)) &&
  mat_eqb (dimT dim q) 1 (meaning dim d ws)
          (meaning dim d (clip_words dim ws)).

(* The file's model (N = Q^4, S = Q^2; 512 columns for the transitive
   sentence). *)
Example probe_junk_invisible_dim2 :
  junk_invisible dim2 tv_red [(nty, john); (tv, likes2); (nty, mary)] = true /\
  junk_invisible dim2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dim2 iv_red [(nty, tv1); (iv, tv2)] = true /\
  junk_invisible dim2 adj_red [(adjt, tv2); (nty, tv1)] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Composite (red_trans) reductions, at the smaller assignments dimA
   (32 columns) and dimB (162 columns) to keep the probe quick. *)
Example probe_junk_invisible_composites :
  junk_invisible dimA tv_red_subj [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimA tv_red_obj [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimA tv_red_alt [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimA adj_iv_red [(adjt, tv2); (nty, tv1); (iv, tv3)] = true /\
  junk_invisible dimB tv_red_subj [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimB adj_iv_red [(adjt, tv2); (nty, tv1); (iv, tv3)] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example probe_junk_invisible_other_dims :
  junk_invisible dim1 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimA tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimB tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimC tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimD tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  junk_invisible dimZ tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Reductions that use expansions (caps): the two snakes on [n], applied to
   a one-word list.  A1-4 is quantified over ALL reductions, so these must
   not refute it. *)
Definition snake1 : Red [n] [n] :=
  red_trans (red_tensor (red_cap_l n) (red_refl [n]))
            (red_tensor (red_refl [n]) (red_cup_l n)).
Definition snake2 : Red [n] [n] :=
  red_trans (red_tensor (red_refl [n]) (red_cap_r n))
            (red_tensor (red_cup_r n) (red_refl [n])).
Definition cap_then_words : Red [n] [n; n; ladj n] :=
  red_tensor (red_refl [n]) (red_cap_l n).

Example probe_junk_invisible_with_caps :
  junk_invisible dim2 snake1 [(nty, tv1)] = true /\
  junk_invisible dim2 snake2 [(nty, tv1)] = true /\
  junk_invisible dimB snake1 [(nty, tv1)] = true /\
  junk_invisible dimB cap_then_words [(nty, tv1)] = true /\
  mat_eqb 4 1 (meaning dim2 snake1 [(nty, tv1)]) tv1 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The five-word negative-sentence reduction at dimensions small enough to
   compute (source dimension 32). *)
Example probe_junk_invisible_neg_red :
  junk_invisible dimNeg neg_red
    [(nty, tv1); (does, tv2); (nott, tv3); (likew, tv1); (nty, tv2)] = true.
Proof. vm_compute; reflexivity. Qed.

(* BOUNDARY: the hypothesis of A1-4 cannot be dropped.  Ill-formed lists on
   which the junk is visible (the first is the skeleton's example). *)
Eval vm_compute in
  (entries 2 (meaning dim2 tv_red [(nty, john); (iv, sleeps)]),
   entries 2 (meaning dim2 tv_red
                (junk_words dim2 17 [(nty, john); (iv, sleeps)]))).
Eval vm_compute in
  (junk_invisible dim2 tv_red [(nty, john); (iv, sleeps)],
   junk_invisible dim2 tv_red [(nty, tv1); (iv, tv2)],
   junk_invisible dim2 tv_red [(nty, tv1)]).

(* SHARPNESS: junk-independence alone holds under a weaker, purely numeric
   condition (the word tensor is at least as long as the reduction's
   source), so it does NOT characterise well-formedness.  The permuted list
   below has the right total dimension and is junk-independent, yet it is
   ill-formed and its value [2; 1] is not the value of any reading. *)
Eval vm_compute in
  (junk_invisible dim2 tv_red [(tv, likes2); (nty, m1); (nty, m1)],
   junk_invisible dim2 iv_red [(nty, john); (tv, likes2); (nty, mary)],
   wf_wordsb basic_eqb [n; radj n; s; ladj n; n]
     [(tv, likes2); (nty, m1); (nty, m1)]).

(* A1-6 instance: deq-equal derivations AND junk at once. *)
Example probe_well_defined_instance :
  mat_eqb 2 1
    (meaning dimB tv_red_subj [(nty, tv1); (tv, tv2); (nty, tv3)])
    (meaning dimB tv_red
       (junk_words dimB 17 [(nty, tv1); (tv, tv2); (nty, tv3)])) = true /\
  mat_eqb 2 1
    (meaning dimB tv_red_obj [(nty, tv1); (tv, tv2); (nty, tv3)])
    (meaning dimB tv_red_alt
       (clip_words dimB [(nty, tv1); (tv, tv2); (nty, tv3)])) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(*  (i)+(ii)  A1-8: the transitive closed form                                *)
(* ========================================================================== *)

(* All basis triples e_a (x) e_r (x) e_c at a given dimension assignment. *)
Definition tv_closed_form_on_basis (dim : basic -> nat) : bool :=
  let dN := dim Bn in
  let dV := (dN * (dim Bs * dN))%nat in
  all_lt dN (fun a => all_lt dV (fun r => all_lt dN (fun c =>
    mat_eqb (dimT dim [s]) 1
      (meaning dim tv_red
         [(nty, basis dN a); (tv, basis dV r); (nty, basis dN c)])
      (tv_contract dim (basis dN a) (basis dV r) (basis dN c))))).

Example probe_tv_closed_form_on_all_basis_triples :
  tv_closed_form_on_basis dimA = true /\     (*  2 *  8 * 2 =  32 triples *)
  tv_closed_form_on_basis dimB = true /\     (*  3 * 18 * 3 = 162 triples *)
  tv_closed_form_on_basis dimC = true /\     (*  2 * 12 * 2 =  48 triples *)
  tv_closed_form_on_basis dimD = true /\     (*  1 triple *)
  tv_closed_form_on_basis dimZ = true.       (*  0 triples: vacuous *)
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Dense junk-laden vectors, several dimension assignments. *)
Example probe_tv_closed_form_dense :
  mat_eqb 2 1 (meaning dim2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)])
              (tv_contract dim2 tv1 tv2 tv3) = true /\
  mat_eqb 1 1 (meaning dim1 tv_red [(nty, tv3); (tv, tv1); (nty, tv2)])
              (tv_contract dim1 tv3 tv1 tv2) = true /\
  mat_eqb 2 1 (meaning dimB tv_red [(nty, tv2); (tv, tv3); (nty, tv1)])
              (tv_contract dimB tv2 tv3 tv1) = true /\
  mat_eqb 3 1 (meaning dimC tv_red [(nty, tv1); (tv, tv2); (nty, tv3)])
              (tv_contract dimC tv1 tv2 tv3) = true /\
  (* degenerate N = Q^0: both sides are the zero vector of S = Q^2 *)
  mat_eqb 2 1 (meaning dimZ tv_red [(nty, tv1); (tv, tv2); (nty, tv3)])
              (tv_contract dimZ tv1 tv2 tv3) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* BOUNDARY: the row bound of the [mat_eq] in A1-8 is needed.  At row
   j = dim Bs (one past the last sentence coordinate) the two sides differ. *)
Eval vm_compute in
  (Qred (meaning dim2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] 2%nat 0%nat),
   Qred (tv_contract dim2 tv1 tv2 tv3 2%nat 0%nat)).

(* The contraction really distinguishes the subject index from the object
   index: with e_0 as subject and e_1 as object it reads Psi_{0,j,1}. *)
Eval vm_compute in
  (entries 2 (meaning dimA tv_red [(nty, basis 2 0); (tv, tv2); (nty, basis 2 1)]),
   [Qred (tv2 1%nat 0%nat); Qred (tv2 3%nat 0%nat)],
   entries 2 (meaning dimA tv_red [(nty, basis 2 1); (tv, tv2); (nty, basis 2 0)]),
   [Qred (tv2 4%nat 0%nat); Qred (tv2 6%nat 0%nat)]).

(* ========================================================================== *)
(*  (i)+(ii)  A1-9, A1-10: argument order                                     *)
(* ========================================================================== *)

Definition tv_argument_order_on_basis (dim : basic -> nat) : bool :=
  let dN := dim Bn in
  let dV := (dN * (dim Bs * dN))%nat in
  all_lt dN (fun a => all_lt dV (fun r => all_lt dN (fun c =>
    mat_eqb (dimT dim [s]) 1
      (meaning dim tv_red
         [(nty, basis dN c); (tv, basis dV r); (nty, basis dN a)])
      (meaning dim tv_red
         [(nty, basis dN a); (tv, tv_swap dim (basis dV r));
          (nty, basis dN c)])))).

Example probe_tv_argument_order_on_all_basis_triples :
  tv_argument_order_on_basis dimA = true /\
  tv_argument_order_on_basis dimB = true /\
  tv_argument_order_on_basis dimC = true /\
  tv_argument_order_on_basis dimD = true /\
  tv_argument_order_on_basis dimZ = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example probe_tv_argument_order_dense :
  mat_eqb 2 1
    (meaning dim2 tv_red [(nty, tv3); (tv, tv2); (nty, tv1)])
    (meaning dim2 tv_red [(nty, tv1); (tv, tv_swap dim2 tv2); (nty, tv3)])
  = true /\
  mat_eqb 3 1
    (meaning dimC tv_red [(nty, tv3); (tv, tv2); (nty, tv1)])
    (meaning dimC tv_red [(nty, tv1); (tv, tv_swap dimC tv2); (nty, tv3)])
  = true.
Proof. split; vm_compute; reflexivity. Qed.

(* tv_swap is an involution in bounds (sanity of the definition). *)
Example probe_tv_swap_involutive :
  mat_eqb 32 1 (tv_swap dim2 (tv_swap dim2 tv2)) tv2 = true /\
  mat_eqb 18 1 (tv_swap dimB (tv_swap dimB tv2)) tv2 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The exchange genuinely changes the value for a dense asymmetric verb,
   so A1-9 is not a statement about two equal things by accident. *)
Eval vm_compute in
  (entries 2 (meaning dim2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)]),
   entries 2 (meaning dim2 tv_red [(nty, tv3); (tv, tv2); (nty, tv1)])).

(* A1-10 with a verb that is symmetric IN BOUNDS only: knows2 with junk
   outside its 32 rows still satisfies the hypothesis, and the exchange
   still changes nothing. *)
Example probe_symmetric_in_bounds_only :
  mat_eqb 32 1 (junk 17 32 knows2) (tv_swap dim2 (junk 17 32 knows2)) = true /\
  mat_eqb 2 1
    (meaning dim2 tv_red [(nty, tv3); (tv, junk 17 32 knows2); (nty, tv1)])
    (meaning dim2 tv_red [(nty, tv1); (tv, junk 17 32 knows2); (nty, tv3)])
  = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(*  (i)+(ii)  A1-11: the adjective closed form                                *)
(* ========================================================================== *)

Definition adj_closed_form_on_basis (dim : basic -> nat) : bool :=
  let dN := dim Bn in
  all_lt (dN * dN) (fun r => all_lt dN (fun c =>
    mat_eqb (dimT dim [n]) 1
      (meaning dim adj_red [(adjt, basis (dN * dN) r); (nty, basis dN c)])
      (adj_apply dim (basis (dN * dN) r) (basis dN c)))).

Example probe_adj_closed_form :
  adj_closed_form_on_basis dimA = true /\
  adj_closed_form_on_basis dimB = true /\
  adj_closed_form_on_basis dim2 = true /\
  adj_closed_form_on_basis dimD = true /\
  adj_closed_form_on_basis dimZ = true /\
  mat_eqb 4 1 (meaning dim2 adj_red [(adjt, tv2); (nty, tv1)])
              (adj_apply dim2 tv2 tv1) = true /\
  mat_eqb 3 1 (meaning dimB adj_red [(adjt, tv2); (nty, tv3)])
              (adj_apply dimB tv2 tv3) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(*  (i)+(ii)  A1-18: the intransitive closed form                             *)
(* ========================================================================== *)

Definition iv_closed_form_on_basis (dim : basic -> nat) : bool :=
  let dN := dim Bn in
  let dV := (dN * dim Bs)%nat in
  all_lt dN (fun a => all_lt dV (fun r =>
    mat_eqb (dimT dim [s]) 1
      (meaning dim iv_red [(nty, basis dN a); (iv, basis dV r)])
      (iv_contract dim (basis dN a) (basis dV r)))).

Example probe_iv_closed_form :
  iv_closed_form_on_basis dimA = true /\
  iv_closed_form_on_basis dimB = true /\
  iv_closed_form_on_basis dimC = true /\
  iv_closed_form_on_basis dim2 = true /\
  mat_eqb 2 1 (meaning dim2 iv_red [(nty, tv1); (iv, tv2)])
              (iv_contract dim2 tv1 tv2) = true /\
  mat_eqb 2 1 (meaning dimZ iv_red [(nty, tv1); (iv, tv2)])
              (iv_contract dimZ tv1 tv2) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(*  (i)  A1-12, A1-13 and the negative test of the indexed design             *)
(* ========================================================================== *)

Example probe_erase_instance :
  ty_eq_decb
    (word_types
       (erase (lex_cons nty john
                 (lex_cons tv likes2 (lex_cons nty mary lex_nil)))))
    (concat [nty; tv; nty]) = true.
Proof. vm_compute; reflexivity. Qed.

(* The mismatched input is a type error under the indexed design.  [Fail]
   succeeds when the enclosed command fails; coqc prints the error text. *)
Fail Check
  (env_meaning dim2 (ts := [nty; iv]) tv_red
     (lex_cons nty m1 (lex_cons iv sleeps lex_nil))).

(* ========================================================================== *)
(*  (i)+(ii)  A1-14, A1-15, A1-16: the optional finite layer                  *)
(* ========================================================================== *)

Definition default_invisible {B : Type} (dim : B -> nat) {p q : Ty B}
  (d : Red p q) (es : list (entry B)) : bool :=
  mat_eqb (dimT dim q) 1 (meaning dim d (to_words 0 es))
                         (meaning dim d (to_words 17 es)) &&
  mat_eqb (dimT dim q) 1 (meaning dim d (to_words 0 es))
                         (meaning dim d (to_words (-3 # 7) es)).

Example probe_default_invisible :
  default_invisible dim2 tv_red
    (tabulate dim2 [(nty, tv1); (tv, tv2); (nty, tv3)]) = true /\
  default_invisible dimB tv_red
    (tabulate dimB [(nty, tv1); (tv, tv2); (nty, tv3)]) = true /\
  default_invisible dimA adj_iv_red
    (tabulate dimA [(adjt, tv2); (nty, tv1); (iv, tv3)]) = true /\
  default_invisible dim2 snake1 (tabulate dim2 [(nty, tv1)]) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* A1-15 at several lengths and defaults. *)
Example probe_tabulate_round_trip :
  mat_eqb 32 1 (vec_of_list 17 (entries 32 tv2)) tv2 = true /\
  mat_eqb 5 1 (vec_of_list (-3 # 7) (entries 5 tv1)) tv1 = true /\
  mat_eqb 0 1 (vec_of_list 1 (entries 0 tv1)) tv1 = true /\
  mat_eqb 32 1 (vec_of_list 0 (entries 32 likes_g)) likes_g = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* A1-16 on dense vectors with non-integer entries (likes_g has 3/4, 1/4)
   and at a second dimension assignment; the equality is syntactic equality
   of lists of reduced fractions. *)
Example probe_lexical_agreement :
  lexical_meaning basic_eqb dim2 tv_red
    (tabulate dim2 [(nty, tv1); (tv, likes_g); (nty, tv3)])
  = Some (entries 2
            (meaning dim2 tv_red [(nty, tv1); (tv, likes_g); (nty, tv3)])) /\
  lexical_meaning basic_eqb dimB tv_red
    (tabulate dimB [(nty, tv1); (tv, tv2); (nty, tv3)])
  = Some (entries 2
            (meaning dimB tv_red [(nty, tv1); (tv, tv2); (nty, tv3)])) /\
  lexical_meaning basic_eqb dim2 adj_iv_red
    (tabulate dim2 [(adjt, male); (nty, john); (iv, sleeps)])
  = Some [0; 1].
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The tabulated entries pass the length check, and an ill-formed word list
   is still rejected after tabulation. *)
Eval vm_compute in
  (forallb (entry_okb dim2)
     (tabulate dim2 [(nty, tv1); (tv, tv2); (nty, tv3)]),
   lexical_meaning basic_eqb dim2 tv_red
     (tabulate dim2 [(nty, m1); (iv, sleeps)])).

(* ========================================================================== *)
(*  (i)+(ii)  A1-17 (stretch): relabelling equivariance                       *)
(* ========================================================================== *)

(* Index maps: a cyclic shift of [0, d) and the exchange of 0 and 1; both
   are the identity outside the range they permute. *)
Definition rot (d : nat) (i : nat) : nat :=
  if Nat.ltb i d then (S i mod d)%nat else i.
Definition swap01 (i : nat) : nat :=
  match i with 0%nat => 1%nat | 1%nat => 0%nat | _ => i end.

(* For dim2 (N = Q^4, S = Q^2, Sigma = Q^4): N and Sigma have the same
   dimension but are relabelled DIFFERENTLY, so a confusion of the two basic
   types is visible. *)
Definition sigma2 (b : basic) : nat -> nat :=
  match b with
  | Bn => rot 4 | Bs => swap01 | Bj => (fun i => i) | Bsig => swap01
  end.
Definition sigmaB (b : basic) : nat -> nat :=      (* for dimB *)
  match b with
  | Bn => rot 3 | Bs => swap01 | Bj => swap01 | Bsig => (fun i => i)
  end.
Definition sigmaA (b : basic) : nat -> nat :=      (* for dimA *)
  match b with
  | Bn => swap01 | Bs => swap01 | Bj => (fun i => i) | Bsig => (fun i => i)
  end.
Definition sigmaNeg (b : basic) : nat -> nat :=    (* for dimNeg *)
  match b with
  | Bn => (fun i => i) | Bs => swap01 | Bj => swap01 | Bsig => (fun i => i)
  end.

(* The index maps above are bijections of the relevant index sets
   (the hypothesis [relabelling_ok], checked here by enumeration). *)
Definition bijective_below (d : nat) (f : nat -> nat) : bool :=
  all_lt d (fun i => Nat.ltb (f i) d) &&
  all_lt d (fun i => all_lt d (fun j =>
    implb (Nat.eqb (f i) (f j)) (Nat.eqb i j))).
Example probe_sigmas_are_bijections :
  forallb (fun b => bijective_below (dim2 b) (sigma2 b) &&
                    bijective_below (dimB b) (sigmaB b) &&
                    bijective_below (dimA b) (sigmaA b) &&
                    bijective_below (dimNeg b) (sigmaNeg b))
          [Bn; Bs; Bj; Bsig] = true.
Proof. vm_compute; reflexivity. Qed.

Definition equivariant {B : Type} (dim : B -> nat) (sigma : B -> nat -> nat)
  {p q : Ty B} (d : Red p q) (ws : words B) : bool :=
  mat_eqb (dimT dim q) 1
    (meaning dim d (relabel_words dim sigma ws))
    (relabel dim sigma q (meaning dim d ws)).

(* Well-formed inputs, several reductions (with and without caps), targets
   [s], [n] and a three-factor type. *)
Example probe_relabelling_equivariance_on_well_formed :
  equivariant dim2 sigma2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  equivariant dim2 sigma2 tv_red [(nty, john); (tv, likes2); (nty, mary)] = true /\
  equivariant dim2 sigma2 iv_red [(nty, tv1); (iv, tv2)] = true /\
  equivariant dim2 sigma2 adj_red [(adjt, tv2); (nty, tv1)] = true /\
  equivariant dim2 sigma2 snake1 [(nty, tv1)] = true /\
  equivariant dimB sigmaB tv_red_subj [(nty, tv1); (tv, tv2); (nty, tv3)] = true /\
  equivariant dimB sigmaB cap_then_words [(nty, tv1)] = true /\
  equivariant dimA sigmaA adj_iv_red [(adjt, tv2); (nty, tv1); (iv, tv3)] = true /\
  equivariant dimNeg sigmaNeg neg_red
    [(nty, tv1); (does, tv2); (nott, tv3); (likew, tv1); (nty, tv2)] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Ill-formed inputs.  Printed, in this order:
   1. the subject tagged with the basic type sigma instead of n (same
      dimension 4, hence numerically indistinguishable to [meaning]);
   2. the permuted list (same total dimension 512);
   3. a first word tagged as a transitive verb;
   4. the verb tagged n s n instead of n^r s n^l (adjoints only). *)
Eval vm_compute in
  (equivariant dim2 sigma2 tv_red [([sg], tv1); (tv, tv2); (nty, tv3)],
   equivariant dim2 sigma2 tv_red [(tv, tv2); (nty, tv1); (nty, tv3)],
   equivariant dim2 sigma2 tv_red [(tv, tv1); (tv, tv2); (nty, tv3)],
   equivariant dim2 sigma2 tv_red [(nty, tv1); ([n; s; n], tv2); (nty, tv3)]).
(* For item 1 the unchecked meaning equals that of the well-formed list. *)
Eval vm_compute in
  (mat_eqb 2 1
     (meaning dim2 tv_red [([sg], tv1); (tv, tv2); (nty, tv3)])
     (meaning dim2 tv_red [(nty, tv1); (tv, tv2); (nty, tv3)])).

(* ========================================================================== *)
(*  (iii)  ONE attempt at the central generic lemma, A1-4                     *)
(* ========================================================================== *)

Lemma probe_tensor_words_in_bounds :
  forall (B : Type) (dim : B -> nat) (ws ws' : words B),
    words_agree dim ws ws' ->
    mat_eq (dimT dim (word_types ws)) 1
      (tensor_words dim ws) (tensor_words dim ws').
Proof.
  intros B dim ws ws' H.
  unfold words_agree in H.
  induction H as [| [t v] [t' v'] rest rest' [Et Ev] Hrest IH].
  - apply mat_eq_refl.
  - simpl in Et, Ev; subst t'.
    assert (Efst : map fst rest = map fst rest').
    { clear - Hrest.
      induction Hrest as [| w w' r r' [E _] _ IHr]; simpl;
        [reflexivity | rewrite E, IHr; reflexivity]. }
    unfold word_types; simpl.
    rewrite (dimT_app B dim), <- Efst.
    exact (kron_ext (dimT dim t) 1 (dimT dim (concat (map fst rest))) 1
             v v' _ _ Ev IH).
Qed.

Theorem probe_meaning_in_bounds : meaning_in_bounds_statement.
Proof.
  intros B dim p q d ws ws' Hwf Hag.
  unfold wf_words in Hwf; subst p.
  unfold meaning.
  apply (mmul_ext (dimT dim q) (dimT dim (word_types ws)) 1).
  - apply mat_eq_refl.
  - apply probe_tensor_words_in_bounds; exact Hag.
Qed.

Print Assumptions probe_meaning_in_bounds.
