(* ========================================================================== *)
(*  A1_DisCoCat_Lexical_spec.v                                                *)
(*  STATEMENT SKELETON for candidate extension A1 (handover of 14 Nov 2026):  *)
(*  "DisCoCat: connect lexical inputs to grammatical reductions explicitly".  *)
(* ========================================================================== *)
(*
   STATUS.  A specification for the author to choose from.  Nothing here is
   part of the repository.  Every candidate is a [Definition ..._statement :
   Prop]: it is STATED AND TYPE-CHECKED, NOT PROVED.  The only proofs in this
   file are closed [Example]s decided by computation.  The file postulates
   nothing and leaves no proof open, and it does not modify, shadow or
   re-prove any declaration of atlas/categorical/DisCoCat.v.  (The separate
   file A1_DisCoCat_Lexical_spec_probe.v holds instance evaluations and one
   scratch proof, of candidate A1-4.)

   COMPILED AGAINST  atlas/categorical/DisCoCat.v at revision
   78404c4c9ab266cb07c0539f7ff39f47c669f1db, Coq 8.20.1, with
       coqc -R atlas "" atlas/categorical/A1_DisCoCat_Lexical_spec.v
   run from the root of an isolated clone (see the log named in the dossier).

   THE GAP (documented in DisCoCat.v, header lines 94-99 and 102-104, and in
   atlas_data/audits/source_reviews_2026_09_15/discocat_2010.md lines 23-28).
   The existing
       meaning dim (d : Red p q) (ws : list (Ty B * (nat -> nat -> Q)))
   accepts ANY word list [ws]: nothing relates the type tags in [ws] to the
   source type [p] of the reduction [d].  The source text (Coecke, Sadrzadeh
   and Clark 2010, Definitions 3.1-3.2, printed p. 15-16) gives every word a
   "meaning space" (W_i, p_i) and applies the map obtained from the reduction
   of p_1 ... p_n; the side condition  concat (map fst ws) = p  is therefore
   part of the source definition and is absent from the Rocq one.

   PARTS
     A  The recommended wrapper: a propositional well-formedness predicate
        over the EXISTING representation, its Boolean decision, an
        option-valued checked meaning, and the generic candidate statements
        (A.1 boundary, A.2 the statement with content, A.3 one STRETCH
        statement that is not needed for the handover's acceptance list).
     B  The example grammar of DisCoCat.v: computed positive and negative
        examples, the transitive, intransitive and adjective contractions
        written independently of the matrix library, and the argument-order
        statements.
     C  The alternative design (a type-indexed lexical environment), stated
        only so that the two designs can be compared.  NOT recommended.
     D  An OPTIONAL second layer: lexical entries as finite lists of
        rationals with a length check, and its translation to Part A.

   NAMING.  "in bounds" always means: row index below [dimT dim t] for a
   vector tagged with the type [t], and column index 0.  Every comparison
   of two computed matrices below is [mat_eq] (or its decision [mat_eqb])
   at the real dimensions.  Two candidates use Leibniz equality, on
   purpose: A1-2, where the wrapper returns the existing function itself
   (syntactic identity, no extensionality involved), and A1-16, which
   compares finite lists of reduced fractions.
*)

From Coq Require Import List ZArith QArith Arith Bool.
Import ListNotations.
From categorical Require Import DisCoCat.

(* ========================================================================== *)
(*  Part A - the recommended wrapper, over the existing representation        *)
(* ========================================================================== *)

(* Zero a vector outside its first [d] rows.  Used only to STATE that
   out-of-bounds values are irrelevant; the wrapper itself never clips. *)
Definition clip (d : nat) (v : nat -> nat -> Q) : nat -> nat -> Q :=
  fun i j => if Nat.ltb i d then v i j else 0%Q.

Section Wrapper.

Variable B : Type.
Variable B_eqb : B -> B -> bool.
Variable dim : B -> nat.

(* A word list exactly as DisCoCat.v represents it: (type tag, vector). *)
Definition words : Type := list (Ty B * (nat -> nat -> Q)).

(* The type sequence a word list claims to have. *)
Definition word_types (ws : words) : Ty B := concat (map fst ws).

(* Boolean equality of pregroup types, from a Boolean equality on basic
   types.  Adjoint iterators are compared, so n^r s n^l differs from n s n
   although both have the same dimension. *)
Definition simple_eqb (a b : Simple B) : bool :=
  B_eqb (fst a) (fst b) && Z.eqb (snd a) (snd b).

Fixpoint ty_eqb (p q : Ty B) : bool :=
  match p, q with
  | [], [] => true
  | a :: p', b :: q' => simple_eqb a b && ty_eqb p' q'
  | _, _ => false
  end.

(* WELL-FORMEDNESS: the word list supplies exactly the type sequence that
   the reduction consumes.  This is the side condition named in the
   repository's own source review. *)
Definition wf_words (p : Ty B) (ws : words) : Prop := word_types ws = p.

(* Its computable decision. *)
Definition wf_wordsb (p : Ty B) (ws : words) : bool :=
  ty_eqb (word_types ws) p.

(* THE WRAPPER.  On a well-formed input it returns the existing [meaning],
   unchanged; otherwise it returns [None].  No translation is involved. *)
Definition checked_meaning {p q : Ty B} (d : Red p q) (ws : words)
  : option (nat -> nat -> Q) :=
  if wf_wordsb p ws then Some (meaning dim d ws) else None.

(* Two word lists carry the same tags and vectors that agree in bounds. *)
Definition words_agree (ws ws' : words) : Prop :=
  Forall2 (fun w w' =>
             fst w = fst w' /\
             mat_eq (dimT dim (fst w)) 1 (snd w) (snd w')) ws ws'.

(* Clip every word vector to the dimension of its own tag. *)
Definition clip_words (ws : words) : words :=
  map (fun w => (fst w, clip (dimT dim (fst w)) (snd w))) ws.

End Wrapper.

Arguments words B : clear implicits.
Arguments word_types {B} ws.
Arguments simple_eqb {B} B_eqb a b.
Arguments ty_eqb {B} B_eqb p q.
Arguments wf_words {B} p ws.
Arguments wf_wordsb {B} B_eqb p ws.
Arguments checked_meaning {B} B_eqb dim {p q} d ws.
Arguments words_agree {B} dim ws ws'.
Arguments clip_words {B} dim ws.

(* Premise used by the generic statements: the supplied Boolean equality
   on basic types decides equality.  Comparison-added infrastructure. *)
Definition B_eqb_correct {B : Type} (B_eqb : B -> B -> bool) : Prop :=
  forall a b : B, B_eqb a b = true <-> a = b.

(* ---- A.1  The boundary of the wrapper (low content; see the dossier) ---- *)

(* CANDIDATE A1-1.  The Boolean check decides the propositional condition. *)
Definition wf_wordsb_spec_statement : Prop :=
  forall (B : Type) (B_eqb : B -> B -> bool),
    B_eqb_correct B_eqb ->
    forall (p : Ty B) (ws : words B),
      wf_wordsb B_eqb p ws = true <-> wf_words p ws.

(* CANDIDATE A1-2.  Generic agreement on valid inputs: for EVERY reduction
   and EVERY well-formed word list the wrapper returns the existing
   interpretation.  Expected to hold by unfolding plus A1-1; listed because
   the handover asks for it, not because it has content. *)
Definition checked_meaning_agreement_statement : Prop :=
  forall (B : Type) (B_eqb : B -> B -> bool),
    B_eqb_correct B_eqb ->
    forall (dim : B -> nat) (p q : Ty B) (d : Red p q) (ws : words B),
      wf_words p ws ->
      checked_meaning B_eqb dim d ws = Some (meaning dim d ws).

(* CANDIDATE A1-3.  Generic rejection: the wrapper returns [None] exactly on
   the ill-formed inputs. *)
Definition checked_meaning_rejects_statement : Prop :=
  forall (B : Type) (B_eqb : B -> B -> bool),
    B_eqb_correct B_eqb ->
    forall (dim : B -> nat) (p q : Ty B) (d : Red p q) (ws : words B),
      checked_meaning B_eqb dim d ws = None <-> ~ wf_words p ws.

(* ---- A.2  The statement with content ------------------------------------ *)

(* CANDIDATE A1-4 (CENTRAL).  On a well-formed input, the sentence meaning,
   inside its own bounds, depends only on the in-bounds entries of each word
   vector.  Quantified over all basic-type sets, all dimension assignments,
   ALL reductions (cups, caps, composites) and all word lists. *)
Definition meaning_in_bounds_statement : Prop :=
  forall (B : Type) (dim : B -> nat) (p q : Ty B) (d : Red p q)
         (ws ws' : words B),
    wf_words p ws ->
    words_agree dim ws ws' ->
    mat_eq (dimT dim q) 1 (meaning dim d ws) (meaning dim d ws').

(* CANDIDATE A1-5 (expected corollary of A1-4).  Zeroing every word vector
   outside the bounds of its declared type does not change the sentence
   meaning. *)
Definition meaning_clip_statement : Prop :=
  forall (B : Type) (dim : B -> nat) (p q : Ty B) (d : Red p q)
         (ws : words B),
    wf_words p ws ->
    mat_eq (dimT dim q) 1
      (meaning dim d ws) (meaning dim d (clip_words dim ws)).

(* CANDIDATE A1-6 (expected from A1-4 and the existing [meaning_deq]).  The
   meaning of a well-formed sentence is a well-defined function of the
   deq-class of its reduction and of the in-bounds part of its lexical
   vectors. *)
Definition sentence_meaning_well_defined_statement : Prop :=
  forall (B : Type) (dim : B -> nat) (p q p' q' : Ty B)
         (d : Red p q) (d' : Red p' q') (ws ws' : words B),
    deq d d' ->
    wf_words p ws ->
    words_agree dim ws ws' ->
    mat_eq (dimT dim q) 1 (meaning dim d ws) (meaning dim d' ws').

(* ---- A.3  STRETCH: a statement for which the TYPES are the operative ----- *)
(* ----      hypothesis (not needed for the handover's acceptance list) ----- *)

(* The conclusion of A1-4 also holds on some ILL-formed lists (the probe
   exhibits two whose word tensor is at least as long as the source of the
   reduction), so A1-4 does not single out the type sequence.  The statement
   below is meant to: relabel the basis of every basic space by a bijection,
   and the meaning of a well-formed sentence is relabelled accordingly.  The
   probe exhibits lists whose basic types do not match the reduction, with
   all dimensions in agreement, on which its conclusion fails. *)

Section Relabel.

Variable B : Type.
Variable dim : B -> nat.
Variable sigma : B -> nat -> nat.       (* one index map per basic type *)

(* Act on a row index of the space of [p] digit by digit (row-major, the
   first simple type is the most significant digit). *)
Fixpoint relabel_index (p : Ty B) (i : nat) : nat :=
  match p with
  | [] => i
  | a :: p' =>
      (sigma (fst a) (i / dimT dim p') * dimT dim p' +
       relabel_index p' (i mod dimT dim p'))%nat
  end.

Definition relabel (p : Ty B) (v : nat -> nat -> Q) : nat -> nat -> Q :=
  fun i c => v (relabel_index p i) c.

Definition relabel_words (ws : words B) : words B :=
  map (fun w => (fst w, relabel (fst w) (snd w))) ws.

(* Each [sigma b] is a bijection of the index set of the space of [b]. *)
Definition relabelling_ok : Prop :=
  forall b : B,
    (forall i, (i < dim b)%nat -> (sigma b i < dim b)%nat) /\
    (forall i j, (i < dim b)%nat -> (j < dim b)%nat ->
                 sigma b i = sigma b j -> i = j).

End Relabel.

Arguments relabel_index {B} dim sigma p i.
Arguments relabel {B} dim sigma p v.
Arguments relabel_words {B} dim sigma ws.
Arguments relabelling_ok {B} dim sigma.

(* CANDIDATE A1-17 (STRETCH).  Equivariance under relabelling of bases. *)
Definition relabelling_equivariance_statement : Prop :=
  forall (B : Type) (dim : B -> nat) (sigma : B -> nat -> nat),
    relabelling_ok dim sigma ->
    forall (p q : Ty B) (d : Red p q) (ws : words B),
      wf_words p ws ->
      mat_eq (dimT dim q) 1
        (meaning dim d (relabel_words dim sigma ws))
        (relabel dim sigma q (meaning dim d ws)).

(* ========================================================================== *)
(*  Part B - the example grammar of DisCoCat.v                                *)
(* ========================================================================== *)

Module Spec.

Import DisCoCat.Examples DisCoCat.ExModel.
Local Open Scope Q_scope.

Definition basic_eqb (a b : basic) : bool :=
  match a, b with
  | Bn, Bn | Bs, Bs | Bj, Bj | Bsig, Bsig => true
  | _, _ => false
  end.

(* CANDIDATE A1-7.  The instance of the hypothesis at the example grammar. *)
Definition basic_eqb_correct_statement : Prop := B_eqb_correct basic_eqb.

(* ---- B.1  Transitive sentence: accepted, and the value is unchanged ------ *)

(* "John likes Mary" at N = Q^4, S = Q^2 (the file's ExModel.ex1b_true). *)
Example ex_checked_tv_true :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, john); (tv, likes2); (nty, mary)])
  = Some [0; 1].
Proof. vm_compute; reflexivity. Qed.

Example ex_checked_tv_false :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, m1); (tv, likes2); (nty, mary)])
  = Some [1; 0].
Proof. vm_compute; reflexivity. Qed.

(* The other three derivations of the same sentence are accepted too. *)
Example ex_checked_tv_other_readings :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red_subj
       [(nty, john); (tv, likes2); (nty, mary)]) = Some [0; 1] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red_obj
       [(nty, john); (tv, likes2); (nty, mary)]) = Some [0; 1] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red_alt
       [(nty, john); (tv, likes2); (nty, mary)]) = Some [0; 1].
Proof. repeat split; vm_compute; reflexivity. Qed.

Example ex_checked_iv :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 iv_red [(nty, john); (iv, sleeps)])
  = Some [0; 1].
Proof. vm_compute; reflexivity. Qed.

(* ---- B.2  Negative tests: mismatched lexical input is rejected ----------- *)

(* (i) A two-word intransitive list given to the transitive reduction.
   The EXISTING function accepts it and returns the vector |0> ("false"). *)
Example ex_unchecked_accepts_missing_object :
  entries 2 (meaning dim2 tv_red [(nty, m1); (iv, sleeps)]) = [1; 0].
Proof. vm_compute; reflexivity. Qed.

Example ex_reject_missing_object :
  checked_meaning basic_eqb dim2 tv_red [(nty, m1); (iv, sleeps)] = None.
Proof. vm_compute; reflexivity. Qed.

(* (ii) The right words in the wrong order.  The total dimension is the
   same (512), so a check on dimensions alone would accept this list; the
   existing function returns [2; 1], which is not a truth value. *)
Example ex_permuted_same_dimension :
  dimT dim2 (word_types [(tv, likes2); (nty, m1); (nty, m1)]) =
  dimT dim2 [n; radj n; s; ladj n; n].
Proof. vm_compute; reflexivity. Qed.

Example ex_unchecked_accepts_permuted :
  entries 2 (meaning dim2 tv_red [(tv, likes2); (nty, m1); (nty, m1)])
  = [2; 1].
Proof. vm_compute; reflexivity. Qed.

Example ex_reject_permuted :
  checked_meaning basic_eqb dim2 tv_red
    [(tv, likes2); (nty, m1); (nty, m1)] = None.
Proof. vm_compute; reflexivity. Qed.

(* (iii) Tags with the right dimensions but the wrong pregroup types:
   John tagged as a transitive verb, the verb tagged n s n, Mary tagged
   n^l.  The existing function returns the same [0; 1] as for the
   well-formed list, because the tag of the first word is never read and
   the other tags are read only through their dimensions. *)
Example ex_unchecked_blind_to_tags :
  entries 2 (meaning dim2 tv_red
               [(tv, john); ([n; s; n], likes2); ([ladj n], mary)])
  = [0; 1].
Proof. vm_compute; reflexivity. Qed.

Example ex_reject_wrong_tags :
  checked_meaning basic_eqb dim2 tv_red
    [(tv, john); ([n; s; n], likes2); ([ladj n], mary)] = None.
Proof. vm_compute; reflexivity. Qed.

Example ex_ty_eqb_sees_adjoints :
  ty_eqb basic_eqb [n; s; n] tv = false /\
  dimT dim2 [n; s; n] = dimT dim2 tv.
Proof. split; vm_compute; reflexivity. Qed.

(* (iv) Type level only: the five-word type sequence of the source's
   negative sentence "John does not like Mary" matches the source type of
   the existing reduction [neg_red].  No lexical vectors for "does" and
   "not" are proposed here. *)
Example ex_wf_negative_sentence_types :
  ty_eqb basic_eqb (concat [nty; does; nott; likew; nty])
                   (n :: does ++ nott ++ likew ++ [n]) = true.
Proof. vm_compute; reflexivity. Qed.

(* ---- B.3  Out-of-bounds values: invisible when well-formed, not otherwise *)

(* The file's own verb vector is non-zero outside the 32 rows of N(x)S(x)N. *)
Example ex_likes2_out_of_bounds :
  Qred (likes2 32%nat 0%nat) = 1 /\ Qred (clip 32 likes2 32%nat 0%nat) = 0.
Proof. split; vm_compute; reflexivity. Qed.

(* A copy of "John" that agrees with it on rows 0..3 and is 1 elsewhere. *)
Definition john_junk : nat -> nat -> Q :=
  fun r c => if Nat.ltb r 4 then john r c else 1.

Example ex_john_junk_agrees_in_bounds :
  mat_eqb 4 1 john john_junk = true /\
  Qred (john 4%nat 0%nat) = 0 /\ Qred (john_junk 4%nat 0%nat) = 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Instance of A1-4: on the well-formed list the junk is not read. *)
Example ex_junk_invisible_when_well_formed :
  entries 2 (meaning dim2 tv_red
               [(nty, john_junk); (tv, likes2); (nty, mary)]) = [0; 1] /\
  entries 2 (meaning dim2 tv_red
               (clip_words dim2 [(nty, john); (tv, likes2); (nty, mary)]))
  = [0; 1].
Proof. split; vm_compute; reflexivity. Qed.

(* BOUNDARY for A1-4: without well-formedness the conclusion fails.  The
   two lists below agree in bounds, are both ill-formed for [tv_red], and
   the existing function returns different vectors. *)
Example ex_junk_leaks_when_ill_formed :
  entries 2 (meaning dim2 tv_red [(nty, john); (iv, sleeps)]) = [0; 0] /\
  entries 2 (meaning dim2 tv_red [(nty, john_junk); (iv, sleeps)]) = [3; 3].
Proof. split; vm_compute; reflexivity. Qed.

(* LIMIT of the wrapper: a type-correct list whose verb vector was written
   for another space is ACCEPTED.  [sleeps] was written for N(x)S (8 rows);
   tagged [tv] it is read on 32 rows.  The check is on declared types, not
   on the provenance of a vector (Part D addresses tabulated entries). *)
Example ex_limit_retagged_vector :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, m1); (tv, sleeps); (nty, m1)]) = Some [1; 1].
Proof. vm_compute; reflexivity. Qed.

(* ---- B.4  The transitive contraction, written independently -------------- *)

(* The contraction of the source (CSC10 section 4.1, printed p. 18): the
   j-th coordinate is  sum_{i,k} v_i * Psi_{ijk} * w_k,  with Psi laid out
   row-major on N (x) S (x) N.  No kron, mmul, eps, F or tensor_words. *)
Definition tv_contract (dim : basic -> nat) (v Psi w : nat -> nat -> Q)
  : nat -> nat -> Q :=
  fun j _ =>
    qsum (dim Bn) (fun i =>
      qsum (dim Bn) (fun k =>
        v i 0%nat *
        Psi (i * (dim Bs * dim Bn) + j * dim Bn + k)%nat 0%nat *
        w k 0%nat)).

(* CANDIDATE A1-8.  Prediction agreement with the source's closed form, for
   every dimension assignment and all three vectors. *)
Definition tv_closed_form_statement : Prop :=
  forall (dim : basic -> nat) (v Psi w : nat -> nat -> Q),
    mat_eq (dimT dim [s]) 1
      (meaning dim tv_red [(nty, v); (tv, Psi); (nty, w)])
      (tv_contract dim v Psi w).

Example ex_tv_closed_form_instances :
  mat_eqb 2 1 (meaning dim2 tv_red [(nty, john); (tv, likes2); (nty, mary)])
              (tv_contract dim2 john likes2 mary) = true /\
  mat_eqb 2 1 (meaning dim2 tv_red [(nty, m1); (tv, likes_g); (nty, f2)])
              (tv_contract dim2 m1 likes_g f2) = true /\
  mat_eqb 1 1 (meaning dim1 tv_red [(nty, john); (tv, likes1); (nty, mary)])
              (tv_contract dim1 john likes1 mary) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Reading the contraction by hand in the file's model: John = e_1,
   Mary = e_3, so coordinate j of the sentence is likes2 (1*8 + j*4 + 3). *)
Example ex_tv_by_hand :
  Qred (likes2 11%nat 0%nat) = 0 /\ Qred (likes2 15%nat 0%nat) = 1.
Proof. split; vm_compute; reflexivity. Qed.

(* The intransitive analogue: coordinate j is  sum_i v_i * Psi_{ij},  with
   Psi laid out row-major on N (x) S. *)
Definition iv_contract (dim : basic -> nat) (v Psi : nat -> nat -> Q)
  : nat -> nat -> Q :=
  fun j _ =>
    qsum (dim Bn) (fun i => v i 0%nat * Psi (i * dim Bs + j)%nat 0%nat).

(* CANDIDATE A1-18.  The header of DisCoCat.v (lines 58-60) announces closed
   forms for intransitive sentences; the file contains no such declaration.
   This is the statement that would back that sentence of the header. *)
Definition iv_closed_form_statement : Prop :=
  forall (dim : basic -> nat) (v Psi : nat -> nat -> Q),
    mat_eq (dimT dim [s]) 1
      (meaning dim iv_red [(nty, v); (iv, Psi)])
      (iv_contract dim v Psi).

Example ex_iv_closed_form_instance :
  mat_eqb 2 1 (meaning dim2 iv_red [(nty, john); (iv, sleeps)])
              (iv_contract dim2 john sleeps) = true.
Proof. vm_compute; reflexivity. Qed.

(* ---- B.5  Subject and object: the effect of argument order --------------- *)

(* Exchange the two noun indices of a verb tensor (a transposition). *)
Definition tv_swap (dim : basic -> nat) (Psi : nat -> nat -> Q)
  : nat -> nat -> Q :=
  fun r c =>
    Psi ((r mod dim Bn) * (dim Bs * dim Bn) +
         ((r / dim Bn) mod dim Bs) * dim Bn +
         r / (dim Bs * dim Bn))%nat c.

(* CANDIDATE A1-9.  Exchanging the subject and object vectors has exactly
   the effect of keeping them and transposing the verb. *)
Definition tv_argument_order_statement : Prop :=
  forall (dim : basic -> nat) (v Psi w : nat -> nat -> Q),
    mat_eq (dimT dim [s]) 1
      (meaning dim tv_red [(nty, w); (tv, Psi); (nty, v)])
      (meaning dim tv_red [(nty, v); (tv, tv_swap dim Psi); (nty, w)]).

(* CANDIDATE A1-10.  Hence for a verb that is symmetric in bounds the
   exchange changes nothing.  (Expected to follow from A1-9 and A1-4.) *)
Definition tv_symmetric_swap_statement : Prop :=
  forall (dim : basic -> nat) (v Psi w : nat -> nat -> Q),
    mat_eq (dimT dim tv) 1 Psi (tv_swap dim Psi) ->
    mat_eq (dimT dim [s]) 1
      (meaning dim tv_red [(nty, w); (tv, Psi); (nty, v)])
      (meaning dim tv_red [(nty, v); (tv, Psi); (nty, w)]).

(* An exchange that CHANGES the meaning: likes2 is not symmetric, John
   likes Mary is |1>, Mary likes John is |0>.  Both lists are well-formed. *)
Example ex_swap_changes_meaning :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, john); (tv, likes2); (nty, mary)]) = Some [0; 1] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, mary); (tv, likes2); (nty, john)]) = Some [1; 0] /\
  mat_eqb 32 1 likes2 (tv_swap dim2 likes2) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* An exchange that changes NOTHING although the verb is not symmetric:
   neither "m1 likes Mary" nor "Mary likes m1" holds in the model. *)
Example ex_swap_unchanged_asymmetric_verb :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, m1); (tv, likes2); (nty, mary)]) = Some [1; 0] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, mary); (tv, likes2); (nty, m1)]) = Some [1; 0].
Proof. split; vm_compute; reflexivity. Qed.

(* A symmetric verb, in the layout of likes2: "knows" holds of (m3, f4)
   and of (f4, m3).  Illustrative lexical data, not taken from a source. *)
Definition knows_rel (i k : nat) : bool :=
  (Nat.eqb i 1 && Nat.eqb k 3) || (Nat.eqb i 3 && Nat.eqb k 1).
Definition knows2 : nat -> nat -> Q :=
  fun r _ =>
    if Nat.eqb ((r / 4) mod 2)%nat
               (if knows_rel (r / 8)%nat (r mod 4)%nat then 1 else 0)%nat
    then 1 else 0.

(* An exchange that changes nothing because the verb is symmetric
   (an instance of A1-10). *)
Example ex_swap_unchanged_symmetric_verb :
  mat_eqb 32 1 knows2 (tv_swap dim2 knows2) = true /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, john); (tv, knows2); (nty, mary)]) = Some [0; 1] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 tv_red
       [(nty, mary); (tv, knows2); (nty, john)]) = Some [0; 1].
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Instance of A1-9 at the asymmetric verb. *)
Example ex_argument_order_instance :
  mat_eqb 2 1
    (meaning dim2 tv_red [(nty, mary); (tv, likes2); (nty, john)])
    (meaning dim2 tv_red [(nty, john); (tv, tv_swap dim2 likes2); (nty, mary)])
  = true.
Proof. vm_compute; reflexivity. Qed.

(* ---- B.6  Modifier: adjective + noun ------------------------------------- *)

(* The contraction for an adjective-noun phrase (Coecke, Grefenstette and
   Sadrzadeh 2013, section 4.2, printed p. 10-11): a matrix applied to a
   vector, the adjective laid out row-major on N (x) N. *)
Definition adj_apply (dim : basic -> nat) (A v : nat -> nat -> Q)
  : nat -> nat -> Q :=
  fun i _ =>
    qsum (dim Bn) (fun m => A (i * dim Bn + m)%nat 0%nat * v m 0%nat).

(* CANDIDATE A1-11.  Prediction agreement for the modifier reduction. *)
Definition adj_closed_form_statement : Prop :=
  forall (dim : basic -> nat) (A v : nat -> nat -> Q),
    mat_eq (dimT dim [n]) 1
      (meaning dim adj_red [(adjt, A); (nty, v)])
      (adj_apply dim A v).

(* Illustrative adjectives over N = Q^4 (basis order m1, m3, f2, f4); not
   taken from a source.  [male] is the projector onto span{m1, m3};
   [to_m1_from_m3] has the single non-zero entry (row 0, column 1). *)
Definition male : nat -> nat -> Q :=
  fun r _ =>
    if (Nat.eqb (r / 4) (r mod 4) && Nat.ltb (r / 4) 2)%bool then 1 else 0.
Definition to_m1_from_m3 : nat -> nat -> Q :=
  fun r _ => if Nat.eqb r 1 then 1 else 0.

Example ex_checked_adj_noun :
  option_map (entries 4)
    (checked_meaning basic_eqb dim2 adj_red [(adjt, male); (nty, john)])
  = Some [0; 1; 0; 0] /\
  option_map (entries 4)
    (checked_meaning basic_eqb dim2 adj_red [(adjt, male); (nty, mary)])
  = Some [0; 0; 0; 0].
Proof. split; vm_compute; reflexivity. Qed.

(* Which index of the adjective meets the noun: the SECOND (its n^l). *)
Example ex_adj_orientation :
  entries 4 (meaning dim2 adj_red [(adjt, to_m1_from_m3); (nty, john)])
  = [1; 0; 0; 0] /\
  entries 4 (meaning dim2 adj_red [(adjt, to_m1_from_m3); (nty, m1)])
  = [0; 0; 0; 0].
Proof. split; vm_compute; reflexivity. Qed.

Example ex_adj_closed_form_instances :
  mat_eqb 4 1 (meaning dim2 adj_red [(adjt, male); (nty, john)])
              (adj_apply dim2 male john) = true /\
  mat_eqb 4 1 (meaning dim2 adj_red [(adjt, to_m1_from_m3); (nty, john)])
              (adj_apply dim2 to_m1_from_m3 john) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* A sentence with a modified subject: n n^l n n^r s -> n n^r s -> s. *)
Definition adj_iv_red : Red [n; ladj n; n; radj n; s] [s] :=
  red_trans (red_tensor adj_red (red_refl iv)) iv_red.

Example ex_checked_adj_sentence :
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 adj_iv_red
       [(adjt, male); (nty, john); (iv, sleeps)]) = Some [0; 1] /\
  option_map (entries 2)
    (checked_meaning basic_eqb dim2 adj_iv_red
       [(adjt, male); (nty, m1); (iv, sleeps)]) = Some [1; 0].
Proof. split; vm_compute; reflexivity. Qed.

(* A modifier without its noun is rejected. *)
Example ex_reject_adj_without_noun :
  checked_meaning basic_eqb dim2 adj_red [(adjt, male)] = None /\
  checked_meaning basic_eqb dim2 adj_iv_red
    [(nty, john); (iv, sleeps)] = None.
Proof. split; vm_compute; reflexivity. Qed.

End Spec.

(* ========================================================================== *)
(*  Part C - the alternative design, for comparison only (NOT recommended)    *)
(* ========================================================================== *)

(* A lexical environment indexed by the list of word types.  The reduction
   handed to [env_meaning] must have source [concat ts], so a mismatched
   input is a type error of Rocq rather than a [None]. *)
Inductive LexEnv {B : Type} : list (Ty B) -> Type :=
| lex_nil : LexEnv []
| lex_cons (t : Ty B) (v : nat -> nat -> Q) {ts : list (Ty B)} :
    LexEnv ts -> LexEnv (t :: ts).

(* Its translation to the existing representation. *)
Fixpoint erase {B : Type} {ts : list (Ty B)} (L : LexEnv ts) : words B :=
  match L with
  | lex_nil => []
  | lex_cons t v L' => (t, v) :: erase L'
  end.

Definition env_meaning {B : Type} (dim : B -> nat) {ts : list (Ty B)}
  {q : Ty B} (d : Red (concat ts) q) (L : LexEnv ts) : nat -> nat -> Q :=
  meaning dim d (erase L).

(* CANDIDATE A1-12.  Every indexed environment erases to a well-formed
   word list ... *)
Definition erase_wf_statement : Prop :=
  forall (B : Type) (ts : list (Ty B)) (L : LexEnv ts),
    wf_words (concat ts) (erase L).

(* CANDIDATE A1-13.  ... and every word list is the erasure of one.  With
   A1-12: the two designs accept exactly the same inputs. *)
Definition erase_onto_statement : Prop :=
  forall (B : Type) (ws : words B),
    exists L : LexEnv (map fst ws), erase L = ws.

Module SpecEnv.
Import DisCoCat.Examples DisCoCat.ExModel.
Local Open Scope Q_scope.

Example ex_env_tv :
  entries 2
    (env_meaning dim2 (ts := [nty; tv; nty]) tv_red
       (lex_cons nty john (lex_cons tv likes2 (lex_cons nty mary lex_nil))))
  = [0; 1].
Proof. vm_compute; reflexivity. Qed.

(* The negative test of this design cannot be an [Example]: it is the
   failure of a term to type-check (see the probe file for the [Fail]). *)

End SpecEnv.

(* ========================================================================== *)
(*  Part D - OPTIONAL second layer: finite lexical entries                    *)
(* ========================================================================== *)

(* Translation of a finite coordinate list to the existing representation.
   [dflt] is the value returned outside the list. *)
Definition vec_of_list (dflt : Q) (l : list Q) : nat -> nat -> Q :=
  fun i _ => nth i l dflt.

Section Finite.

Variable B : Type.
Variable B_eqb : B -> B -> bool.
Variable dim : B -> nat.

(* A lexical entry: a pregroup type and finitely many coordinates. *)
Definition entry : Type := (Ty B * list Q)%type.

(* The entry has exactly as many coordinates as its type has dimensions. *)
Definition entry_okb (e : entry) : bool :=
  Nat.eqb (length (snd e)) (dimT dim (fst e)).

(* The translation to the existing representation ... *)
Definition to_words (dflt : Q) (es : list entry) : words B :=
  map (fun e => (fst e, vec_of_list dflt (snd e))) es.

(* ... and back: tabulate each vector inside the bounds of its tag, using
   the existing [entries]. *)
Definition tabulate (ws : words B) : list entry :=
  map (fun w => (fst w, entries (dimT dim (fst w)) (snd w))) ws.

Definition lexical_okb (p : Ty B) (es : list entry) : bool :=
  ty_eqb B_eqb (concat (map fst es)) p && forallb entry_okb es.

(* The finite wrapper: finite data in, finite data out. *)
Definition lexical_meaning {p q : Ty B} (d : Red p q) (es : list entry)
  : option (list Q) :=
  if lexical_okb p es
  then Some (entries (dimT dim q) (meaning dim d (to_words 0%Q es)))
  else None.

End Finite.

Arguments entry B : clear implicits.
Arguments entry_okb {B} dim e.
Arguments to_words {B} dflt es.
Arguments tabulate {B} dim ws.
Arguments lexical_okb {B} B_eqb dim p es.
Arguments lexical_meaning {B} B_eqb dim {p q} d es.

(* CANDIDATE A1-14.  On well-formed finite entries the default value is
   never read.  (Expected to follow from A1-4.) *)
Definition default_independence_statement : Prop :=
  forall (B : Type) (dim : B -> nat) (p q : Ty B) (d : Red p q)
         (es : list (entry B)) (c c' : Q),
    concat (map fst es) = p ->
    forallb (entry_okb dim) es = true ->
    mat_eq (dimT dim q) 1
      (meaning dim d (to_words c es)) (meaning dim d (to_words c' es)).

(* CANDIDATE A1-15.  Recovery: tabulating a vector and translating it back
   returns the vector, in bounds, whatever the default. *)
Definition tabulate_round_trip_statement : Prop :=
  forall (d : nat) (v : nat -> nat -> Q) (c : Q),
    mat_eq d 1 (vec_of_list c (entries d v)) v.

(* CANDIDATE A1-16.  Agreement through a translation that is NOT the
   identity: tabulate a well-formed word list, run the finite wrapper, and
   obtain exactly the reduced coordinates of the existing meaning.  The
   equality is Leibniz equality of finite lists of reduced rationals. *)
Definition lexical_meaning_agreement_statement : Prop :=
  forall (B : Type) (B_eqb : B -> B -> bool),
    B_eqb_correct B_eqb ->
    forall (dim : B -> nat) (p q : Ty B) (d : Red p q) (ws : words B),
      wf_words p ws ->
      lexical_meaning B_eqb dim d (tabulate dim ws)
      = Some (entries (dimT dim q) (meaning dim d ws)).

Module SpecFinite.
Import DisCoCat.Examples DisCoCat.ExModel.
Import Spec.
Local Open Scope Q_scope.

(* Nouns as four literal coordinates; the verb tabulated from likes2. *)
Definition john_e : entry basic := (nty, [0; 1; 0; 0]).
Definition mary_e : entry basic := (nty, [0; 0; 0; 1]).
Definition likes2_e : entry basic := (tv, entries 32 likes2).

Example ex_lexical_tv :
  lexical_meaning basic_eqb dim2 tv_red [john_e; likes2_e; mary_e]
  = Some [0; 1].
Proof. vm_compute; reflexivity. Qed.

(* Instance of A1-16. *)
Example ex_lexical_agreement_instance :
  lexical_meaning basic_eqb dim2 tv_red
    (tabulate dim2 [(nty, john); (tv, likes2); (nty, mary)])
  = Some (entries 2
            (meaning dim2 tv_red [(nty, john); (tv, likes2); (nty, mary)])).
Proof. vm_compute; reflexivity. Qed.

(* Negative tests that Part A cannot express: a coordinate is missing; the
   8-row vector of "sleeps" is offered as a transitive verb. *)
Example ex_reject_short_vector :
  lexical_meaning basic_eqb dim2 tv_red
    [(nty, [0; 1; 0]); likes2_e; mary_e] = None.
Proof. vm_compute; reflexivity. Qed.

Example ex_reject_retagged_vector :
  lexical_meaning basic_eqb dim2 tv_red
    [john_e; (tv, entries 8 sleeps); mary_e] = None.
Proof. vm_compute; reflexivity. Qed.

(* BOUNDARY for A1-14: with a too-short entry the default value is read. *)
Example ex_default_leaks_when_too_short :
  entries 2 (meaning dim2 tv_red
               (to_words 0 [(nty, [0; 1; 0; 0]); likes2_e; (nty, [0; 0; 0])]))
  = [0; 0] /\
  entries 2 (meaning dim2 tv_red
               (to_words 1 [(nty, [0; 1; 0; 0]); likes2_e; (nty, [0; 0; 0])]))
  = [0; 1].
Proof. split; vm_compute; reflexivity. Qed.

(* Instance of A1-14: on well-formed entries the default is invisible. *)
Example ex_default_invisible_when_well_formed :
  entries 2 (meaning dim2 tv_red (to_words 0 [john_e; likes2_e; mary_e]))
  = [0; 1] /\
  entries 2 (meaning dim2 tv_red (to_words 7 [john_e; likes2_e; mary_e]))
  = [0; 1].
Proof. split; vm_compute; reflexivity. Qed.

End SpecFinite.
