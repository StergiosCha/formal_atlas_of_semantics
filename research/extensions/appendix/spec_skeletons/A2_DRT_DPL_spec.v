(* ========================================================================== *)
(*  A2_DRT_DPL_spec.v  --  STATEMENT SKELETON for candidate extension A2       *)
(*  (one dynamic-semantics bridge: DRT to DPL).  14 November 2026.             *)
(* ========================================================================== *)
(*
   STATUS.  This file is a specification for the author to select from.  It is
   NOT part of the Formal Atlas and proves no theorem of it.  It contains
     - the new definitions needed to state the candidates,
     - each candidate as   Definition <name>_statement : Prop := ...
       (STATED, UNPROVED: a statement that type-checks is not a theorem),
     - closed Examples proved by computation (reflexivity) only.
   It contains no Axiom, Parameter, Admitted or admit.

   It compiles against the existing module dynamic.DPL (atlas/dynamic/DPL.v at
   revision 78404c4c), whose signatures, models, total assignments, terms,
   formulas and relational semantics are reused UNCHANGED:
     signature, term, form, model, G, tval, Rel, rel_eq, sem, sat_set,
     true_wrt, dif, condition, equiv, AQV, FV, term_vars,
     and the example objects Sigma_ex, M_bool, M_boolQ, g0, h1, Px, Qx,
     Sigma_dk, M_dk, farmer_x, donkey_y, own_xy, beat_xy, dk2.

   SOURCES (printed page / PDF page; see the dossier A2_drt_dpl.md, section 4)
     [GS91]  Groenendijk & Stokhof 1991, Dynamic Predicate Logic, Linguistics
             and Philosophy 14(1):39-100, PUBLISHED version, section 4.2
             "DPL and DRT", pp. 76-83 (PDF pp. 38-45): Definition 25
             (DRT-syntax), 26 (DRT-semantics), 27 (truth), 28 (DRT-to-DPL
             translation), Facts 25-27.
     [K81]   Kamp 1981, A Theory of Truth and Semantic Representation, in the
             2013 Brill reprint (printed pp. 329-369): Definitions 4-5
             (truth, verification), construction rules CR 1-CR 5.
     [KGR11] Kamp, van Genabith & Reyle 2011, Discourse Representation Theory,
             Handbook of Philosophical Logic vol. 15, section 3.1,
             pp. 145-150: Definitions 2-12.  A LATER formulation; used only
             in Part D and marked there.

   PARTS
     A  The DRS language of [GS91] Def. 25, its semantics (Def. 26-27), the
        translation (Def. 28), and the interpretation-preservation candidates.
     B  Boundary and negative examples as concrete terms.
     C  The reverse direction (DPL to DRT): candidates from a small
        investigation.
     D  A SEPARATE candidate: total-assignment semantics against
        partial-embedding verification.
*)

Require Import List Arith Bool.
Import ListNotations.
Require Import dynamic.DPL.

(* ========================================================================== *)
(*  Part A -- the DRS language, its semantics, the translation                *)
(* ========================================================================== *)

(* [GS91] Def. 25 (DRT-syntax), p. 76-77.  Conditions and DRSs are defined by
   simultaneous recursion; a DRS prefixes k >= 0 variables to n >= 0
   conditions.  Variables are DPL.v's [Var]; terms are DPL.v's [term]. *)
Inductive cond (Σ : signature) : Type :=
| CAtom : Pred Σ -> list (term Σ) -> cond Σ          (* clause 1 *)
| CEq   : term Σ -> term Σ -> cond Σ                 (* clause 2 *)
| CNeg  : drs Σ -> cond Σ                            (* clause 3 *)
| COr   : drs Σ -> drs Σ -> cond Σ                   (* clause 4 *)
| CImp  : drs Σ -> drs Σ -> cond Σ                   (* clause 5 *)
with drs (Σ : signature) : Type :=
| Box   : list Var -> list (cond Σ) -> drs Σ.        (* clause 6 *)
Arguments CAtom {Σ} _ _.
Arguments CEq   {Σ} _ _.
Arguments CNeg  {Σ} _.
Arguments COr   {Σ} _ _.
Arguments CImp  {Σ} _ _.
Arguments Box   {Σ} _ _.

Definition universe {Σ} (K : drs Σ) : list Var :=
  match K with Box xs _ => xs end.

(* "h[x1...xk]g" of [GS91] Def. 26 clause 6: h differs from g at most in
   x1...xk.  ADDED INFRASTRUCTURE (DPL.v has only the one-variable [dif]).
   [difs] iterates DPL.v's [dif]; for the empty list it is identity of
   assignments, which is the source's own gloss ("h[ ]g means the same as
   h = g", p. 78).  This choice is what lets the candidates below be stated
   without functional extensionality; [dif_out] is the pointwise reading. *)
Fixpoint difs {D : Type} (xs : list Var) (h g : Assign D) : Prop :=
  match xs with
  | []       => h = g
  | x :: xs' => exists k, dif x k g /\ difs xs' h k
  end.

Definition dif_out {D : Type} (xs : list Var) (h g : Assign D) : Prop :=
  forall y, ~ In y xs -> h y = g y.

Section AllAt.
  Context {A : Type} (P : A -> Prop).
  (* P holds of every member of the list (the "&...&" of Def. 26 clause 6). *)
  Fixpoint all_at (l : list A) : Prop :=
    match l with
    | []      => True
    | a :: l' => P a /\ all_at l'
    end.
End AllAt.

(* [GS91] Def. 26 (DRT-semantics), p. 77.  Models, assignments and term
   values "are the same as those for DPL" (p. 77): DPL.v's [model], [G],
   [tval].  Conditions denote sets of assignments; DRSs denote relations
   between assignments, <g,h> read as "h is a verifying embedding of the DRS
   with respect to g". *)
Fixpoint csem {Σ} (M : model Σ) (c : cond Σ) : G M -> Prop :=
  match c with
  | CAtom R ts => fun g => F_pred M R (map (tval M g) ts)
  | CEq t1 t2  => fun g => tval M g t1 = tval M g t2
  | CNeg K     => fun g => ~ exists h, dsem M K g h
  | COr K1 K2  => fun g => exists h, dsem M K1 g h \/ dsem M K2 g h
  | CImp K1 K2 => fun g => forall h, dsem M K1 g h -> exists k, dsem M K2 h k
  end
with dsem {Σ} (M : model Σ) (K : drs Σ) : Rel (G M) :=
  match K with
  | Box xs cs => fun g h => difs xs h g /\ all_at (fun c => csem M c h) cs
  end.

(* [GS91] Def. 27 (Truth in DRT), p. 77. *)
Definition drs_true {Σ} (M : model Σ) (K : drs Σ) (g : G M) : Prop :=
  exists h, dsem M K g h.

(* ADDED INFRASTRUCTURE.  Def. 25 clause 6 allows n = 0 conditions, but the
   target of Def. 28 clause 6 is a conjunction "t1 /\ ... /\ tn" and DPL
   (Def. 1) has no empty conjunction.  [dpl_top] is a closed DPL formula
   whose meaning is the identity relation in every model. *)
Definition dpl_top {Σ} : form Σ := All 0 (Eq (TVar 0) (TVar 0)).

Fixpoint conjs {Σ} (φs : list (form Σ)) : form Σ :=
  match φs with
  | []       => dpl_top
  | [φ]      => φ
  | φ :: φs' => Conj φ (conjs φs')
  end.

Fixpoint exs {Σ} (xs : list Var) (φ : form Σ) : form Σ :=
  match xs with
  | []       => φ
  | x :: xs' => Ex x (exs xs' φ)
  end.

(* [GS91] Def. 28 (DRT-to-DPL translation), p. 78; the source writes a
   dagger.  The unbracketed conjunction of clause 6 is nested to the right. *)
Fixpoint tr_c {Σ} (c : cond Σ) : form Σ :=
  match c with
  | CAtom R ts => Atom R ts
  | CEq t1 t2  => Eq t1 t2
  | CNeg K     => Neg (tr_d K)
  | COr K1 K2  => Disj (tr_d K1) (tr_d K2)
  | CImp K1 K2 => Impl (tr_d K1) (tr_d K2)
  end
with tr_d {Σ} (K : drs Σ) : form Σ :=
  match K with
  | Box xs cs => exs xs (conjs (map tr_c cs))
  end.

(* The positive fragment (first checkpoint): atomic and identity conditions
   only, under a universe.  A computable test. *)
Definition positive_c {Σ} (c : cond Σ) : bool :=
  match c with
  | CAtom _ _ | CEq _ _ => true
  | _ => false
  end.
Definition positive_d {Σ} (K : drs Σ) : bool :=
  match K with Box _ cs => forallb positive_c cs end.

Example positive_examples :
  positive_d (Box [0] [@CAtom Σ_ex Pe [TVar 0]; @CAtom Σ_ex Qe [TVar 0]]) = true /\
  positive_d (Box [] [CNeg (Box [0] [@CAtom Σ_ex Pe [TVar 0]])]) = false.
Proof. split; reflexivity. Qed.

(* -------------------------------------------------------------------------- *)
(*  Candidate statements, Part A                                              *)
(* -------------------------------------------------------------------------- *)

(* A0.  First checkpoint: interpretation preservation on the positive
   fragment.  Agreement is on the whole input-output relation. *)
Definition drt_dpl_positive_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ),
    positive_d K = true ->
    forall g h : G M, dsem M K g h <-> sem M (tr_d K) g h.

(* A1.  [GS91] Fact 25, clause 1: for a condition, the DRT truth set is the
   DPL satisfaction set of its translation. *)
Definition drt_dpl_cond_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (c : cond Σ) (g : G M),
    csem M c g <-> sat_set M (tr_c c) g.

(* A2.  [GS91] Fact 25, clause 2: for a DRS, the verifying-embedding relation
   is the DPL meaning of its translation -- same inputs, same OUTPUTS. *)
Definition drt_dpl_drs_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ),
    rel_eq (dsem M K) (sem M (tr_d K)).

(* A3.  The relational content of A1: the translation of a condition denotes
   exactly the identity relation restricted to the DRT truth set (it is a
   test whose test set is the truth set).  A3 implies A1. *)
Definition drt_dpl_cond_test_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (c : cond Σ) (g h : G M),
    sem M (tr_c c) g h <-> (h = g /\ csem M c g).

(* A4.  Truth agreement ([GS91] p. 78, first paragraph); a corollary of A2. *)
Definition drt_dpl_truth_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ) (g : G M),
    drs_true M K g <-> true_wrt M (tr_d K) g.

(* A5.  [GS91] Fact 26, in list form: the translated condition list of a DRS
   is a DPL-condition in the sense of DPL.v's [condition] (Def. 12). *)
Definition fact26_statement : Prop :=
  forall (Σ : signature) (cs : list (cond Σ)),
    condition (conjs (map tr_c cs)).

(* A6.  [GS91] Fact 27: for DPL-conditions, the satisfaction set of a
   conjunction is the intersection of the satisfaction sets. *)
Definition fact27_statement : Prop :=
  forall (Σ : signature) (φ ψ : form Σ),
    condition φ -> condition ψ ->
    forall (M : model Σ) (g : G M),
      sat_set M (Conj φ ψ) g <-> (sat_set M φ g /\ sat_set M ψ g).

(* A7.  The two readings of "h[x1...xk]g" agree for a non-empty universe;
   for the empty universe the pointwise reading is weaker than identity
   unless assignments are extensional. *)
Definition difs_pointwise_statement : Prop :=
  forall (D : Type) (xs : list Var) (h g : Assign D),
    (difs xs h g -> dif_out xs h g) /\
    (xs <> [] -> dif_out xs h g -> difs xs h g).

(* A8.  The universe of a DRS is exactly the list of actively quantifying
   variables (DPL.v's AQV, [GS91] Def. 16) of its translation.  With A2 and
   DPL.v's fact9 this confines the difference between input and output to
   the universe. *)
Definition aqv_translation_statement : Prop :=
  forall (Σ : signature) (K : drs Σ), AQV (tr_d K) = universe K.

(* ========================================================================== *)
(*  Part B -- boundary and negative examples, as concrete terms               *)
(* ========================================================================== *)

(* DPL.v's example vocabulary: Pe, Qe one-place, Re2 two-place; x is 0. *)
Definition cP (v : Var) : cond Σ_ex := @CAtom Σ_ex Pe [TVar v].
Definition cQ (v : Var) : cond Σ_ex := @CAtom Σ_ex Qe [TVar v].

(* B1.  The source's own examples (p. 78). *)
Definition K_px_qx : drs Σ_ex := Box [0] [cP 0; cQ 0].          (* [x][Px,Qx] *)
Example tr_K_px_qx : tr_d K_px_qx = (∃' 0 , (Px ∧' Qx))%dpl.
Proof. reflexivity. Qed.

(* B2.  Empty universe, one condition: the DRS [ ][Px] discussed on p. 78
   translates to the atomic formula itself. *)
Definition K_test : drs Σ_ex := Box [] [cP 0].                  (* [ ][Px] *)
Example tr_K_test : tr_d K_test = Px.
Proof. reflexivity. Qed.
Example aqv_K_test : AQV (tr_d K_test) = [].
Proof. reflexivity. Qed.

(* B3.  Empty universe AND no conditions; and the DRS [x][ ] that the source
   itself uses on p. 82.  Both need the added [dpl_top]. *)
Definition K_empty : drs Σ_ex := Box [] [].                     (* [ ][ ] *)
Definition K_x_only : drs Σ_ex := Box [0] [].                   (* [x][ ] *)
Example tr_K_empty : tr_d K_empty = dpl_top.
Proof. reflexivity. Qed.
Example tr_K_x_only : tr_d K_x_only = (∃' 0 , dpl_top)%dpl.
Proof. reflexivity. Qed.
Example fv_dpl_top : FV (@dpl_top Σ_ex) = [] /\ AQV (@dpl_top Σ_ex) = [].
Proof. split; reflexivity. Qed.

(* B4.  A referent introduced inside a NEGATED DRS is unavailable afterwards.
   [ ][ not [ ][ not [x][Px] ], Qx ]  --  "It is not the case that no P
   exists.  It is Q."  The translation has no active quantifier (so by
   DPL.v's fact9 no output differs from its input) and the x of Qx is free. *)
Definition K_negneg : drs Σ_ex :=
  Box [] [CNeg (Box [] [CNeg (Box [0] [cP 0])]); cQ 0].
Example tr_K_negneg :
  tr_d K_negneg = ((¬' (¬' (∃' 0 , Px))) ∧' Qx)%dpl.
Proof. reflexivity. Qed.
Example aqv_K_negneg : AQV (tr_d K_negneg) = [].
Proof. reflexivity. Qed.
Example fv_K_negneg : FV (tr_d K_negneg) = [0].
Proof. reflexivity. Qed.
(* Contrast: without the negations the referent is active and binds Qx. *)
Example aqv_K_px_qx : AQV (tr_d K_px_qx) = [0] /\ FV (tr_d K_px_qx) = [].
Proof. split; reflexivity. Qed.
(* B4a.  The semantic face of B4, in DPL.v's model M_bool (P and Q hold of
   true only) at the input g0 (every variable false): [x][Px,Qx] is true,
   the doubly negated variant is not, because its Qx reads the input x. *)
Definition referent_under_negation_statement : Prop :=
  drs_true M_bool K_px_qx g0 /\ ~ drs_true M_bool K_negneg g0.

(* B5.  A referent introduced in an ANTECEDENT DRS is available in the
   consequent and unavailable after the conditional.
   [ ][ [x][Px] => [ ][Qx] ]  and  [ ][ [x][Px] => [ ][Qx] , Qx ]. *)
Definition K_cond : drs Σ_ex :=
  Box [] [CImp (Box [0] [cP 0]) (Box [] [cQ 0])].
Definition K_cond_then : drs Σ_ex :=
  Box [] [CImp (Box [0] [cP 0]) (Box [] [cQ 0]); cQ 0].
Example tr_K_cond : tr_d K_cond = ((∃' 0 , Px) →' Qx)%dpl.
Proof. reflexivity. Qed.
Example fv_K_cond : FV (tr_d K_cond) = [] /\ AQV (tr_d K_cond) = [].
Proof. split; reflexivity. Qed.
Example fv_K_cond_then :
  FV (tr_d K_cond_then) = [0] /\ AQV (tr_d K_cond_then) = [].
Proof. split; reflexivity. Qed.
(* B5a.  The semantic face of B5: the truth of the second DRS depends on the
   value the INPUT gives to x (true at h1, where x is true; not at g0). *)
Definition referent_in_antecedent_statement : Prop :=
  drs_true M_bool K_cond_then h1 /\ ~ drs_true M_bool K_cond_then g0.

(* B6.  A reused variable.  The inner universe re-declares x; under the
   total-assignment semantics the inner x SHADOWS the outer one (the
   reassignment reading), exactly as in the DPL translation.  [K_renamed]
   is the same DRS with the inner referent renamed to a fresh y. *)
Definition K_reuse : drs Σ_ex :=
  Box [0] [cP 0; CImp (Box [0] [cQ 0]) (Box [] [cP 0])].
Definition K_renamed : drs Σ_ex :=
  Box [0] [cP 0; CImp (Box [1] [cQ 1]) (Box [] [cP 0])].
Example tr_K_reuse :
  tr_d K_reuse = (∃' 0 , (Px ∧' ((∃' 0 , Qx) →' Px)))%dpl.
Proof. reflexivity. Qed.
(* B6a.  In M_boolQ (P holds of true only, Q of false only) renaming the
   reused referent changes the truth value: the consequent Px is about the
   inner x in K_reuse and about the outer x in K_renamed. *)
Definition reuse_changes_truth_statement : Prop :=
  ~ drs_true M_boolQ K_reuse (g0 : G M_boolQ) /\
  drs_true M_boolQ K_renamed (g0 : G M_boolQ).

(* B7.  Cross-sentential anaphora: "A man walks.  He talks."  The DRS for the
   two-sentence discourse (shape (1c) of [GS91] p. 80), its translation
   (shape (1a)), and the compositional DPL rendering (shape (1b)). *)
Inductive pred_mw : Type := man | walk | talk.
Definition Σ_mw : signature :=
  {| Pred := pred_mw; arity := fun _ => 1; Const := Empty_set |}.
Definition man_x  : form Σ_mw := @Atom Σ_mw man  [TVar 0].
Definition walk_x : form Σ_mw := @Atom Σ_mw walk [TVar 0].
Definition talk_x : form Σ_mw := @Atom Σ_mw talk [TVar 0].

Definition K_mw : drs Σ_mw :=
  Box [0] [@CAtom Σ_mw man [TVar 0]; @CAtom Σ_mw walk [TVar 0];
           @CAtom Σ_mw talk [TVar 0]].
Definition dpl_mw : form Σ_mw := ((∃' 0 , (man_x ∧' walk_x)) ∧' talk_x)%dpl.

Example tr_K_mw : tr_d K_mw = (∃' 0 , (man_x ∧' (walk_x ∧' talk_x)))%dpl.
Proof. reflexivity. Qed.
(* The translation is not the DPL rendering syntactically ... *)
Example tr_K_mw_differs :
  match tr_d K_mw, dpl_mw with
  | Ex _ _, Conj _ _ => True
  | _, _ => False
  end.
Proof. exact I. Qed.

(* B7a.  ... but the two are DPL-equivalent (Egli's theorem and associativity
   of conjunction, both already in DPL.v). *)
Definition anaphora_translation_equiv_statement : Prop :=
  equiv (tr_d K_mw) dpl_mw.

(* B7b.  The example carried through the DRS semantics: outputs and truth
   conditions over an arbitrary model of the vocabulary. *)
Definition M_mw (Dm : Type) (d0 : Dm) (Mn Wk Tk : Dm -> Prop) : model Σ_mw :=
  @Build_model Σ_mw Dm d0 (fun e : Empty_set => match e with end)
    (fun R ds => match R, ds with
                 | man,  [a] => Mn a
                 | walk, [a] => Wk a
                 | talk, [a] => Tk a
                 | _, _      => False
                 end).

Definition anaphora_outputs_statement : Prop :=
  forall (Dm : Type) (d0 : Dm) (Mn Wk Tk : Dm -> Prop)
         (g h : G (M_mw Dm d0 Mn Wk Tk)),
    dsem (M_mw Dm d0 Mn Wk Tk) K_mw g h <->
    ((forall v, v <> 0 -> h v = g v) /\ Mn (h 0) /\ Wk (h 0) /\ Tk (h 0)).

Definition anaphora_dpl_agreement_statement : Prop :=
  forall (Dm : Type) (d0 : Dm) (Mn Wk Tk : Dm -> Prop),
    rel_eq (dsem (M_mw Dm d0 Mn Wk Tk) K_mw) (sem (M_mw Dm d0 Mn Wk Tk) dpl_mw).

(* B8.  The donkey conditional of DPL.v.  The DRS of shape (3c) of [GS91]
   p. 80 translates to shape (3d), which is not DPL.v's [dk2] syntactically
   (the antecedent quantifiers are prefixed, not nested). *)
Definition K_dk2 : drs Σ_dk :=
  Box [] [CImp (Box [0; 1] [@CAtom Σ_dk farmer [TVar 0];
                            @CAtom Σ_dk donkey [TVar 1];
                            @CAtom Σ_dk own [TVar 0; TVar 1]])
               (Box [] [@CAtom Σ_dk beat [TVar 0; TVar 1]])].
Example tr_K_dk2 :
  tr_d K_dk2 =
  ((∃' 0 , (∃' 1 , (farmer_x ∧' (donkey_y ∧' own_xy)))) →' beat_xy)%dpl.
Proof. reflexivity. Qed.
Example fv_K_dk2 : FV (tr_d K_dk2) = [] /\ FV dk2 = [].
Proof. split; reflexivity. Qed.

Definition donkey_truth_statement : Prop :=
  forall (Dm : Type) (d0 : Dm) (Fa Dk : Dm -> Prop) (Ow Bt : Dm -> Dm -> Prop)
         (g : G (M_dk Dm d0 Fa Dk Ow Bt)),
    drs_true (M_dk Dm d0 Fa Dk Ow Bt) K_dk2 g <->
    (forall a b, Fa a -> Dk b -> Ow a b -> Bt a b).

(* Instances of A8 on the examples above. *)
Example aqv_universe_examples :
  AQV (tr_d K_mw) = universe K_mw /\ AQV (tr_d K_dk2) = universe K_dk2 /\
  AQV (tr_d K_reuse) = universe K_reuse /\ AQV (tr_d K_empty) = universe K_empty.
Proof. repeat split; reflexivity. Qed.

(* B9.  Negative tests for the observation relation of A2 (same DRS, a DPL
   formula that is NOT its translation).
   (a) A misplaced quantifier: Px /\ exists x Qx does not have the meaning
       of [x][Px,Qx].
   (b) Agreement on outputs is strictly stronger than agreement on truth:
       the double negation of the translation has the same truth conditions
       as the DRS in M_bool at every input, but not the same relation. *)
Definition misplaced_quantifier_statement : Prop :=
  ~ rel_eq (dsem M_bool K_px_qx) (sem M_bool (Px ∧' (∃' 0 , Qx))%dpl).

Definition outputs_stronger_than_truth_statement : Prop :=
  (forall g : G M_bool,
     drs_true M_bool K_px_qx g <->
     true_wrt M_bool (¬' (¬' (tr_d K_px_qx)))%dpl g) /\
  ~ rel_eq (dsem M_bool K_px_qx)
           (sem M_bool (¬' (¬' (tr_d K_px_qx)))%dpl).

(* ========================================================================== *)
(*  Part C -- the reverse direction (DPL to DRT)                              *)
(* ========================================================================== *)

(* C1.  Every DRS meaning is "output-reflexive": a verifying embedding h of
   K with respect to g is also one with respect to itself. *)
Definition drs_output_reflexive_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ) (g h : G M),
    dsem M K g h -> dsem M K h h.

(* C2.  A DPL formula whose meaning, in one fixed model, is the meaning of NO
   DRS: Qx /\ exists x Px in DPL.v's M_boolQ (the pattern of the source's own
   example "Px /\ exists x Qx", p. 83).  This rules out every translation,
   compositional or not, that preserves meanings strictly. *)
Definition dpl_not_drs_expressible_statement : Prop :=
  forall K : drs Σ_ex,
    ~ rel_eq (dsem M_boolQ K) (sem M_boolQ (Qx ∧' (∃' 0 , Px))%dpl).

(* C3.  A structurally recursive candidate for the truth-preserving
   translation the source asserts to exist (p. 82) but does not define.
   [d2k φ κs] is a DRS intended to be true at g iff φ has an output from g
   at which all the conditions κs hold.  [closed K] is the condition "K is
   true here" (the empty DRS as antecedent); no variable is renamed. *)
Definition closed {Σ} (K : drs Σ) : cond Σ := CImp (Box [] []) K.

Fixpoint d2k {Σ} (φ : form Σ) (κs : list (cond Σ)) : drs Σ :=
  match φ with
  | Atom R ts  => Box [] (CAtom R ts :: κs)
  | Eq t1 t2   => Box [] (CEq t1 t2 :: κs)
  | Neg φ1     => Box [] (CNeg (d2k φ1 []) :: κs)
  | Disj φ1 φ2 => Box [] (COr (d2k φ1 []) (d2k φ2 []) :: κs)
  | Impl φ1 φ2 => Box [] (CNeg (d2k φ1 [CNeg (d2k φ2 [])]) :: κs)
  | All x φ1   => Box [] (CImp (Box [x] []) (d2k φ1 []) :: κs)
  | Conj φ1 φ2 => d2k φ1 [closed (d2k φ2 κs)]
  | Ex x φ1    => match d2k φ1 κs with Box ys cs => Box (x :: ys) cs end
  end.

Definition dpl_drt_truth_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (φ : form Σ) (g : G M),
    drs_true M (d2k φ []) g <-> true_wrt M φ g.

(* The translation of the inexpressible formula of C2 is a test: it keeps the
   truth conditions and drops the output. *)
Example d2k_qx_expx :
  d2k (Qx ∧' (∃' 0 , Px))%dpl [] = Box [] [cQ 0; closed (Box [0] [cP 0])].
Proof. reflexivity. Qed.
(* On an existential prefix over tests it keeps the referent. *)
Example d2k_expx_qx :
  d2k ((∃' 0 , Px) ∧' Qx)%dpl [] = Box [0] [cP 0; closed (Box [] [cQ 0])].
Proof. reflexivity. Qed.

(* C4.  Inexpressibility must not be read off the failure of one algorithm.
   The source's SECOND illustration (p. 83), exists x Px /\ exists x Qx,
   which its normal-form algorithm can only treat by renaming, does have a
   DRS with exactly its meaning in every model: [x][Qx, closed [x][Px]]. *)
Definition K_second : drs Σ_ex := Box [0] [cQ 0; closed (Box [0] [cP 0])].
Definition second_example_expressible_statement : Prop :=
  forall M : model Σ_ex,
    rel_eq (dsem M K_second) (sem M ((∃' 0 , Px) ∧' (∃' 0 , Qx))%dpl).

(* ========================================================================== *)
(*  Part D -- SEPARATE candidate: total assignments against partial           *)
(*  embeddings                                                                *)
(* ========================================================================== *)
(*
   [GS91] p. 77 replaces DRT's partial embeddings by total assignments and
   remarks that nothing of principle depends on the choice.  The candidate
   below turns that remark into a statement with explicit side conditions.

   The partial-embedding semantics is written in the input/output style of
   [KGR11] Def. 10 (a LATER formulation).  For DRSs whose only complex
   conditions are conditionals it is [K81] Def. 5 read with the stored
   functions united into one (the reading announced at [K81] pp. 363-364);
   [K81] itself has no negation, no disjunction and no identity between two
   referents.  Everything in this Part is comparison infrastructure.
*)

(* Partial assignments (embeddings); None = undefined. *)
Definition PAssign (D : Type) : Type := Var -> option D.
Definition pempty {D : Type} : PAssign D := fun _ => None.   (* Lambda *)

(* The domain of g is (the set of members of) b. *)
Definition pdom_is {D : Type} (b : list Var) (g : PAssign D) : Prop :=
  forall v, g v <> None <-> In v b.

(* h extends g to the referents xs: h agrees with g where g is defined, and
   Dom(h) = Dom(g) u xs  ([KGR11] p. 147-148). *)
Definition pext {D : Type} (xs : list Var) (g h : PAssign D) : Prop :=
  (forall v d, g v = Some d -> h v = Some d) /\
  (forall v, h v <> None <-> (g v <> None \/ In v xs)).

(* The total assignment a extends the partial assignment g. *)
Definition textends {D : Type} (a : Assign D) (g : PAssign D) : Prop :=
  forall v d, g v = Some d -> a v = d.

Definition ptval {Σ} (M : model Σ) (g : PAssign (dom M)) (t : term Σ)
  : option (dom M) :=
  match t with
  | TVar v => g v
  | TCon c => Some (F_con M c)
  end.

(* Verification by partial embeddings.  Atomic conditions require their
   referents to be defined. *)
Fixpoint pcsem {Σ} (M : model Σ) (c : cond Σ) : PAssign (dom M) -> Prop :=
  match c with
  | CAtom R ts => fun g =>
      exists ds, map (ptval M g) ts = map Some ds /\ F_pred M R ds
  | CEq t1 t2  => fun g =>
      exists d, ptval M g t1 = Some d /\ ptval M g t2 = Some d
  | CNeg K     => fun g => ~ exists h, pdsem M K g h
  | COr K1 K2  => fun g => (exists h, pdsem M K1 g h) \/ (exists h, pdsem M K2 g h)
  | CImp K1 K2 => fun g => forall m, pdsem M K1 g m -> exists k, pdsem M K2 m k
  end
with pdsem {Σ} (M : model Σ) (K : drs Σ)
  : PAssign (dom M) -> PAssign (dom M) -> Prop :=
  match K with
  | Box xs cs => fun g h => pext xs g h /\ all_at (fun c => pcsem M c h) cs
  end.

(* The side condition, computable.  [wf_d b K] holds iff, relative to the
   already available referents b,
     (proper) every referent used in a condition is available where it is
              used: it is in b or in an enclosing or antecedent universe;
     (fresh)  no universe re-declares a referent that is available there.
   Proper: [KGR11] Def. 3-4, [K81] rule CR 3.  Fresh: [KGR11] Def. 6
   ("pure"), [K81] rules CR 2 and CR 5 (a NEW element of V). *)
Definition memb (v : Var) (l : list Var) : bool :=
  if in_dec Nat.eq_dec v l then true else false.
Definition subsetb (l b : list Var) : bool := forallb (fun v => memb v b) l.
Definition disjointb (l b : list Var) : bool :=
  forallb (fun v => negb (memb v b)) l.

Fixpoint wf_c {Σ} (b : list Var) (c : cond Σ) : bool :=
  match c with
  | CAtom _ ts => subsetb (flat_map term_vars ts) b
  | CEq t1 t2  => subsetb (term_vars t1 ++ term_vars t2) b
  | CNeg K     => wf_d b K
  | COr K1 K2  => wf_d b K1 && wf_d b K2
  | CImp K1 K2 => wf_d b K1 && wf_d (b ++ universe K1) K2
  end
with wf_d {Σ} (b : list Var) (K : drs Σ) : bool :=
  match K with
  | Box xs cs => disjointb xs b && forallb (wf_c (b ++ xs)) cs
  end.

(* D1.  Agreement on OUTPUTS.  For a proper and fresh DRS, a partial input g
   with domain b and any total assignment a extending g: the partial
   verifying embeddings of K with respect to g are exactly the restrictions,
   to b together with the universe of K, of the total outputs of K from a. *)
Definition partial_total_agreement_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ) (b : list Var)
         (g : PAssign (dom M)) (a : G M),
    wf_d b K = true -> pdom_is b g -> textends a g ->
    forall h : PAssign (dom M),
      pdsem M K g h <->
      (pdom_is (b ++ universe K) h /\
       exists h' : G M, dsem M K a h' /\ textends h' h).

(* D2.  Agreement on truth; in particular (b = [], g = pempty) truth of a
   proper DRS in the sense of [K81] Def. 4 and [KGR11] Def. 11 coincides
   with truth in the sense of [GS91] Def. 27 at EVERY total assignment. *)
Definition partial_total_truth_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ) (b : list Var)
         (g : PAssign (dom M)) (a : G M),
    wf_d b K = true -> pdom_is b g -> textends a g ->
    ((exists h, pdsem M K g h) <-> drs_true M K a).

Definition proper_drs_truth_statement : Prop :=
  forall (Σ : signature) (M : model Σ) (K : drs Σ) (a : G M),
    wf_d [] K = true ->
    ((exists h, pdsem M K pempty h) <-> drs_true M K a).

(* D3.  Boundary: FRESHNESS cannot be dropped.
   (a) The closed DRS K_reuse of B6 is proper but re-declares x.  In M_boolQ
       it is verified by a partial embedding of the empty one (the inner
       re-declaration cannot move x, so the antecedent is never verified),
       but it is not true under the total semantics (B6a).
   (b) [x][Qx] evaluated where x is already in use and carries true: the
       total semantics reassigns x and the DRS is true; a partial embedding
       must keep x and the DRS is not verified. *)
Definition freshness_needed_statement : Prop :=
  (exists h, pdsem M_boolQ K_reuse pempty h) /\
  ~ drs_true M_boolQ K_reuse (g0 : G M_boolQ).

Definition K_qx : drs Σ_ex := Box [0] [cQ 0].                    (* [x][Qx] *)
Definition g_x_true : PAssign (dom M_boolQ) :=
  fun v => if Nat.eqb v 0 then Some true else None.
Example wf_K_qx_fresh : wf_d [] K_qx = true.
Proof. reflexivity. Qed.
Example wf_K_qx_reused : wf_d [0] K_qx = false.
Proof. reflexivity. Qed.
Definition reuse_at_input_statement : Prop :=
  drs_true M_boolQ K_qx (h1 : G M_boolQ) /\
  ~ exists h, pdsem M_boolQ K_qx g_x_true h.

(* D4.  Boundary: PROPERNESS cannot be dropped.  [ ][Px] with x undeclared:
   the total semantics reads x off the input assignment; no partial
   embedding extending the empty one verifies it. *)
Example wf_K_test_improper : wf_d [] K_test = false.
Proof. reflexivity. Qed.
Example wf_K_test_proper_given_x : wf_d [0] K_test = true.
Proof. reflexivity. Qed.
Definition properness_needed_statement : Prop :=
  drs_true M_bool K_test (h1 : G M_bool) /\
  ~ exists h, pdsem M_bool K_test pempty h.

(* The side condition on the examples of Part B. *)
Example wf_examples :
  wf_d [] K_px_qx = true /\ wf_d [] K_cond = true /\
  wf_d [] K_negneg = false /\ wf_d [] K_cond_then = false /\
  wf_d [] K_reuse = false /\ wf_d [] K_renamed = true /\
  wf_d [] K_mw = true /\ wf_d [] K_dk2 = true.
Proof. repeat split; reflexivity. Qed.

(* ========================================================================== *)
(*  End of A2_DRT_DPL_spec.v                                                  *)
(* ========================================================================== *)
