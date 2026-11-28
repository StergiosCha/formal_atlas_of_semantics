(* ========================================================================== *)
(*  A3_TTR_Dependent_spec.v                                                   *)
(*  STATEMENT SKELETON for candidate extension A3 (first-pass checkpoint,     *)
(*  14 November 2026).  NOT part of the repository.  NOT selected.            *)
(* ========================================================================== *)
(*
   STATUS
     A specification for the author to choose from.  Every candidate below
     is a [Definition ..._statement : Prop] (one of them, C4', is a Type).
     Such a definition only shows that the statement TYPE-CHECKS against
     the existing compiled modules: it is STATED, UNPROVED.  The only
     proofs in this file are four definitional checks and small closed
     Examples over one four-element signature, closed by computation and
     finite case analysis; they show concrete positive and negative
     behaviour and are not instances of a general theorem proved here.
     The file contains no Axiom, Parameter, Admitted or admit.

   QUESTION
     At a fixed TTR model, do the witnesses of a record type with ONE
     genuinely dependent field, [x : B, c : P(x)], correspond to dependent
     packages (Sigma) of the kind the MTT and Ranta encodings provide, by
     maps that RETAIN the evidence field which the existing subject
     projection (ttr.TTR_vs_MTT) erases?  Under which named conditions on
     models does the correspondence transport, and where do those
     conditions differ from the existing zero-arity contract?

   SOURCE FRAGMENT (paraphrased; locators in the dossier A3_ttr_dependent.md)
     Cooper 2023: section 1.4.3.1 (25)-(28), printed pp. 26-27; definition
       (49), printed pp. 35-36, repeated in Appendix A11.2, printed
       pp. 409-410: a record r is of the type obtained by adding a
       dependent field <l, <F, <pi_1..pi_m>>> to R iff r : R, r has a field
       <l, a>, the r.pi_i have the argument types of the type-valued
       function F, and a is of the type F(r.pi_1)...(r.pi_m).
     Cooper, Dobnik, Lappin and Larsson 2015: section 2, printed
       pp. 17-18, clause 3 of the compact definition which TTR.v
       transcribes: the same condition without the explicit clause on
       the types of the r.pi_i.
     Chatzikyriakidis and Luo 2020: section 2.2.2, printed pp. 30-32
       (Sigma types; record-style notation (2.8), (2.11)); section 6.2.4,
       printed p. 141 (a dependent record type with fields x and z).
     Ranta (title page of the scan: 1994): section 2.18, printed
       pp. 43-45 (Sigma rules); section 3.3, printed p. 64 (a bare element
       of a separated subset does not carry the proof; the Sigma element
       yields it as right projection); section 6.2, printed pp. 126-127
       (a text as a context and its instances).

   WHAT ALREADY EXISTS AND IS REUSED HERE (nothing below renames it)
     ttr.TTR                 of_ty / of_rty, path resolution (dependency by
                             reference), rlookup.
     ttr.TTR_Model           model, typing, record_typing, admissible.
     ttr.TTR_vs_MTT          individual (the noun type induced from a basic
                             extension); man (the ERASED unary predicate);
                             ptype_at_subject (the atomic case of C1 below).
     ttr.Witness_Contract    Fragment.code / sat / mtt_realization /
                             ranta_realization / preserves / reflects.  The
                             evidence fibre over a subject is, literally,
                             the existing zero-arity realization at the
                             model [fibre M d] defined below.
     mtt_ranta.MTT           strong_package, some, inter_cn.
     mtt_ranta.Ranta         some.

   COMPARISON-ADDED INFRASTRUCTURE (local to this comparison; it is not an
   ontology attributed to Cooper, to Chatzikyriakidis and Luo, or to Ranta)
     fibre, evidence_for, Noun, Ev, package, ranta_package, subject_cn,
     forget_evidence, the observation functions subject_of / evidence_of /
     subject / evidence, the record builders mk_record / to_record, the
     relations corresponds / same_fields / only_type_labels, and the model
     relations base_preserves / base_reflects / dep_preserves /
     dep_reflects.
*)

Require Import List Bool.
Require ttr.TTR ttr.TTR_Model ttr.TTR_vs_MTT ttr.Witness_Contract.
Require mtt_ranta.MTT mtt_ranta.Ranta.
Import ListNotations.

Module WC := Witness_Contract.Fragment.

(* ========================================================================== *)
(*  Part 1 - Definitions needed to state the candidates                       *)
(* ========================================================================== *)

Section Infrastructure.
Variables D Base Pred : Type.

(* The two labels of the fragment: the subject field and the evidence field. *)
Definition lx : TTR.label := 0.
Definition lc : TTR.label := 1.

(* ---- TTR side: the selected type codes (existing TTR.ty constructors) ---- *)

(* The type of the evidence field: a unary ptype whose argument is the PATH
   [lx] into the record being judged, or a binary meet of such types.  For
   [WC.atom p] this is Cooper's official dependent field
   <lambda v:B. p(v), <x>> in the path-argument rendering of TTR.v. *)
Fixpoint dep_ty (c : WC.code Pred) : TTR.ty Base Pred :=
  match c with
  | WC.atom p => TTR.TPty p [[lx]]
  | WC.meet a b => TTR.TMeet (dep_ty a) (dep_ty b)
  end.

(* The dependent record type [x : B, c : dep_ty c]. *)
Definition dep_rty (B : Base) (c : WC.code Pred) : TTR.rty Base Pred :=
  [(lx, TTR.TBase B); (lc, dep_ty c)].

(* ---- comparison-added: a model seen from a fixed subject ---- *)

(* [fibre M d] supplies d as the first argument of every predicate, so that a
   unary ptype about d in M is a zero-argument ptype in [fibre M d].  The
   existing zero-arity contract then applies to each fibre separately. *)
Definition fibre (M : TTR_Model.model D Base Pred) (d : D)
  : TTR_Model.model D Base Pred :=
  {| TTR_Model.basic_extension := TTR_Model.basic_extension M;
     TTR_Model.ptype_extension :=
       fun p ds v => TTR_Model.ptype_extension M p (d :: ds) v |}.

(* "w is evidence that the code c holds of the subject d in M": the existing
   zero-arity satisfaction, taken in the fibre over d. *)
Definition evidence_for (M : TTR_Model.model D Base Pred) (c : WC.code Pred)
  (d : D) (w : TTR.val D) : Prop :=
  WC.sat D Base Pred (fibre M d) c w.

(* ---- observations on records (proof-free and computable) ---- *)

Definition subject_of (r : TTR.rec D) : option D :=
  match TTR.rlookup r lx with
  | Some (TTR.VBase d) => Some d
  | _ => None
  end.

Definition evidence_of (r : TTR.rec D) : option (TTR.val D) :=
  TTR.rlookup r lc.

Definition mk_record (d : D) (w : TTR.val D) : TTR.rec D :=
  [(lx, TTR.VBase d); (lc, w)].

(* Records compared as finite maps from labels to values.  Association
   lists are finer than Cooper's records, which are sets of fields. *)
Definition same_fields (r r' : TTR.rec D) : Prop :=
  forall l, TTR.rlookup r l = TTR.rlookup r' l.

Definition only_type_labels (r : TTR.rec D) : Prop :=
  forall l, l <> lx -> l <> lc -> TTR.rlookup r l = None.

(* ---- MTT / Ranta side: the dependent package induced from the model ---- *)

(* The noun type induced from the basic type B: the EXISTING induced type
   [individual] of TTR_vs_MTT.  B need not be Cooper's type Ind. *)
Definition Noun (M : TTR_Model.model D Base Pred) (B : Base) : MTT.CN :=
  TTR_vs_MTT.individual D Base Pred M B.

(* The evidence family over a subject: the EXISTING zero-arity realization
   of Witness_Contract, taken in the fibre over that subject. *)
Definition Ev (M : TTR_Model.model D Base Pred) (B : Base) (c : WC.code Pred)
  (x : Noun M B) : Type :=
  WC.mtt_realization D Base Pred (fibre M (proj1_sig x)) c.

(* The dependent package: Sigma x : Noun. Ev(x), in the MTT encoding ... *)
Definition package (M : TTR_Model.model D Base Pred) (B : Base)
  (c : WC.code Pred) : Type :=
  MTT.strong_package (Noun M B) (Ev M B c).

(* ... and in the Ranta encoding (a context x : Noun, c : Ev(x), reified). *)
Definition ranta_package (M : TTR_Model.model D Base Pred) (B : Base)
  (c : WC.code Pred) : Type :=
  Ranta.some (Noun M B)
    (fun x => WC.ranta_realization D Base Pred (fibre M (proj1_sig x)) c).

(* The two carrier observations of a package.  [evidence] returns the TTR
   value stored as evidence, of the NON-dependent type TTR.val D; it is not
   the proof term that this value satisfies the ptype's extension. *)
Definition subject {M B c} (s : package M B c) : D := proj1_sig (projT1 s).
Definition evidence {M B c} (s : package M B c) : TTR.val D :=
  projT1 (projT2 s).

Definition to_record {M B c} (s : package M B c) : TTR.rec D :=
  mk_record (subject s) (evidence s).

(* The observation relation between a record and a package. *)
Definition corresponds {M B c} (r : TTR.rec D) (s : package M B c) : Prop :=
  subject_of r = Some (subject s) /\ evidence_of r = Some (evidence s).

(* The weak (proposition-valued, witness-erasing) reading. *)
Definition weak_reading (M : TTR_Model.model D Base Pred) (B : Base)
  (c : WC.code Pred) : Prop :=
  MTT.some (Noun M B) (fun x => exists w, evidence_for M c (proj1_sig x) w).

(* The middle observation level: the subjects for which evidence exists, as
   the EXISTING subset noun type of MTT.v (inter_cn: a Sigma whose second
   component is a proposition).  It keeps the subject and erases the evidence
   object.  The subject projection of the existing bridge lands here. *)
Definition subject_cn (M : TTR_Model.model D Base Pred) (B : Base)
  (c : WC.code Pred) : MTT.CN :=
  MTT.inter_cn (Noun M B)
    (fun x => exists w, evidence_for M c (proj1_sig x) w).

Definition forget_evidence {M B c} (s : package M B c) : subject_cn M B c :=
  exist _ (projT1 s) (ex_intro _ (projT1 (projT2 s)) (projT2 (projT2 s))).

(* ---- relations between two models ---- *)

(* A subject map g and an evidence map f.  The zero-arity contract has only
   f: its predicates take no arguments, so no subject map can be stated. *)
Definition base_preserves (M N : TTR_Model.model D Base Pred) (B : Base)
  (g : D -> D) : Prop :=
  forall d, TTR_Model.basic_extension M d B ->
            TTR_Model.basic_extension N (g d) B.

Definition base_reflects (M N : TTR_Model.model D Base Pred) (B : Base)
  (g : D -> D) : Prop :=
  forall d, TTR_Model.basic_extension N (g d) B ->
            TTR_Model.basic_extension M d B.

(* Fibrewise instances of the EXISTING preserves / reflects. *)
Definition dep_preserves (M N : TTR_Model.model D Base Pred) (g : D -> D)
  (f : TTR.val D -> TTR.val D) : Prop :=
  forall d, WC.preserves D Base Pred (fibre M d) (fibre N (g d)) f.

Definition dep_reflects (M N : TTR_Model.model D Base Pred) (g : D -> D)
  (f : TTR.val D -> TTR.val D) : Prop :=
  forall d, WC.reflects D Base Pred (fibre M d) (fibre N (g d)) f.

End Infrastructure.

Arguments dep_ty {Base Pred} c.
Arguments dep_rty {Base Pred} B c.
Arguments fibre {D Base Pred} M d.
Arguments evidence_for {D Base Pred} M c d w.
Arguments subject_of {D} r.
Arguments evidence_of {D} r.
Arguments mk_record {D} d w.
Arguments same_fields {D} r r'.
Arguments only_type_labels {D} r.
Arguments Noun {D Base Pred} M B.
Arguments Ev {D Base Pred} M B c x.
Arguments package {D Base Pred} M B c.
Arguments ranta_package {D Base Pred} M B c.
Arguments subject {D Base Pred M B c} s.
Arguments evidence {D Base Pred M B c} s.
Arguments to_record {D Base Pred M B c} s.
Arguments corresponds {D Base Pred M B c} r s.
Arguments weak_reading {D Base Pred} M B c.
Arguments subject_cn {D Base Pred} M B c.
Arguments forget_evidence {D Base Pred M B c} s.
Arguments base_preserves {D Base Pred} M N B g.
Arguments base_reflects {D Base Pred} M N B g.
Arguments dep_preserves {D Base Pred} M N g f.
Arguments dep_reflects {D Base Pred} M N g f.

(* ========================================================================== *)
(*  Part 2 - Candidate statements (STATED, UNPROVED)                          *)
(* ========================================================================== *)

(* C1.  Field-level adequacy (the central generic lemma).  When the record
   being judged has the individual d at the subject label, a value is of the
   dependent evidence type exactly when it satisfies the existing zero-arity
   contract in the fibre over d.  The atomic case is the existing
   TTR_vs_MTT.ptype_at_subject; the extension to meets is new. *)
Definition dep_field_adequacy_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred)
         (c : WC.code Pred) (r : TTR.rec D) (d : D) (v : TTR.val D),
    subject_of r = Some d ->
    (TTR_Model.typing M r v (dep_ty c) <-> evidence_for M c d v).

(* C2.  What it is for a record to be of the dependent type: the formal
   counterpart, for this fragment, of Cooper's clause for dependent fields.
   The right-hand side has the shape of a Sigma type. *)
Definition dep_record_characterization_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (r : TTR.rec D),
    TTR_Model.record_typing M r (dep_rty B c) <->
    exists d w, subject_of r = Some d /\
                TTR_Model.basic_extension M d B /\
                evidence_of r = Some w /\
                evidence_for M c d w.

(* C3.  Preservation, MTT/Ranta to TTR: every dependent package yields a
   record of the dependent record type.  A two-field, code-generic variant
   of the existing Shared_Examples.discourse_record_sound. *)
Definition package_to_record_sound_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (s : package M B c),
    TTR_Model.record_typing M (to_record s) (dep_rty B c).

(* C4.  Reflection with retention, TTR to MTT/Ranta: there is a map from
   records of the dependent type to dependent packages which keeps BOTH the
   subject and the evidence object.  New: the existing maps in this
   direction erase the evidence (TTR_vs_MTT.record_to_mtt), or work in one
   concrete model (TTR.Examples.ttr_to_mtt), or concern ptypes without a
   subject (Witness_Contract.Fragment.ttr_to_mtt). *)
Definition record_to_package_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred),
  exists of_record :
    (forall r : TTR.rec D,
       TTR_Model.record_typing M r (dep_rty B c) -> package M B c),
    forall r H, corresponds r (of_record r H).

(* C4'.  The same content as a TYPE: the map itself, in the style of the
   existing TTR.Examples.ttr_to_mtt.  This is the form recommended for an
   implementation; C4 is its propositional shadow, and an inhabitant of C4'
   yields C4.  It is a Type and not a Prop because its content is a
   function into packages, which an existential in Prop does not exhibit. *)
Definition record_to_package_computable_statement : Type :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (r : TTR.rec D),
    TTR_Model.record_typing M r (dep_rty B c) ->
    {s : package M B c | corresponds r s}.

(* C5.  Recovery (round trips at carrier observations).  For EVERY map that
   meets the specification in C4: package -> record -> package returns the
   same subject and the same evidence object, whichever typing derivation is
   supplied; record -> package -> record returns a record with the same
   values at the two labels of the type.  No equality of proof terms and no
   equality of packages is claimed. *)
Definition carrier_roundtrips_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred)
         (of_record : forall r : TTR.rec D,
            TTR_Model.record_typing M r (dep_rty B c) -> package M B c),
    (forall r H, corresponds r (of_record r H)) ->
    (forall (s : package M B c)
            (H : TTR_Model.record_typing M (to_record s) (dep_rty B c)),
       subject (of_record (to_record s) H) = subject s /\
       evidence (of_record (to_record s) H) = evidence s) /\
    (forall r H,
       TTR.rlookup (to_record (of_record r H)) lx = TTR.rlookup r lx /\
       TTR.rlookup (to_record (of_record r H)) lc = TTR.rlookup r lc).

(* C6.  The image of the package-to-record map, up to equality of fields:
   exactly the records of the type that have no field beyond the two labels
   of the type.  The analogue, for this map, of the existing
   Packages.image_exactly_aligned. *)
Definition image_up_to_fields_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (r : TTR.rec D),
    (exists s : package M B c, same_fields (to_record s) r) <->
    (TTR_Model.record_typing M r (dep_rty B c) /\ only_type_labels r).

(* C7.  Agreement of the inhabitation observations: the record type is
   witnessed, the dependent package type is inhabited, the subset noun type
   is inhabited, the weak existential holds.  The four agree on whether
   there is a witness and differ in what a witness retains.  At [WC.atom p]
   the equivalence of the first and the last is the two-field analogue of
   the existing TTR_vs_MTT.fixed_model_inhabitation. *)
Definition observation_ladder_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred),
    ((exists r : TTR.rec D, TTR_Model.record_typing M r (dep_rty B c)) <->
     inhabited (package M B c)) /\
    (inhabited (package M B c) <-> inhabited (subject_cn M B c)) /\
    (inhabited (subject_cn M B c) <-> weak_reading M B c).

(* C8.  Retention: the package-to-record map identifies two packages exactly
   when they have the same subject and the same evidence object.  It loses
   proof terms only. *)
Definition retention_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (s1 s2 : package M B c),
    to_record s1 = to_record s2 <->
    (subject s1 = subject s2 /\ evidence s1 = evidence s2).

(* C9.  Transport across models.  Preservation needs a subject map g with
   base-type preservation, and evidence preservation fibrewise ALONG g. *)
Definition dep_transport_statement : Prop :=
  forall (D Base Pred : Type) (M N : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (g : D -> D) (f : TTR.val D -> TTR.val D),
    base_preserves M N B g -> dep_preserves M N g f ->
    forall (r : TTR.rec D) (d : D) (w : TTR.val D),
      TTR_Model.record_typing M r (dep_rty B c) ->
      subject_of r = Some d -> evidence_of r = Some w ->
      TTR_Model.record_typing N (mk_record (g d) (f w)) (dep_rty B c).

(* C10.  Reflection across models, on the image of the two maps. *)
Definition dep_reflection_statement : Prop :=
  forall (D Base Pred : Type) (M N : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (g : D -> D) (f : TTR.val D -> TTR.val D),
    base_reflects M N B g -> dep_reflects M N g f ->
    forall (d : D) (w : TTR.val D),
      TTR_Model.record_typing N (mk_record (g d) (f w)) (dep_rty B c) ->
      TTR_Model.record_typing M (mk_record d w) (dep_rty B c).

(* C11.  Agreement of inhabitation across models.  Sufficient conditions,
   not a minimality claim.  Surjectivity of the SUBJECT map is a hypothesis
   with no counterpart in the existing whole_carrier_inhabitation. *)
Definition dep_whole_carrier_inhabitation_statement : Prop :=
  forall (D Base Pred : Type) (M N : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (g : D -> D) (f : TTR.val D -> TTR.val D),
    base_preserves M N B g -> base_reflects M N B g ->
    dep_preserves M N g f -> dep_reflects M N g f ->
    (forall d', exists d, g d = d') ->
    (forall v, exists w, f w = v) ->
    ((exists r : TTR.rec D, TTR_Model.record_typing M r (dep_rty B c)) <->
     (exists r : TTR.rec D, TTR_Model.record_typing N r (dep_rty B c))).

(* C12.  A named model condition.  In a model that is admissible for an
   arity assigning [B] to p, evidence for p about d already makes d a
   B-individual, so the basic-type check on the subject field is implied.
   Cooper 2023 (49) states explicitly that the argument found at the path
   has the argument type.  The 2015 compact definition transcribed by TTR.v
   does not state it, the judgement of TTR.v does not check it, and TTR.v
   delegates arities to TTR_Model.admissible.  Admissibility is the
   condition under which the judgement and the 2023 clause agree. *)
Definition admissible_subject_typing_statement : Prop :=
  forall (D Base Pred : Type) (arity : Pred -> list Base)
         (M : TTR_Model.model D Base Pred) (B : Base) (p : Pred),
    TTR_Model.admissible D Base Pred arity M -> arity p = [B] ->
    forall r : TTR.rec D,
      TTR_Model.record_typing M r (dep_rty B (WC.atom p)) <->
      exists d w, subject_of r = Some d /\ evidence_of r = Some w /\
                  TTR_Model.ptype_extension M p [d] w.

(* C13.  The fragment lies outside the existing zero-arity contract: no
   dependent evidence type is the image of a zero-arity code, and in the
   empty ambient record used by the existing Fragment.ttr_adequacy no value
   is of a dependent evidence type. *)
Definition dep_code_outside_zero_arity_statement : Prop :=
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred)
         (c : WC.code Pred),
    (forall c' : WC.code Pred,
       @dep_ty Base Pred c <> WC.ttr_code Base Pred c') /\
    (forall w : TTR.val D, ~ TTR_Model.typing M [] w (dep_ty c)).

(* ========================================================================== *)
(*  Part 3 - Definitional checks (closed by reflexivity)                      *)
(* ========================================================================== *)

(* The MTT and the Ranta package are the same Coq type.  This restates, for
   the new type, what MTT_vs_Ranta.strong_some_agree and
   Fragment.mtt_ranta_roundtrips already record; it is not a new result. *)
Example packages_convertible :
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred),
    package M B c = ranta_package M B c.
Proof. reflexivity. Qed.

(* At an atomic code the weak reading IS the existing erased predicate of
   TTR_vs_MTT; the erasing bridge is the weak end of the same ladder. *)
Example weak_reading_is_existing_erasure :
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (p : Pred),
    weak_reading M B (WC.atom p) =
    MTT.some (TTR_vs_MTT.individual D Base Pred M B)
             (TTR_vs_MTT.man D Base Pred M B p).
Proof. reflexivity. Qed.

(* The evidence fibre unfolds to the unary ptype extension at the subject. *)
Example evidence_for_atom :
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (p : Pred)
         (d : D) (w : TTR.val D),
    evidence_for M (WC.atom p) d w = TTR_Model.ptype_extension M p [d] w.
Proof. reflexivity. Qed.

(* The package-to-record map exposes both observations, by computation. *)
Example to_record_observations :
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (s : package M B c),
    subject_of (to_record s) = Some (subject s) /\
    evidence_of (to_record s) = Some (evidence s).
Proof. intros; split; reflexivity. Qed.

(* Forgetting the evidence keeps the subject, by computation. *)
Example forget_evidence_keeps_subject :
  forall (D Base Pred : Type) (M : TTR_Model.model D Base Pred) (B : Base)
         (c : WC.code Pred) (s : package M B c),
    proj1_sig (proj1_sig (forget_evidence s)) = subject s.
Proof. reflexivity. Qed.

(* ========================================================================== *)
(*  Part 4 - Closed examples: two individuals, the predicate true of one      *)
(* ========================================================================== *)

Module Two.

(* Two individuals and two events.  One basic type for each sort; one
   predicate, "run", whose arity is one individual. *)
Inductive Dom : Set := ann | bob | e1 | e2.
Inductive BaseT : Set := b_ind | b_evt.
Inductive PredT : Set := run.

Definition arity (_ : PredT) : list BaseT := [b_ind].

(* A model from two Boolean tables: who is an individual, and which value
   witnesses that the predicate holds of which argument. *)
Definition mk (ind : Dom -> bool) (runs : Dom -> Dom -> bool)
  : TTR_Model.model Dom BaseT PredT :=
  {| TTR_Model.basic_extension := fun d b =>
       match b with
       | b_ind => ind d = true
       | b_evt => ind d = false
       end;
     TTR_Model.ptype_extension := fun (_ : PredT) ds v =>
       match ds, v with
       | [d], TTR.VBase e => runs d e = true
       | _, _ => False
       end |}.

Definition is_ind (d : Dom) : bool :=
  match d with ann | bob => true | e1 | e2 => false end.
Definition is_evt (d : Dom) : bool := negb (is_ind d).

(* M_ann: ann runs, witnessed by e1 and by e2; bob does not run. *)
Definition M_ann : TTR_Model.model Dom BaseT PredT :=
  mk is_ind (fun d e => match d with ann => is_evt e | _ => false end).

(* M_bob: bob runs, witnessed by e1 and by e2; ann does not run. *)
Definition M_bob : TTR_Model.model Dom BaseT PredT :=
  mk is_ind (fun d e => match d with bob => is_evt e | _ => false end).

(* M_none: nobody runs. *)
Definition M_none : TTR_Model.model Dom BaseT PredT :=
  mk is_ind (fun _ _ => false).

(* M_shift: the ptype assignment of M_ann, but ann is no longer classified as
   an individual.  Not admissible for [arity]. *)
Definition M_shift : TTR_Model.model Dom BaseT PredT :=
  mk (fun d => match d with bob => true | _ => false end)
     (fun d e => match d with ann => is_evt e | _ => false end).

(* "An individual runs": [x : Ind, c : run(x)]. *)
Definition T : TTR.rty BaseT PredT := dep_rty b_ind (WC.atom run).

Definition r_ann_e1 : TTR.rec Dom := mk_record ann (TTR.VBase e1).
Definition r_ann_e2 : TTR.rec Dom := mk_record ann (TTR.VBase e2).
Definition r_bob_e1 : TTR.rec Dom := mk_record bob (TTR.VBase e1).
(* r_ann_e1 with one more field, and with its two fields in the other order. *)
Definition r_extra : TTR.rec Dom := r_ann_e1 ++ [(2, TTR.VBase bob)].
Definition r_swapped : TTR.rec Dom := [(lc, TTR.VBase e1); (lx, TTR.VBase ann)].

Definition swap (d : Dom) : Dom :=
  match d with ann => bob | bob => ann | e => e end.
Definition bob_to_ann (d : Dom) : Dom :=
  match d with bob => ann | e => e end.

(* E0.  M_ann is admissible for [arity]; M_shift is not. *)
Example M_ann_admissible : TTR_Model.admissible Dom BaseT PredT arity M_ann.
Proof.
  split.
  - intros d; destruct d;
      [exists b_ind | exists b_ind | exists b_evt | exists b_evt]; reflexivity.
  - intros p ds v; destruct ds as [|d [|d' ds']]; cbn; try tauto.
    destruct v as [e | rr]; [|tauto].
    destruct d; cbn; intros H; try discriminate H.
    repeat constructor.
Qed.

Example M_shift_not_admissible :
  ~ TTR_Model.admissible Dom BaseT PredT arity M_shift.
Proof.
  intros [_ H].
  specialize (H run [ann] (TTR.VBase e1) eq_refl).
  inversion H as [|? ? ? ? Hbad _]; discriminate Hbad.
Qed.

(* E1.  THE DEPENDENCY MATTERS.  The same evidence object e1 makes a record
   of type T with subject ann and fails to with subject bob, although bob is
   an individual.  The type of the evidence field depends on the subject
   field.  No zero-arity satisfaction [WC.sat M c w] can behave so: it has
   no subject to depend on. *)
Example dependency_matters :
  TTR_Model.record_typing M_ann r_ann_e1 T /\
  ~ TTR_Model.record_typing M_ann r_bob_e1 T /\
  TTR_Model.basic_extension M_ann bob b_ind.
Proof.
  cbn; repeat split; try reflexivity.
  intros [_ [H _]]; discriminate H.
Qed.

(* E2.  WHAT THE SUBJECT PROJECTION LOSES.  Two records of type T with the
   same subject and different evidence objects: the erasing projection of
   the existing TTR_vs_MTT bridge identifies them. *)
Example subject_projection_loses_evidence :
  TTR_Model.record_typing M_ann r_ann_e1 T /\
  TTR_Model.record_typing M_ann r_ann_e2 T /\
  subject_of r_ann_e1 = subject_of r_ann_e2 /\
  evidence_of r_ann_e1 <> evidence_of r_ann_e2.
Proof. cbn; repeat split; try reflexivity; discriminate. Qed.

(* E3.  THE RICHER MAP RETAINS IT, and the loss is a property of projecting,
   on either side.  Two dependent packages map to the two records of E2; they
   have the same first projection and different evidence objects, and
   forgetting the evidence sends both to the same element of the noun type. *)
Definition s_ann_e1 : package M_ann b_ind (WC.atom run) :=
  existT _ (exist _ ann eq_refl) (existT _ (TTR.VBase e1) eq_refl).
Definition s_ann_e2 : package M_ann b_ind (WC.atom run) :=
  existT _ (exist _ ann eq_refl) (existT _ (TTR.VBase e2) eq_refl).

Example packages_retain_evidence :
  to_record s_ann_e1 = r_ann_e1 /\ to_record s_ann_e2 = r_ann_e2 /\
  corresponds r_ann_e1 s_ann_e1 /\ corresponds r_ann_e2 s_ann_e2 /\
  ~ corresponds r_ann_e1 s_ann_e2 /\
  subject s_ann_e1 = subject s_ann_e2 /\
  evidence s_ann_e1 <> evidence s_ann_e2 /\
  proj1_sig (forget_evidence s_ann_e1) = proj1_sig (forget_evidence s_ann_e2).
Proof.
  repeat split; try reflexivity; try discriminate.
  intros [_ H]; discriminate H.
Qed.

(* E4.  WHAT THE RICHER MAP STILL DOES NOT RECOVER.  A record of type T may
   have further fields.  r_extra is of type T and agrees with r_ann_e1 on
   both labels of the type, yet no package maps to it, even up to equality of
   fields.  Sigma types have no counterpart of this. *)
Example extra_field_outside_image :
  TTR_Model.record_typing M_ann r_extra T /\
  corresponds r_extra s_ann_e1 /\
  ~ same_fields r_ann_e1 r_extra /\
  ~ (exists s : package M_ann b_ind (WC.atom run),
       same_fields (to_record s) r_extra).
Proof.
  repeat split; try reflexivity.
  - intros H; specialize (H 2); discriminate H.
  - intros [s H]; specialize (H 2); discriminate H.
Qed.

(* E5.  Field order is an artefact of association lists.  r_swapped has the
   same fields as r_ann_e1 and is a different list; this is why C5 and C6
   compare lookups and not lists. *)
Example field_order_is_a_list_artefact :
  TTR_Model.record_typing M_ann r_swapped T /\
  same_fields r_ann_e1 r_swapped /\
  r_ann_e1 <> r_swapped.
Proof.
  repeat split; try reflexivity; try discriminate.
  intros [|[|l]]; reflexivity.
Qed.

(* E6.  TRANSPORT NEEDS A SUBJECT MAP.  M_ann and M_bob both witness T, and
   the hypothesis of the EXISTING zero-arity transport holds for the identity
   map (vacuously: neither model has zero-argument evidence).  The record of
   E1 nevertheless is not of type T in M_bob, and the identity pair does not
   preserve.  Exchanging the two individuals does. *)
Example zero_arity_preservation_does_not_transport :
  WC.preserves Dom BaseT PredT M_ann M_bob (fun w => w) /\
  TTR_Model.record_typing M_ann r_ann_e1 T /\
  TTR_Model.record_typing M_bob r_bob_e1 T /\
  ~ TTR_Model.record_typing M_bob r_ann_e1 T /\
  ~ dep_preserves M_ann M_bob (fun d => d) (fun w => w) /\
  dep_preserves M_ann M_bob swap (fun w => w) /\
  base_preserves M_ann M_bob b_ind swap.
Proof.
  split; [intros p w H; destruct H|].
  split; [cbn; repeat split; reflexivity|].
  split; [cbn; repeat split; reflexivity|].
  split; [cbn; intros [_ [H _]]; discriminate H|].
  split.
  - intros H; specialize (H ann run (TTR.VBase e1) eq_refl); discriminate H.
  - split.
    + intros d p w; destruct d; destruct w as [e | rr]; cbn; intros H;
        (exact H || discriminate H || destruct H).
    + intros d; destruct d; cbn; intros H; (exact H || discriminate H).
Qed.

(* E7.  SURJECTIVITY OF THE SUBJECT MAP CANNOT BE DROPPED IN C11.  From
   M_none to M_bob, the subject map bob_to_ann and the identity on evidence
   satisfy all four preservation and reflection hypotheses, and the evidence
   map is surjective; bob is outside the image of the subject map.  T is
   witnessed in M_bob and by no two-field record in M_none. *)
Example subject_surjectivity_needed :
  base_preserves M_none M_bob b_ind bob_to_ann /\
  base_reflects M_none M_bob b_ind bob_to_ann /\
  dep_preserves M_none M_bob bob_to_ann (fun w => w) /\
  dep_reflects M_none M_bob bob_to_ann (fun w => w) /\
  (forall v : TTR.val Dom, exists w, (fun w => w) w = v) /\
  ~ (exists d, bob_to_ann d = bob) /\
  TTR_Model.record_typing M_bob r_bob_e1 T /\
  (forall d w, ~ TTR_Model.record_typing M_none (mk_record d w) T).
Proof.
  split; [intros d; destruct d; cbn; intros H; (exact H || discriminate H)|].
  split; [intros d; destruct d; cbn; intros H; (exact H || discriminate H)|].
  split; [intros d p w; destruct w as [e | rr]; cbn; intros H;
            (discriminate H || destruct H)|].
  split; [intros d p w; destruct d; destruct w as [e | rr]; cbn; intros H;
            (discriminate H || destruct H)|].
  split; [intros v; exists v; reflexivity|].
  split; [intros [d H]; destruct d; discriminate H|].
  split; [cbn; repeat split; reflexivity|].
  intros d w [_ [H _]]; cbn in H.
  destruct w as [e | rr]; [discriminate H | destruct H].
Qed.

(* E8.  BASE-TYPE PRESERVATION CANNOT BE DROPPED IN C9, AND ADMISSIBILITY
   MATTERS FOR SOURCE FIDELITY.  M_shift has the ptype assignment of M_ann,
   so the identity pair preserves evidence; ann is not an individual there,
   so r_ann_e1 stops being of type T.  In M_shift the record IS of the type
   [x : Evt, c : run(x)], although the arity of run asks for an individual:
   on an inadmissible model the judgement of TTR.v accepts a record that
   the clause of Cooper 2023 (49) for dependent fields would reject. *)
Example base_preservation_needed :
  dep_preserves M_ann M_shift (fun d => d) (fun w => w) /\
  ~ base_preserves M_ann M_shift b_ind (fun d => d) /\
  TTR_Model.record_typing M_ann r_ann_e1 T /\
  ~ TTR_Model.record_typing M_shift r_ann_e1 T /\
  TTR_Model.record_typing M_shift r_ann_e1 (dep_rty b_evt (WC.atom run)).
Proof.
  split; [intros d p w H; exact H|].
  split; [intros H; specialize (H ann eq_refl); discriminate H|].
  split; [cbn; repeat split; reflexivity|].
  split; [cbn; intros [H _]; discriminate H|].
  cbn; repeat split; reflexivity.
Qed.

(* E9.  THE ADMISSIBILITY HYPOTHESIS OF C12 CANNOT BE DROPPED.  In M_shift
   the right-hand side of C12 holds of r_ann_e1 (there is evidence that run
   holds of its subject) while the left-hand side fails (E8). *)
Example admissibility_needed_for_C12 :
  ~ TTR_Model.record_typing M_shift r_ann_e1 T /\
  (exists d w, subject_of r_ann_e1 = Some d /\ evidence_of r_ann_e1 = Some w /\
               TTR_Model.ptype_extension M_shift run [d] w).
Proof.
  split; [cbn; intros [H _]; discriminate H|].
  exists ann, (TTR.VBase e1); repeat split; reflexivity.
Qed.

End Two.

(* ========================================================================== *)
(*  Part 5 - What compiling this file shows                                   *)
(* ========================================================================== *)
(* Each candidate is a well-typed proposition (C4' a well-typed type).  This
   is all that is claimed for the candidates: none of them is proved in this
   file. *)
Check dep_field_adequacy_statement.
Check dep_record_characterization_statement.
Check package_to_record_sound_statement.
Check record_to_package_statement.
Check record_to_package_computable_statement.
Check carrier_roundtrips_statement.
Check image_up_to_fields_statement.
Check observation_ladder_statement.
Check retention_statement.
Check dep_transport_statement.
Check dep_reflection_statement.
Check dep_whole_carrier_inhabitation_statement.
Check admissible_subject_typing_statement.
Check dep_code_outside_zero_arity_statement.

(* The closed examples are proved, with no assumptions. *)
Print Assumptions packages_convertible.
Print Assumptions weak_reading_is_existing_erasure.
Print Assumptions evidence_for_atom.
Print Assumptions to_record_observations.
Print Assumptions forget_evidence_keeps_subject.
Print Assumptions Two.M_ann_admissible.
Print Assumptions Two.M_shift_not_admissible.
Print Assumptions Two.dependency_matters.
Print Assumptions Two.subject_projection_loses_evidence.
Print Assumptions Two.packages_retain_evidence.
Print Assumptions Two.extra_field_outside_image.
Print Assumptions Two.field_order_is_a_list_artefact.
Print Assumptions Two.zero_arity_preservation_does_not_transport.
Print Assumptions Two.subject_surjectivity_needed.
Print Assumptions Two.base_preservation_needed.
Print Assumptions Two.admissibility_needed_for_C12.
