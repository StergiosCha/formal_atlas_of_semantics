(* OI2. Statement checkpoint, Rocq 8.20.1.
   Oikonomou, Detecting variable force in imperatives, NLLT 41, 1201-1256.
   Do the two positions of only with existential closure have distinct
   predictions? Section 3.1 supplies the LFs. Section 5 supplies the domain.
   General *_statement terms name propositions. All Examples are closed. *)
Require Import AB1_Alternatives_spec.
Set Implicit Arguments.

Definition possible {W : Type} (domain p : W -> Prop) :=
  exists w, domain w /\ p w.
Definition necessary {W : Type} (domain p : W -> Prop) :=
  forall w, domain w -> p w.

(* Section 5.2, pp. 1229-1231, (65)-(70). Inputs are resolved for a fixed
   speaker, addressee, utterance world and time. Separate the condition
   on beliefs from the desire restriction so both can be audited. *)
Definition uncertain {W : Type} (belief p : W -> Prop) :=
  possible belief (fun w => ~ p w) /\ possible belief p.
Definition mood_imp {W : Type} (desire belief p : W -> Prop) : packet W :=
  {| presupposition := fun w => desire w /\ uncertain belief p;
     assertion := p |}.
Definition bare_force {W : Type} (m : packet W) :=
  possible (presupposition m) (assertion m).
(* Section 5.3, pp. 1233-34, (74)-(76). This is the raw restricted
   universal. An empty domain gives vacuous truth, not felicity. *)
Definition definitely_force {W : Type} (m : packet W) :=
  necessary (presupposition m) (assertion m).
Definition definitely_implies_bare_statement : Prop :=
  forall (W : Type) (m : packet W), (exists w, presupposition m w) ->
    definitely_force m -> bare_force m.

(* Section 3.1.3, pp. 1214-15. The prejacent is presupposed. Competitors
   index the proper alternatives (square and triangular in (27)).
   Indexing distinguishes nominal alternatives without deciding equality
   of intensions. Each Section 3 scope comparison holds its domain fixed. *)
Definition horn_only {I W : Type} (prejacent : W -> Prop)
    (competitor : I -> Prop) (alternative : I -> W -> Prop) : packet W :=
  {| presupposition := prejacent;
     assertion := fun w => forall i, competitor i -> ~ alternative i w |}.

Section Scope.
Context {W I : Type}.
Variable domain : W -> Prop.
Variable round_p : W -> Prop.
Variable competitor : I -> Prop.
Variable paint : I -> W -> Prop.
Definition local_only := horn_only round_p competitor paint.
(* The at-issue clauses of printed (28a,b). *)
Definition narrow_at_issue := possible domain (assertion local_only).
Definition wide_at_issue := forall i, competitor i -> ~ possible domain (paint i).

(* Our joint-witness test for a locally supported prejacent. Display both
   layers rather than attributing a projection rule to (28a). For wide
   scope the presupposed prejacent is the modal proposition itself. *)
Definition narrow_supported := possible domain (defined_true local_only).
Definition wide_supported := possible domain round_p /\ wide_at_issue.
Definition universal_wide_supported :=
  necessary domain round_p /\ forall i, competitor i -> ~ necessary domain (paint i).

Definition wide_implies_narrow_statement : Prop := wide_supported -> narrow_supported.
Definition common_observation_statement : Prop :=
  (forall i, competitor i ->
     forall u v, domain u -> domain v -> paint i u -> paint i v) ->
  (narrow_supported <-> wide_supported).
End Scope.

(* Paper's LF inventory for focus fronting, (11)-(14), (27), pp. 1208-10,
   1215. An input to the semantics, not a syntactic derivation or a
   categorical claim about speakers' acceptance in a dialogue. *)
Inductive position := InSitu | Fronted.
Inductive scope := BelowModal | AboveModal.
Definition licensed (pos : position) (s : scope) : Prop :=
  match pos, s with Fronted, BelowModal => False | _, _ => True end.
Definition form_supported {W I : Type} (d p : W -> Prop) (c : I -> Prop)
    (a : I -> W -> Prop) pos :=
  exists s, licensed pos s /\
    match s with BelowModal => narrow_supported d p c a
               | AboveModal => wide_supported d p c a end.

Module Tables.
Inductive world := RoundOnly | RoundAndSquare | TriangleOnly | NothingPainted.
Inductive rival := Square | Triangle.
Definition competitors (_ : rival) := True.
Definition round_p w := match w with RoundOnly | RoundAndSquare => True | _ => False end.
Definition paint i w : Prop :=
  match i, w with Square, RoundAndSquare | Triangle, TriangleOnly => True | _, _ => False end.
Definition mixed w := w = RoundOnly \/ w = RoundAndSquare.
Definition strict w := w = RoundOnly.
Definition all_worlds (_ : world) := True.

Example same_permission_different_scopes :
  narrow_supported mixed round_p competitors paint /\
  ~ wide_supported mixed round_p competitors paint.
Proof.
  split.
  - exists RoundOnly. split. { left. reflexivity. }
    split. { exact I. } intros i _. destruct i; cbn; tauto.
  - intros [_ exclude]. apply (exclude Square I). exists RoundAndSquare.
    split. { right. reflexivity. } exact I.
Qed.

Example same_facts_fronted_versus_in_situ :
  form_supported mixed round_p competitors paint InSitu /\
  ~ form_supported mixed round_p competitors paint Fronted.
Proof.
  split. { exists BelowModal. split; [exact I | exact (proj1 same_permission_different_scopes)]. }
  intros [s [licensed_s holds]]. destruct s.
  - exact licensed_s.
  - exact (proj2 same_permission_different_scopes holds).
Qed.

Example both_scopes_in_strict_context :
  narrow_supported strict round_p competitors paint /\
  wide_supported strict round_p competitors paint.
Proof.
  split.
  - exists RoundOnly. split. { reflexivity. }
    split. { exact I. } intros i _. destruct i; cbn; tauto.
  - split. { exists RoundOnly. split; [reflexivity | exact I]. }
    intros i _ [w [-> h]]. destruct i; exact h.
Qed.

(* Two admitted worlds differ on painting the round table while every
   rival's painting status stays fixed. The common-observation premise
   can thus hold in a domain with genuine variation. *)
Definition stable_rivals w := w = RoundOnly \/ w = NothingPainted.
Example agreement_with_two_live_worlds :
  stable_rivals RoundOnly /\ stable_rivals NothingPainted /\
  round_p RoundOnly /\ ~ round_p NothingPainted /\
  (forall i, competitors i -> forall u v, stable_rivals u -> stable_rivals v ->
      paint i u -> paint i v) /\
  narrow_supported stable_rivals round_p competitors paint /\
  wide_supported stable_rivals round_p competitors paint.
Proof.
  split. { left. reflexivity. } split. { right. reflexivity. }
  split. { exact I. } split. { cbn. tauto. }
  split.
  { intros i _ u v [-> | ->] _ h; destruct i; contradiction. }
  split.
  - exists RoundOnly. split. { left. reflexivity. }
    split. { exact I. } intros i _. destruct i; cbn; tauto.
  - split. { exists RoundOnly. split; [left; reflexivity | exact I]. }
    intros i _ [w [[-> | ->] h]]; destruct i; exact h.
Qed.

Example strict_fronted_is_licensed :
  form_supported strict round_p competitors paint Fronted.
Proof. exists AboveModal. split; [exact I | exact (proj2 both_scopes_in_strict_context)]. Qed.

(* Section 3.1.4 (29)-(30): not required to paint the square table is
   compatible with being allowed to paint it. Round is presupposed
   under both operators in this comparison. *)
Example universal_wide_misses_prohibition :
  universal_wide_supported mixed round_p competitors paint /\
  ~ wide_supported mixed round_p competitors paint.
Proof.
  split.
  - split. { intros w [-> | ->]; exact I. }
    intros i _ hall. specialize (hall RoundOnly (or_introl eq_refl)).
    destruct i; exact hall.
  - exact (proj2 same_permission_different_scopes).
Qed.

Example dropping_prejacent_changes_narrow_test :
  narrow_at_issue strict (fun _ => False) competitors paint /\
  ~ narrow_supported strict (fun _ => False) competitors paint.
Proof.
  split. { exists RoundOnly. split. { reflexivity. } intros i _. destruct i; cbn; tauto. }
  intros [w [_ [h _]]]. exact h.
Qed.

(* Section 5. In the same nonempty mood domain an action is possible
   and optional. With a stricter desire set it is required. Beliefs
   remain fixed and witness both possibilities in each comparison. *)
Definition square_p := paint Square.
Definition mixed_mood := mood_imp mixed all_worlds square_p.
Example possible_but_not_definite :
  (exists w, presupposition mixed_mood w) /\ bare_force mixed_mood /\
  ~ definitely_force mixed_mood.
Proof.
  assert (u : uncertain all_worlds square_p).
  { split. { exists RoundOnly. split. { exact I. } intros h. exact h. }
    exists RoundAndSquare. split; exact I. }
  assert (h : presupposition mixed_mood RoundOnly).
  { split. { left. reflexivity. } exact u. }
  split. { exists RoundOnly. exact h. } split.
  - exists RoundAndSquare. split. { split; [right; reflexivity | exact u]. } exact I.
  - intro every. exact (every RoundOnly h).
Qed.

Example definitely_with_nonempty_domain :
  let m := mood_imp (fun w => w = RoundAndSquare) all_worlds square_p in
  (exists w, presupposition m w) /\ definitely_force m /\ bare_force m.
Proof.
  cbv zeta.
  assert (u : uncertain all_worlds square_p).
  { split. { exists RoundOnly. split. { exact I. } intros h. exact h. }
    exists RoundAndSquare. split; exact I. }
  split. { exists RoundAndSquare. split; [reflexivity | exact u]. }
  split. { intros w [-> _]. exact I. }
  exists RoundAndSquare. split. { split; [reflexivity | exact u]. } exact I.
Qed.

Example epistemic_certainty_blocks_mood :
  ~ exists w, presupposition (mood_imp mixed strict square_p) w.
Proof. intros [w [_ [_ [v [-> h]]]]]. exact h. Qed.

Example empty_domain_tests_nonemptiness_premise :
  let m := mood_imp mixed strict square_p in definitely_force m /\ ~ bare_force m.
Proof.
  cbv zeta. split.
  - intros w h. exfalso. apply epistemic_certainty_blocks_mood. exists w. exact h.
  - intros [w [h _]]. apply epistemic_certainty_blocks_mood. exists w. exact h.
Qed.
End Tables.
