(* Dowty 1979, Word Meaning and Montague Grammar, ch. 3. Statement checkpoint.
   pp. 133, 140, 145-149, 151-152. See D79_CONNECTION_SPEC.md.
   General propositions are statements. Proofs concern closed examples.
   We use finite test histories, closed intervals on natural-number time,
   and interval-sensitive lexical extensions. These are modelling choices. *)
From Coq Require Import Arith.PeanoNat Lia List.
Import ListNotations.

(* Sec. 3.2, p. 140: bounded nonempty closed intervals in this fragment.
   Inclusion plus a strictly later right endpoint rules out final subintervals. *)
Record interval := span { lo : nat; hi : nat; ordered : lo <= hi }.
Definition later_span (i j : interval) : Prop := lo j <= lo i /\ hi i < hi j.
Definition observation := span 1 2 (ltac:(lia)).
Definition at_three := span 1 3 (ltac:(lia)).
Definition at_four := span 1 4 (ltac:(lia)).
Definition left_only := span 0 2 (ltac:(lia)).

(* Sec. 3.4: actual-world superinterval on p. 145, possible continuation
   in (24), p. 146, and a common superinterval in (25), pp. 148-149. *)
Definition actual_progressive {W} (p : interval -> W -> Prop) i w :=
  exists j, later_span i j /\ p j w.
Definition possible24 {W} (past : interval -> W -> W -> Prop)
    (p : interval -> W -> Prop) i w :=
  exists j, later_span i j /\ exists v, past i w v /\ p j v.
Definition prog25 {W} (inertia : interval -> W -> W -> Prop)
    (p : interval -> W -> Prop) i w :=
  exists j, later_span i j /\ forall v, inertia i w v -> p j v.

(* Comparison on a common time line. It permits a different completion
   interval per world. Sec. 3.6 changes temporal structures as well, and
   its actual branching condition is represented separately below. *)
Definition each_world {W} (inertia : interval -> W -> W -> Prop)
    (p : interval -> W -> Prop) i w :=
  forall v, inertia i w v -> exists j, later_span i j /\ p j v.

Definition common_implies_individual_statement : Prop :=
  forall W inertia (p : interval -> W -> Prop) i w,
    prog25 inertia p i w -> each_world inertia p i w.
(* Proposed converse for this natural-number interval fragment. Enclose
   the finitely many witness spans by taking the earliest beginning and
   latest end. The test is whether the lexical interpretation persists
   on the enclosing interval. Neither premise is part of equation (25). *)
Definition encloses (outer inner : interval) :=
  lo outer <= lo inner /\ hi inner <= hi outer.
Definition finite_persistence_statement : Prop :=
  forall W inertia (p : interval -> W -> Prop) i w (members : list W),
    members <> [] -> (forall v, In v members <-> inertia i w v) ->
    (forall v j k, inertia i w v -> later_span i j -> encloses k j -> p j v -> p k v) ->
    each_world inertia p i w -> prog25 inertia p i w.
Definition supports_possible_statement : Prop :=
  forall W inertia past (p : interval -> W -> Prop) i w,
    (exists v, inertia i w v) -> (forall v, inertia i w v -> past i w v) ->
    prog25 inertia p i w -> possible24 past p i w.
Definition actual_inertia_statement : Prop :=
  forall W inertia (p : interval -> W -> Prop) i w,
    inertia i w w -> prog25 inertia p i w -> actual_progressive p i w.

(* Our three histories are indistinguishable up to the observed interval.
   The two ordinary paths differ after time 2. The interrupted actual
   path may be outside its own inertia set (p. 148). A signature below
   specifies which paths count as normal. It is not a probability. *)
Inductive world := Interrupted | A | B.
Inductive trace := Shared | TraceA | TraceB | Stopped.
Definition trace_at (w : world) (t : nat) :=
  if Nat.leb t 2 then Shared else
  match w with Interrupted => Stopped | A => TraceA | B => TraceB end.
Definition past (i : interval) (w v : world) :=
  forall t, t <= hi i -> trace_at w t = trace_at v t.
Definition normal (v : world) := v = A \/ v = B.
Definition inertia i w v := past i w v /\ normal v.
Definition only_a i w v := past i w v /\ v = A.
Definition both_after_shared_past :
    forall v, normal v -> inertia observation Interrupted v.
Proof.
  intros v normal_v. split; [|exact normal_v].
  intros t H. assert (Hle : (t <=? 2) = true) by (apply Nat.leb_le; exact H).
  unfold trace_at. rewrite Hle. reflexivity.
Qed.
Definition ext3 : later_span observation at_three.
Proof. unfold later_span; simpl; lia. Qed.
Definition ext4 : later_span observation at_four.
Proof. unfold later_span; simpl; lia. Qed.
Example actual_need_not_be_an_inertia_world :
  inertia observation Interrupted A /\ inertia observation Interrupted B /\
  ~ inertia observation Interrupted Interrupted.
Proof.
  split; [apply both_after_shared_past; left; reflexivity|].
  split; [apply both_after_shared_past; right; reflexivity|].
  intros [_ [H|H]]; discriminate.
Qed.
Example extending_only_into_the_past_does_not_count :
  ~ later_span observation left_only.
Proof. unfold later_span; simpl; lia. Qed.
Example equal_interval_does_not_count : ~ later_span observation observation.
Proof. unfold later_span; simpl; lia. Qed.

(* Sec. 3.1, (1)-(4): the progressive drawing can be true on an
   interrupted actual path on which there is never a completed circle.
   A homogeneous stretch of cart pushing already holds on the observed
   interval under our stipulated lexical interpretation. *)
Definition finishes_at (t : nat) (j : interval) := lo j = 1 /\ hi j = t.
Definition circle (j : interval) (v : world) := normal v /\ finishes_at 3 j.
Definition cart (j : interval) (_ : world) := 1 <= lo j /\ hi j <= 3.
Example circle_without_actual_completion :
  prog25 inertia circle observation Interrupted /\
  (forall j, ~ circle j Interrupted) /\ ~ actual_progressive circle observation Interrupted.
Proof.
  split.
  - exists at_three. split; [exact ext3|]. intros v [_ n]. split; [exact n|split; reflexivity].
  - assert (absent : forall j, ~ circle j Interrupted).
    { intros j [[H|H] _]; discriminate. }
    split; [exact absent|]. intros [j [_ H]]. exact (absent j H).
Qed.
Example cart_pushing_is_already_actual :
  prog25 inertia cart observation Interrupted /\ cart observation Interrupted.
Proof.
  split; [exists at_three; split; [exact ext3|intros]|]; unfold cart; simpl; lia.
Qed.
(* The text also allows actual completion, pp. 146-147. In this concrete
   control there are two events and only one counts as a whole drawing.
   The negative result-state requirement of ImperfectiveParadox.v:166
   excludes that particular witness. *)
Inductive drawing_event := Stroke | WholeCircle.
Definition draw_time e := match e with Stroke => 2 | WholeCircle => 3 end.
Definition draw_result e := match e with Stroke => False | WholeCircle => True end.
Definition intended_demo :=
  exists stage full : drawing_event,
    (stage = Stroke /\ full = WholeCircle) /\ full = WholeCircle /\
    draw_time stage = 2 /\ ~ draw_result full.
Example actual_completion_is_compatible_with_25 :
  prog25 inertia circle observation A /\ actual_progressive circle observation A /\
  ~ intended_demo.
Proof.
  split.
  - exists at_three. split; [exact ext3|]. intros v [_ good].
    split; [exact good|split; reflexivity].
  - split.
    + exists at_three. split; [exact ext3|]. split; [left|split]; reflexivity.
    + intros [stage [full [_ [-> [_ lacks_result]]]]]. exact (lacks_result I).
Qed.

(* Sec. 3.4, pp. 147-148: an undecided coin. Same past, two normal
   outcomes. (24) admits both directional descriptions, (25) rejects both. *)
Definition heads j v := v = A /\ finishes_at 3 j.
Definition tails j v := v = B /\ finishes_at 3 j.
Example possible_heads_and_possible_tails :
  possible24 past heads observation Interrupted /\ possible24 past tails observation Interrupted.
Proof.
  destruct actual_need_not_be_an_inertia_world as [[HA _] [[HB _] _]].
  split; exists at_three; split; try exact ext3.
  - exists A. split; [exact HA|repeat split; reflexivity].
  - exists B. split; [exact HB|repeat split; reflexivity].
Qed.
Example mixed_inertia_rules_out_both_directional_progressives :
  ~ prog25 inertia heads observation Interrupted /\ ~ prog25 inertia tails observation Interrupted.
Proof.
  destruct actual_need_not_be_an_inertia_world as [a [b _]]. split; intros [j [_ H]].
  - destruct (H B b) as [bad _]. discriminate.
  - destruct (H A a) as [bad _]. discriminate.
Qed.
Example keeping_only_heads_changes_the_answer :
  prog25 only_a heads observation Interrupted /\ ~ prog25 inertia heads observation Interrupted.
Proof.
  split; [|exact (proj1 mixed_inertia_rules_out_both_directional_progressives)].
  exists at_three. split; [exact ext3|]. intros v [_ H]. split; [exact H|split; reflexivity].
Qed.

(* Our control for interval-sensitive Inr (p. 148). Evaluate from
   exactly the same world twice. After time 2 the tracks have begun
   to diverge, so fewer histories match the observed past. *)
Definition heads_at_four j v := v = A /\ finishes_at 4 j.
Example selection_changes_with_more_observed_history :
  ~ prog25 inertia heads_at_four observation A /\ prog25 inertia heads_at_four at_three A.
Proof.
  split.
  - intros [j [_ H]].
    assert (same : past observation A B).
    { intros t bound. assert (early : (t <=? 2) = true) by (apply Nat.leb_le; exact bound).
      unfold trace_at. rewrite early. reflexivity. }
    destruct (H B (conj same (or_intror eq_refl))) as [bad _]. discriminate.
  - exists at_four. split; [unfold later_span; simpl; lia|].
    intros v [same [-> | ->]].
    + repeat split; reflexivity.
    + pose proof (same 3 (Nat.le_refl 3)) as bad. discriminate.
Qed.

(* Sec. 3.5, p. 150, (28): watching television up to falling asleep
   is compatible with no actual watching after that instant. *)
Definition watching (j : interval) (v : world) :=
  1 <= lo j /\ hi j <= match v with Interrupted => 2 | _ => 3 end.
Example watching_up_to_sleep :
  watching observation Interrupted /\ prog25 inertia watching observation Interrupted /\
  ~ actual_progressive watching observation Interrupted.
Proof.
  split; [split; cbv; lia|]. split.
  - exists at_three. split; [exact ext3|]. intros v [_ [-> | ->]]; cbv; lia.
  - intros [j [[_ later] [_ stop]]]. cbn in *. lia.
Qed.

(* Our control: both normal continuations have a completed circle, but
   the exact completion spans differ. An interval ending at 3 cannot
   also end at 4. A common time coordinate does not supply a common witness. *)
Definition split_time (j : interval) (v : world) :=
  match v with Interrupted => False | A => finishes_at 3 j | B => finishes_at 4 j end.
Example distinct_finishing_times_separate_the_quantifiers :
  each_world inertia split_time observation Interrupted /\
  ~ prog25 inertia split_time observation Interrupted.
Proof.
  destruct actual_need_not_be_an_inertia_world as [a [b _]]. split.
  - intros v [_ [-> | ->]].
    + exists at_three. split; [exact ext3|split; reflexivity].
    + exists at_four. split; [exact ext4|split; reflexivity].
  - intros [j [_ H]]. destruct (H A a) as [_ e3]. destruct (H B b) as [_ e4]. lia.
Qed.
(* Compare "finishes on exactly this span" with the constructed result
   reading "has finished by the end of this span". *)
Definition finished_by (j : interval) (v : world) :=
  match v with Interrupted => False | A => 3 <= hi j | B => 4 <= hi j end.
Example finite_persistence_premises_are_realized :
  [A; B] <> [] /\
  (forall v, In v [A; B] <-> inertia observation Interrupted v) /\
  (forall v j k, inertia observation Interrupted v -> later_span observation j ->
     encloses k j -> finished_by j v -> finished_by k v) /\
  each_world inertia finished_by observation Interrupted /\
  prog25 inertia finished_by observation Interrupted.
Proof.
  split; [discriminate|]. split.
  - intro v. split.
    + simpl. intros [<-|[<-|[]]]; apply both_after_shared_past; unfold normal; auto.
    + intros [_ [-> | ->]]; simpl; auto.
  - split.
    + intros v j k [_ [-> | ->]] _ [_ H] P; cbn [finished_by] in *; lia.
    + assert (by_four : forall v, inertia observation Interrupted v -> finished_by at_four v).
      { intros v [_ [-> | ->]]; cbv; lia. }
      split.
      * intros v H. exists at_four. split; [exact ext4|exact (by_four v H)].
      * exists at_four. split; [exact ext4|exact by_four].
Qed.
Example an_empty_inertia_set_vacuously_licenses_a_false_predicate :
  prog25 (fun _ _ _ : _ => False) (fun _ _ => False) observation Interrupted.
Proof. exists at_three. split; [exact ext3|intros v H; contradiction]. Qed.

(* Sec. 3.6, pp. 151-152. One shared past and three branches.
   Node lists follow their temporal order. The six-point paths are
   maximal histories of this finite tree. Windows below are contiguous
   proper subintervals. Only the windows needed for the comparison are
   enumerated. Three and Four occur on different branches, not at
   common future nodes. *)
Inductive node := Zero | One | Two | Three (h : world) | Four (h : world) | Five (h : world).
Definition path h := [Zero; One; Two; Three h; Four h; Five h].
Inductive window := Seen | Leftward | ToThree (h : world) | ToFour (h : world).
Definition nodes j :=
  match j with
  | Seen => [One; Two] | Leftward => [Zero; One; Two]
  | ToThree h => [One; Two; Three h]
  | ToFour h => [One; Two; Three h; Four h]
  end.
Definition proper_segment (part whole : list node) :=
  length part < length whole /\ exists prefix suffix, whole = prefix ++ part ++ suffix.
Definition on_history j h := proper_segment (nodes j) (path h).
Definition proper_extension i j := proper_segment (nodes i) (nodes j).
(* The displayed clause on p. 152 requires proper inclusion. Its preceding
   prose speaks of stretching into the future. The left-only control below
   makes the difference visible without changing the printed clause. *)
Definition branching152 (p : window -> Prop) i :=
  forall h, normal h -> exists j, on_history j h /\ proper_extension i j /\ p j.
Definition project_time j :=
  match j with Seen => observation | Leftward => left_only | ToThree _ => at_three | ToFour _ => at_four end.
Definition on_future (p : interval -> world -> Prop) j :=
  match j with
  | ToThree h | ToFour h => p (project_time j) h
  | _ => False
  end.
(* A proposed exact map for *arbitrary* predicates on the two represented
   future windows of each path. It discards the path tag on the time
   endpoints and retains it as the world argument of the predicate. *)
Definition branch_projection_statement : Prop :=
  forall p : interval -> world -> Prop,
    branching152 (on_future p) Seen <->
    forall h, normal h -> p at_three h \/ p at_four h.
Example synchronized_completion_in_both_presentations :
  prog25 inertia circle observation Interrupted /\ branching152 (on_future circle) Seen.
Proof.
  split; [exact (proj1 circle_without_actual_completion)|].
  intros h good. exists (ToThree h). split.
  - split; [cbv; lia|exists [Zero], [Four h; Five h]; reflexivity].
  - split; [split; [cbv; lia|exists (@nil node), [Three h]; reflexivity]|].
    split; [exact good|split; reflexivity].
Qed.
Example branch_witnesses_and_no_common_linear_interval :
  branching152 (on_future split_time) Seen /\ ~ prog25 inertia split_time observation Interrupted.
Proof.
  split; [|exact (proj2 distinct_finishing_times_separate_the_quantifiers)].
  intros h [-> | ->].
  - exists (ToThree A). split.
    + split; [cbv; lia|exists [Zero], [Four A; Five A]; reflexivity].
    + split; [split; [cbv; lia|exists (@nil node), [Three A]; reflexivity]|split; reflexivity].
  - exists (ToFour B). split.
    + split; [cbv; lia|exists [Zero], [Five B]; reflexivity].
    + split; [split; [cbv; lia|exists (@nil node), [Three B; Four B]; reflexivity]|split; reflexivity].
Qed.
Example persistent_completion_in_both_presentations :
  prog25 inertia finished_by observation Interrupted /\ branching152 (on_future finished_by) Seen.
Proof.
  split.
  - exists at_four. split; [exact ext4|intros v [_ [-> | ->]]; cbv; lia].
  - intros h good. exists (ToFour h). split.
    + split; [cbv; lia|exists [Zero], [Five h]; reflexivity].
    + split; [split; [cbv; lia|exists (@nil node), [Three h; Four h]; reflexivity]|].
      destruct good as [-> | ->]; cbv; lia.
Qed.
Example left_extension_distinguishes_printed_conditions :
  branching152 (fun j => j = Leftward) Seen /\
  ~ later_span observation (project_time Leftward).
Proof.
  split; [|exact extending_only_into_the_past_does_not_count].
  intros h _. exists Leftward. split.
  - split; [cbv; lia|exists (@nil node), [Three h; Four h; Five h]; reflexivity].
  - split; [split; [cbv; lia|exists [Zero], (@nil node); reflexivity]|reflexivity].
Qed.

(* Algebraic shape of the Atlas PROG_MODAL completion condition. Its
   unindexed VP and result_state determine one proposition c independent
   of the accessible world. The additional timed stage is held fixed in
   these two controls. See the separate native interface statements. *)
Definition legacy_shape {W} (accessible_from_here : W -> Prop) (stage completion : Prop) :=
  stage /\ forall v, accessible_from_here v -> completion.
Definition projected_heads := exists j v, heads j v.
Example nonempty_selection_changes_source_but_not_projected_legacy_reading :
  legacy_shape (only_a observation Interrupted) True projected_heads /\
  legacy_shape (inertia observation Interrupted) True projected_heads /\
  prog25 only_a heads observation Interrupted /\ ~ prog25 inertia heads observation Interrupted.
Proof.
  assert (completed : projected_heads) by (exists at_three, A; repeat split; reflexivity).
  split; [split; [exact I|intros; exact completed]|].
  split; [split; [exact I|intros; exact completed]|exact keeping_only_heads_changes_the_answer].
Qed.
(* A positive control for the restricted Atlas correspondence, using a
   world-independent result and a timed stage. There is just one recorded
   completion, at time 1, already before the observation ends at time 2. *)
Definition previous_result (j : interval) (_ : world) := 1 <= hi j.
Example agreement_on_a_world_independent_completed_result :
  legacy_shape (inertia observation Interrupted) (2 = hi observation) (1 <= 2) /\
  prog25 inertia previous_result observation Interrupted.
Proof.
  split.
  - split; [reflexivity|intros; lia].
  - exists at_three. split; [exact ext3|intros; cbv; lia].
Qed.
