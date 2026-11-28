(* Our comparison between Ranta 1994, sections 5.2-5.6, pp. 104-112,
   and Dowty 1979, section 3.4, p. 149 (25). Reuses the checked local
   D79 file; see R94_CONNECTION_SPEC.md for its hash. This is a chosen
   mapping of temporal observations, not an identification of Ranta's
   years with Dowty's intervals. General statements await review. *)
From Coq Require Import Arith.PeanoNat Lia.
Require R94_Temporal_Anaphora_spec D79_Inertia_spec.
Module T := R94_Temporal_Anaphora_spec.
Module D := D79_Inertia_spec.

(* Replace the year scale by closed intervals for this bridge. The
   Ranta context still stores the time and its antecedent evidence.
   Evaluate Dowty's continuation at the projected time and a given world. *)
Definition right_endpoint {A : D.interval -> Type} (z : T.dated A) := D.hi (T.at_time z).
Definition progress (w : D.world) (p : D.interval -> D.world -> Prop) i :=
  D.prog25 D.inertia p i w.

(* In the D79 model the observed past is cut off by the right endpoint.
   For a fixed duration the left endpoint is then determined as well.
   This is a sufficient condition for *arbitrary* complement predicates
   p, since the test of p itself is made at the candidate later span. *)
Definition fixed_duration_endpoint_statement : Prop :=
  forall (A : D.interval -> Type) duration w p,
    (forall i, A i -> D.lo i + duration = D.hi i) ->
    T.can_read_time (@right_endpoint A) (progress w p).

(* At a fixed interval, agreement about every mathematical complement
   tests which worlds belong to the inertia set. Natural-number time
   always supplies a proper forward extension. Predicates constant in
   the interval but selective among worlds are admissible test cases. *)
Definition fixed_time_all_complements_statement : Prop :=
  forall (W : Type) (inertia : D.interval -> W -> W -> Prop) i a b,
    (forall p : D.interval -> W -> Prop,
        D.prog25 inertia p i a <-> D.prog25 inertia p i b) <->
    (forall v, inertia i a v <-> inertia i b v).

(* Three reference windows from the earlier file. The leftward one
   starts at 0, the ordinary observation starts at 1. Both end at 2. *)
Inductive observation_evidence : D.interval -> Type :=
| short_entry : observation_evidence D.observation
| left_entry : observation_evidence D.left_only.
Definition narrow := existT observation_evidence D.observation short_entry.
Definition long_left := existT observation_evidence D.left_only left_entry.
Example same_endpoint_different_progressives :
  right_endpoint narrow = right_endpoint long_left /\
  progress D.Interrupted D.circle (T.at_time narrow) /\
  ~ progress D.Interrupted D.circle (T.at_time long_left).
Proof.
  split; [reflexivity|]. split; [exact (proj1 D.circle_without_actual_completion)|].
  intros [j [[start _] H]].
  assert (a : D.inertia D.left_only D.Interrupted D.A)
    by exact (proj1 D.actual_need_not_be_an_inertia_world).
  destruct (H D.A a) as [_ [starts_at_one _]]. change (D.lo j <= 0) in start. lia.
Qed.
Example endpoint_fails_for_this_linguistic_test :
  ~ T.can_read_time (@right_endpoint observation_evidence) (progress D.Interrupted D.circle).
Proof.
  intros [read agree]. destruct same_endpoint_different_progressives as [_ [pos neg]].
  exact (neg (proj2 (agree long_left) (proj1 (agree narrow) pos))).
Qed.
Example full_time_suffices_in_the_fixed_world :
  T.can_read_time (@T.at_time D.interval observation_evidence) (progress D.Interrupted D.circle).
Proof. exists (progress D.Interrupted D.circle). intro z. reflexivity. Qed.

(* A nontrivial positive condition: both [1,2] and [2,3] have duration 1. *)
Definition second_point_of_view := D.span 2 3 (ltac:(lia)).
Inductive one_step : D.interval -> Type :=
| step12 : one_step D.observation | step23 : one_step second_point_of_view.
Definition known_step1 := existT one_step D.observation step12.
Definition known_step2 := existT one_step second_point_of_view step23.
Example equal_duration_retains_a_genuine_temporal_difference :
  (forall i, one_step i -> D.lo i + 1 = D.hi i) /\
  right_endpoint known_step1 <> right_endpoint known_step2 /\
  ~ progress D.A D.heads_at_four (T.at_time known_step1) /\
  progress D.A D.heads_at_four (T.at_time known_step2).
Proof.
  split; [intros i e; destruct e; reflexivity|].
  split; [discriminate|]. split; [exact (proj1 D.selection_changes_with_more_observed_history)|].
  exists D.at_four. split; [unfold D.later_span; cbn; lia|].
  intros v [past [-> | ->]]; [repeat split; reflexivity|].
  discriminate (past 3 (Nat.le_refl 3)).
Qed.

(* Retain the interval but erase the assessment world. The coin case
   changes truth once the two histories have diverged. *)
Definition world_entry := (D.world * D.interval)%type.
Definition coin_read (z : world_entry) := progress (fst z) D.heads_at_four (snd z).
Example same_interval_different_assessment_worlds :
  coin_read (D.A, D.at_three) /\ ~ coin_read (D.B, D.at_three).
Proof.
  split; [exact (proj2 D.selection_changes_with_more_observed_history)|].
  intros [j [_ H]].
  assert (b : D.inertia D.at_three D.B D.B).
  { split; [intros t _; reflexivity|right; reflexivity]. }
  destruct (H D.B b) as [bad _]. discriminate.
Qed.
Example dropping_world_loses_coin_reading :
  ~ T.factors (@snd D.world D.interval) coin_read.
Proof.
  intros [read agree]. destruct same_interval_different_assessment_worlds as [yes no].
  exact (no (proj2 (agree (D.B, D.at_three)) (proj1 (agree (D.A, D.at_three)) yes))).
Qed.
Example histories_share_inertia_before_diverging :
  (forall v, D.inertia D.observation D.A v <-> D.inertia D.observation D.B v) /\
  ~ (forall v, D.inertia D.at_three D.A v <-> D.inertia D.at_three D.B v).
Proof.
  split.
  - assert (common : forall t, t <= 2 -> D.trace_at D.A t = D.trace_at D.B t).
    { intros t H. unfold D.trace_at. apply Nat.leb_le in H. rewrite H. reflexivity. }
    intros v. split; intros [past n]; split; try exact n; intros t bound.
    + rewrite <- (common t bound). exact (past t bound).
    + rewrite (common t bound). exact (past t bound).
  - intro equiv.
    assert (a : D.inertia D.at_three D.A D.A).
    { split; [intros t _; reflexivity|left; reflexivity]. }
    destruct (proj1 (equiv D.A) a) as [past _]. discriminate (past 3 (Nat.le_refl 3)).
Qed.
