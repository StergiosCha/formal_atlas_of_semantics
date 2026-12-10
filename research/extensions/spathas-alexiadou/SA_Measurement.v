(* Spathas & Alexiadou 2023, Glossa, doi:10.16995/glossa.5862.
   Statements and closed instances. The separate SA_Proofs module proves
   the general statements. Percentages use (129), including its weak bound. *)
From Coq Require Import QArith List Bool Arith.PeanoNat.
From model_theoretic Require Import Scale_Structure GQ_Properties.
From Measurement Require Export MeasurementScale.
Open Scope Q_scope.

(* (129), p. 35. A true, false or undefined reading at numeral n. *)
Definition percentage (n : Q) (side : endpoint) (i : degree_interval)
    : option bool :=
  option_map (Qle_bool (n / 100)) (endpoint_ratio side i).

(* (122), (134), (137)-(141), pp. 34-37, and (143)-(146), pp. 37-38.
   A missing upper bound represents an unrestricted scale, not the largest
   value measured in a particular sample. *)
Definition cardinal_comparison (today yesterday : Q) :=
  interval today yesterday None.
Definition share_comparison (today yesterday : Q) :=
  interval today yesterday (Some 1).
Definition juxtaposed (observed_degree : Q) (upper : option Q) :=
  interval 0 observed_degree upper.

Definition share_of {A} (p : population A) (whole property : @eset A) :=
  positive_ratio (count p (inter whole property)) (count p whole).

(* (114), (144): choosing the hirees as whole yields the reverse share.
   The construction also accepts the students as the contextual whole. *)
Definition in_juxtaposition {A} (p : population A) (whole property : @eset A)
    (n : Q) : option bool :=
  match share_of p whole property with
  | Some q => percentage n Top (juxtaposed q (Some 1))
  | None => None
  end.

(* (55), pp. 16-17, and (115)-(117), pp. 31-32. Earlier contextual-MAX
   account, specialised to juxtaposition. c is MAX(C) here. *)
Definition contextual_percentage (n amount c : Q) :=
  option_map (Qle_bool (n / 100)) (positive_ratio amount c).

(* (179), (181)-(191), pp. 45-47. The unit is k: use k=1 for raw
   cardinality. The external percentage sees both the rescaled observation
   and the rescaled nominal ceiling. SA_Proofs derives their maximality. *)
Definition partitive_percentage (n h s k : Q) : option bool :=
  if Qlt_le_dec 0 k then
    percentage n Top (juxtaposed (h / k) (Some (s / k)))
  else None.

Definition in_partitive {A} (p : population A) (nominal hired : @eset A)
    (n k : Q) :=
  partitive_percentage n (count p (inter nominal hired)) (count p nominal) k.

(* General propositions to review. *)
Definition absolute_entails_relative_statement : Prop :=
  forall n today yesterday, 0 <= n -> unit_degree today ->
    unit_degree yesterday -> 0 < today -> today <= yesterday ->
    percentage n Top (share_comparison today yesterday) = Some true ->
    percentage n Bottom (share_comparison today yesterday) = Some true.

Definition unbounded_juxtaposition_statement : Prop :=
  forall n d side, percentage n side (juxtaposed d None) = None.

(* The two constructions have the same upper-endpoint licensing condition.
   Raw thresholds can differ because their interval lengths differ. *)
Definition shared_upper_licensing_statement : Prop :=
  forall lower main upper, ordered (interval lower main upper) = true ->
  ordered (juxtaposed main upper) = true ->
  ((exists r, endpoint_ratio Top (interval lower main upper) = Some r) <->
    exists r, endpoint_ratio Top (juxtaposed main upper) = Some r) /\
  ((exists r, endpoint_ratio Top (interval lower main upper) = Some r) <->
    exists t, upper = Some t /\ 0 < t).

Definition restricted_maxima_statement : Prop :=
  forall A (p : population A) (students hires : @eset A) k, 0 < k ->
    maximum_on_parts p students (fun x => scaled_count p x k)
                                (scaled_count p students k) /\
    ((exists x, part_of p x students /\ part_of p x hires /\
          scaled_count p x k == scaled_count p (inter students hires) k) /\
     (forall x, part_of p x students -> part_of p x hires ->
          scaled_count p x k <= scaled_count p (inter students hires) k)).

Definition partitive_cancellation_statement : Prop :=
  forall h s k, 0 < s -> 0 < k -> (h/k)/(s/k) == h/s.

Definition partitive_truth_statement : Prop :=
  forall n h s k, 0 <= h -> h <= s -> 0 < s -> 0 < k ->
    partitive_percentage n h s k = Some (Qle_bool (n / 100) (h / s)).

Definition finite_forward_statement : Prop :=
  forall A (p : population A) (students hires : @eset A) n k,
    0 < count p students -> 0 < k ->
    in_partitive p students hires n k =
      Some (Qle_bool (n / 100) (count p (inter students hires) / count p students)).

(* Probe prompted by pp. 46-47: if exactly half of k hirees are students,
   when is the partitive true at the (129) threshold? *)
Definition half_threshold_statement : Prop :=
  forall h s k, 0 < s -> 0 < k -> 0 <= h -> h <= s -> 2*h == k ->
    (partitive_percentage 50 h s k = Some true <-> s <= k) /\
    (h/s == (1#2) <-> s == k).

(* Instances. For (132) and (136), generate finite lists with h student
   hires among t hirees. Different days can have different populations. *)
Definition numbered (t : nat) : population nat :=
  {| members := seq 0 t; distinct_members := seq_NoDup t 0 |}.
Definition first (n : nat) : @eset nat := fun person => Nat.ltb person n.
Definition day_count (h t : nat) := count (numbered t) (first h).
Definition day_share (h t : nat) := share_of (numbered t) full (first h).

Definition day_comparison (side : endpoint) (today_h today_t yest_h yest_t : nat) :=
  match day_share today_h today_t, day_share yest_h yest_t with
  | Some today, Some yesterday => percentage 50 side (share_comparison today yesterday)
  | _, _ => None
  end.

(* Closed rational equalities use Qeq, not equality of fraction syntax. *)
Definition gives (result : option Q) (q : Q) : Prop :=
  match result with Some x => x == q | None => False end.

Example context_A :
  let i := cardinal_comparison (day_count 50 50) (day_count 75 75) in
  gives (endpoint_ratio Bottom i) (1#2) /\ percentage 50 Bottom i = Some true /\
  percentage 50 Top i = None.
Proof. vm_compute; repeat split. Qed.

Example context_B :
  day_comparison Bottom 100 200 75 100 = Some true /\
  day_comparison Top 100 200 75 100 = Some false /\
  gives (endpoint_ratio Bottom (share_comparison (1#2) (3#4))) (1#2) /\
  gives (endpoint_ratio Top (share_comparison (1#2) (3#4))) (1#4).
Proof. vm_compute; repeat split. Qed.

Example context_C :
  day_comparison Bottom 100 400 75 100 = Some true /\
  day_comparison Top 100 400 75 100 = Some true /\
  gives (endpoint_ratio Bottom (share_comparison (1#4) (3#4))) 2 /\
  gives (endpoint_ratio Top (share_comparison (1#4) (3#4))) (1#2).
Proof. vm_compute; repeat split. Qed.

Example juxtaposition_146 :
  in_juxtaposition (numbered 100) full (first 50) 50 = Some true /\
  percentage 50 Bottom (juxtaposed (1#2) (Some 1)) = None.
Proof. vm_compute; split; reflexivity. Qed.

(* Our values instantiating (117): 5 signs / 10 miles. The earlier
   denominator succeeds. This juxtaposition has no usable scale endpoint. *)
Example density_separation :
  contextual_percentage 50 5 10 = Some true /\
  percentage 50 Top (juxtaposed (5/10) None) = None /\
  percentage 50 Bottom (juxtaposed (5/10) None) = None /\
  percentage 50 Bottom (interval (4/10) (6/10) None) = Some true.
Proof. vm_compute; repeat split. Qed.

Example boundary_cases :
  percentage 50 Bottom (share_comparison 0 (1#2)) = None /\
  percentage 50 Top (share_comparison 0 (1#2)) = Some true /\
  percentage 50 Top (share_comparison (3#4) (1#4)) = None /\
  percentage 50 Top (share_comparison (1#2) (1#2)) = Some false /\
  percentage 50 Top (share_comparison (1#2) (5#4)) = None /\
  partitive_percentage 50 0 0 6 = None /\ partitive_percentage 50 3 4 0 = None /\
  day_comparison Bottom 0 0 75 100 = None.
Proof. vm_compute; repeat split. Qed.

(* Our first model: 8 students, 4 hirees, 3 in both. *)
Definition eight_students := first 8.
Definition four_hirees : @eset nat := fun i => Nat.ltb i 3 || Nat.eqb i 8.
Example forward_reverse_separate :
  let p := numbered 9 in
  in_partitive p eight_students four_hirees 50 (count p four_hirees) = Some false /\
  in_juxtaposition p four_hirees eight_students 50 = Some true /\
  in_juxtaposition p eight_students four_hirees 50 = Some false.
Proof. vm_compute; repeat split. Qed.

(* Our second model: keep the paper's 3 student hires and 6 hirees while
   varying the total number of students. The ceiling on this scale is 4/6. *)
Definition four_students := first 4.
Definition six_hirees : @eset nat := fun i => negb (Nat.eqb i 3).
Example unequal_totals_191 :
  let p := numbered 7 in
  count p four_students == 4 /\ count p six_hirees == 6 /\
  count p (inter four_students six_hirees) == 3 /\
  in_partitive p four_students six_hirees 50 (count p six_hirees) = Some true /\
  gives (endpoint_ratio Top (juxtaposed (3/6) (Some (4/6)))) (3#4) /\
  in_partitive p four_students six_hirees 60 1 = Some true /\
  in_juxtaposition p six_hirees four_students 60 = Some false.
Proof. vm_compute; repeat split. Qed.

(* (149), (151), (179), (181), (184), (188). Atomic individuals are the
   atoms of pluralities. The distributive VP holds of a plurality when
   each of its members was hired. Exists is over ALL subaggregates. *)
Definition nominal_degree {A} (p : population A) (nominal : @eset A) k d : Prop :=
  0 <= d /\ exists x, part_of p x nominal /\ d <= scaled_count p x k.
Definition hired_degree {A} (p : population A) (nominal hired : @eset A) k d : Prop :=
  0 <= d /\ exists x, part_of p x nominal /\ part_of p x hired /\
                       d <= scaled_count p x k.

Definition measure_interval {A} (p : population A) (nominal hired : @eset A) k :=
  juxtaposed (scaled_count p (inter nominal hired) k) (Some (scaled_count p nominal k)).

Definition finite_degree_predicate_statement : Prop :=
  forall A (p : population A) (s h : @eset A) k d, 0 < k ->
  (domain_contains (measure_interval p s h k) d <-> nominal_degree p s k d) /\
  (true_at (measure_interval p s h k) d <-> hired_degree p s h k d).

(* Consequence of contexts B/C in (136): the student-hire counts on both
   days are held fixed. There is no function of just those counts that
   reconstructs the absolute proportional verdict across finite contexts. *)
Definition no_counts_only_absolute_statement : Prop :=
  ~ exists f : nat -> nat -> option bool, forall hT tT hY tY : nat,
    (hT <= tT)%nat -> (hY <= tY)%nat -> (0 < tT)%nat -> (0 < tY)%nat ->
    f hT hY = day_comparison Top hT tT hY tY.

(* (68)-(71), pp. 19-20. Vary the possible number of signs at a fixed
   positive road length. A road's actual observed count can of course
   be finite. This formalizes the absence of a maximal density degree. *)
Definition signs_per_mile (n : nat) (miles : Q) := inject_Z (Z.of_nat n) / miles.
Definition density_has_no_maximum_statement : Prop :=
  forall miles, 0 < miles -> ~ exists n, forall m,
    signs_per_mile m miles <= signs_per_mile n miles.

Example roads_71 :
  gives (endpoint_ratio Bottom (interval 50 75 None)) (1#2) /\
  gives (endpoint_ratio Bottom (interval 25 75 None)) 2 /\
  percentage 50 Top (interval 25 75 None) = None /\
  percentage 50 Bottom (interval 25 75 None) = Some true.
Proof. vm_compute; repeat split. Qed.

(* (179)/(180), pp. 45-49. Here h and s denote the observed and maximal
   cardinalities in the restricted domain. Unscaled and normalized
   degrees are passed to the SAME comparative or absolute measure phrase. *)
Inductive partitive_entry := RestrictedMeasure | DivideByLimit (side : endpoint).
Definition partitive_degree (entry : partitive_entry) (h s : Q) : option Q :=
  if ordered (juxtaposed h (Some s)) then
    match entry with
    | RestrictedMeasure => Some h
    | DivideByLimit Top => positive_ratio h s
    | DivideByLimit Bottom => positive_ratio h 0
    end
  else None.

Definition bare_more (a b : option Q) : Prop :=
  match a, b with
  | Some main, Some standard =>
      more bool (fun is_main => if is_main then main else standard) true false
  | _, _ => False
  end.

(* Scalar absolute MPs (125)-(126), (150), (179), (182). A dimension has
   already been selected, i.e. kilograms with kilograms or counts with
   counts. Unlike (129), the overt absolute MP uses exact length. *)
Definition absolute_MP (n : Q) (i : degree_interval) : option bool :=
  if ordered i then Some (Qeq_bool (observed i - lo i) n) else None.
Definition absolute_partitive (n : Q) (entry : partitive_entry) (h s : Q) :=
  match partitive_degree entry h s with
  | Some x => absolute_MP n (juxtaposed x None)
  | None => None
  end.

Example partitive_entries_192 :
  let comparatively entry := bare_more (partitive_degree entry 10 20)
                                       (partitive_degree entry 8 10) in
  comparatively RestrictedMeasure /\ ~ comparatively (DivideByLimit Top) /\
  partitive_degree (DivideByLimit Bottom) 10 20 = None /\
  bare_more (partitive_degree (DivideByLimit Top) 10 30)
            (partitive_degree (DivideByLimit Top) 8 30).
Proof. vm_compute; repeat split; discriminate. Qed.

Example absolute_MPs :
  absolute_MP 3 (cardinal_comparison 7 10) = Some true /\
  absolute_MP 3 (juxtaposed 3 None) = Some true /\
  absolute_MP 3 (juxtaposed 4 None) = Some false /\
  absolute_partitive 3 RestrictedMeasure 3 6 = Some true /\
  absolute_partitive 3 (DivideByLimit Top) 3 6 = Some false.
Proof. vm_compute; repeat split. Qed.

(* Non-vacuity and the distinction between a false degree and an undefined
   one. In the 4-student, 6-hiree model, 4/6 is a domain degree, but the
   largest degree witnessed by a hired student plurality is 3/6. *)
Example partitive_domain_and_truth :
  let i := measure_interval (numbered 7) four_students six_hirees 6 in
  domain_contains i (4#6) /\ ~ true_at i (4#6) /\ true_at i (3#6).
Proof.
  vm_compute. repeat split; try discriminate. intros [_ H]; apply H; reflexivity.
Qed.

(* Diagnostic motivated by the exact glosses in section 3.2, pp. 15-16.
   This is our explicit strengthening of (129). It is not the printed
   lexical entry. It keeps the measure, domain and partiality identical. *)
Definition exact_percentage (n : Q) (side : endpoint) (i : degree_interval) :=
  option_map (Qeq_bool (n / 100)) (endpoint_ratio side i).

Definition exact_readings_disjoint_statement : Prop :=
  forall n b y, 0 < n -> unit_degree b -> unit_degree y -> 0 < b -> b <= y ->
    ~ (exact_percentage n Top (share_comparison b y) = Some true /\
       exact_percentage n Bottom (share_comparison b y) = Some true).

Example exact_versus_weak :
  let b := share_comparison (1#2) (3#4) in
  let c := share_comparison (1#4) (3#4) in
  exact_percentage 50 Bottom b = Some true /\ exact_percentage 50 Top b = Some false /\
  exact_percentage 50 Bottom c = Some false /\ exact_percentage 50 Top c = Some true /\
  percentage 50 Bottom c = Some true /\ percentage 50 Top c = Some true.
Proof. vm_compute; repeat split. Qed.
