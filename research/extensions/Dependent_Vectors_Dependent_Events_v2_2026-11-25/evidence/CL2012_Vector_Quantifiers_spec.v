(* Scope extension requested at the collective-coordination checkpoint.
   Chatzikyriakidis & Luo, CSLP 2012 (2013), sec. 3.3, author PDF
   pp. 10-12, (32)-(39): quantified phrases take group predicates.
   Sundholm (1989), pp. 7-8, (23): majority requires finiteness and
   distinct satisfying witnesses. The generalizations below are ours. *)
From Coq Require Import Lists.List Vectors.Vector Arith Lia.
Require CL2012_Collective_Coordination_spec mtt_ranta.Ranta_GQ.
Import ListNotations.
Module C := CL2012_Collective_Coordination_spec.
Module G := mtt_ranta.Ranta_GQ.
Module V := Vector.

(* D n k says that a group size k is acceptable in a restrictor
   of size n. The continuation may itself be a collective predicate. *)
Definition size_rule := nat -> nat -> Prop.
Definition select_group {A : Type} (d : size_rule) (dom : list A)
  (scope : forall k, V.t A k -> Prop) :=
  exists k, d (List.length dom) k /\ C.numeral k dom (scope k).

(* The following three readings apply when the scope is an individual
   predicate. We use a Boolean test so that filtering is constructive. *)
Definition witness_reading {A} (d : size_rule) (dom : list A) (p : A -> bool) :=
  select_group d dom (fun k (v : V.t A k) =>
    List.Forall (fun x => p x = true) (V.to_list v)).
Definition count_reading {A} (d : size_rule) (dom : list A) (p : A -> bool) :=
  d (List.length dom) (@G.cnt A dom p).
Definition exhaustive_reading {A} (d : size_rule) (dom : list A) (p : A -> bool) :=
  select_group d dom (fun k (v : V.t A k) =>
    forall x, List.In x dom -> (List.In x (V.to_list v) <-> p x = true)).

(* A canonical, executable vector of all satisfiers. Its type records
   the actual count computed from the whole supplied enumeration. *)
Definition satisfying_vector {A} (dom : list A) (p : A -> bool)
  : V.t A (@G.cnt A dom p) := V.of_list (List.filter p dom).

(* Q4. A positive witness may select any number up to the true count.
   With no duplicate restrictor entries, this captures the full effect
   of switching from a complete count to a positive group witness. *)
Definition witness_profile_statement : Prop :=
  forall (d : size_rule) (A : Type) (dom : list A) (p : A -> bool),
    List.NoDup dom ->
    (witness_reading d dom p <-> exists k, k <= @G.cnt A dom p /\ d (List.length dom) k).

(* Q5. The exact boundary is upward closure in the scope count, for
   a FIXED size of restrictor. Feasible counts run from zero to n. *)
Definition upward_on_counts (d : size_rule) :=
  forall n k j, k <= j -> j <= n -> d n k -> d n j.
Definition positive_witness_boundary_statement : Prop :=
  forall d : size_rule,
    upward_on_counts d <->
    (forall (A : Type) (dom : list A) (p : A -> bool), List.NoDup dom ->
       (witness_reading d dom p <-> count_reading d dom p)).

(* Q6. Requiring the vector to contain all satisfiers permits any rule
   on the two counts, including nonmonotone and downward rules.
   D is Prop-valued. A decision procedure for D is a separate input. *)
Definition exhaustive_count_statement : Prop :=
  forall (d : size_rule) (A : Type) (dom : list A) (p : A -> bool),
    List.NoDup dom -> (exhaustive_reading d dom p <-> count_reading d dom p).

Definition exactly_three : size_rule := fun _ k => k = 3.
Definition no_one : size_rule := fun _ k => k = 0.
Definition majority : size_rule := fun n k => n < 2 * k.
Definition students := [0;1;2;3].
Definition three_came (x : nat) := x <? 3.
Definition all_came (_ : nat) := true.
Definition no_arrivals (_ : nat) := false.

Example all_four_yield_a_positive_vector_of_three :
  witness_reading exactly_three students all_came /\
  ~ count_reading exactly_three students all_came.
Proof.
  split; [|discriminate].
  exists 3. split; [reflexivity|]. exists (V.of_list [0;1;2]).
  cbn. split.
  - change (List.NoDup (List.seq 0 3)). apply List.seq_NoDup.
  - split; [unfold List.incl; cbn; tauto|repeat constructor].
Qed.

Example adding_a_fourth_arrival_changes_the_complete_vector :
  V.to_list (satisfying_vector students three_came) = [0;1;2] /\
  V.to_list (satisfying_vector students all_came) = [0;1;2;3] /\
  V.to_list (satisfying_vector students no_arrivals) = [].
Proof. repeat split; reflexivity. Qed.

Example a_complete_vector_of_three_describes_three_arrivals :
  exhaustive_reading exactly_three students three_came /\
  count_reading exactly_three students three_came.
Proof.
  split; [|reflexivity]. exists 3. split; [reflexivity|].
  exists (V.of_list [0;1;2]). cbn. split.
  - change (List.NoDup (List.seq 0 3)). apply List.seq_NoDup.
  - split; [unfold List.incl; cbn; tauto|].
    intros x [<-|[<-|[<-|[<-|[]]]]]; cbn; intuition discriminate.
Qed.

Example the_fourth_student_defeats_an_exhaustive_vector_of_three :
  ~ exhaustive_reading exactly_three students all_came.
Proof.
  intros [k [size [v [nd [allowed covers]]]]].
  change (k = 3) in size. subst k.
  assert (all_listed : List.incl students (V.to_list v)).
  { intros x hx. apply (proj2 (covers x hx)). reflexivity. }
  assert (nd4 : List.NoDup students).
  { change (List.NoDup (List.seq 0 4)). apply List.seq_NoDup. }
  pose proof (List.NoDup_incl_length nd4 all_listed) as bound.
  rewrite V.length_to_list in bound. cbn in bound. lia.
Qed.

Example the_empty_witness_works_even_when_everyone_came :
  witness_reading no_one students all_came /\ ~ count_reading no_one students all_came.
Proof.
  split; [|discriminate]. exists 0. split; [reflexivity|].
  exists (V.nil nat). cbn. split; [constructor|]. split; [intros x []|constructor].
Qed.

Example a_complete_empty_vector_works_when_nobody_came :
  exhaustive_reading no_one students no_arrivals /\ count_reading no_one students no_arrivals.
Proof.
  split; [|reflexivity]. exists 0. split; [reflexivity|]. exists (V.nil nat). cbn.
  split; [constructor|]. split; [intros x []|]. intros x hx. cbn. intuition discriminate.
Qed.

Example one_arrival_defeats_an_exhaustive_empty_vector :
  ~ exhaustive_reading no_one students (Nat.eqb 0).
Proof.
  intros [k [size [v [nd [allowed covers]]]]].
  change (k = 0) in size. subst k.
  assert (absent : V.to_list v = []).
  { apply List.length_zero_iff_nil. apply V.length_to_list. }
  assert (present : List.In 0 (V.to_list v)).
  { apply (proj2 (covers 0 (or_introl eq_refl))). reflexivity. }
  rewrite absent in present. exact present.
Qed.

Example three_witnesses_out_of_four_validate_sundholms_most :
  witness_reading majority students three_came /\ @G.most_c nat students three_came.
Proof.
  split; [|unfold G.most_c, G.cnt, students, three_came; cbn; lia].
  exists 3. split; [unfold majority, students; cbn; lia|].
  exists (V.of_list [0;1;2]). cbn. split.
  - change (List.NoDup (List.seq 0 3)). apply List.seq_NoDup.
  - split; [unfold List.incl; cbn; tauto|repeat constructor].
Qed.

(* A full vector can retain the identities as well as scope membership.
   It distinguishes identity-sensitive quantifiers on a fixed finite
   roster even when cardinal profiles cannot. Student 0 is Ada here. *)
Definition annotated {A n} (v : V.t A n) (p : A -> bool) :=
  V.map (fun x => (x, p x)) v.
Example counting_forgets_whether_ada_came :
  let ada := Nat.eqb 0 in let ben := Nat.eqb 1 in
  @G.cnt nat students ada = @G.cnt nat students ben /\
  List.In (0, true) (V.to_list (annotated (V.of_list students) ada)) /\
  ~ List.In (0, true) (V.to_list (annotated (V.of_list students) ben)).
Proof. cbn. repeat split; intuition congruence. Qed.

(* Q7. An ordered finite carrier supplies one slot per individual.
   A vector of Booleans retains the whole extension of a decidable
   scope. This is a representation claim, including quantifiers that
   can distinguish names. Evaluating an arbitrary Prop-valued Q still
   requires its own semantics. The inverse laws avoid global axioms. *)
Definition scope_bits {A n} (roster : V.t A n) (p : A -> bool) := V.map p roster.
Definition read_scope {A n} (locate : A -> Fin.t n) (bits : V.t bool n)
  (a : A) := V.nth bits (locate a).
Definition finite_vector_representation_statement : Prop :=
  forall (A : Type) n (roster : V.t A n) (locate : A -> Fin.t n),
    (forall a, V.nth roster (locate a) = a) ->
    (forall i, locate (V.nth roster i) = i) ->
    (forall (q : (A -> bool) -> Prop),
      (forall p r, (forall a, p a = r a) -> (q p <-> q r)) ->
      forall p, q p <-> q (read_scope locate (scope_bits roster p))) /\
    (forall (bits : V.t bool n) i,
      V.nth (scope_bits roster (read_scope locate bits)) i = V.nth bits i).

Definition two_people : V.t bool 2 := V.of_list [false;true].
Definition seat (person : bool) : Fin.t 2 :=
  if person then Fin.FS Fin.F1 else Fin.F1.
Example one_attendee_in_both_cases_but_different_scope_vectors :
  V.to_list (scope_bits two_people negb) = [true;false] /\
  V.to_list (scope_bits two_people (fun x => x)) = [false;true] /\
  read_scope seat (scope_bits two_people negb) false = true /\
  read_scope seat (scope_bits two_people (fun x => x)) false = false.
Proof. repeat split; reflexivity. Qed.

(* Event scope. Compare CL 2020 sec. 7.2, (7.34)-(7.36), "Nobody
   talked". The new bridge concerns the extension passed to the vector
   quantifier. A student is included once if any arrival involves them.
   A finite event history can be empty. In the examples each arrival
   has an explicitly named participant. *)
Definition came_by {A E} (arrival_by : A -> E -> bool) (history : list E) x :=
  List.existsb (arrival_by x) history.

Definition negative_event_scope_statement : Prop :=
  forall (A E : Type) (classroom : list A) (history : list E)
    (arrival_by : A -> E -> bool),
  exhaustive_reading no_one classroom (came_by arrival_by history) <->
  ~ exists x e, List.In x classroom /\ List.In e history /\ arrival_by x e = true.

Inductive person := Ada | Visitor.
Inductive event := Arrival (who : person) | TelephoneCall.
Definition is_arrival e := match e with Arrival _ => true | TelephoneCall => false end.
Definition arrival_of x e :=
  match x, e with Ada, Arrival Ada | Visitor, Arrival Visitor => true | _, _ => false end.
Definition classroom := [Ada].
Definition student_arrivals h := satisfying_vector classroom (came_by arrival_of h).
Definition no_student_came h := exhaustive_reading no_one classroom (came_by arrival_of h).
Definition some_arrival_without_students (h : list event) :=
  exists e, List.In e h /\ is_arrival e = true /\
    forall s, List.In s classroom -> arrival_of s e = false.

Example the_empty_student_vector_can_arise_three_ways :
  V.to_list (student_arrivals []) = [] /\
  V.to_list (student_arrivals [TelephoneCall]) = [] /\
  V.to_list (student_arrivals [Arrival Visitor]) = [].
Proof. repeat split; reflexivity. Qed.

Ltac exhibit_empty_student_vector :=
  exists 0; split; [reflexivity|]; exists (V.nil person); cbn;
  split; [constructor|]; split; [intros x []|];
  intros x [<-|[]]; cbn; intuition discriminate.

Example an_empty_history_makes_the_sentence_true_without_an_arrival :
  no_student_came [] /\ ~ some_arrival_without_students [].
Proof. split; [exhibit_empty_student_vector|intros [e [[] _]]]. Qed.

Example a_visitor_arriving_alone_also_makes_the_sentence_true :
  no_student_came [Arrival Visitor] /\ arrival_of Visitor (Arrival Visitor) = true.
Proof. split; [exhibit_empty_student_vector|reflexivity]. Qed.

Example picking_one_event_can_miss_the_student_in_another :
  let h := [Arrival Visitor; Arrival Ada] in
  V.to_list (student_arrivals h) = [Ada] /\
  some_arrival_without_students h /\ ~ no_student_came h.
Proof.
  cbn zeta. split; [reflexivity|]. split.
  - exists (Arrival Visitor). split; [now left|].
    split; [reflexivity|]. intros s [<-|[]]. reflexivity.
  - intros [k [size [v [nd [allowed covers]]]]].
    change (k = 0) in size. subst k.
    assert (absent : V.to_list v = []).
    { apply List.length_zero_iff_nil, V.length_to_list. }
    assert (present : List.In Ada (V.to_list v)).
    { apply (proj2 (covers Ada (or_introl eq_refl))). reflexivity. }
    rewrite absent in present. exact present.
Qed.

Example a_student_who_arrives_twice_is_counted_once :
  V.to_list (student_arrivals [Arrival Ada; Arrival Ada]) = [Ada].
Proof. reflexivity. Qed.
