(* Vector quantifiers with dependent event types. Chatzikyriakidis & Luo,
   CSLP 2012, sec. 3.3 (33)-(39), and Formal Semantics in Modern Type
   Theories (2020), sec. 7.2, pp. 159-161, (7.34)-(7.42).
   The alignment of participant vectors with indexed event evidence
   and the finite histories below are our proposed combination. *)
From Coq Require Import Lists.List Vectors.Vector Vectors.Fin Arith.
Require CL2012_Vector_Quantifiers_spec CL2012_Collective_Coordination_spec.
Import ListNotations.
Module Q := CL2012_Vector_Quantifiers_spec.
Module C := CL2012_Collective_Coordination_spec.
Module V := Vector.

(* The event kind and its lexical condition may both depend on the
   individual. A complete vector contains precisely the qualifying
   people on the given roster. Negation can scope over event existence. *)
Definition dependent_reading {A} (d : Q.size_rule) (dom : list A)
  (evt : A -> Type) (qualifies : forall x, evt x -> Prop) :=
  Q.select_group d dom (fun n (v : V.t A n) =>
    forall x, List.In x dom ->
      (List.In x (V.to_list v) <-> exists e : evt x, qualifies x e)).

Definition event_reflection_statement : Prop :=
  forall (A : Type) (dom : list A) (evt : A -> Type)
    (qualifies : forall x, evt x -> Prop) (p : A -> bool),
  (forall x, List.In x dom -> (p x = true <-> exists e : evt x, qualifies x e)) ->
  forall d, dependent_reading d dom evt qualifies <-> Q.exhaustive_reading d dom p.

(* No separate enumeration of events or decidability assumption is
   needed for this negative sentence. A qualifying event is sought at
   the type of a person already bound in the restrictor. *)
Definition no_dependent_arrival_statement : Prop :=
  forall (A : Type) (dom : list A) (evt : A -> Type)
    (qualifies : forall x, evt x -> Prop),
  dependent_reading Q.no_one dom evt qualifies <->
    ~ exists x, List.In x dom /\ exists e : evt x, qualifies x e.

(* To retain actual events, each vector position carries an event at
   the type indexed by its individual. This is Type-valued evidence.
   No extraction of a Type witness from a Prop existential is assumed. *)
Definition event_evidence {A n} (evt : A -> Type)
  (qualifies : forall x, evt x -> Prop) (v : V.t A n) : Type :=
  forall i : Fin.t n, {e : evt (V.nth v i) | qualifies (V.nth v i) e}.

(* One event shared by a group, with the arity constraint of (33). *)
Definition group_event {A E} (happened : E -> Prop) (participates : E -> A -> Prop)
  k (v : V.t A (k + 2)) : Type :=
  {e : E | happened e /\ forall i, participates e (V.nth v i)}.

(* Same-event condition, with an explicit map forgetting it. *)
Definition from_shared_event {A E} (happened : E -> Prop)
  (participates : E -> A -> Prop) k (v : V.t A (k + 2))
  (joint : group_event happened participates k v) :
  event_evidence (fun x => {e : E | participates e x})
    (fun x e => happened (proj1_sig e)) v :=
  fun i => exist _ (exist _ (proj1_sig joint) (proj2 (proj2_sig joint) i))
    (proj1 (proj2_sig joint)).

(* Finite histories. The actor is a mandatory field of every occurrence.
   A phone call belongs to its actor's event type and fails "came". *)
Inductive kind := Arrival | Call.
Record occurrence := obs {ticket : nat; actor : nat; action : kind}.
Definition events_of (history : list occurrence) (x : nat) :=
  {e : occurrence | List.In e history /\ actor e = x}.
Definition came {history x} (e : events_of history x) := action (proj1_sig e) = Arrival.
Definition report d (history : list occurrence) :=
  dependent_reading d Q.students (events_of history) (fun x e => came e).

Definition visitor_only := [obs 0 9 Arrival; obs 1 3 Call].
Example no_students_came_even_with_an_inhabited_student_event_type :
  report Q.no_one visitor_only /\ inhabited (events_of visitor_only 3).
Proof.
  split.
  - exists 0. split; [reflexivity|]. exists (V.nil nat).
    split; [constructor|]. split; [intros x []|].
    intros x member. split; [intros []|].
    intros [[e [present owns]] arrival].
    destruct present as [s|[s|[]]]; subst e; cbn in owns, arrival.
    + subst x. cbn in member. intuition discriminate.
    + discriminate.
  - constructor. exists (obs 1 3 Call). split; [right; now left|reflexivity].
Qed.

Example no_students_came_in_an_empty_history : report Q.no_one [].
Proof.
  exists 0. split; [reflexivity|]. exists (V.nil nat).
  split; [constructor|]. split; [intros x []|].
  intros x member. split; [intros [] | intros [[e [[] _]] _]].
Qed.

(* Three students came. Student 0 arrived twice. An extra event for the
   same person can be kept in the history without generating a fourth
   participant. The eligibility decision below is witnessed by real
   occurrences in each person's event type. *)
Definition h3 := [obs 10 0 Arrival; obs 11 1 Arrival; obs 12 2 Arrival;
                  obs 13 0 Arrival; obs 14 3 Call].
Definition three_students : V.t nat 3 := V.of_list [0;1;2].

Example three_students_have_indexed_evidence : inhabited
  (event_evidence (events_of h3) (fun x e => came e) three_students).
Proof.
  constructor. intro i. refine (exist _ (exist _ (obs (10 + V.nth three_students i)
    (V.nth three_students i) Arrival) _) eq_refl). split; [|reflexivity].
  assert (member : List.In (V.nth three_students i) [0;1;2]).
  { change (List.In (V.nth three_students i) (V.to_list three_students)).
    apply V.to_list_In, V.In_nth. }
  destruct member as [v|[v|[v|[]]]]; rewrite <- v; cbn; tauto.
Qed.

Example student_zeros_arrival_cannot_be_student_ones_witness :
  ~ exists e : events_of h3 1, proj1_sig e = obs 10 0 Arrival.
Proof. intros [[e [observed owns]] same]. cbn in same. subst e. discriminate. Qed.

Example exactly_three_students_came_in_h3 : report Q.exactly_three h3.
Proof.
  exists 3. split; [reflexivity|]. exists three_students. split.
  - change (List.NoDup (List.seq 0 3)). apply List.seq_NoDup.
  - split; [unfold List.incl; cbn; tauto|].
    intros x member. split.
    + intros present. change (List.In x [0;1;2]) in present.
      refine (ex_intro _ (exist _ (obs (10+x) x Arrival) _) eq_refl). split; [|reflexivity].
      destruct present as [<-|[<-|[<-|[]]]]; cbn; tauto.
    + intros [[e [present owns]] arrival].
      destruct present as [h|[h|[h|[h|[h|[]]]]]]; subst e; cbn in owns, arrival;
        try discriminate; subst x; cbn; tauto.
Qed.

(* Two occasions and two people. Every participant has an indexed
   event, but there is no single event in which they both participate. *)
Inductive day := Monday | Tuesday.
Definition attended day person :=
  match day with Monday => person = false | Tuesday => person = true end.
Definition occasions {k} (v : V.t bool (k+2)) :=
  group_event (fun _ : day => True) attended k v.

Example separate_events_do_not_supply_a_group_event :
  inhabited (event_evidence (fun x => {d : day | attended d x})
    (fun x e => True) Q.two_people) /\ ~ inhabited (@occasions 0 Q.two_people).
Proof.
  split.
  - constructor. intro i.
    destruct (V.nth Q.two_people i) eqn:h.
    + exact (exist _ (exist _ Tuesday eq_refl) I).
    + exact (exist _ (exist _ Monday eq_refl) I).
  - intros [[d [_ all_here]]]. destruct d.
    + specialize (all_here (Fin.FS Fin.F1)). discriminate.
    + specialize (all_here Fin.F1). discriminate.
Qed.

Example one_meeting_supplies_evidence_at_both_positions :
  let together := fun (_ : day) (_ : bool) => True in
  inhabited (group_event (fun d => d = Monday) together 0 Q.two_people).
Proof. constructor. exists Monday. split; [reflexivity|intros; exact I]. Qed.

(* The collective reading of (36) itself takes a predicate on vectors.
   Here its scope is inhabitation of an event type indexed by the whole
   selected group. A token is identified by its attendee list in this
   finite meeting model. *)
Definition quantified_group_event offset (events : list (list nat)) :=
  C.collective_and (C.lift_group C.left_human (C.numeral 3 (C.roster 3)))
    (C.lift_group (C.right_human offset) (C.numeral 5 (C.roster 5)))
    (fun v => inhabited (group_event (fun e => List.In e events)
      (fun e x => List.In x e) 6 v)).

Definition collective_event_bridge_statement : Prop :=
  forall offset events, quantified_group_event offset events <-> C.report offset events.

Example three_and_five_supply_one_shared_event :
  quantified_group_event 3 [C.eight_person_meeting].
Proof.
  exists C.first_group. split; [apply (proj1 C.separate_groups_are_internally_distinct)|].
  split; [intros ? _; apply C.D.fin_list_complete|].
  exists C.second_group. split; [apply (proj2 C.separate_groups_are_internally_distinct)|].
  split; [intros ? _; apply C.D.fin_list_complete|].
  constructor. exists C.eight_person_meeting. split; [now left|]. intro i.
  change (List.In (V.nth (C.group_of_eight 3) i) (V.to_list (C.group_of_eight 3))).
  apply V.to_list_In, V.In_nth.
Qed.
