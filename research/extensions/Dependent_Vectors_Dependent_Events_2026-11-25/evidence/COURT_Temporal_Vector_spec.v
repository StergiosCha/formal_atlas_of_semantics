(* Statement checkpoint. All three general comparisons and all courtyard
   models are ours. Chatzikyriakidis & Luo, CSLP 2012 (2013), sec. 3.3
   (32)-(39), author pp. 10-12: participant vectors. Their Formal Semantics
   in Modern Type Theories (2020), sec. 7.2, pp. 159-161: indexed events.
   Ranta, Type-Theoretical Grammar (1994), secs. 5.5-5.6, pp. 109-112:
   a time and evidence at that time; secs. 6.1-6.2, pp. 125-127: sequential
   discourse. The following dynamic numeral interface is our proposal. *)
From Coq Require Import Lists.List Vectors.Vector Vectors.Fin Arith.PeanoNat.
Require CL2012_Vector_Events_spec CL2012_Vector_Quantifiers_spec R94_Temporal_Anaphora_spec.
Import ListNotations.
Module Q := CL2012_Vector_Quantifiers_spec.
Module E := CL2012_Vector_Events_spec.
Module R := R94_Temporal_Anaphora_spec.
Module V := Vector.

(* A is the student restrictor. The premise is exhaustive in A, so a
   fourth crosser defeats an exactly-three update. Field order records
   no semantic priority among the k distinct members. *)
Record counted (A T : Type) (k : nat) := {
  members : V.t A k;
  distinct_members : List.NoDup (V.to_list members);
  crossing : A -> T -> Type;
  coverage : forall a, List.In a (V.to_list members) <->
                       exists t, inhabited (crossing a t)
}.
Arguments members {A T k} _.
Arguments crossing {A T k} _ _ _.

(* Resolve "then" at an explicitly fixed crossing, or range over the
   alternatives at a given participant before a focus has been fixed. *)
Definition fixed {T O} {C : T -> Type} (obs : T -> O) (query : O -> Prop)
    (event : R.dated C) := query (obs (R.at_time event)).
Definition possible {T O} (C : T -> Type) (obs : T -> O) (query : O -> Prop) :=
  exists event : R.dated C, fixed obs query event.
Definition observed {T O} (C : T -> Type) (obs : T -> O) (o : O) :=
  possible C obs (fun v => v = o).

(* C1. The least information up to all named-person tests on O is the
   person-to-observed-values relation. This concerns the discourse after
   a successful numeral, with its witnesses still available. *)
Definition temporal_profile_statement : Prop :=
  forall A T O k (h h' : counted A T k) (obs : T -> O),
    (forall a (query : O -> Prop),
      possible (crossing h a) obs query <-> possible (crossing h' a) obs query)
    <-> (forall a o, observed (crossing h a) obs o <-> observed (crossing h' a) obs o).

(* Reuse E.event_evidence rather than presuppose that a Prop existential
   in the coverage field can be eliminated to supply a witness in Type. *)
Definition selection {A T k} (h : counted A T k) :=
  E.event_evidence (fun a => R.dated (crossing h a)) (fun _ _ => True) (members h).
Definition selected_at {A T k} (h : counted A T k) (s : selection h) (i : Fin.t k)
    : R.dated (crossing h (V.nth (members h) i)) := proj1_sig (s i).

(* C2. For exact-hour tests obs is identity. For shift tests observations
   may coincide even if times or underlying events differ. *)
Definition single_selection_statement : Prop :=
  forall A T O k (h : counted A T k) (s : selection h) (obs : T -> O),
    (forall (i : Fin.t k) (query : O -> Prop),
      possible (crossing h (V.nth (members h) i)) obs query <->
      fixed obs query (selected_at h s i))
    <-> (forall (i : Fin.t k) (z : R.dated (crossing h (V.nth (members h) i))),
      obs (R.at_time z) = obs (R.at_time (selected_at h s i))).

(* C3. Distributing existential choice over two conjuncts is exact for
   all tests iff every two alternatives have the same observation.
   Empty fibres are included; no witness choice principle is assumed. *)
Definition shared_anchor_statement : Prop :=
  forall (T O : Type) (C : T -> Type) (obs : T -> O),
    (forall (p q : O -> Prop),
      possible C obs (fun x => p x /\ q x) <-> (possible C obs p /\ possible C obs q))
    <-> (forall z w : R.dated C, obs (R.at_time z) = obs (R.at_time w)).

Inductive student := Ada | Ben | Cy | Di.
Definition classroom := [Ada; Ben; Cy; Di].
Definition calendar (first : bool) (a : student) : list nat :=
  match a with
  | Ada => if first then [8;9] else [8;10]
  | Ben => if first then [8;10] else [8;9]
  | Cy => [10]
  | Di => []
  end.
Definition listed (m : bool) (a : student) (t : nat) : Prop := List.In t (calendar m a).
Definition came (m : bool) (a : student) := negb (Nat.eqb (length (calendar m a)) 0).
Definition roster3 := V.of_list [Ada;Ben;Cy].
Definition model (m : bool) : counted student nat 3.
Proof.
  refine {| members := roster3; crossing := fun a t => listed m a t |}.
  - repeat constructor; cbn; intuition congruence.
  - intro a. destruct a, m; cbn; split.
    all: try (intros; exists 8; constructor; cbn; tauto).
    all: try (intros; exists 10; constructor; cbn; tauto).
    all: try (intros; cbn; tauto).
    all: try (intro impossible; exfalso; intuition discriminate).
    all: intros [t [impossible]]; contradiction.
Defined.
Definition at_hour {m a} t (p : listed m a t) : R.dated (crossing (model m) a) :=
  existT _ t p.
Definition early : R.dated (crossing (model true) Ada) := @at_hour true Ada 8 (or_introl eq_refl).
Definition late : R.dated (crossing (model true) Ada) := @at_hour true Ada 9 (or_intror (or_introl eq_refl)).
Definition hour (t:nat) := t.
Definition gate (t:nat) := t = 9.
Definition bell (t:nat) := t = 8.
Definition morning_shift (t:nat) := Nat.ltb t 10.

Definition event_slot (i : Fin.t 3) :=
  {z : R.dated (crossing (model true) (V.nth roster3 i)) | True}.
Definition earliest_vector : selection (model true).
Proof.
  intro i. change (event_slot i).
  refine (Fin.caseS' i event_slot (exist _ early I) _). intro j.
  refine (Fin.caseS' j (fun s => event_slot (Fin.FS s))
    (exist _ (@at_hour true Ben 8 (or_introl eq_refl)) I) _). intro k.
  refine (Fin.caseS' k (fun s => event_slot (Fin.FS (Fin.FS s)))
    (exist _ (@at_hour true Cy 10 (or_introl eq_refl)) I) _).
  exact (Fin.case0 (fun s => event_slot (Fin.FS (Fin.FS (Fin.FS s))))).
Defined.
Example one_indexed_witness_per_member :
  let h := model true in
  (R.at_time (selected_at h earliest_vector Fin.F1),
   R.at_time (selected_at h earliest_vector (Fin.FS Fin.F1)),
   R.at_time (selected_at h earliest_vector (Fin.FS (Fin.FS Fin.F1)))) = (8,8,10).
Proof. reflexivity. Qed.

Example the_quantifier_counts_three_in_both_histories :
  V.to_list (Q.satisfying_vector classroom (came true)) = V.to_list roster3 /\
  V.to_list (Q.satisfying_vector classroom (came false)) = V.to_list roster3.
Proof. split; reflexivity. Qed.

Example changing_ownership_of_the_nine_crossing_changes_the_answer :
  possible (crossing (model true) Ada) hour gate /\
  ~ possible (crossing (model false) Ada) hour gate.
Proof.
  split; [exists late; reflexivity |].
  intros [[t p] yes]. change (t=9) in yes. subst t.
  change (8=9 \/ 10=9 \/ False) in p. intuition discriminate.
Qed.

Example keeping_earliest_can_lose_a_reading :
  possible (crossing (model true) Ada) hour gate /\ ~ fixed hour gate early.
Proof. split; [exists late; reflexivity | discriminate]. Qed.

Example fixed_readings_at_eight_and_nine :
  ~ fixed hour gate early /\ fixed hour gate late.
Proof. split; [discriminate | reflexivity]. Qed.

Example two_tests_do_not_supply_one_good_anchor :
  (possible (crossing (model true) Ada) hour gate /\
   possible (crossing (model true) Ada) hour bell) /\
  ~ possible (crossing (model true) Ada) hour (fun t => gate t /\ bell t).
Proof.
  split; [split; [exists late | exists early]; reflexivity |].
  intros [z [g b]]. unfold gate in g. unfold bell in b. congruence.
Qed.

Example one_person_can_supply_two_dates_in_the_same_shift :
  R.at_time early <> R.at_time late /\
  morning_shift (R.at_time early) = morning_shift (R.at_time late).
Proof. split; [discriminate | reflexivity]. Qed.

Example one_ada_date_suffices_for_every_shift_test_in_H1 :
  forall query : bool -> Prop,
    possible (crossing (model true) Ada) morning_shift query <-> fixed morning_shift query early.
Proof.
  intro query. split; [|intro yes; exists early; exact yes].
  intros [[t p] yes]. change (8=t \/ 9=t \/ False) in p.
  destruct p as [<-|[<-|[]]]; exact yes.
Qed.

Example no_temporal_witness_for_the_nonparticipant :
  ~ possible (crossing (model true) Di) hour (fun _ => True).
Proof. intros [[t []] _]. Qed.

(* Our plural continuation. The argument of "each of them" ranges over
   exactly the people in the numeral witness. Each has a personal signal. *)
Definition signal (a : student) (t : nat) := t =
  match a with Ada => 9 | Ben => 10 | Cy => 10 | Di => 8 end.
Definition each_at_signal (m : bool) :=
  forall a, List.In a (V.to_list (members (model m))) ->
    possible (crossing (model m) a) hour (signal a).
Example same_three_opposite_distributive_continuation :
  each_at_signal true /\ ~ each_at_signal false.
Proof.
  split.
  - intros a inside. destruct a.
    + exists late. reflexivity.
    + exists (@at_hour true Ben 10 (or_intror (or_introl eq_refl))). reflexivity.
    + exists (@at_hour true Cy 10 (or_introl eq_refl)). reflexivity.
    + cbn in inside. intuition discriminate.
  - intro each. exact (proj2 changing_ownership_of_the_nine_crossing_changes_the_answer
                           (each Ada (or_introl eq_refl))).
Qed.
