(* Two closed instances of CL2012: Sundholm 1989, pp. 7-8 (23),
   and the person-indexed event interpretation of CL 2020, sec. 7.2.
   Relate majority to actual arrivals in the finite class of four. *)
From Coq Require Import Lists.List Vectors.Vector Arith Lia.
Require CL2012_Vector_Events_spec CL2012_Vector_Quantifiers_spec.
Import ListNotations.
Module E := CL2012_Vector_Events_spec.
Module Q := CL2012_Vector_Quantifiers_spec.

Example most_came_in_the_three_student_history : E.report Q.majority E.h3.
Proof.
  destruct E.exactly_three_students_came_in_h3 as [k [three rest]].
  exists k. split; [|exact rest].
  change (k = 3) in three. subst k. change (4 < 2 * 3). lia.
Qed.

Definition four_arrivals_by_one :=
  [E.obs 10 0 E.Arrival; E.obs 11 0 E.Arrival;
   E.obs 12 0 E.Arrival; E.obs 13 0 E.Arrival].

Example four_arrivals_by_one_student_do_not_make_a_majority :
  ~ E.report Q.majority four_arrivals_by_one.
Proof.
  intros [k [major [v [nd [available covers]]]]].
  assert (only_zero : List.incl (Vector.to_list v) [0]).
  { intros x hx.
    destruct (proj1 (covers x (available x hx)) hx) as [[e [observed actor]] kind].
    destruct observed as [h|[h|[h|[h|[]]]]]; subst e; cbn in actor;
      subst x; now left. }
  pose proof (List.NoDup_incl_length nd only_zero) as bound.
  rewrite Vector.length_to_list in bound. cbn in bound.
  change (4 < 2 * k) in major. lia.
Qed.

(* Single-meeting reading, on the same class of four. A majority
   witness here must fit within one recorded event. *)
Definition most_met (meetings : list (list nat)) :=
  Q.select_group Q.majority Q.students (fun _ v => Q.C.attends_one meetings v).

Example three_at_one_meeting_are_a_majority : most_met [[0;1;2]].
Proof.
  exists 3. split; [change (4 < 2 * 3); lia|].
  exists (Vector.of_list [0;1;2]). split.
  - change (List.NoDup (List.seq 0 3)). apply List.seq_NoDup.
  - split; [unfold List.incl; cbn; tauto|].
    exists [0;1;2]. split; [now left|apply List.incl_refl].
Qed.

Example two_separate_pairs_do_not_make_one_majority_meeting :
  ~ most_met [[0;1];[2;3]].
Proof.
  intros [k [major [v [nd [classroom [e [recorded incl]]]]]]].
  pose proof (List.NoDup_incl_length nd incl) as bound.
  rewrite Vector.length_to_list in bound. change (4 < 2 * k) in major.
  destruct recorded as [h|[h|[]]]; subst e; cbn in bound; lia.
Qed.
