(* Dowty 1991, section 6, p.567: parts of a theme map to parts of a
   mowing event. The text also asks what can be learned by inspecting
   the lawn or the mower. Our two-strip model distinguishes those claims.
   Role counting is defined in Dowty_spec (sections 7-8 of the source). *)
From Coq Require Import List Bool Arith.
Require Import Dowty_spec.
Import ListNotations.

Inductive strip := west | east.
Inductive extent := neither_cut | west_cut | east_cut | both_cut.
Definition contains x s :=
  match x,s with
  | both_cut,_ | west_cut,west | east_cut,east => true
  | _,_ => false
  end.
Definition within a b :=
  forall s, contains a s = true -> contains b s = true.

(* Index a subevent by the two strokes it contains. Names of the four
   subevents are distinct from names for extents of grass. *)
Inductive stage := idle | west_stroke | east_stroke | finished.
Definition event_for x :=
  match x with neither_cut => idle | west_cut => west_stroke
             | east_cut => east_stroke | both_cut => finished end.
Definition cut_extent e :=
  match e with idle => neither_cut | west_stroke => west_cut
             | east_stroke => east_cut | finished => both_cut end.
Definition event_part e f :=
  forall s, (match e, s with
    | finished,_ | west_stroke,west | east_stroke,east => true | _,_ => false end) = true ->
    (match f, s with
    | finished,_ | west_stroke,west | east_stroke,east => true | _,_ => false end) = true.
Definition preserves_part (map_event : extent -> stage) :=
  forall a b, within a b -> event_part (map_event a) (map_event b).
Definition reads_progress {X : Type} (observe : stage -> X) :=
  exists readout : X -> extent, forall e, readout (observe e) = cut_extent e.

(* In this experiment the worker's observed appearance stays constant.
   A different observation of the worker could be more informative. *)
Definition appearance (_ : stage) := tt.
Example mowing_preserves_parts : preserves_part event_for.
Proof. intros [] [] h s; destruct s; first [exact (h west) | exact (h east)]. Qed.
Example lawn_reports_progress : reads_progress cut_extent.
Proof. exists (fun p => p). reflexivity. Qed.
Example looking_at_mower_is_inconclusive : ~ reads_progress appearance.
Proof. intros [r h]. pose proof (h idle) as a. pose proof (h finished) as b.
       change (r tt = neither_cut) in a. change (r tt = both_cut) in b. congruence. Qed.
Example constant_map_preserves_parts : preserves_part (fun _ => idle).
Proof. intros a b h s k. exact k. Qed.

Definition stages := [idle;west_stroke;east_stroke;finished].
Definition stage_rank e :=
  match e with idle => 0 | west_stroke | east_stroke => 1 | finished => 2 end.
(* Our finite diagnostic checks whether equal observations ever coincide
   with DIFFERENT degrees of completion. This tests the progress reading,
   weaker than recovering the entire extent. *)
Definition tracks_degree {X} (same : X -> X -> bool) (observe : stage -> X) :=
  forallb (fun e => forallb (fun f => implb (same (observe e) (observe f))
                                         (Nat.eqb (stage_rank e) (stage_rank f))) stages) stages.
Definition lawn_degree x :=
  match x with neither_cut => 0 | west_cut | east_cut => 1 | both_cut => 2 end.
Definition degree_from_lawn := tracks_degree Nat.eqb (fun e => lawn_degree (cut_extent e)).
Definition degree_from_worker := tracks_degree (fun _ _ : unit => true) appearance.
Definition degree_as_patient flag := {| entails_agent := fun _ => false;
  entails_patient := fun f => match f with Incremental => flag | _ => false end |}.

Example measured_feature_breaks_tie :
  degree_from_lawn = true /\ degree_from_worker = false /\
  availability false 0 (degree_as_patient degree_from_worker)
                       (degree_as_patient degree_from_lawn) = (true,false).
Proof. repeat split; reflexivity. Qed.

(* Inspect the exact order in Linglib's outranks_iff at daf7d986.
   Its first disjunct is a strict Proto-Agent advantage. These profiles
   put both independent maxima on the same participant. This example
   tests encodings, not an attested lexical verb. *)
Definition lexicographic full a b :=
  let '(aa, ap) := counts full a in let '(ba, bp) := counts full b in
  (ba <? aa) || ((aa =? ba) && (ap <? bp)).
Definition weaker := {| entails_agent := entails_agent undergoer;
                         entails_patient := entails_patient initiator |}.
Example two_policies_diverge :
  counts false affected_initiator = (2,2) /\ counts false weaker = (1,1) /\
  lexicographic false affected_initiator weaker = true /\
  availability false 0 affected_initiator weaker = (false,false).
Proof. repeat split; reflexivity. Qed.

Print Assumptions mowing_preserves_parts. Print Assumptions lawn_reports_progress.
Print Assumptions looking_at_mower_is_inconclusive.
Print Assumptions constant_map_preserves_parts.
Print Assumptions measured_feature_breaks_tie. Print Assumptions two_policies_diverge.

