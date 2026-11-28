(* edu_heim_instructor_checks.v
   Instructor-side checks for the proposed Heim accommodation activity.
   Compiled on 14 November 2026 with Coq 8.20.1 in a private clone of the
   Formal Atlas at revision 78404c4c9ab266cb07c0539f7ff39f47c669f1db.

   STATUS. This file is NOT part of the repository and is not proposed as a new
   result. Every statement is an instance of a general theorem that already
   exists (local_world_truth, global_world_truth, local_global_domain_difference
   in Heim1982_Policies.v; existentially_supported_introduction_preserves_worlds
   in Heim1982_Extensions.v), or a computation check between existing
   definitions. It records what a student edit should be compared against.

   Compile from the repository root, after building the Heim modules:
     coqc -R atlas "" <this file>
   Reading convention used below: P is the descriptive predicate ("king"),
   Q is the predicate under negation ("had lunch"). *)
From Coq Require Import List Arith Bool Lia.
From dynamic Require Import Heim1982 Heim1982_Examples Heim1982_Extensions
  Heim1982_Indexed Heim1982_Binding Heim1982_Integration Heim1982_EndToEnd
  Heim1982_Policies.

(* Unfoldings used by the plain-language glosses in the dossier. Each holds by
   computation from the definitions in Heim1982.v and Heim1982_Policies.v. *)
Section Unfoldings.
Context {W D : Type}.
Example repair_satisfaction : forall (F : @File W D) i (P : W -> D -> Prop) w g,
  sat (description_repair F i P) w g <-> sat F w g /\ P w (g i).
Proof. intros; reflexivity. Qed.
Example repair_domain : forall (F : @File W D) i (P : W -> D -> Prop) j,
  dom (description_repair F i P) j <-> dom F j \/ j = i.
Proof. intros; simpl; intuition. Qed.
Example local_domain : forall (F : @File W D) i (P Q : W -> D -> Prop) j,
  dom (local_result F i P Q) j <-> dom F j.
Proof. intros; reflexivity. Qed.
Example global_domain : forall (F : @File W D) i (P Q : W -> D -> Prop) j,
  dom (global_result F i P Q) j <-> dom F j \/ j = i.
Proof. intros; simpl; intuition. Qed.
Example use_is_domain_membership : forall (F : @File W D) i,
  licensed (Use i) F <-> dom F i.
Proof. intros; reflexivity. Qed.
Example negation_rule_unfolds : forall (F : @File W D) (p : @Formula W D) w g,
  sat (update (Not p) F) w g <->
  sat F w g /\ ~ exists h, agree (dom F) g h /\ sat (update p F) w h.
Proof. intros; reflexivity. Qed.
End Unfoldings.

Module EduChecks.
Import NegationModels.

(* Case 3 of the four-case table: a king exists and had lunch.
   Both readings are false; the pronoun contrast is unchanged. *)
Theorem king_lunched_both_false_pronoun_contrast_remains :
  ~ world_content (local_result F 0 king lunch) tt /\
  ~ world_content (global_result F 0 king lunch) tt /\
  ~ licensed (Use 0) (local_result F 0 king lunch) /\
  licensed (Use 0) (global_result F 0 king lunch).
Proof.
  split.
  - rewrite local_world_truth.
    + intros [_ Hnone]; apply Hnone; exists true; split; [reflexivity|exact I].
    + apply supported_implies_B, empty_supported.
    + simpl; tauto.
  - split.
    + rewrite global_world_truth.
      * intros [_ [x [_ Hn]]]; apply Hn; exact I.
      * apply supported_implies_B, empty_supported.
      * simpl; tauto.
    + apply local_global_domain_difference; simpl; tauto.
Qed.

(* Case 4: both individuals satisfy the description, exactly one had lunch.
   Local is false and global is true: the description carries no uniqueness
   requirement in this encoding. *)
Definition both_kings (_ : unit) (_ : bool) := True.
Definition only_true_lunched (_ : unit) (x : bool) := x = true.
Theorem two_kings_local_false_global_true :
  ~ world_content (local_result F 0 both_kings only_true_lunched) tt /\
  world_content (global_result F 0 both_kings only_true_lunched) tt.
Proof.
  split.
  - rewrite local_world_truth.
    + intros [_ Hnone]; apply Hnone; exists true; split; [exact I|reflexivity].
    + apply supported_implies_B, empty_supported.
    + simpl; tauto.
  - apply global_world_truth; [apply supported_implies_B, empty_supported|simpl; tauto|].
    split; [exists (fun _ => false); exact I|].
    exists false; split; [exact I|intro E; discriminate E].
Qed.

(* Worlds against assignments, for the file that global repair builds in the
   existing-king model: the same worlds, fewer satisfying assignments. *)
Theorem king_repair_keeps_worlds_loses_assignments :
  (forall w, world_content (description_repair F 0 king) w <-> world_content F w) /\
  exists w g, sat F w g /\ ~ sat (description_repair F 0 king) w g.
Proof.
  split.
  - apply existentially_supported_introduction_preserves_worlds.
    + apply supported_implies_B, empty_supported.
    + simpl; tauto.
    + intros w _; exists true; reflexivity.
  - exists tt, (fun _ => false); split; [exact I|].
    intros [_ H]; discriminate H.
Qed.

(* By computation, that repaired file is the file G of
   RequirementModels.world_preservation_is_not_Sat_preservation. *)
Example king_repair_is_requirement_model :
  description_repair F 0 king = RequirementModels.G.
Proof. reflexivity. Qed.

(* A following sentence "He_0 is Q" is licensed after global repair only. *)
Theorem next_sentence_with_pronoun :
  forall Q : unit -> bool -> Prop,
  ~ licensed (Seq (Use 0) (unary 0 Q)) (local_result F 0 king no_lunch) /\
  licensed (Seq (Use 0) (unary 0 Q)) (global_result F 0 king no_lunch).
Proof.
  intro Q; split.
  - intros [H _]; revert H; apply local_global_domain_difference; simpl; tauto.
  - split; [|exact I]. apply local_global_domain_difference; simpl; tauto.
Qed.

(* A description true of every individual loses no assignment. *)
Example trivial_entry_loses_no_assignment :
  forall w g, sat F w g ->
  sat (update (indefinite 0 (fun (_ : unit) (_ : bool) => True)) F) w g.
Proof. intros w g H; split; [exact H|exact I]. Qed.
End EduChecks.

(* The king example of Heim1982_Extensions and the absent-king example of
   Heim1982_Policies use the same repaired file and the same two results. *)
Example extensions_king_file_is_policy_repair :
  RequirementModels.king_file =
  description_repair RequirementModels.F 0 RequirementModels.no_king.
Proof. reflexivity. Qed.
Example extensions_local_is_policy_local :
  negative_result RequirementModels.F
    (update RequirementModels.king_body RequirementModels.king_file) =
  local_result RequirementModels.F 0 RequirementModels.no_king RequirementModels.lunch.
Proof. reflexivity. Qed.
Example extensions_global_is_policy_global :
  negative_result RequirementModels.king_file
    (update RequirementModels.king_body RequirementModels.king_file) =
  global_result RequirementModels.F 0 RequirementModels.no_king RequirementModels.lunch.
Proof. reflexivity. Qed.

(* Two worlds: a king exists in world [true] only; nobody had lunch.
   Local repair keeps both worlds; global repair removes the kingless one. *)
Module TwoWorlds.
Definition F2 : @File bool bool := empty_file.
Definition king2 (w : bool) (x : bool) := w = true /\ x = true.
Definition lunch2 (_ : bool) (_ : bool) := False.
Theorem local_keeps_both_worlds_global_removes_the_kingless_one :
  (forall w, world_content (local_result F2 0 king2 lunch2) w) /\
  world_content (global_result F2 0 king2 lunch2) true /\
  ~ world_content (global_result F2 0 king2 lunch2) false.
Proof.
  assert (HB : condition_B F2) by (apply supported_implies_B, empty_supported).
  assert (Hfresh : ~ dom F2 0) by (simpl; tauto).
  split.
  - intro w; apply local_world_truth; [exact HB|exact Hfresh|].
    split; [exists (fun _ => false); exact I|intros [x [_ H]]; exact H].
  - split.
    + apply global_world_truth; [exact HB|exact Hfresh|].
      split; [exists (fun _ => false); exact I|].
      exists true; split; [split; reflexivity|intro H; exact H].
    + rewrite global_world_truth; [|exact HB|exact Hfresh].
      intros [_ [x [[E _] _]]]; discriminate E.
Qed.
End TwoWorlds.

Print Assumptions repair_satisfaction.
Print Assumptions repair_domain.
Print Assumptions local_domain.
Print Assumptions global_domain.
Print Assumptions use_is_domain_membership.
Print Assumptions negation_rule_unfolds.
Print Assumptions EduChecks.king_lunched_both_false_pronoun_contrast_remains.
Print Assumptions EduChecks.two_kings_local_false_global_true.
Print Assumptions EduChecks.king_repair_keeps_worlds_loses_assignments.
Print Assumptions EduChecks.king_repair_is_requirement_model.
Print Assumptions EduChecks.next_sentence_with_pronoun.
Print Assumptions EduChecks.trivial_entry_loses_no_assignment.
Print Assumptions extensions_king_file_is_policy_repair.
Print Assumptions extensions_local_is_policy_local.
Print Assumptions extensions_global_is_policy_global.
Print Assumptions TwoWorlds.local_keeps_both_worlds_global_removes_the_kingless_one.
