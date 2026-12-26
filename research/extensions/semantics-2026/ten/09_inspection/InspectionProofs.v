(* Scratch proofs for InspectionSpec. *)
Require Import List inquisitive.InqB inquisitive.Questions_Partitions InspectionSpec.
Import ListNotations.
Section General.
Context {W D : Type}.
Theorem combined_partition (cs : list (W -> D)) : is_question W (combined cs).
Proof.
  induction cs as [|c cs IH].
  - unfold is_question. simpl. auto.
  - apply (proj1 (meet_cells W _ _ (proj1 (question_is_partition W) D c) IH)).
Qed.

Lemma agreement (cs : list (W -> D)) (w v : W) :
  combined cs w v <-> forall c, In c cs -> c w = c v.
Proof.
  induction cs as [|c cs IH].
  - simpl. intuition.
  - change (c w = c v /\ combined cs w v <->
            forall d, c = d \/ In d cs -> d w = d v).
    rewrite IH. split.
    + intros [H Hs] d [<-|Hin]. exact H. apply Hs; exact Hin.
    + intros H. split; [apply H; left; reflexivity | intros; apply H; auto].
Qed.

Theorem inspection_cell : @update_statement W D.
Proof.
  intros s w cs. revert s. induction cs as [|c cs IH]; intros s v.
  - unfold answer. simpl. tauto.
  - simpl run. rewrite IH. unfold answer, inspect. simpl.
    unfold meet, of_denotation. tauto.
Qed.

Theorem actual_survives (s : state W) w (cs : list (W -> D)) :
  s w -> run s w cs w.
Proof.
  intro H. apply inspection_cell. split. exact H.
  apply (proj1 (combined_partition cs)).
Qed.

Lemma unrestricted (cs : list (W -> D)) w v :
  run (fun _ => True) w cs v <-> combined cs w v.
Proof. rewrite (inspection_cell (fun _ => True) w cs v). unfold answer. tauto. Qed.

Theorem enumeration (cs ds : list (W -> D)) (s : state W) w v :
  (forall c, In c cs <-> In c ds) -> (run s w cs v <-> run s w ds v).
Proof.
  intro H. rewrite (inspection_cell s w cs v), (inspection_cell s w ds v). unfold answer.
  rewrite !agreement. split; intros [Hs A]; split; auto;
    intros c Hc; apply A; apply H; exact Hc.
Qed.

Lemma pointed_cell (cs ds : list (W -> D)) w :
  kv w cs ds <-> forall v, combined cs w v -> combined ds w v.
Proof.
  split.
  - intros H v Hv. apply agreement. intros d Hd.
    apply H. exact Hd. apply unrestricted. exact Hv.
  - intros H d Hd v Hv. apply unrestricted in Hv.
    exact (proj1 (agreement ds w v) (H v Hv) d Hd).
Qed.

Theorem local_issue : @local_statement W D.
Proof.
  intros w cs ds. rewrite pointed_cell.
  destruct (combined_partition ds) as [R [S T]]. split.
  - intros H i j Hi Hj. apply unrestricted in Hi. apply unrestricted in Hj.
    exact (T i w j (S w i (H i Hi)) (H j Hj)).
  - intros H v Hv. apply (H w v).
    + apply actual_survives. exact I.
    + apply unrestricted. exact Hv.
Qed.

Theorem global_refinement : @global_statement W D.
Proof.
  intros cs ds. split.
  - intros H w. exact (proj1 (pointed_cell cs ds w) (H w)).
  - intros H w. apply pointed_cell. exact (H w).
Qed.

Theorem global_issue : @issue_statement W D.
Proof.
  intros cs ds. split.
  - intro H. apply (proj1 (proj2 (issue_bridge W))).
    apply global_refinement. exact H.
  - intros H w. apply local_issue. apply H. apply local_issue.
    apply pointed_cell. auto.
Qed.

Theorem armstrong : @armstrong_statement W D.
Proof.
  intros w cs ds es. split.
  - intro H. apply pointed_cell. intros v Hv. apply agreement.
    intros d Hd. exact (proj1 (agreement cs w v) Hv d (H d Hd)).
  - split.
    + rewrite !pointed_cell. intuition eauto.
    + intros Hd He a Hin v Hv. apply in_app_iff in Hin.
      destruct Hin as [H|H]. exact (Hd a H v Hv). exact (He a H v Hv).
Qed.
End General.

(* A one-column instance exposes the exact pointwise dependency. *)
Lemma one_column {W D : Type} (w : W) (c d : W -> D) :
  kv w [c] [d] <-> forall v, c w = c v -> d w = d v.
Proof.
  rewrite pointed_cell. simpl. unfold meet, of_denotation. firstorder.
Qed.

Example red_succeeds : kv red [colour] [number].
Proof. apply one_column. intros []; simpl; congruence. Qed.
Example blue_fails : ~ kv blue1 [colour] [number].
Proof.
  rewrite one_column. intro H. specialize (H blue2 eq_refl). discriminate.
Qed.
Example no_refinement :
  ~ entails row (combined [colour]) (combined [number]).
Proof.
  intro H. apply blue_fails. apply (proj2 (global_refinement [colour] [number]) H).
Qed.
Example merged_refines :
  entails row (combined [colour]) (combined [merged]).
Proof.
  apply global_refinement. intros w. apply one_column.
  destruct w; intros []; simpl; congruence.
Qed.
Example repeated_sequence : forall w v,
  run (fun _ => True) w [number; colour; number] v <->
  run (fun _ => True) w [colour; number] v.
Proof. intros. apply enumeration. simpl. tauto. Qed.

(* The authors' example 4. At either of the first two rows d is
   determined. At either of the last two rows e is determined. *)
Theorem pointed_disjunction : pointed_statement.
Proof.
  split.
  - intros []; [left | left | right | right]; apply one_column;
      intros []; simpl; congruence.
  - intros [Hd|He].
    + specialize (Hd r221). rewrite one_column in Hd.
      specialize (Hd r231 eq_refl). discriminate.
    + specialize (He r113). rewrite one_column in He.
      specialize (He r112 eq_refl). discriminate.
Qed.
Check blue_peer. Print Assumptions blue_peer.
Check blue_split. Print Assumptions blue_split.
Check combined_partition. Print Assumptions combined_partition.
Check agreement. Print Assumptions agreement.
Check inspection_cell. Print Assumptions inspection_cell.
Check actual_survives. Print Assumptions actual_survives.
Check unrestricted. Print Assumptions unrestricted.
Check enumeration. Print Assumptions enumeration.
Check pointed_cell. Print Assumptions pointed_cell.
Check local_issue. Print Assumptions local_issue.
Check global_refinement. Print Assumptions global_refinement.
Check global_issue. Print Assumptions global_issue.
Check armstrong. Print Assumptions armstrong.
Check one_column. Print Assumptions one_column.
Check red_succeeds. Print Assumptions red_succeeds.
Check blue_fails. Print Assumptions blue_fails.
Check no_refinement. Print Assumptions no_refinement.
Check merged_refines. Print Assumptions merged_refines.
Check repeated_sequence. Print Assumptions repeated_sequence.
Check pointed_disjunction. Print Assumptions pointed_disjunction.

(* Our extra binary observation. Neither bit alone identifies the
   number, while their joint inspection does at every world. *)
Definition second_bit (w : row) := match w with blue2 => 1 | _ => 0 end.
Example jointly_sufficient :
  ~ kv blue1 [colour] [number] /\
  ~ kv blue1 [second_bit] [number] /\
  forall w, kv w [colour; second_bit] [number].
Proof.
  split. exact blue_fails. split.
  - rewrite one_column. intro H. specialize (H red eq_refl). discriminate.
  - intro w. apply pointed_cell. destruct w; intros []; simpl;
      unfold meet, of_denotation; simpl; intuition discriminate.
Qed.
Check jointly_sufficient. Print Assumptions jointly_sufficient.
