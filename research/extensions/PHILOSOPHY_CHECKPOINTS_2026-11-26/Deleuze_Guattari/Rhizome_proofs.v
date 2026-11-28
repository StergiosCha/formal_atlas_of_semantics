(* Scratch proofs for the labelled rupture experiment. *)
From Coq Require Import List Bool.
Require Import Rhizome.
Import ListNotations.

Theorem established_detour : old_trace.
Proof.
  intros g entry delivery.
  apply (snoc _ _ [established_in] relay established_out); [| now constructor].
  apply (snoc _ _ [] source established_in); [constructor | now constructor].
Qed.

Theorem new_carriage : can_create_statement.
Proof.
  intros g visits absent.
  assert (enabled : carriage_on (regrow true g) = true).
  { simpl. rewrite absent, visits. reflexivity. }
  split.
  - intro E. inversion E; congruence.
  - split; [now constructor |].
    apply (snoc _ _ [visit] carrier carriage); [| now constructor].
    apply (snoc _ _ [] source visit); [constructor | now constructor].
Qed.

Theorem path_without_carriage : all_paths_without_carriage_statement.
Proof.
  intros g absent a ks b journey. induction journey as [|ks b k c prefix IH edge].
  - exact (fun contradiction => contradiction).
  - intros H. apply in_app_iff in H. destruct H as [old | new].
    + exact (IH old).
    + simpl in new. destruct new as [E | E]; [subst k | contradiction].
      inversion edge; congruence.
Qed.

Theorem same_endpoints_different_evidence : endpoint_observation_loses_history_statement.
Proof.
  split; [exists old_route; exact old_route_survives |].
  split; [exists new_route; exact new_route_enabled |].
  split; [| exact new_route_enabled].
  intro H. apply (path_without_carriage after_cut eq_refl source new_route destination H).
  unfold new_route; simpl; auto.
Qed.

Theorem old_network_preserved_when_disabled : forall g, regrow false g = g.
Proof. intros [d e o v c]. simpl. destruct c; reflexivity. Qed.

Theorem additional_break_makes_rule_decisive :
  ~ transmits (regrow false two_breaks) /\ transmits (regrow true two_breaks).
Proof.
  split.
  - rewrite old_network_preserved_when_disabled. exact twice_cut_no_transmission.
  - exists new_route. exact twice_cut_resumes.
Qed.

Theorem final_graph_forgets_acquisition : snapshot_history_statement.
Proof.
  intros [classify valid].
  pose (final := regrow true after_cut).
  assert (has_edge : edge final carrier carriage destination) by (constructor; reflexivity).
  assert (newly : acquired after_cut final) by (split; [exact dormant_edge_missing | exact has_edge]).
  pose proof (proj2 (valid after_cut true) newly) as yes.
  pose proof (valid final false) as kept.
  rewrite old_network_preserved_when_disabled in kept.
  destruct (proj1 kept yes) as [absent _]. exact (absent has_edge).
Qed.

Theorem same_initial_and_final_networks : shared_start_history_statement.
Proof.
  unfold shared_start_history_statement.
  rewrite !old_network_preserved_when_disabled.
  assert (carried : edge (regrow true after_cut) carrier carriage destination)
    by (constructor; reflexivity).
  split; [reflexivity |]. split.
  - split; [exact dormant_edge_missing | exact carried].
  - intros [absent _]. exact (absent carried).
Qed.
