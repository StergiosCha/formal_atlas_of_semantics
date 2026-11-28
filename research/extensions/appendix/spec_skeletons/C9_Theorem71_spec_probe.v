(* C9 small dependency and finite-separation probe, 14 November 2026.
   NOT a proof round for Theorem 7.1. No general source law is proved.
   Reuses unchanged C2 through C9_Theorem71_spec.
   All finite carriers and maps are comparison-added, not source models.
   Primary source locators and choices are in the statement file. *)

Require Import C2_CN_Dual_spec C9_Theorem71_spec.
Import C9.

(* Native heterogeneous equality transports properties of the TYPE too.
   These two finite tests need neither same-type collapse nor classical
   logic. They must not be transferred to a different equality relation. *)
Lemma native_unit_bool_separated (u : unit) (b : bool) :
  ~ native_heq unit u bool b.
Proof.
  intro H.
  assert (K : forall x y : bool, x = y).
  { refine (native_heq_ind unit u
      (fun (T : Type) (_ : T) => forall x y : T, x = y)
      _ bool b H).
    intros [] []. reflexivity. }
  discriminate (K true false).
Qed.

Lemma native_bool_unit_separated (b : bool) (u : unit) :
  ~ native_heq bool b unit u.
Proof.
  intro H.
  assert (K : exists x y : unit, x <> y).
  { refine (native_heq_ind bool b
      (fun (T : Type) (_ : T) => exists x y : T, x <> y)
      _ unit u H).
    exists true, false. discriminate. }
  destruct K as [[] [[] K]]. apply K. reflexivity.
Qed.

Example strict_inclusion_incompatible : strict_inclusion_incompatible_statement.
Proof.
  split. exact proper_injection_instance.
  intro H. exact (native_unit_bool_separated tt true (H tt)).
Qed.

Example native_A3_separation :
  ~ A3_statement unit bool unit unit_into_bool.
Proof.
  intro H.
  assert (N : NOT_native bool (fun _ => True) unit tt).
  { intros b e _. exact (native_bool_unit_separated b tt e). }
  exact (H proper_injection_instance (fun _ => True) tt N
    tt (native_heq_refl unit tt) I).
Qed.

Example native_A4_separation :
  ~ A4_statement unit bool unit unit_into_bool.
Proof.
  intro H.
  assert (N : forall b : bool, NOT_native unit (fun _ => True) bool b).
  { intros b u e _. exact (native_unit_bool_separated u b e). }
  exact (H proper_injection_instance (fun _ => True) N
    tt tt (native_heq_refl unit tt) I).
Qed.

Example native_A5_separation :
  ~ A5_statement unit bool bool unit_into_bool.
Proof.
  intro H.
  assert (N : exists u : unit, NOT_native bool (fun _ => True) unit u).
  { exists tt. intros b e _. exact (native_bool_unit_separated b tt e). }
  destruct (H proper_injection_instance (fun _ => True) N) as [b Nb].
  exact (Nb b (native_heq_refl bool b) I).
Qed.

Example native_Ad3_separation :
  ~ Ad3_statement unit bool unit unit_into_bool.
Proof.
  intro H.
  assert (N : NOT_native bool (fun _ => True) unit tt).
  { intros b e _. exact (native_bool_unit_separated b tt e). }
  exact (H proper_injection_instance (fun _ => True) tt positive_DO_instance N).
Qed.

Example native_Ad4_separation :
  ~ Ad4_statement unit bool unit unit_into_bool.
Proof.
  intro H.
  assert (N : forall b : bool, ~ DO_native unit bool (fun _ => True) b).
  { intros b D. apply D. intros u e _.
    exact (native_unit_bool_separated u b e). }
  exact (H proper_injection_instance (fun _ => True) N tt positive_DO_instance).
Qed.

Example native_Ad5_separation :
  ~ Ad5_statement unit bool bool unit_into_bool.
Proof.
  intro H.
  assert (N : exists u : unit, ~ DO_native bool unit (fun _ => True) u).
  { exists tt. intro D. apply D. intros b e _.
    exact (native_bool_unit_separated b tt e). }
  destruct (H proper_injection_instance (fun _ => True) N) as [b Nb].
  apply Nb. intro K. exact (K b (native_heq_refl bool b) I).
Qed.

Example proper_inclusion_separates : proper_inclusion_separates_statement.
Proof.
  split. exact proper_injection_instance.
  split. exact native_A3_separation.
  split. exact native_A4_separation.
  split. exact native_A5_separation.
  split. exact native_Ad3_separation.
  split. exact native_Ad4_separation.
  exact native_Ad5_separation.
Qed.

(* Two short tests justify NECESSARY conditions. They do not establish
   sufficiency and do not assume either source law globally. *)
Lemma A1_unit_requires_DNE : A1_unit_requires_DNE_statement.
Proof.
  intros H P NN.
  apply (proj1 (H (fun _ : unit => P) tt)).
  intro N. apply NN. intro p.
  exact (N tt (native_heq_refl unit tt) p).
Qed.

Lemma A1_requires_collapse : A1_requires_collapse_statement.
Proof.
  intros A H x y E. symmetry.
  apply (proj1 (H (fun z : A => z = x) y)).
  intro N. exact (N x E eq_refl).
Qed.

Check native_unit_bool_separated.
Check native_bool_unit_separated.
Check strict_inclusion_incompatible.
Check native_A3_separation.
Check native_A4_separation.
Check native_A5_separation.
Check native_Ad3_separation.
Check native_Ad4_separation.
Check native_Ad5_separation.
Check proper_inclusion_separates.
Check A1_unit_requires_DNE.
Check A1_requires_collapse.
Print C9.A1_unit_requires_DNE_statement.
Print C9.A1_requires_collapse_statement.
Print Assumptions native_unit_bool_separated.
Print Assumptions native_bool_unit_separated.
Print Assumptions strict_inclusion_incompatible.
Print Assumptions native_A3_separation.
Print Assumptions native_A4_separation.
Print Assumptions native_A5_separation.
Print Assumptions native_Ad3_separation.
Print Assumptions native_Ad4_separation.
Print Assumptions native_Ad5_separation.
Print Assumptions proper_inclusion_separates.
Print Assumptions A1_unit_requires_DNE.
Print Assumptions A1_requires_collapse.
