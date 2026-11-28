(* Review probe for Astra's V1 checkpoint (Veltman, Defaults in Update
   Semantics).  Claude, 15 November 2026.  Rule 8 cross-review.  Not
   integrated.  Astra's file is imported unchanged:
     V1_Veltman_spec.v  8e70dbb9...b385
   The five stated obligations are proved.  None of the proofs uses the
   [complete] premise. *)

From Coq Require Import List Bool.
Import ListNotations.
Require Import V1_Veltman_spec.

Section Review.
Variable W : Type.
Variable worlds : list W.
Variable val : W -> nat -> bool.

Theorem rv_classical_reduction : classical_reduction_statement val.
Proof.
  intros p. induction p as [n|p IH|p IH1 q IH2|p IH1 q IH2]; intros s w; simpl.
  - reflexivity.
  - rewrite IH. destruct (s w), (truth val p w); reflexivity.
  - rewrite IH1, IH2.
    destruct (s w), (truth val p w), (truth val q w); reflexivity.
  - rewrite IH1, IH2.
    destruct (s w), (truth val p w), (truth val q w); reflexivity.
Qed.

Theorem rv_might_compatibility : might_compatibility_statement worlds val.
Proof.
  intros _ p s Hs. unfold might.
  destruct (compatible worlds val p s) eqn:E.
  - split; [intros _; reflexivity | intros _ w; reflexivity].
  - split; [|discriminate]. intros H. exfalso.
    apply existsb_exists in Hs. destruct Hs as [w [_ Hw]].
    specialize (H w). simpl in H. rewrite Hw in H. discriminate H.
Qed.

Lemma refine_preorder (eps : pattern W) (p : formula) :
  preorder eps -> preorder (refine val eps p).
Proof.
  intros [R T]. split.
  - intros w. unfold refine. rewrite R.
    destruct (truth val p w); reflexivity.
  - intros u v w H1 H2. unfold refine in *.
    apply andb_true_iff in H1. apply andb_true_iff in H2.
    destruct H1 as [A1 B1]. destruct H2 as [A2 B2].
    apply andb_true_iff. split; [exact (T u v w A1 A2)|].
    destruct (truth val p w), (truth val p v), (truth val p u);
      simpl in *; try reflexivity; discriminate.
Qed.

Lemma refine_keeps_normal (eps : pattern W) (p : formula) (w : W) :
  normal worlds eps w = true -> truth val p w = true ->
  normal worlds (refine val eps p) w = true.
Proof.
  unfold normal. rewrite !forallb_forall. intros N P v Hv.
  unfold refine. rewrite (N v Hv), P.
  destruct (truth val p v); reflexivity.
Qed.

Theorem rv_valid_update : valid_update_statement worlds val.
Proof.
  intros _ c [[eps s]|] Hv; [|exact I].
  destruct Hv as [Hpre [Hn Hs]]. destruct c as [p|p|p]; unfold update.
  - cbv zeta.
    destruct (existsb (fun w => s w && truth val p w) worlds) eqn:E;
      [|exact I].
    split; [exact Hpre|]. split; [exact Hn | exact E].
  - destruct (existsb (fun w => normal worlds eps w && truth val p w) worlds)
      eqn:E; [|exact I].
    split; [apply refine_preorder; exact Hpre|]. split; [|exact Hs].
    apply existsb_exists in E. destruct E as [w [Hw Hc]].
    apply andb_true_iff in Hc. destruct Hc as [Nw Pw].
    apply existsb_exists. exists w.
    split; [exact Hw | apply refine_keeps_normal; assumption].
  - destruct (forallb (fun w => negb (optimal worlds eps s w) || truth val p w)
                      worlds); [|exact I].
    split; [exact Hpre|]. split; assumption.
Qed.

Theorem rv_normal_refinement : normal_refinement_statement worlds val.
Proof.
  intros _ eps p _ E w.
  apply existsb_exists in E. destruct E as [v0 [Hv0 Hc]].
  apply andb_true_iff in Hc. destruct Hc as [N0 P0].
  apply eq_true_iff_eq. split.
  - intros H. unfold normal in H. rewrite forallb_forall in H.
    apply andb_true_iff. split.
    + unfold normal. apply forallb_forall. intros v Hv.
      specialize (H v Hv). unfold refine in H.
      apply andb_true_iff in H. exact (proj1 H).
    + specialize (H v0 Hv0). unfold refine in H.
      apply andb_true_iff in H. destruct H as [_ H].
      rewrite P0 in H. simpl in H. exact H.
  - intros H. apply andb_true_iff in H. destruct H as [N P].
    apply refine_keeps_normal; assumption.
Qed.

Theorem rv_default_persistence : default_persistence_statement worlds val.
Proof.
  intros _ eps s p q _ Hacc. unfold update in *. cbv zeta.
  destruct (existsb (fun w => normal worlds eps w && truth val p w) worlds)
    eqn:E; [|contradiction].
  destruct (existsb (fun w => s w && truth val q w) worlds); [|exact I].
  rewrite E. split; [exact (proj1 Hacc) | intros w; reflexivity].
Qed.
End Review.

Print Assumptions rv_classical_reduction.
Print Assumptions rv_might_compatibility.
Print Assumptions rv_valid_update.
Print Assumptions rv_normal_refinement.
Print Assumptions rv_default_persistence.
