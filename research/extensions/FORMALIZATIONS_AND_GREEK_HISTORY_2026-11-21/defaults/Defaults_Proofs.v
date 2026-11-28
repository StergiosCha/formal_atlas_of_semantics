(* Veltman, Defaults in Update Semantics, typescript sections 2-3,
   definitions 3.2-3.9. The five earlier proofs are by Claude and are
   imported intact. Idempotence is part of the source's Proposition 3.6.
   The test about the enumeration and its counterexample are ours. *)
From Coq Require Import List Bool.
Require Import V1_Veltman_spec V1_review_probe_by_Claude.
Import ListNotations.
Set Implicit Arguments.

Section Finite.
Variable W : Type.
Variable worlds : list W.
Variable val : W -> nat -> bool.

Theorem semantic_normality : complete worlds ->
  forall (eps : pattern W) w,
  normal worlds eps w = true <-> forall v, eps w v = true.
Proof.
  intros all eps w. unfold normal. rewrite forallb_forall. split.
  - intros h v. exact (h v (all v)).
  - intros h v _. exact (h v).
Qed.

Theorem normally_idempotent : forall p (sigma : dstate W),
  deq (update worlds val (Normally p) (update worlds val (Normally p) sigma))
      (update worlds val (Normally p) sigma).
Proof.
  intros p [[eps s]|]; [|exact I]. cbn.
  destruct (existsb (fun w => normal worlds eps w && truth val p w) worlds)
    eqn:works; [|exact I]. cbn.
  assert (again : existsb (fun w => normal worlds (refine val eps p) w &&
                                     truth val p w) worlds = true).
  { apply existsb_exists in works. destruct works as [w [listed raises]].
    apply andb_true_iff in raises. destruct raises as [nw pw].
    apply existsb_exists. exists w. split; [exact listed|].
    apply andb_true_iff. split; [apply refine_keeps_normal |]; assumption. }
  rewrite again. split; [|intro w; reflexivity].
  intros u v. unfold refine.
  destruct (eps u v), (truth val p u), (truth val p v); reflexivity.
Qed.
End Finite.

(* The identity preorder on two worlds. In the truncated enumeration
   [true], true is judged normal, yet it does not precede false. *)
Example unlisted_world_reverses_the_normality_test :
  preorder Bool.eqb /\ normal [true] Bool.eqb true = true /\
  ~ (forall w, Bool.eqb true w = true).
Proof.
  split.
  - split. { intros []; reflexivity. }
    intros [] [] []; simpl; congruence.
  - split; [reflexivity|]. intro h. specialize (h false). discriminate.
Qed.

Print Assumptions semantic_normality.
Print Assumptions normally_idempotent.
Print Assumptions unlisted_world_reverses_the_normality_test.
