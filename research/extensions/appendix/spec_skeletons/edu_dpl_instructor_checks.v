(* edu_dpl_instructor_checks.v
   Instructor-side checks for the proposed DPL fallback activity.
   Compiled on 14 November 2026 with Coq 8.20.1 in a private clone of the
   Formal Atlas at revision 78404c4c9ab266cb07c0539f7ff39f47c669f1db.

   STATUS. This file is NOT part of the repository and is not proposed as a new
   result. Every statement is a small corollary of declarations that already
   exist in atlas/dynamic/DPL.v (ex_px_g0_h1, dk_ante_out, dk_ante_in,
   dk1_truth, d46_egli, fact1). It records what a student edit should be
   compared against.

   Compile from the repository root, after building DPL:
     coqc -R atlas "" <this file> *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From dynamic Require Import DPL.

Module EduChecksDPL.

(* The statement produced by the result-changing edit is false, not merely
   unproved by the old script: the consequent's variable 1 is not the
   variable 0 that the existential resets. *)
Theorem not_valid_ex_px_impl_py : ~ valid ((∃' 0 , Px) →' Py)%dpl.
Proof.
  intro H.
  destruct (H M_bool g0) as [j [Ej HC]]; subst j.
  destruct (HC h1 ex_px_g0_h1) as [m [Em HP]]; subst m.
  simpl in HP; unfold h1 in HP.
  rewrite upd_neq in HP by discriminate.
  discriminate HP.
Qed.

(* The statement produced by the result-preserving edit, as its own theorem. *)
Theorem valid_ex_py_impl_py : valid ((∃' 1 , Py) →' Py)%dpl.
Proof.
  intros M g.
  exists g; split; [reflexivity |].
  intros k [k' [Hd [-> HP]]].
  exists k'; split; [reflexivity | exact HP].
Qed.

Section SentenceOrder.
Variable Dm : Type.
Variable d0 : Dm.
Variables Fa Dk : Dm -> Prop.
Variables Ow Bt : Dm -> Dm -> Prop.
Let M := M_dk Dm d0 Fa Dk Ow Bt.

(* "He beats it. A farmer owns a donkey." *)
Definition dk1_swapped : form Σ_dk := (beat_xy ∧' (∃' 0 , dk_ante))%dpl.

Theorem dk1_swapped_truth : forall g : G M,
  true_wrt M dk1_swapped g <->
  Bt (g 0) (g 1) /\ exists a b, Fa a /\ Dk b /\ Ow a b.
Proof.
  intros g; split.
  - intros [h [k [[Ek HB] HEx]]]; subst k.
    cbn in HB.
    destruct (dk_ante_out Dm d0 Fa Dk Ow Bt g h HEx) as [_ [HF [HD HO]]].
    split; [exact HB | exists (h 0), (h 1); repeat split; assumption].
  - intros [HB [a [b [HFa [HDb HOw]]]]].
    exists (upd (upd g 0 a) 1 b), g; split.
    + split; [reflexivity | exact HB].
    + apply dk_ante_in; assumption.
Qed.

(* Extending the scope of the existential over the second sentence leaves the
   truth conditions of "A farmer owns a donkey. He beats it." unchanged
   (transport along Egli's theorem, d46_egli). *)
Theorem dk1_rebracketed_truth : forall g : G M,
  true_wrt M (∃' 0 , (dk_ante ∧' beat_xy))%dpl g <->
  exists a b, Fa a /\ Dk b /\ Ow a b /\ Bt a b.
Proof.
  intro g.
  rewrite <- (dk1_truth Dm d0 Fa Dk Ow Bt g).
  symmetry; exact (fact1 _ _ _ (d46_egli Σ_dk 0 dk_ante beat_xy) M g).
Qed.
End SentenceOrder.

(* A concrete model separating the two sentence orders at one input. *)
Definition M_sep : model Σ_dk :=
  M_dk bool true (fun a => a = true) (fun b => b = false)
       (fun a b => a = true /\ b = false) (fun a b => a = true /\ b = false).

Theorem sentence_order_matters :
  true_wrt M_sep dk1 (fun _ => false) /\
  ~ true_wrt M_sep dk1_swapped (fun _ => false).
Proof.
  split.
  - apply dk1_truth; exists true, false; repeat split; reflexivity.
  - intro H; apply dk1_swapped_truth in H.
    destruct H as [[E _] _]; discriminate E.
Qed.
End EduChecksDPL.

Print Assumptions EduChecksDPL.not_valid_ex_px_impl_py.
Print Assumptions EduChecksDPL.valid_ex_py_impl_py.
Print Assumptions EduChecksDPL.dk1_swapped_truth.
Print Assumptions EduChecksDPL.dk1_rebracketed_truth.
Print Assumptions EduChecksDPL.sentence_order_matters.
