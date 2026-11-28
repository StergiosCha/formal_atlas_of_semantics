(* Independent review probes for the 26 November 2026 Dropbox TTR_Model.v. *)
From Coq Require Import List.
Require Import TTR_Model.
Import ListNotations.
Module E := TTR_Model.Example.

Definition W := wit E.fn E.app E.A E.arity E.Fp.

Lemma nothing_is_type : forall n, istype E.fn E.app E.A E.arity E.Fp n E.Nothing.
Proof. intro n. apply (proj1 (A2_basic_types E.fn E.app E.A E.arity E.Fp n 1)). Qed.

Lemma nothing_empty : forall n a, ~ W n E.Nothing a.
Proof.
  intros n a w. apply (proj1 (proj2 (A2_basic_types E.fn E.app E.A E.arity E.Fp n 1) a)) in w.
  destruct w as [bad _]. discriminate.
Qed.

Theorem no_named_empty_function : forall n g, ~ W n (TFun E.Nothing E.Nothing) g.
Proof.
  intros n g w. apply (proj1 (proj2 (A4_function_types E.fn E.app E.A E.arity E.Fp n
    E.Nothing E.Nothing (nothing_is_type n) (nothing_is_type n)) g)) in w.
  destruct w as [[f ->] [dom _]]. apply (nothing_empty n (VInd 0)).
  apply (proj2 (dom (VInd 0))). destruct f; discriminate.
Qed.

(* On p. 408 a multi-label path requires the intermediate value to be a record. *)
Definition duplicate : E.V := VRec [(1,VInd 0); (1,VInd 1)].
Definition outer : E.V := VRec [(0,duplicate)].
Example reaches_through_duplicate :
  is_record outer /\ ~ is_record duplicate /\ resolve E.fn outer [0;1] = Some (VInd 0).
Proof.
  split.
  - exists [(0,duplicate)]. split; [reflexivity | repeat constructor; simpl; tauto].
  - split; [|reflexivity]. intros [fs [eq nodup]]. injection eq as eq. subst fs.
    inversion nodup as [|? ? absent _]; subst. apply absent. simpl. auto.
Qed.

Print Assumptions no_named_empty_function.
Print Assumptions reaches_through_duplicate.

(* Cooper 2023, p. 312, (69). This is a separate reading of that clause.
   A witness of a negated type must itself witness a precluding type. *)
Section Preclusion.
Context {World Ty Obj : Type} (has : World -> Ty -> Obj -> Prop).
Definition precludes T U := forall w a, ~ (has w T a /\ has w U a).
Definition negative_witness w T a := exists U, precludes T U /\ has w U a.
Theorem excludes_same_witness : forall w T a, has w T a -> ~ negative_witness w T a.
Proof. intros w T a pos [U [apart alt]]. apply (apart w a). auto. Qed.
End Preclusion.

Definition split_witness (_ : unit) (T a : bool) := a = T.
Example distinct_positive_and_negative_witnesses :
  split_witness tt true true /\ negative_witness split_witness tt true false.
Proof.
  split; [reflexivity |]. exists false. split; [|reflexivity].
  intros w a [P N]. unfold split_witness in *. congruence.
Qed.
Print Assumptions excludes_same_witness.
Print Assumptions distinct_positive_and_negative_witnesses.
