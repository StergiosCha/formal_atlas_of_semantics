(* ========================================================================== *)
(*  C2_review_probe_by_Claude.v                                               *)
(*  Cross-review of the C2 statement checkpoint, 14 November 2026.            *)
(*  Review evidence only.  NOT part of C2 and NOT part of the repository.     *)
(*  No C2 file is edited.                                                     *)
(* ========================================================================== *)
(*
   PURPOSE
     Rule 8 asks the reviewer to try to refute each statement.  For the
     statements C2 leaves unproved, the strongest test is to try to prove
     them exactly as worded.  Each result below either proves a C2
     statement as stated or adds one observation about its premises.
     Premises are the hypotheses displayed in the C2 statement bodies.
     No Axiom, Parameter, Admitted or admit is used.
*)

Require Import C2_CN_Dual_spec.

(* ---- R1.  C2-02 as stated ---- *)
Lemma review_C2_02 : C2_02_forward_injective_statement.
Proof.
  intros A B c Hc x y H.
  apply Hc. exact (f_equal (fun z : weak_image c => proj1_sig z) H).
Qed.

(* ---- R2.  C2-03 as stated ---- *)
Lemma review_C2_03 : C2_03_injective_reflection_statement.
Proof.
  intros A B c HU; split.
  - intros Hw x y H. apply Hw. unfold to_weak_image.
    generalize (MTT.judgment_to_prop A B c x) (MTT.judgment_to_prop A B c y).
    rewrite H. intros p q. rewrite (HU (c y) p q). reflexivity.
  - apply review_C2_02.
Qed.

(* ---- R3.  OBSERVATION.  The premise [proofs_unique (image c)] of C2-03
   and C2-04 is not independent of injectivity: it follows from it whenever
   identity proofs in the carrier are unique, for instance when the carrier
   has decidable equality.  It is a genuine extra assumption only when c
   identifies two objects. ---- *)
Definition UIP_on (B : Type) : Prop :=
  forall (x y : B) (p q : x = y), p = q.

Lemma review_image_proofs_unique :
  forall (A B : Type) (c : A -> B),
    injective c -> UIP_on B -> proofs_unique (image c).
Proof.
  intros A B c Hc HB y [a e] [a' e'].
  assert (E : a = a') by (apply Hc; rewrite e, e'; reflexivity).
  subst a'. rewrite (HB _ _ e e'). reflexivity.
Qed.

(* ---- R4.  The inverse as a named term, then C2-04 and C2-05a ---- *)
Definition review_inverse (A B : Type@{c2_level}) (c : A -> B)
  (Hc : injective c) (HU : proofs_unique (image c)) (UD : UniqueDescription)
  : weak_inverse_data c.
Proof.
  assert (pick : forall z : weak_image c, {a : A | c a = proj1_sig z}).
  { intro z. apply UD. destruct z as [y [a e]]. exists a. split; [exact e|].
    intros a' e'. apply Hc. simpl in *. rewrite e, e'. reflexivity. }
  exists (fun z => proj1_sig (pick z)). split.
  - intro a. apply Hc. exact (proj2_sig (pick (to_weak_image c a))).
  - intros [y q]. cbv beta.
    destruct (pick (exist (image c) y q)) as [b Hb]. simpl in Hb. simpl.
    unfold to_weak_image.
    generalize (MTT.judgment_to_prop A B c b). rewrite Hb. intro p.
    rewrite (HU y p q). reflexivity.
Defined.

Lemma review_C2_04 : C2_04_inverse_with_description_statement.
Proof.
  intros A B c Hc HU. constructor. exact (review_inverse A B c Hc HU).
Qed.

Lemma review_C2_05a : C2_05_description_to_inverses_statement.
Proof.
  intros PI. constructor. intros UD A B c Hc.
  exact (review_inverse A B c Hc (fun y p q => PI (image c y) p q) UD).
Qed.

(* ---- R5.  The converse as a named term, then C2-05b ---- *)
Definition review_description (PI : all_proofs_unique)
  (W : WeakImageInverses) : UniqueDescription.
Proof.
  intros A P Hex.
  pose (c := fun _ : {a : A | P a} => tt).
  assert (Hc : injective c).
  { intros [a p] [a' p'] _.
    assert (E : a = a').
    { destruct Hex as [a0 [_ Hu]].
      rewrite <- (Hu a p), <- (Hu a' p'). reflexivity. }
    subst a'. rewrite (PI (P a) p p'). reflexivity. }
  destruct (W {a : A | P a} unit c Hc) as [back _].
  apply back. exists tt.
  destruct Hex as [a0 [p0 _]]. exists (exist P a0 p0). reflexivity.
Defined.

Lemma review_C2_05b : C2_05_inverses_to_description_statement.
Proof. intros PI. constructor. exact (review_description PI). Qed.

(* ---- R6.  C2-08a as stated ---- *)
Lemma review_C2_08a : C2_08_image_NOT_statement.
Proof.
  intros A E c e; unfold NOT_image, predicational_form, image, MTT.in_prop.
  split.
  - intros H [a Ha]. exact (H a Ha I).
  - intros H a Ha _. apply H. exists a. exact Ha.
Qed.

(* ---- R7.  OBSERVATION.  [NOT_native], the shape of CL20 (7.11), is
   defined in C2 and used in no statement or example.  Two checks. ---- *)

(* Across two types that differ in size, the negative sentence is provable
   with no extra principle: "the table does not meow". *)
Lemma review_NOT_native_cross_type : NOT_native Animate meow Table table_t.
Proof.
  intros a H _.
  assert (K : exists x y : Table, x <> y).
  { refine (native_heq_ind Animate a (fun (B : Type) (_ : B) =>
              exists x y : B, x <> y) _ Table table_t H).
    exists dog_a, cat_a. discriminate. }
  destruct K as [x [y K]]. destruct x, y. apply K. reflexivity.
Qed.

(* Within one type, "the dog does not meow" follows once heterogeneous
   equality at a single type collapses to equality.  That collapse is a
   premise here.  Whether plain Rocq proves this instance without it is
   NOT settled by this file; the review note argues that it does not. *)
Lemma review_NOT_native_same_type_given_collapse :
  (forall (A : Type) (a b : A), native_heq A a A b -> a = b) ->
  NOT_native Animate meow Animate dog_a.
Proof.
  intros J a H Hm. apply J in H. unfold meow in Hm.
  rewrite Hm in H. discriminate H.
Qed.

(* ---- Assumption audit ---- *)
Print Assumptions review_NOT_native_cross_type.
Print Assumptions review_NOT_native_same_type_given_collapse.
Print Assumptions review_C2_02.
Print Assumptions review_C2_03.
Print Assumptions review_image_proofs_unique.
Print Assumptions review_inverse.
Print Assumptions review_C2_04.
Print Assumptions review_C2_05a.
Print Assumptions review_description.
Print Assumptions review_C2_05b.
Print Assumptions review_C2_08a.
