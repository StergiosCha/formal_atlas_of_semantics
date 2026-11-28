(* C2 small probe only, 14 November 2026. No integration.
   General proofs are limited to the predicate and strong-graph round trips.
   Finite examples test noninjectivity and the proposed lexical distinctions.
   Source scope and added choices are in C2_CN_Dual_spec.v. *)
Require Import C2_CN_Dual_spec.

Lemma C2_probe_predicate_roundtrip : C2_01_predicate_roundtrip_statement.
Proof.
  intros B P y. split.
  - intros [[x H] E]. simpl in E. now subst y.
  - intro H. exists (exist P y H). reflexivity.
Qed.

Lemma C2_probe_strong_roundtrip : C2_06_strong_roundtrip_statement.
Proof.
  intros A B c. split.
  - intro a. reflexivity.
  - intros [y [a H]]. destruct H. reflexivity.
Qed.

(* A nonempty closed instance of the injectivity and image-proof
   uniqueness hypotheses. This does not inhabit global UniqueDescription. *)
Example C2_probe_identity_hypotheses :
  injective (fun b : bool => b) /\
  proofs_unique (image (fun b : bool => b)).
Proof.
  split.
  - intros x y H. exact H.
  - intros y [a H] [b K]. simpl in H, K.
    destruct H. destruct K. reflexivity.
Qed.

Example C2_probe_identity_inverse :
  weak_inverse_laws (fun b : bool => b)
    (fun z => proj1_sig z).
Proof.
  split.
  - intro b. reflexivity.
  - intros [y [a H]]. simpl in H. destruct H.
    unfold to_weak_image. simpl. apply f_equal.
    exact (proj2 C2_probe_identity_hypotheses a _ _).
Qed.

Example C2_probe_forward_identity :
  injective (to_weak_image (fun b : bool => b)).
Proof.
  intros x y H.
  exact (f_equal (fun z : weak_image (fun b : bool => b) => proj1_sig z) H).
Qed.

Example C2_probe_content_no_inverse : C2_07_content_projection_statement.
Proof.
  split.
  - intro H. specialize (H true false eq_refl). discriminate.
  - intros [back H]. pose proof (H true) as Ht.
    pose proof (H false) as Hf.
    change (back tt = true) in Ht. change (back tt = false) in Hf.
    rewrite Ht in Hf. discriminate.
Qed.

(* All noun domains used here are inhabited. This is not vacuous truth
   due to an empty type of dogs or tables. *)
Example C2_probe_lexical_domains_inhabited :
  inhabited Animate /\ inhabited Table /\ exists x, dog x.
Proof. split. exact (inhabits dog_a). split.
  exact (inhabits table_t). exists dog_a. reflexivity. Qed.

Example C2_probe_finite_negation : C2_08_finite_negation_statement.
Proof.
  unfold C2_08_finite_negation_statement.
  repeat split.
  - intros x H a E Hm. unfold dog in H. subst x.
    destruct a. discriminate Hm. discriminate E.
  - intros x a E Hm. destruct a. discriminate Hm. discriminate E.
  - intros a E H. discriminate E.
  - intros a E H. discriminate E.
  - intros x H Hm. unfold dog in H. subst x. discriminate Hm.
  - discriminate.
  - discriminate.
Qed.

(* The rejected application is deliberately in the probe, not the spec.
   It checks ONLY this lexicon and the absence of an inserted coercion. *)
Fail Check (meow table_t).
Fail Check (forall x : Table, ~ meow x).
Check (forall x : Animate, dog x -> ~ meow x).

Check C2_probe_predicate_roundtrip.
Print Assumptions C2_probe_predicate_roundtrip.
Check C2_probe_strong_roundtrip.
Print Assumptions C2_probe_strong_roundtrip.
Check C2_probe_content_no_inverse.
Print Assumptions C2_probe_content_no_inverse.
Check C2_probe_identity_hypotheses.
Print Assumptions C2_probe_identity_hypotheses.
Check C2_probe_identity_inverse.
Print Assumptions C2_probe_identity_inverse.
Check C2_probe_forward_identity.
Print Assumptions C2_probe_forward_identity.
Check C2_probe_lexical_domains_inhabited.
Print Assumptions C2_probe_lexical_domains_inhabited.
Check C2_probe_finite_negation.
Print Assumptions C2_probe_finite_negation.
