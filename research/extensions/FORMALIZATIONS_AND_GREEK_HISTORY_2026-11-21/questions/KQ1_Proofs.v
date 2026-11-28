(* KQ1 proof round. The clause calculations and the three principal proofs
   are adapted from Claude's KQ1_review_probe_by_Claude.v, 15 November 2026.
   The checkpoint propositions are unmodified. We compare the actual IL
   translation in a finite family of Atlas models in KQ1_Instances.v. *)
From Coq Require Import List Bool.
From MontaguePTQ Require Import Syntax Models.
Require Import AB1_Alternatives_spec KQ1_Karttunen_spec.
Import ListNotations.

Section Karttunen.
Variable M : model.
Variable sigma : free_env M.

Lemma up_weaken G a (phi : tm G t) (rho : env M G) (x : domain (carrier M) a) :
  (fun j => eval M (weaken phi) (extend rho x) sigma j) =
  (fun j => eval M phi rho sigma j).
Proof. apply (function_extensionality M). intro j. apply eval_weaken. Qed.

(* PQ (23): p is a true answer of ?phi iff p is true here and p = ^phi. *)
Lemma pq_clause G (phi : tm G t) (rho : env M G) i
  (p : domain (carrier M) (intens t)) :
  eval M (pq phi) rho sigma i p = true <->
  p i = true /\ p = (fun j => eval M phi rho sigma j).
Proof.
  unfold pq. cbn -[weaken].
  rewrite andb_true_iff, truth_spec, up_weaken. reflexivity.
Qed.

(* AQ (24), binary. *)
Lemma aq_clause G (q r : tm G question_type) (rho : env M G) i p :
  eval M (aq q r) rho sigma i p =
  (eval M q rho sigma i p || eval M r rho sigma i p)%bool.
Proof. unfold aq. cbn -[weaken]. rewrite !eval_weaken. reflexivity. Qed.

Lemma has_answer_clause G (q : tm G question_type) (rho : env M G) i :
  eval M (has_answer q) rho sigma i = true <->
  exists x, eval M q rho sigma i x = true.
Proof.
  unfold has_answer. cbn -[weaken]. rewrite truth_spec.
  split; intros [x H]; exists x;
    [rewrite eval_weaken in H | rewrite eval_weaken]; exact H.
Qed.

(* YNQ (26), literal form. *)
Lemma ynq_clause G (q : tm G question_type) (rho : env M G) i
  (p : domain (carrier M) (intens t)) :
  eval M (ynq q) rho sigma i p = true <->
  eval M q rho sigma i p = true \/
  (eval M (has_answer q) rho sigma i = false /\
   p = (fun j => negb (eval M (has_answer q) rho sigma j))).
Proof.
  assert (E : (fun j => negb (eval M (weaken (has_answer q))
                                   (@extend M G (intens t) rho p) sigma j)) =
              (fun j => negb (eval M (has_answer q) rho sigma j))).
  { apply (function_extensionality M). intro j.
    rewrite eval_weaken. reflexivity. }
  unfold ynq. cbn -[weaken has_answer].
  rewrite orb_true_iff, andb_true_iff, truth_spec, negb_true_iff, E,
    !eval_weaken.
  reflexivity.
Qed.

Theorem karttunen_translation_preservation : translation_preservation_statement sigma.
Proof.
  intros [phi psi|phi] i p; unfold direct, candidates, translate, intension.
  - rewrite aq_clause, orb_true_iff, !pq_clause. tauto.
  - rewrite ynq_clause, pq_clause.
    assert (HA : forall j,
      eval M (has_answer (pq phi)) (empty_env M) sigma j =
      eval M phi (empty_env M) sigma j).
    { intro j. apply eq_true_iff_eq. rewrite has_answer_clause. split.
      - intros [x Hx]. apply pq_clause in Hx. destruct Hx as [Hx E].
        subst x. exact Hx.
      - intros H. exists (fun j => eval M phi (empty_env M) sigma j).
        apply pq_clause. split; [exact H | reflexivity]. }
    assert (E : (fun j => negb (eval M (has_answer (pq phi)) (empty_env M)
                                     sigma j)) =
                (fun j => eval M (Neg phi) (empty_env M) sigma j)).
    { apply (function_extensionality M). intro j. rewrite HA. reflexivity. }
    rewrite E, HA. split.
    + intros [[H1 H2] | [H1 H2]].
      * split; [left; exact H2 | exact H1].
      * split; [right; exact H2|]. subst p. cbn. rewrite H1. reflexivity.
    + intros [[H2 | H2] H1].
      * left. split; assumption.
      * right. split; [|exact H2]. subst p. cbn in H1.
        apply negb_true_iff in H1. exact H1.
Qed.

(* Statement 2 is the polar case of statement 1. *)
Theorem karttunen_polar_normalization : polar_normalization_statement sigma.
Proof.
  intros phi i p.
  pose proof (karttunen_translation_preservation (Polar phi) i p) as H.
  cbn [translate] in H. rewrite H. unfold direct, candidates. tauto.
Qed.

(* Statement 3 holds for any set of candidates: it uses nothing about
   questions or about the PTQ layer. *)
Theorem karttunen_bridge_generic
  (Cnd : (index (carrier M) -> bool) -> Prop) i r :
  image (@reflect M) (fun p => Cnd p /\ p i = true) r <->
  true_answers (image (@reflect M) Cnd) i r.
Proof.
  unfold image, true_answers, reflect. split.
  - intros [p [[C T] E]]. subst r.
    split; [exists p; split; [exact C | reflexivity] | exact T].
  - intros [[p [C E]] T]. subst r.
    exists p. split; [split; assumption | reflexivity].
Qed.

Theorem karttunen_shared_bridge : shared_bridge_statement sigma.
Proof. intros q i r. apply karttunen_bridge_generic. Qed.
End Karttunen.

Section Consequences.
Variable M : model.
Variable sigma : free_env M.

(* An answer is individuated by its whole intension. The positive and
   negative alternatives cannot both be true at the evaluation index. *)
Theorem uniquely_answered_polar (phi : tm [] t) i :
  exists! p, eval M (translate (Polar phi)) (empty_env M) sigma i p = true.
Proof.
  set (pos := intension sigma phi).
  set (neg := intension sigma (Neg phi)).
  assert (complement : forall j, neg j = negb (pos j)) by reflexivity.
  assert (clause : forall p,
    eval M (translate (Polar phi)) (empty_env M) sigma i p = true <->
    p i = true /\ (p = pos \/ p = neg)).
  { exact (karttunen_polar_normalization M sigma phi i). }
  destruct (pos i) eqn:at_index.
  - exists pos. split.
    + apply clause. auto.
    + intros q answer. apply clause in answer.
      destruct answer as [holds [same | same]]; subst q.
      * reflexivity.
      * rewrite complement, at_index in holds. discriminate.
  - exists neg. split.
    + apply clause. split; [rewrite complement, at_index; reflexivity | auto].
    + intros q answer. apply clause in answer.
      destruct answer as [holds [same | same]]; subst q.
      * rewrite at_index in holds. discriminate.
      * reflexivity.
Qed.

(* Unlike the generic reflection lemma, this one refers to the actual AQ
   translation and to the two particular clause intensions that it admits. *)
Theorem translated_alternative_images (phi psi : tm [] t) i r :
  image (@reflect M)
    (fun p => eval M (translate (Alternative phi psi)) (empty_env M) sigma i p = true) r
  <-> r i /\
    (r = @reflect M (intension sigma phi) \/ r = @reflect M (intension sigma psi)).
Proof.
  split.
  - intros [p [answer refl_p]]. subst r.
    apply (karttunen_translation_preservation M sigma) in answer.
    destruct answer as [[first | second] observed].
    + subst p. split; [exact observed | auto].
    + subst p. split; [exact observed | auto].
  - intros [observed [first | second]]; subst r.
    + exists (intension sigma phi). split; [|reflexivity].
      apply (karttunen_translation_preservation M sigma).
      split; [left; reflexivity | exact observed].
    + exists (intension sigma psi). split; [|reflexivity].
      apply (karttunen_translation_preservation M sigma).
      split; [right; reflexivity | exact observed].
Qed.
End Consequences.

