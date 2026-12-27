From Coq Require Import List Bool.
Require Import ChoiceSpec.
Require Donkey_Relative.
Import ListNotations.

Section Observe.
Context {M D:Type} (own:M -> D -> Prop) (policy:@choice M D -> Prop).
Lemma uncurry_relative (p:M -> D -> Prop) :
  strong own p <-> (forall x d, own x d -> p x d).
Proof.
  destruct (Donkey_Relative.relative_strong_reading M D
     (fun x d => own x d) (fun x d => p x d)) as [out back].
  split; [intros [w]; exact (out w) | intro h; constructor; exact (back h)].
Qed.

Theorem unary : unary_statement own policy.
Proof.
  split.
  - intros agree.
    pose (q := fun x d => exists f, allowed own policy f /\ f x = Some d).
    refine (proj1 (uncurry_relative q) _). apply (proj2 (agree q)).
    intros f good x d hit; exists f; auto.
  - intros cover p. rewrite uncurry_relative. split.
    + intros h f [[sound _] _] x d hit. apply h; exact (sound x d hit).
    + intros h x d hx. destruct (cover x d hx) as [f [good hit]].
      exact (h f good x d hit).
Qed.

Theorem binary : binary_statement own policy.
Proof.
  intros x y. split.
  - intro h. apply (proj2 (h (fun a b => exists f,
      allowed own policy f /\ f x = Some a /\ f y = Some b))).
    intros f good a b u v. exists f; auto.
  - intros cover q. split.
    + intros test f [[ok _] _] a b u v. apply test; eauto.
    + intros test a b u v. destruct (cover a b u v) as [f [ok [i j]]].
      exact (test f ok a b i j).
Qed.

Theorem diagonal : diagonal_statement own policy.
Proof.
  intros x cover. split.
  - intros simultaneous a b u v. destruct (simultaneous a b u v) as [f [_ [l r]]].
    congruence.
  - intros unique a b u v. rewrite <- (unique a b u v).
    destruct (cover x a u) as [f [ok i]]. exists f; auto.
Qed.
End Observe.

Section Build.
Context {M D:Type} (dec:forall x y:M, {x=y}+{x<>y}) (own:M -> D -> Prop).
Lemma patch_here (f:@choice M D) x a : patch dec f x a x = Some a.
Proof. unfold patch; destruct (dec x x); congruence. Qed.
Lemma patch_valid (f:@choice M D) x a :
  valid own f -> own x a -> valid own (patch dec f x a).
Proof.
  intros [ok total] u. split; intros y d; unfold patch; destruct (dec y x) as [->|ne].
  - intro e. inversion e; subst; assumption.
  - apply ok.
  - intros; exists a; reflexivity.
  - apply total.
Qed.
Theorem completion : completion_statement dec own.
Proof.
  split; [exact patch_valid|]. intros [f good]. split.
  - intros x d u. exists (patch dec f x d). split.
    + split; [now apply patch_valid | exact I].
    + apply patch_here.
  - intros x y ne a b u v. exists (patch dec (patch dec f x a) y b).
    split; [split; [apply patch_valid; [now apply patch_valid|assumption]|exact I]|].
    split; [unfold patch at 1; destruct (dec x y); [contradiction|apply patch_here]|apply patch_here].
Qed.
End Build.

Theorem enumeration {M D:Type} (own:M -> D -> Prop) test :
  enumeration_statement own test.
Proof.
  intros ds full agrees. split.
  - intros x d e. apply (agrees x d). exact (proj2 (find_some _ _ e)).
  - intros x d u. unfold pick. destruct (find (test x) ds) as [a|] eqn:e.
    + exists a; reflexivity.
    + pose proof (find_none _ _ e d (full d)) as bad.
      apply (agrees x d) in u. congruence.
Qed.

Module Examples.
Import Control.
Lemma marginal : reaches owns constant.
Proof.
  intros x d _. exists (fun _ => Some d).
  split; [split; [split |reflexivity] |reflexivity].
  - intros. exact I.
  - intros; exists d; reflexivity.
Qed.
Theorem joint_failure : contrast_statement.
Proof.
  split; [exact marginal|]. split.
  - intros f [_ eq] a b l r. unfold constant in eq. unfold same; congruence.
  - split.
    + intro h. specialize (h false true I I). discriminate.
    + split.
      * intro h. destruct (h false true I I) as [f [[_ eq] [l r]]].
        unfold constant in eq. congruence.
      * split.
        -- intros f [_ h] x d e. specialize (h x); congruence.
        -- intro h. pose proof (proj1 (uncurry_relative owns (fun _ d => d = true)) h false false I) as bad. discriminate.
Qed.
Example independent : together owns unrestricted false true.
Proof. pose proof (proj2 (completion Bool.bool_dec owns) (ex_intro _ _ both_own)) as [h k]. apply k. discriminate. Qed.
End Examples.
