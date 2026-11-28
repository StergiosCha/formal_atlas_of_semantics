(* Sources: CSM (5b), p.168, and (37)-(44), pp.176-178. Chatzikyriakidis
   and Spathas, AMGL36 talk, slides 6, 14-19: revised additive, double
   nominal additive, distributive pair. Iliad 18.417-420, esp. 419-420.
   Ours: a single propositional additive above a distributive pair, a
   context with earlier names, and a left-to-right availability policy.
   No claim about a date, actual reanalysis or the projection of Greek
   presuppositions in unrestricted discourse. See README.md. *)
From Coq Require Import List.
Require Import AB1_Alternatives_spec KE1_AdditiveKe_spec
  KE2_DoubleAdditive_spec KE2_DoubleAdditive_spec_probe.
Import ListNotations.
Set Implicit Arguments.

Section Readings.
Variables D W : Type.
Variable P : D -> W -> Prop.

Definition pair_content x y (w : W) := P x w /\ P y w.
Definition pair_additive (K : (W -> Prop) -> Prop) x y :=
  also (pair_content x y) K K.
Definition prior_alternative (K : (W -> Prop) -> Prop) x y w :=
  exists q, K q /\ q <> pair_content x y /\ q w.

Theorem distributive_pair x y w :
  double_ke P [x;y] w <-> pair_content x y w.
Proof.
  split.
  - intro h. split. { apply h. left. reflexivity. } apply h. right. left. reflexivity.
  - intros [hx hy] n [e | [e | []]]; subst n; assumption.
Qed.

Theorem prior_support_for_pair K x y w :
  defined_true (pair_additive K x y) w <->
  double_ke P [x;y] w /\ prior_alternative K x y w.
Proof.
  split.
  - intros [[_ witness] both]. split.
    + apply distributive_pair. exact both.
    + exact witness.
  - intros [hd witness]. split.
    + split. { intros q hq. exact hq. } exact witness.
    + apply distributive_pair. exact hd.
Qed.

(* An input context is a set of worlds. Asserting an independent earlier
   proposition restricts the input in the usual way. If q remains salient,
   the additive over the pair places no further restriction on those worlds
   beyond the pair's ordinary content. This is our explicit update policy. *)
Theorem pair_after_prior_assertion (input : W -> Prop) K x y q :
  K q -> q <> pair_content x y -> forall w,
  (input w /\ q w /\ defined_true (pair_additive K x y) w) <->
  (input w /\ q w /\ double_ke P [x;y] w).
Proof.
  intros hq neq w. rewrite prior_support_for_pair. split.
  - intros [hi [holds [hd _]]]. repeat split; assumption.
  - intros [hi [holds hd]]. split. { exact hi. } split. { exact holds. }
    split. { exact hd. } exists q. repeat split; assumption.
Qed.

(* Reuse the KE2 probe for the forward/backward implications. *)
Theorem two_nominals_and_one_pair Cx Cy x y K w :
  x <> y -> Cx y -> Cy x ->
  (defined_true (pair_additive K x y) w <->
   defined_true (double_additive P Cx Cy x y) w /\ prior_alternative K x y w).
Proof.
  intros diff hy hx. rewrite prior_support_for_pair. split.
  - intros [hd hk]. split.
    { exact (@double_additive_backward D W P Cx Cy x y w diff hy hx hd). } exact hk.
  - intros [hn hk]. split.
    { exact (@double_additive_forward D W P Cx Cy x y w hn). } exact hk.
Qed.

(* The same independently available individual may also license both
   nominal additives. The associates need not license each other. *)
Theorem earlier_witness_for_both (C : D -> Prop) x y z w :
  C z -> z <> x -> z <> y -> P z w ->
  (defined_true (double_additive P C C x y) w <-> double_ke P [x;y] w).
Proof.
  intros available neq_x neq_y holds. split.
  - apply double_additive_forward.
  - intro hd. apply distributive_pair in hd. destruct hd as [hx hy].
    assert (prior_x : antecedent P C x w).
    { exists z. repeat split; assumption. }
    assert (prior_y : antecedent P C y w).
    { exists z. repeat split; assumption. }
    split. { split; assumption. } split; split; assumption.
Qed.

Theorem unrestricted_nominals : unrestricted_two_distinct_statement P.
Proof.
  intros x y w diff. split.
  - intro hd. eapply double_additive_backward; try exact diff; try exact I; exact hd.
  - apply double_additive_forward.
Qed.

Theorem original_revised_on_defined_truth : original_revised_observation_statement P.
Proof.
  intros C x w. cbn. unfold defined_true. cbn. tauto.
Qed.

Theorem individual_proposition_witness : entity_proposition_bridge_statement P.
Proof.
  intros C x w keep. split.
  - intros [y [hy [ne hold]]]. exists (P y). split.
    + exists y. split. { exact hy. } reflexivity.
    + split. { exact (keep y hy ne). } exact hold.
  - intros [q [[y [hy e]] [neq hold]]]. subst q. exists y. split. { exact hy. }
    split. { intro e. apply neq. now subst y. } exact hold.
Qed.

(* C lists salient individuals on entry. Once the first nominal is
   asserted, x is available to the second. Project the first additive's
   entire prior requirement to the input. There is no look-ahead.
   The ordering and candidate policy are ours. *)
Definition after_first (C : D -> Prop) (x z : D) := C z \/ z = x.

Theorem left_to_right_prior (C : D -> Prop) x y w :
  x <> y ->
  (defined_true (double_additive P C (after_first C x) x y) w <->
   double_ke P [x;y] w /\ antecedent P C x w).
Proof.
  intro diff. split.
  - intros h. split.
    { exact (@double_additive_forward D W P C (after_first C x) x y w h). }
    exact (proj1 (proj1 h)).
  - intros [hd hx_prior]. apply distributive_pair in hd. destruct hd as [hx hy].
    assert (hy_prior : antecedent P (after_first C x) y w).
    { exists x. split. { right. reflexivity. } split; assumption. }
    split. { split; assumption. } split; split; assumption.
Qed.

(* With an empty input the first cannot borrow the second. With both
   names supplied to each other, the same atom facts suffice. *)
Theorem empty_prior_distinguishes_policies x y w :
  x <> y -> double_ke P [x;y] w ->
  defined_true (double_additive P (fun z => z=y) (fun z => z=x) x y) w /\
  ~ defined_true (double_additive P (fun _ => False)
                     (after_first (fun _ => False) x) x y) w.
Proof.
  intros diff hd. split.
  - eapply double_additive_backward; try exact diff; try reflexivity; exact hd.
  - intros h. destruct (proj1 (proj1 h)) as [z [hz _]]. exact hz.
Qed.

Theorem ordinary_distributive_reading (collective : list D -> W -> Prop) x y w :
  single_ke P collective Distributive [x;y] w <-> pair_content x y w.
Proof. exact (distributive_pair x y w). Qed.
End Readings.

(* Concrete collective-only configuration already established in KE1:
   reuse its example, including its actual stipulated group predicate. *)
Example ordinary_collective_apart :
  single_ke (fun (_ : bool) (_ : unit) => False)
    (fun atoms _ => atoms = [true;false]) Collective [true;false] tt /\
  ~ double_ke (fun (_ : bool) (_ : unit) => False) [true;false] tt.
Proof. exact LiftingExample.collective_is_not_bisyndetic. Qed.

Module Attendants.
Inductive faculty := Mind | Voice | Strength.
(* In the reported situation all three are present. A comparison world
   makes the preceding mind proposition distinct from the new pair. *)
Definition present (a : faculty) (reported : bool) :=
  match a with Mind => True | Voice | Strength => reported = true end.
Definition K (q : bool -> Prop) :=
  q = present Mind \/ q = pair_content present Voice Strength.
Definition preexisting (z : faculty) := z = Mind.
Definition without_external (q : bool -> Prop) :=
  q = pair_content present Voice Strength.

Lemma preceding_mind_is_independent :
  present Mind <> pair_content present Voice Strength.
Proof.
  intro e. assert (h : pair_content present Voice Strength false).
  { rewrite <- e. exact I. }
  discriminate (proj1 h).
Qed.
Lemma voice_strength_at_report : double_ke present [Voice;Strength] true.
Proof. apply distributive_pair. split; reflexivity. Qed.
Lemma prior_mind_additive_over_pair :
  defined_true (pair_additive present K Voice Strength) true.
Proof.
  apply prior_support_for_pair. split. { exact voice_strength_at_report. }
  exists (present Mind). split. { left. reflexivity. }
  split. { exact preceding_mind_is_independent. } exact I.
Qed.
Lemma earlier_mind_supports_serial_nominals :
  defined_true (double_additive present preexisting
    (after_first preexisting Voice) Voice Strength) true.
Proof.
  apply left_to_right_prior. { discriminate. }
  split. { exact voice_strength_at_report. } exists Mind.
  split. { reflexivity. } split. { discriminate. } exact I.
Qed.
Lemma earlier_mind_supports_each_without_mutual_access :
  ~ preexisting Voice /\ ~ preexisting Strength /\
  defined_true (double_additive present preexisting preexisting Voice Strength) true.
Proof.
  split. { discriminate. } split. { discriminate. }
  apply (proj2 (@earlier_witness_for_both faculty bool present preexisting Voice
        Strength Mind true eq_refl ltac:(discriminate) ltac:(discriminate) I)).
  exact voice_strength_at_report.
Qed.
(* If only the proposition about mind can be retrieved, wide also is
   defined but the first nominal has no accessible individual. This
   compares two salience assumptions, not two historical tokens. *)
Lemma sentential_only_salience :
  defined_true (pair_additive present K Voice Strength) true /\
  ~ defined_true (double_additive present (fun _ => False)
    (after_first (fun _ => False) Voice) Voice Strength) true.
Proof.
  split. { exact prior_mind_additive_over_pair. }
  intros [[first _] _]. destruct first as [z [hz _]]. exact hz.
Qed.
Lemma mutual_support_without_a_pair_antecedent :
  defined_true (double_additive present (fun z => z=Strength)
                 (fun z => z=Voice) Voice Strength) true /\
  ~ presupposition (pair_additive present without_external Voice Strength) true.
Proof.
  split.
  - eapply double_additive_backward; try discriminate; try reflexivity.
    exact voice_strength_at_report.
  - intros [_ [q [he [different _]]]]. exact (different he).
Qed.
End Attendants.

Check distributive_pair. Print Assumptions distributive_pair.
Check prior_support_for_pair. Print Assumptions prior_support_for_pair.
Check pair_after_prior_assertion. Print Assumptions pair_after_prior_assertion.
Check two_nominals_and_one_pair. Print Assumptions two_nominals_and_one_pair.
Check earlier_witness_for_both. Print Assumptions earlier_witness_for_both.
Check unrestricted_nominals. Print Assumptions unrestricted_nominals.
Check original_revised_on_defined_truth. Print Assumptions original_revised_on_defined_truth.
Check individual_proposition_witness. Print Assumptions individual_proposition_witness.
Check left_to_right_prior. Print Assumptions left_to_right_prior.
Check empty_prior_distinguishes_policies. Print Assumptions empty_prior_distinguishes_policies.
Check ordinary_distributive_reading. Print Assumptions ordinary_distributive_reading.
Check ordinary_collective_apart. Print Assumptions ordinary_collective_apart.
Check Attendants.preceding_mind_is_independent. Print Assumptions Attendants.preceding_mind_is_independent.
Check Attendants.prior_mind_additive_over_pair. Print Assumptions Attendants.prior_mind_additive_over_pair.
Check Attendants.earlier_mind_supports_serial_nominals. Print Assumptions Attendants.earlier_mind_supports_serial_nominals.
Check Attendants.earlier_mind_supports_each_without_mutual_access. Print Assumptions Attendants.earlier_mind_supports_each_without_mutual_access.
Check Attendants.sentential_only_salience. Print Assumptions Attendants.sentential_only_salience.
Check Attendants.mutual_support_without_a_pair_antecedent. Print Assumptions Attendants.mutual_support_without_a_pair_antecedent.
