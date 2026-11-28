(* A corpus-motivated test of what counts as "another" in the two-author
   talk (slide 6, and mutual licensing on slide 19). In Sphrantzes 35.9
   "my late lord and emperor, Constantine" names one man. The comparison
   of readings after identifying names is ours. *)
Require Import KE2_DoubleAdditive_spec.
Set Implicit Arguments.

Section Reference.
Variables Name E W : Type.
Variable denotes : Name -> E.
Variable C : Name -> Prop.
Variable P : E -> W -> Prop.
Definition named_candidates (a : E) := exists n, C n /\ denotes n = a.

Theorem alternative_after_resolving_names : forall x w,
  antecedent P named_candidates (denotes x) w <->
  exists n, C n /\ denotes n <> denotes x /\ P (denotes n) w.
Proof.
  intros x w. split.
  - intros [a [[n [hn same]] [diff holds]]]. subst a.
    exists n. repeat split; assumption.
  - intros [n [hn [diff holds]]]. exists (denotes n).
    split. { exists n. split; [assumption|reflexivity]. } split; assumption.
Qed.

(* Only the true, accessible alternatives to the selected name enter
   the premise. Other names in the language can co-refer freely. *)
Theorem name_alternatives_survive : forall x w,
  (forall n, C n -> n <> x -> P (denotes n) w -> denotes n <> denotes x) ->
  (antecedent (fun n => P (denotes n)) C x w <->
   antecedent P named_candidates (denotes x) w).
Proof.
  intros x w separates. rewrite alternative_after_resolving_names. split.
  - intros [n [hn [diff holds]]]. exists n. repeat split; auto.
  - intros [n [hn [diff holds]]]. exists n. repeat split; auto.
    intro equal. subst n. exact (diff eq_refl).
Qed.
End Reference.

Module Sphrantzes.
Inductive name := lord | emperor | other_person.
Inductive person := constantine | another.
Definition refers n := match n with other_person => another | _ => constantine end.
Definition died (_ : person) (_ : unit) : Prop := True.
Definition title n := match n with other_person => False | _ => True end.

Example two_titles_one_referent :
  antecedent (fun n => died (refers n)) title lord tt /\
  ~ antecedent died (named_candidates refers title) constantine tt.
Proof.
  split.
  - exists emperor. repeat split; try exact I. discriminate.
  - intros [a [[n [hn same]] [diff _]]]. destruct n; cbn in *;
      subst a; contradiction.
Qed.

(* A different salient person who died can license the additive for
   Constantine even though the two titles still have one referent. *)
Example independent_person_can_license_addition :
  antecedent died (named_candidates refers (fun _ => True)) constantine tt.
Proof.
  exists another. split. { exists other_person. split; [exact I|reflexivity]. }
  split; [discriminate|exact I].
Qed.
End Sphrantzes.

Print Assumptions alternative_after_resolving_names.
Print Assumptions name_alternatives_survive.
Print Assumptions Sphrantzes.two_titles_one_referent.
Print Assumptions Sphrantzes.independent_person_can_license_addition.
