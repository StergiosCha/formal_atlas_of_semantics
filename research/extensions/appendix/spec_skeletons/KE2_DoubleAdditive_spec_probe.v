(* Small feasibility probe, not a full proof round. No historical claim.
   Sources and representation choices are in KE2_DoubleAdditive_spec.v.
   These two conditional semantic implications are Proved in scratch only
   after the logged compile and kernel recheck. Ordinary premises matter. *)
From Coq Require Import List.
Require Import AB1_Alternatives_spec KE1_AdditiveKe_spec KE2_DoubleAdditive_spec.
Import ListNotations.
Set Implicit Arguments.

Lemma double_additive_forward (D W : Type) (P : D -> W -> Prop) Cx Cy x y w :
  defined_true (double_additive P Cx Cy x y) w -> DIST P [x; y] w.
Proof.
  intros [_ [[Hx _] [Hy _]]] z [H | [H | []]]; subst z; assumption.
Qed.
Lemma double_additive_backward (D W : Type) (P : D -> W -> Prop) Cx Cy x y w :
  x <> y -> Cx y -> Cy x -> DIST P [x; y] w ->
  defined_true (double_additive P Cx Cy x y) w.
Proof.
  intros Hne Hcy Hcx Hd.
  assert (Hx : P x w) by (apply Hd; left; reflexivity).
  assert (Hy : P y w) by (apply Hd; right; left; reflexivity).
  assert (Ha : antecedent P Cx x w).
  { exists y. split; [exact Hcy |]. split; [congruence | exact Hy]. }
  assert (Hb : antecedent P Cy y w).
  { exists x. split; [exact Hcx |]. split; assumption. }
  repeat split; assumption.
Qed.
Check double_additive_forward.
Print Assumptions double_additive_forward.
Check double_additive_backward.
Print Assumptions double_additive_backward.
