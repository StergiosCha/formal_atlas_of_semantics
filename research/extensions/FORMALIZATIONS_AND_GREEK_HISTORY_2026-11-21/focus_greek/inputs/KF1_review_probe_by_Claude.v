(* Review probe for Astra's KF1 checkpoint (Krifka 1993, formula (32)).
   Claude, 15 November 2026.  Rule 8 cross-review.  Not integrated.
   Astra's files are imported unchanged:
     AB1_Alternatives_spec.v  4d36f5d9...f544
     KF1_Krifka_spec.v        267454bd...8c64
   The probe is short on purpose: the four stated obligations, and one
   separating example for the premise of the static bridge. *)

Require Import AB1_Alternatives_spec KF1_Krifka_spec.

Section Review.
Variables W D : Type.

Theorem rv_static_bridge : static_bridge_statement W D.
Proof.
  intros p C s w Hs.
  unfold world_content, only, lifted_alternatives, test, flat_only. split.
  - intros [g [_ [[Hsg Hpw] Hno]]].
    split; [exists g; exact Hsg|]. split; [exact Hpw|].
    intros q Cq ne qw. apply Hno.
    exists (fun (s0 : state W D) v h => s0 v h /\ q v). split.
    + exists q. split; [split; assumption | reflexivity].
    + exists g. split; assumption.
  - intros [[g Hsg] [Hpw Hex]]. exists g.
    split; [exact Hs|]. split; [split; assumption|].
    intros [Q [[q [[Cq ne] E]] [h K]]]. subst Q.
    exact (Hex q Cq ne (proj2 K)).
Qed.

Theorem rv_marker_preservation : marker_preservation_statement W D.
Proof. intros P C s n d H w g [_ [K _]]. exact (H w g K). Qed.

Theorem rv_no_alternative_projection : no_alternative_projection_statement W D.
Proof. intros P C s w g [_ [K _]]. exact K. Qed.

Theorem rv_failed_presupposition : failed_presupposition_statement W D.
Proof. intros P C s Hn w g [K _]. exact (Hn K). Qed.
End Review.

(* The premise of the static bridge cannot be dropped.  Two worlds, the
   prejacent true at one of them, no alternatives.  The static clause holds
   at the true world; the dynamic "only" has no output there, because its
   presupposition is tested on the whole input state. *)
Example rv_bridge_needs_support :
  exists (p : bool -> Prop) (C : (bool -> Prop) -> Prop)
         (s : state bool unit) (w : bool),
    ~ prejacent_supported (test (D := unit) p) s /\
    (world_content s w /\ flat_only p C w) /\
    ~ world_content
        (only (test (D := unit) p)
              (lifted_alternatives (fun q => C q /\ q <> p)) s) w.
Proof.
  exists (fun w => w = true), (fun _ => False), (fun _ _ => True), true.
  split; [|split].
  - intros H. destruct (H false (fun _ => None) I) as [h [_ K]].
    discriminate K.
  - split; [exists (fun _ => None); exact I|].
    split; [reflexivity | intros q []].
  - intros [g [H _]]. destruct (H false (fun _ => None) I) as [h [_ K]].
    discriminate K.
Qed.

Print Assumptions rv_static_bridge.
Print Assumptions rv_marker_preservation.
Print Assumptions rv_no_alternative_projection.
Print Assumptions rv_failed_presupposition.
Print Assumptions rv_bridge_needs_support.
