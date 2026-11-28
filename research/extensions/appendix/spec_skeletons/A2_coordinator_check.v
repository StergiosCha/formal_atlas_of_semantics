(* Coordinator's scratch check for the DRT-to-DPL specification, 14 November 2026.
   NOT part of the Formal Atlas.  It proves the one statement of the analyst's
   skeleton on which the encoding of "h[x1...xk]g" rests (A7), which the analyst
   left unproved, and states the exact price of the pointwise reading at the
   empty universe.  No Axiom, Parameter or Admitted. *)
Require Import List Arith Bool.
Import ListNotations.
Require Import dynamic.DPL.
Require Import a2spec.A2_DRT_DPL_spec.

Lemma difs_dif_out : forall (D : Type) (xs : list Var) (h g : Assign D),
  difs xs h g -> dif_out xs h g.
Proof.
  intros D xs; induction xs as [|x xs IH]; intros h g H y Hy.
  - simpl in H; subst; reflexivity.
  - simpl in H; destruct H as [k [Hk Hd]].
    rewrite (IH h k Hd y).
    + apply Hk; intro E; apply Hy; left; symmetry; exact E.
    + intro Hin; apply Hy; right; exact Hin.
Qed.

Lemma dif_out_difs : forall (D : Type) (xs : list Var) (h g : Assign D),
  xs <> [] -> dif_out xs h g -> difs xs h g.
Proof.
  intros D xs; induction xs as [|x xs IH]; intros h g Hne H.
  - contradiction.
  - destruct xs as [|x' xs'].
    + change (exists k, dif x k g /\ h = k).
      exists h; split; [| reflexivity].
      intros y Hy; apply H; intros [E | []]; apply Hy; symmetry; exact E.
    + change (exists k, dif x k g /\ difs (x' :: xs') h k).
      exists (upd g x (h x)); split; [apply dif_upd |].
      apply IH; [discriminate |].
      intros y Hy; unfold upd; destruct (Nat.eq_dec y x) as [E | N].
      * subst; reflexivity.
      * apply H; intros [E | Hin]; [apply N; symmetry; exact E | apply Hy; exact Hin].
Qed.

(* A7 of the skeleton, proved. *)
Theorem coordinator_A7 : difs_pointwise_statement.
Proof.
  intros D xs h g; split; [apply difs_dif_out | apply dif_out_difs].
Qed.

(* The price of the pointwise reading at the empty universe, stated exactly:
   it coincides with identity of assignments if and only if assignments are
   extensional. *)
Theorem empty_universe_price :
  (forall (D : Type) (h g : Assign D), dif_out [] h g -> difs [] h g) <->
  (forall (D : Type) (h g : Assign D), (forall v, h v = g v) -> h = g).
Proof.
  split; intros H D h g Hp.
  - apply (H D h g); intros y _; apply Hp.
  - apply (H D h g); intros v; apply Hp; intros [].
Qed.

Print Assumptions coordinator_A7.
Print Assumptions empty_universe_price.
