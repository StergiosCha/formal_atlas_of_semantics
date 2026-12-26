(* HedgesProofs.v -- proofs of the statements in HedgesSpec.v.
   One statement, criteria_statement, was false as first written.  It is kept
   in the spec, its negation is proved here, and criteria_corrected_statement
   was added.  No other statement was changed. *)

From Coq Require Import List Bool QArith Qminmax Lqa Lia.
From Coq Require Qcanon.
Import ListNotations.
Require pilots.Rosch1978.
From HEDGES Require Import HedgesSpec.
Open Scope Q_scope.

(* ---------------- Tools ---------------- *)

Lemma imp_spec : forall p q,
  (p <= q /\ imp_fpl p q = 1) \/ (q < p /\ imp_fpl p q = 0).
Proof.
  intros p q. unfold imp_fpl. destruct (Qle_bool p q) eqn:E.
  - left. apply Qle_bool_iff in E. auto.
  - right. split; [|reflexivity]. apply Qnot_le_lt. intros H.
    apply Qle_bool_iff in H. congruence.
Qed.

Lemma int_spec : forall m,
  (m <= half /\ int m = int_low m) \/ (half < m /\ int m = int_high m).
Proof.
  intros m. unfold int. destruct (Qle_bool m half) eqn:E.
  - left. apply Qle_bool_iff in E. auto.
  - right. split; [|reflexivity]. apply Qnot_le_lt. intros H.
    apply Qle_bool_iff in H. congruence.
Qed.

(* Replace minima, maxima and conditionals by fresh numbers, one case each. *)
Ltac abs_min a b := let m := fresh "m" in let E := fresh "E" in
  destruct (Q.min_spec a b) as [[? E]|[? E]];
  set (m := Qmin a b) in *; clearbody m.
Ltac abs_max a b := let m := fresh "m" in let E := fresh "E" in
  destruct (Q.max_spec a b) as [[? E]|[? E]];
  set (m := Qmax a b) in *; clearbody m.
Ltac abs_imp a b := let m := fresh "m" in let E := fresh "E" in
  destruct (imp_spec a b) as [[? E]|[? E]];
  set (m := imp_fpl a b) in *; clearbody m; subst m.
Ltac cases := repeat match goal with
  | |- context [Qmin ?a ?b] => abs_min a b
  | |- context [Qmax ?a ?b] => abs_max a b
  | |- context [imp_fpl ?a ?b] => abs_imp a b
  | _ : context [Qmin ?a ?b] |- _ => abs_min a b
  | _ : context [Qmax ?a ?b] |- _ => abs_max a b
  | _ : context [imp_fpl ?a ?b] |- _ => abs_imp a b
  end.

Lemma value_unit : forall v f, model v -> unit (value v f).
Proof.
  intros v f Hv. induction f; simpl.
  - apply Hv.
  - unfold unit in *; lra.
  - unfold unit in *; cases; lra.
  - unfold unit in *; cases; lra.
  - unfold unit in *; cases; lra.
Qed.

(* ---------------- Statement 1 ---------------- *)

Lemma value_crisp : forall b f, value (fun n => b2q (b n)) f == b2q (beval b f).
Proof.
  intros b f. induction f; simpl.
  - reflexivity.
  - rewrite IHf. destruct (beval b f); reflexivity.
  - rewrite IHf1, IHf2. destruct (beval b f1), (beval b f2); reflexivity.
  - rewrite IHf1, IHf2. destruct (beval b f1), (beval b f2); reflexivity.
  - destruct (beval b f1), (beval b f2); simpl in *; cases; lra.
Qed.

Definition v3 (p q r : Q) (n : nat) : Q :=
  match n with 0%nat => p | 1%nat => q | _ => r end.
Lemma v3_model : forall p q r, unit p -> unit q -> unit r -> model (v3 p q r).
Proof. intros p q r Hp Hq Hr [|[|n]]; assumption. Qed.

Ltac refute p q r :=
  let H := fresh "Hval" in intros H;
  specialize (H (v3 p q r) ltac:(apply v3_model; split; vm_compute; discriminate));
  vm_compute in H; discriminate H.
Ltac taut := let b := fresh "b" in intros b; simpl;
  destruct (b 0%nat), (b 1%nat), (b 2%nat); reflexivity.

Theorem fpl_laws : fpl_laws_statement.
Proof.
  split; [|split; [|split; [split|split]]].
  - intros P Q R. unfold valid_list, Iff.
    repeat (apply Forall_cons || apply Forall_nil);
      intros v Hv; simpl;
      pose proof (value_unit v P Hv) as [? ?];
      pose proof (value_unit v Q Hv) as [? ?];
      pose proof (value_unit v R Hv) as [? ?];
      generalize dependent (value v P); generalize dependent (value v Q);
      generalize dependent (value v R); intros; cases; lra.
  - unfold not_valid_list. repeat (apply Forall_cons || apply Forall_nil); (split; [taut|]).
    + refute half 0 0.
    + refute half 1 0.
    + refute half 0 0.
    + refute half 1 half.
    + refute half half 0.
    + refute half 0 0.
    + refute half 1 0.
  - exact value_crisp.
  - intros f H b. specialize (H (fun n => b2q (b n))).
    rewrite value_crisp in H.
    assert (M : model (fun n => b2q (b n))).
    { intros n. destruct (b n); split; vm_compute; discriminate. }
    specialize (H M). destruct (beval b f); [reflexivity | discriminate H].
  - intros P v Hv. simpl. unfold half. cases; lra.
  - exists (fun _ => half). split; [intros n; split; vm_compute; discriminate | reflexivity].
Qed.

(* ---------------- Statement 2 ---------------- *)

Lemma Qle_bool_false : forall a b, Qle_bool a b = false -> b < a.
Proof.
  intros a b E. apply Qnot_le_lt. intros H. apply Qle_bool_iff in H. congruence.
Qed.

Ltac by_leb := match goal with
  | |- context [Qle_bool ?a ?b] =>
      let E := fresh "E" in destruct (Qle_bool a b) eqn:E;
      [apply Qle_bool_iff in E
      | apply Qle_bool_false in E]
  end.

Lemma flies_spec : forall w,
  (7 # 10 <= birdiness w /\ flies w = 1) \/ (birdiness w < 7 # 10 /\ flies w = 0).
Proof. intros w. unfold flies. by_leb; auto. Qed.

Theorem entailment : entailment_statement.
Proof.
  repeat apply conj.
  - intros P Q. unfold ent, valid. split; intros H v Hv; specialize (H v Hv); simpl in *;
      cases; lra.
  - intros P Q v alpha Hv Ha H. simpl in H. cases; lra.
  - intros v Hv. simpl. cases; lra.
  - intros H. specialize (H (v3 half 1 0)
      ltac:(apply v3_model; split; vm_compute; discriminate)).
    vm_compute in H. apply H. reflexivity.
  - intros W P Q alpha H0 H1. split; intros H w; specialize (H w); cases; lra.
  - intros W P Q alpha H0 H1. split.
    + split; intros H w; specialize (H w); unfold imp_goedel in *;
        revert H; by_leb; intros H; cases; lra.
    + split; intros H w; specialize (H w); unfold imp_luk in *;
        revert H; by_leb; intros H; lra.
  - intros alpha Ha.
    assert (U : unit half) by (split; vm_compute; discriminate).
    split; intros H; specialize (H (exist _ half U)).
    + change (alpha <= 0) in H. lra.
    + change (alpha <= 0) in H. lra.
  - intros alpha. split.
    + intros H. apply Qnot_lt_le. intros Ha.
      assert (Hl : exists l, 0 <= l /\ 1 - alpha <= l /\ l < 7 # 10)
        by (exists (Qmax (1 - alpha) 0); cases; lra).
      destruct Hl as [l Hl].
      assert (U : unit ((l + (7 # 10)) * (1 # 2))) by (split; lra).
      specialize (H (exist _ _ U)).
      destruct (flies_spec (exist _ _ U)) as [[F E]|[F E]]; rewrite E in H;
        unfold birdiness in F, H; simpl proj1_sig in F, H; [lra|].
      revert H. unfold imp_luk. by_leb; lra.
    + intros Ha w. pose proof (proj2_sig w) as [Hb0 Hb1].
      change (0 <= birdiness w) in Hb0. change (birdiness w <= 1) in Hb1.
      destruct (flies_spec w) as [[F E]|[F E]]; rewrite E; unfold imp_luk; by_leb; lra.
Qed.

(* ---------------- Statement 3 ---------------- *)

Lemma con_iter_bound : forall m k, 0 <= m -> m < 1 ->
  0 <= iter k con m /\ iter k con m <= m /\
  iter k con m * (1 + inject_Z (Z.of_nat k) * (1 - m)) <= 1.
Proof.
  intros m k H0 H1. induction k as [|k [I0 [I1 I2]]].
  - simpl. change (inject_Z 0) with 0. repeat split; lra.
  - rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
    change (inject_Z 1) with 1. simpl iter.
    assert (K : 0 <= inject_Z (Z.of_nat k)).
    { change 0 with (inject_Z 0). rewrite <- Zle_Qle. lia. }
    set (x := iter k con m) in *. clearbody x.
    set (n := inject_Z (Z.of_nat k)) in *. clearbody n. unfold con.
    split; [nra|]. split; [nra|].
    assert (S1 : x * (x * (1 + n * (1 - m))) <= x * 1) by nra.
    assert (S2 : x * x <= 1) by nra.
    assert (S3 : (x * x) * (1 - m) <= 1 * (1 - m)) by (apply Qmult_le_compat_r; lra).
    lra.
Qed.

Lemma no_golden : forall d : Q, ~ d * d + d - 1 == 0.
Proof.
  intros d H. rewrite <- (Qred_correct d) in H.
  assert (G : Z.gcd (Qnum (Qred d)) (Zpos (Qden (Qred d))) = 1%Z)
    by (apply Qcanon.Qred_identity2; apply Qcanon.Qred_involutive).
  destruct (Qred d) as [a b]. simpl in G.
  assert (E : (a * a + a * Zpos b = Zpos b * Zpos b)%Z).
  { unfold Qeq in H. simpl in H. nia. }
  clear H. generalize dependent (Zpos b). intros c G E.
  assert (Hev : (Z.Even a /\ Z.Even c)).
  { destruct (Z.Even_or_Odd a) as [[x Hx]|[x Hx]], (Z.Even_or_Odd c) as [[y Hy]|[y Hy]].
    - split; [exists x | exists y]; assumption.
    - exfalso. subst. lia.
    - exfalso. subst. lia.
    - exfalso. subst. lia. }
  destruct Hev as [[x Hx] [y Hy]].
  assert (D : (2 | Z.gcd a c)%Z)
    by (apply Z.gcd_greatest; [exists x | exists y]; lia).
  rewrite G in D. destruct D as [z Hz]. lia.
Qed.

Theorem zadeh : zadeh_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - repeat split; try reflexivity.
    + unfold int_low_printed; lra.
    + unfold int_low_printed, int_low, con, half in *. intros E. nra.
  - repeat split; try reflexivity.
    + intros m H0 H1. unfold half in *.
      destruct (int_spec m) as [[H E]|[H E]]; rewrite E;
        unfold int_low, int_high, con, half in *; nra.
    + intros m H0 H1. unfold half in *.
      destruct (int_spec m) as [[H E]|[H E]]; rewrite E;
        unfold int_low, int_high, con, half in *; nra.
    + destruct H as [H0 H1]. destruct (int_spec m) as [[H E]|[H E]]; rewrite E;
        unfold int_low, int_high, con, half in *; nra.
    + destruct H as [H0 H1]. destruct (int_spec m) as [[H E]|[H E]]; rewrite E;
        unfold int_low, int_high, con, half in *; nra.
    + intros m H0 H1. destruct (int_spec m) as [[H E]|[H E]]; rewrite E;
        unfold int_low, int_high, con, neg, half in *.
      * assert (m == 1 # 2) as -> by lra. reflexivity.
      * ring.
  - split.
    + intros m H0 H1. unfold con. nra.
    + intros m. unfold con. split.
      * intros H. assert (K : m * (m - 1) == 0) by lra.
        apply Qmult_integral in K. destruct K; [left | right]; lra.
      * intros [-> | ->]; reflexivity.
  - intros m eps H0 H1 He.
    set (B := / (eps * (1 - m))).
    assert (HB : B * (eps * (1 - m)) == 1).
    { unfold B. field. split; lra. }
    destruct (Qarchimedean B) as [p Hp].
    exists (Pos.to_nat p). intros k Hk.
    destruct (con_iter_bound m k H0 H1) as [I0 [I1 I2]].
    assert (K : inject_Z (Zpos p) <= inject_Z (Z.of_nat k)).
    { rewrite <- Zle_Qle. lia. }
    change (Zpos p # 1) with (inject_Z (Zpos p)) in Hp.
    set (n := inject_Z (Z.of_nat k)) in *. clearbody n.
    assert (Hn : B < n) by lra.
    set (x := iter k con m) in *. clearbody x. clearbody B.
    apply Qnot_le_lt. intros L.
    assert (D : 0 < eps * (1 - m)) by nra.
    assert (N : 1 < n * (eps * (1 - m))) by nra.
    assert (n * (eps * (1 - m)) <= x * (n * (1 - m))) by nra.
    nra.
  - repeat split.
    + intros m H0 H1. unfold dil5, neg, con. nra.
    + intros m d H0 H1 Hd E. nra.
    + intros H1. unfold dil5, neg, con in H1.
      (* d = 2m - m^2 and m = d^2 give d (d - 1) (d^2 + d - 1) = 0. *)
      assert (K : d * ((d - 1) * (d * d + d - 1)) == 0) by (rewrite <- H0 in H1; lra).
      apply Qmult_integral in K. destruct K as [K | K].
      * left. rewrite <- H0, K. reflexivity.
      * apply Qmult_integral in K. destruct K as [K | K].
        -- right. assert (Ed : d == 1) by lra. rewrite <- H0, Ed. reflexivity.
        -- exfalso. exact (no_golden d K).
    + intros [E | E]; unfold dil5, neg, con.
      * assert (K : d * d == 0) by lra.
        apply Qmult_integral in K. assert (Ed : d == 0) by (destruct K; assumption).
        rewrite Ed, E. reflexivity.
      * assert (K : (d - 1) * (d + 1) == 0) by lra.
        apply Qmult_integral in K. assert (Ed : d == 1) by (destruct K; lra).
        rewrite Ed, E. reflexivity.
Qed.

(* ---------------- Statement 4 ---------------- *)

Ltac ints := repeat match goal with
  | |- context [int ?a] => let E := fresh "E" in
      destruct (int_spec a) as [[? E]|[? E]]; rewrite E in *; clear E
  end; unfold int_low, int_high, con, neg, half in *.

Lemma int_mono : forall m n, unit m -> unit n -> m <= n -> int m <= int n.
Proof. intros m n [? ?] [? ?] Hmn. ints; nra. Qed.

Lemma neg_unit : forall m, unit m -> unit (neg m).
Proof. unfold unit, neg; intros; lra. Qed.

Lemma dil5_dilation : dilation dil5.
Proof.
  repeat split; unfold unit, dil5, neg, con in *; intros; nra.
Qed.

Lemma half_unit : unit half.
Proof. split; vm_compute; discriminate. Qed.

Lemma sort_of_facts : forall dil, dilation dil ->
  sort_of dil 0 == 0 /\ sort_of dil 1 == 0 /\ half <= sort_of dil half /\
  forall m, unit m -> sort_of dil m <= sort_of dil half /\
                      sort_of dil (neg m) == sort_of dil m.
Proof.
  intros dil (Mono & Up & D0 & D1).
  assert (Ext : forall m n, unit m -> unit n -> m == n -> int (dil m) == int (dil n)).
  { intros m n Hm Hn E.
    destruct (Up m Hm) as [Um _], (Up n Hn) as [Un _].
    apply Qle_antisym; apply int_mono; try assumption; apply Mono; try assumption; lra. }
  assert (U0 : unit 0) by (split; lra). assert (U1 : unit 1) by (split; lra).
  assert (I0 : int (dil 0) == 0) by (ints; rewrite ?D0 in *; lra).
  assert (I1 : int (dil 1) == 1) by (ints; rewrite ?D1 in *; lra).
  assert (N : forall m, unit m -> 0 <= int (dil m) /\ int (dil m) <= 1).
  { intros m Hm. rewrite <- I0, <- I1. destruct (Up m Hm) as [Um _].
    destruct (Up 0 U0), (Up 1 U1).
    split; apply int_mono; try assumption; apply Mono; destruct Hm; try assumption;
      split; assumption. }
  assert (Hh : half <= int (dil half)).
  { destruct (Up half half_unit) as [[? ?] ?]. ints; nra. }
  assert (Nh : int (dil (neg half)) == int (dil half))
    by (apply Ext; [apply neg_unit, half_unit | apply half_unit | reflexivity]).
  unfold sort_of. repeat apply conj.
  - pose proof (N (neg 0) (neg_unit _ U0)). cases; lra.
  - assert (E : int (dil (neg 1)) == 0).
    { rewrite <- I0. apply Ext; [apply neg_unit, U1 | exact U0 | reflexivity]. }
    cases; lra.
  - cases; lra.
  - intros m Hm. pose proof (neg_unit m Hm) as Hn. split.
    + assert (C : int (dil m) <= int (dil half) \/ int (dil (neg m)) <= int (dil half)).
      { destruct (Up m Hm), (Up _ Hn), (Up half half_unit).
        destruct (Qlt_le_dec half m) as [L | L]; [right | left];
          (apply int_mono; [assumption | assumption |];
           apply Mono; [assumption | apply half_unit | unfold neg, half in *; lra]). }
      destruct C; cases; lra.
    + assert (E : int (dil (neg (neg m))) == int (dil m)).
      { apply Ext; [apply neg_unit, Hn | exact Hm | unfold neg; ring]. }
      cases; lra.
Qed.

Theorem hedges : hedges_statement.
Proof.
  split; [exact dil5_dilation|]. split; [exact sort_of_facts|].
  split; [split|split; [split; [|split; [|split]]|split; [|split]]].
  - intros m d d' H0 H1 Hd Ed Hd' Ed'. unfold neg in Ed'.
    assert (d <= 1 # 2) by nra. assert (1 # 2 < d') by nra. assert (d' <= 1) by nra.
    assert (m < int d) by (ints; nra).
    assert (m < int d') by (ints; nra).
    cases; lra.
  - intros m H0 H1. unfold sort_of.
    assert (int (dil5 m) < m).
    { assert (L : dil5 m <= 1 # 5) by (unfold dil5, neg, con; nra).
      assert (L0 : 0 <= dil5 m) by (unfold dil5, neg, con; nra).
      assert (L2 : dil5 m <= 2 * m) by (unfold dil5, neg, con; nra).
      generalize dependent (dil5 m). intros x ? ? ?. ints; nra. }
    cases; lra.
  - intros m [H0 H1]. split; [unfold very, con; nra|].
    unfold rather2.
    assert (C : int (con m) <= m \/ neg (con m) <= m).
    { destruct (int_spec (con m)) as [[H E]|[H E]]; rewrite E;
        [left | right]; unfold int_low, con, neg, half in *; nra. }
    destruct C; cases; lra.
  - exists (9 # 10). repeat split; vm_compute; congruence.
  - exists (6 # 10). repeat split; vm_compute; congruence.
  - exists half. repeat split; vm_compute; congruence.
  - unfold figures_1_4. repeat constructor; vm_compute; discriminate.
  - intros f h0 c Pf F0 F1 Hn0 Hn1 [g [Pg G]].
    pose proof (G h0) as G0. pose proof (G (h0 + c)) as G1.
    rewrite (Pg _ _ F0) in G0. rewrite (Pg _ _ F1) in G1.
    assert (E : f (h0 + c - c) == 1) by (rewrite <- F0; apply Pf; ring).
    unfold con in *. rewrite E in G1.
    apply Hn1. rewrite <- G1 in G0.
    assert (K : (f (h0 - c) - 1) * (f (h0 - c) + 1) == 0) by lra.
    apply Qmult_integral in K. destruct K; lra.
  - intros [g G]. unfold figures_1_4 in G.
    do 6 apply Forall_inv_tail in G.
    pose proof (Forall_inv G) as A. apply Forall_inv_tail in G.
    pose proof (Forall_inv G) as B. simpl in A, B. rewrite <- B in A. discriminate A.
Qed.

(* ---------------- Statement 5 ---------------- *)

Lemma pick_unit : forall c v, good v -> unit (pick c v).
Proof.
  intros c v H. induction H as [|[k d] t Hd Ht IH]; simpl.
  - split; lra.
  - destruct (crit_eqb c k); [|exact IH]. unfold unit in *; simpl in *. cases; lra.
Qed.

Theorem criteria_first_version_false : ~ criteria_statement.
Proof.
  intros (_ & _ & H & _). destruct (H odd_fish) as (_ & _ & K).
  vm_compute in K. apply K. reflexivity.
Qed.

Theorem criteria_corrected : criteria_corrected_statement.
Proof.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros v Hv. unfold tech, strict, loose, regular, regular_u, def_, prim, sec_, char, neg.
    destruct (pick_unit Definitional v Hv), (pick_unit Primary v Hv),
      (pick_unit Secondary v Hv), (pick_unit Characteristic v Hv).
    generalize dependent (pick Definitional v). generalize dependent (pick Primary v).
    generalize dependent (pick Secondary v). generalize dependent (pick Characteristic v).
    intros. repeat match goal with |- _ /\ _ => split end;
      (split; intros K;
       [ cases; repeat split;
         first [lra | left; lra | right; lra | right; left; lra | right; right; lra]
       | repeat match goal with
           H : _ /\ _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H end;
         cases; lra ]).
  - repeat split; vm_compute; reflexivity.
  - intros v. unfold tech, strict, loose, def_, prim, sec_, neg, half.
    repeat split; cases; lra.
  - split; vm_compute; reflexivity.
  - split; vm_compute; reflexivity.
  - intros v. unfold tech, strict, loose, regular_u, regular, def_, prim, sec_, char, neg, half.
    repeat split; cases; lra.
  - split; vm_compute; reflexivity.
Qed.

(* ---------------- Statement 6 ---------------- *)

Section Quant.
Context {X : Type} (x : X) (F : X -> Q).

Lemma all_glb : forall l alpha,
  alpha <= all_ x l F <-> forall y, In y (x :: l) -> alpha <= F y.
Proof.
  intros l alpha. induction l as [|z l IH]; simpl in *.
  - split; [intros H y [<- | []]; exact H | intros H; apply H; auto].
  - fold (all_ x l F). split.
    + intros H y Hy.
      assert (H1 : alpha <= F z /\ alpha <= all_ x l F) by (cases; lra).
      destruct H1 as [H1 H2]. destruct Hy as [<- | [<- | Hy]]; [| exact H1 |];
        apply (proj1 IH H2); auto.
    + intros H. assert (alpha <= F z) by (apply H; auto).
      assert (alpha <= all_ x l F) by (apply IH; intros y [|]; apply H; auto).
      cases; lra.
Qed.

Lemma all_reached : forall l, exists y, In y (x :: l) /\ all_ x l F == F y.
Proof.
  induction l as [|z l [y [Hy E]]]; simpl in *.
  - exists x. split; [auto | reflexivity].
  - fold (all_ x l F). destruct (Q.min_spec (F z) (all_ x l F)) as [[_ M]|[_ M]].
    + exists z. auto.
    + exists y. split; [tauto | rewrite M; exact E].
Qed.

Lemma dual : forall l, neg (all_ x l F) == ex_ x l (fun y => neg (F y)).
Proof.
  induction l as [|z l IH]; simpl.
  - reflexivity.
  - fold (all_ x l F). fold (ex_ x l (fun y => neg (F y))). rewrite <- IH.
    unfold neg. cases; lra.
Qed.

Lemma ex_reached : forall l, exists y, In y (x :: l) /\ ex_ x l F == F y.
Proof.
  induction l as [|z l [y [Hy E]]]; simpl in *.
  - exists x. split; [auto | reflexivity].
  - fold (ex_ x l F). destruct (Q.max_spec (F z) (ex_ x l F)) as [[_ M]|[_ M]].
    + exists y. split; [tauto | rewrite M; exact E].
    + exists z. auto.
Qed.

Lemma ex_upper : forall l y, In y (x :: l) -> F y <= ex_ x l F.
Proof.
  induction l as [|z l IH]; intros y Hy; simpl in *.
  - destruct Hy as [<- | []]. apply Qle_refl.
  - fold (ex_ x l F).
    assert (F y <= F z \/ F y <= ex_ x l F) as C.
    { destruct Hy as [<- | [<- | Hy]]; [right | left; apply Qle_refl | right]; apply IH; auto. }
    destruct C; cases; lra.
Qed.

Lemma very_all : forall l, (forall y, unit (F y)) ->
  unit (all_ x l F) /\ very (all_ x l F) == all_ x l (fun y => very (F y)).
Proof.
  intros l U. induction l as [|z l [IU IH]]; simpl.
  - split; [apply U | reflexivity].
  - fold (all_ x l F). fold (all_ x l (fun y => very (F y))). rewrite <- IH.
    destruct (U z). unfold unit, very, con in *. split; [cases; lra|].
    generalize dependent (all_ x l F). generalize dependent (F z). intros a ? ? b ? _.
    destruct (Q.min_spec a b) as [[L E]|[L E]]; rewrite E;
      destruct (Q.min_spec (a * a) (b * b)) as [[L' E']|[L' E']]; rewrite E'; nra.
Qed.
End Quant.

Theorem quantifiers : quantifiers_statement.
Proof.
  split; [|split].
  - intros X x l F. repeat apply conj.
    + intros y Hy. split; [|exact (ex_upper x F l y Hy)].
      exact (proj1 (all_glb x F l _) (Qle_refl _) y Hy).
    + apply all_reached.
    + apply ex_reached.
    + intros alpha. apply all_glb.
    + apply dual.
    + intros U. exact (proj2 (very_all x F l U)).
  - exists (fun _ => 9 # 10), half. repeat split; vm_compute; congruence.
  - exists (fun b : bool => if b then 1 else half). split.
    + intros [|]; split; vm_compute; discriminate.
    + vm_compute. discriminate.
Qed.

(* ---------------- Statement 7 ---------------- *)

Theorem presupposition : presupposition_statement.
Proof.
  split; [|split]; repeat apply conj.
  - intros P Q [H1 H2] v Hv. specialize (H1 v Hv). specialize (H2 v Hv).
    simpl in H2. unfold half. lra.
  - intros P. split; intros v Hv; simpl; cases; lra.
  - intros q [H0 H1]. exists (T3 q 0 (1 - q)). unfold proper3; simpl. repeat split; lra.
  - intros p q (H0 & H1 & H2 & H3) E. unfold presup3; simpl. split; lra.
  - intros p q (H0 & H1 & H2 & H3) [K1 K2]. simpl in K2. lra.
  - intros q H0 H1. exists (T3 q q (1 - 2 * q)). unfold proper3, presup3, half in *; simpl.
    repeat split; lra.
  - intros p q (H0 & H1 & H2 & H3) [K1 K2] E. simpl in K2. unfold half. lra.
  - intros p q (H0 & H1 & H2 & H3) [K1 K2] [E | E] L; [|exact E].
    simpl in K2. unfold half in L. lra.
Qed.

(* ---------------- Statement 8 ---------------- *)

Section Degree.
Variables (A : Type) (rank : A -> nat) (M : nat).
Hypotheses (HM : (0 < M)%nat) (HB : forall x, (rank x <= M)%nat).

Lemma M_pos : 0 < inject_Z (Z.of_nat M).
Proof. change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. lia. Qed.

Lemma degree_unit : forall x, unit (degree rank M x).
Proof.
  intros x. unfold degree. split.
  - apply Qle_shift_div_l; [apply M_pos|]. rewrite Qmult_0_l.
    change 0 with (inject_Z 0). rewrite <- Zle_Qle. lia.
  - apply Qle_shift_div_r; [apply M_pos|]. rewrite Qmult_1_l.
    rewrite <- Zle_Qle. specialize (HB x). lia.
Qed.

Lemma degree_order : forall x y,
  R.Typicality.at_least A rank x y <-> by_degree (degree rank M) x y.
Proof.
  intros x y. unfold R.Typicality.at_least, by_degree, degree.
  assert (E : forall z, inject_Z (Z.of_nat (rank z)) / inject_Z (Z.of_nat M) *
                        inject_Z (Z.of_nat M) == inject_Z (Z.of_nat (rank z))).
  { intros z. field. pose proof M_pos. lra. }
  rewrite <- (Qmult_le_r _ _ _ M_pos), (E x), (E y), <- Zle_Qle. lia.
Qed.

Lemma very_order : forall x y,
  R.Typicality.at_least A rank x y <-> by_degree (fun z => very (degree rank M z)) x y.
Proof.
  intros x y. rewrite degree_order. unfold by_degree, very, con.
  destruct (degree_unit x), (degree_unit y).
  generalize dependent (degree rank M x). generalize dependent (degree rank M y).
  intros b ? ? a ? ?. split; intros K; [nra|].
  apply Qnot_lt_le. intros L. nra.
Qed.
End Degree.

Theorem rosch_bridge : rosch_bridge_statement.
Proof.
  split; [|split; [|split]].
  - intros A rank M HM HB. repeat apply conj.
    + apply degree_unit; assumption.
    + apply degree_order; assumption.
    + apply very_order; assumption.
    + intros member. apply R.Typicality.best_preserved_by_order.
      intros x y _ _. apply very_order; assumption.
  - cbv zeta. repeat apply conj; try (vm_compute; reflexivity).
    + intros [| | |] H; try discriminate H; vm_compute; discriminate.
    + intros [_ H]. specialize (H Birds.penguin eq_refl). vm_compute in H. apply H. reflexivity.
    + intros [| | |] _; vm_compute; lia.
  - intros A sample small large cue Hi Hc.
    pose proof (R.Frequency.cue_ratio_range A sample small cue Hc) as Hs.
    pose proof (R.Frequency.cue_ratio_range A sample large cue Hc) as Hl.
    pose proof (R.Frequency.cue_ratio_monotone A sample small large cue Hi Hc) as Hm.
    split; [exact Hs|]. split; [exact Hl|]. unfold very, con.
    destruct Hs. nra.
  - split; [|split].
    + intros [| | |]; vm_compute; lia.
    + exact (proj1 (proj2 R.ConstructedCategories.hierarchy_and_positive_cues)).
    + vm_compute. reflexivity.
Qed.

Print Assumptions fpl_laws.
Print Assumptions entailment.
Print Assumptions zadeh.
Print Assumptions hedges.
Print Assumptions criteria_first_version_false.
Print Assumptions criteria_corrected.
Print Assumptions quantifiers.
Print Assumptions presupposition.
Print Assumptions rosch_bridge.
