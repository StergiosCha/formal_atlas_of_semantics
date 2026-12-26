(* CcgProofs.v: proofs of the eight statements of CcgSpec.v. *)

Require Import List Bool Arith ZArith Lia.
Require Import Lambek Lambek_Count Lambek_Decision.
Require Import CCG.CcgSpec.
Import ListNotations.

(* ---------- Derivations without interpretations --------------------------- *)

(* Used to refute derivability: no dependent interpretation to invert. *)
Inductive der (g : regime) (x : bool) : list cat -> cat -> Prop :=
| der_lex : forall c, der g x [c] c
| der_bin : forall G1 G2 a b c (r : bin g a b c), x = true \/ crossed r = false ->
    der g x G1 a -> der g x G2 b -> der g x (G1 ++ G2) c
| der_FT : forall G a T i, raisable a = true -> der g x G (At a) ->
    der g x G (Fw i T (Bw i T (At a)))
| der_BT : forall G a T i, raisable a = true -> der g x G (At a) ->
    der g x G (Bw i T (Fw i T (At a))).

Lemma ccg_der : forall g x E G c m, ccg g x E G c m -> der g x (map scat G) c.
Proof.
  intros g x E G c m H; induction H.
  - apply der_lex.
  - rewrite map_app; eapply der_bin; eauto.
  - apply der_FT; auto.
  - apply der_BT; auto.
Qed.

Lemma der_nonempty : forall g x G c, der g x G c -> G <> [].
Proof.
  intros g x G c H; induction H; auto; [discriminate|].
  destruct G1; [contradiction|discriminate].
Qed.

(* c0 itself, or c0 raised. *)
Definition up (c0 c : cat) : Prop :=
  c = c0 \/ exists a T i, raisable a = true /\ c0 = At a /\
    (c = Fw i T (Bw i T (At a)) \/ c = Bw i T (Fw i T (At a))).

Lemma up_trans_atom : forall c0 a T i c, up c0 (At a) -> raisable a = true ->
  c = Fw i T (Bw i T (At a)) \/ c = Bw i T (Fw i T (At a)) -> up c0 c.
Proof.
  intros c0 a T i c [<-|(b & T' & j & _ & _ & [H|H])] R H'; try discriminate.
  right; exists a, T, i; auto.
Qed.

Lemma der1 : forall g x s c, der g x [s] c -> up s c.
Proof.
  intros g x s c H; remember [s] as G eqn:EG; revert s EG; induction H; intros s EG.
  - injection EG as <-; left; reflexivity.
  - apply der_nonempty in H0; apply der_nonempty in H1.
    destruct G1 as [|? [|]]; destruct G2; try contradiction; discriminate.
  - eapply up_trans_atom; eauto.
  - eapply up_trans_atom; eauto.
Qed.

Lemma der_split : forall g x G c, der g x G c -> 2 <= length G ->
  exists G1 G2 a b c0, G = G1 ++ G2 /\ G1 <> [] /\ G2 <> [] /\
    der g x G1 a /\ der g x G2 b /\ inhabited (bin g a b c0) /\ up c0 c.
Proof.
  intros g x G c H; induction H; intros L.
  - simpl in L; lia.
  - exists G1, G2, a, b, c.
    do 5 (split; [eauto using der_nonempty|]); split; [exact (inhabits r)|left; reflexivity].
  - destruct (IHder L) as (G1 & G2 & p & q & c0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    exists G1, G2, p, q, c0; do 6 (split; [assumption|]); eapply up_trans_atom; eauto.
  - destruct (IHder L) as (G1 & G2 & p & q & c0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    exists G1, G2, p, q, c0; do 6 (split; [assumption|]); eapply up_trans_atom; eauto.
Qed.

Lemma der2 : forall g x s t c, der g x [s; t] c ->
  exists a b c0, up s a /\ up t b /\ inhabited (bin g a b c0) /\ up c0 c.
Proof.
  intros g x s t c H; destruct (der_split _ _ _ _ H) as
    (G1 & G2 & a & b & c0 & A1 & A2 & A3 & A4 & A5 & A6 & A7); [simpl; lia|].
  destruct G1 as [|p [|q G1]]; [contradiction| |].
  - injection A1 as <- <-; exists a, b, c0; do 2 (split; [eapply der1; eauto|]); auto.
  - destruct G1, G2; try contradiction; discriminate.
Qed.

Lemma der3 : forall g x s t u c, der g x [s; t; u] c ->
  exists a b c0, inhabited (bin g a b c0) /\ up c0 c /\
    ((up s a /\ der g x [t; u] b) \/ (der g x [s; t] a /\ up u b)).
Proof.
  intros g x s t u c H; destruct (der_split _ _ _ _ H) as
    (G1 & G2 & a & b & c0 & A1 & A2 & A3 & A4 & A5 & A6 & A7); [simpl; lia|].
  exists a, b, c0; split; [auto|split; [auto|]].
  destruct G1 as [|p [|q [|r G1]]]; [contradiction| | |].
  - injection A1 as <- <-; left; split; auto; eapply der1; eauto.
  - injection A1 as <- <- <-; right; split; auto; eapply der1; eauto.
  - destruct G1, G2; try contradiction; discriminate.
Qed.

(* ---------- Statement 1 --------------------------------------------------- *)

Fixpoint csize (c : cat) : nat :=
  match c with At _ => 0 | Fw _ X Y | Bw _ X Y => S (csize X + csize Y) end.
Ltac by_size :=
  exfalso;
  repeat match goal with H : @eq cat _ _ |- _ => apply (f_equal csize) in H; simpl in H end;
  lia.
(* Equations between categories: solve by injection, or refute by size. *)
Ltac cyc := intros; subst; try discriminate; try by_size;
  repeat match goal with
  | H : Fw _ _ _ = Fw _ _ _ |- _ => injection H; clear H; intros; subst
  | H : Bw _ _ _ = Bw _ _ _ |- _ => injection H; clear H; intros; subst
  end; try discriminate; try by_size.

(* [bin] without dependent indices. *)
Lemma bin_inv : forall g a b c, bin g a b c ->
     (exists i Y, a = Fw i c Y /\ b = Y /\ ok g i Star = true)
  \/ (exists i Y, b = Bw i c Y /\ a = Y /\ ok g i Star = true)
  \/ (exists i j X Y Z, a = Fw i X Y /\ b = Fw j Y Z /\ c = Fw j X Z
        /\ ok g i Dia = true /\ ok g j Dia = true)
  \/ (exists i j X Y Z, a = Bw j Y Z /\ b = Bw i X Y /\ c = Bw j X Z
        /\ ok g i Dia = true /\ ok g j Dia = true)
  \/ (exists i j X Y Z, a = Fw i X Y /\ b = Bw j Y Z /\ c = Bw j X Z
        /\ ok g i Cross = true /\ ok g j Cross = true)
  \/ (exists i j X Y Z, a = Fw j Y Z /\ b = Bw i X Y /\ c = Fw j X Z
        /\ ok g i Cross = true /\ ok g j Cross = true)
  \/ (exists i j k X Y W Z, a = Fw i X Y /\ b = Fw j (Fw k Y W) Z
        /\ c = Fw j (Fw k X W) Z
        /\ ok g i Dia = true /\ ok g j Dia = true /\ ok g k Dia = true)
  \/ (exists i j k X Y W Z, a = Fw i X Y /\ b = Fw j (Bw k Y W) Z
        /\ c = Fw j (Bw k X W) Z
        /\ ok g i Cross = true /\ ok g j Cross = true /\ ok g k Cross = true).
Proof.
  intros g a b c r; destruct r.
  - left; eauto 10.
  - right; left; eauto 10.
  - do 2 right; left; eauto 12.
  - do 3 right; left; eauto 12.
  - do 4 right; left; eauto 12.
  - do 5 right; left; eauto 12.
  - do 6 right; left; eauto 15.
  - do 7 right; eauto 15.
Qed.

Ltac un H := repeat match type of H with
  | _ \/ _ => destruct H as [H|H]
  end;
  repeat match goal with
  | K : exists _, _ |- _ => destruct K
  | K : _ /\ _ |- _ => destruct K
  end.
Ltac binv r := apply bin_inv in r; un r.

Ltac solve_in := unfold inherits; simpl; intros;
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H
  | H : False |- _ => destruct H
  end; try congruence;
  repeat match goal with H : (_, _, _) = (_, _, _) |- _ => injection H; clear H; intros; subst end;
  auto.

Theorem principles : principles_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros E a b c r; destruct r; simpl in *.
    + exists true, (fwd, i), []; split; [exact (principal_left E (fwd, i) [] X Y)|].
      repeat split; solve_in.
    + exists false, (bwd, i), []; split; [exact (principal_right E (bwd, i) [] X Y)|].
      repeat split; solve_in.
    + exists true, (fwd, i), [((fwd, j), Z, (fwd, j))].
      split; [exact (principal_left E (fwd, i) [((fwd, j), Z, (fwd, j))] X Y)|].
      repeat split; solve_in.
    + exists false, (bwd, i), [((bwd, j), Z, (bwd, j))].
      split; [exact (principal_right E (bwd, i) [((bwd, j), Z, (bwd, j))] X Y)|].
      repeat split; solve_in.
    + exists true, (fwd, i), [((bwd, j), Z, (bwd, j))].
      split; [exact (principal_left E (fwd, i) [((bwd, j), Z, (bwd, j))] X Y)|].
      repeat split; solve_in.
    + exists false, (bwd, i), [((fwd, j), Z, (fwd, j))].
      split; [exact (principal_right E (bwd, i) [((fwd, j), Z, (fwd, j))] X Y)|].
      repeat split; solve_in.
    + exists true, (fwd, i), [((fwd, j), Z, (fwd, j)); ((fwd, k), W, (fwd, k))].
      split; [exact (principal_left E (fwd, i)
        [((fwd, j), Z, (fwd, j)); ((fwd, k), W, (fwd, k))] X Y)|].
      repeat split; solve_in.
    + exists true, (fwd, i), [((fwd, j), Z, (fwd, j)); ((bwd, k), W, (bwd, k))].
      split; [exact (principal_left E (fwd, i)
        [((fwd, j), Z, (fwd, j)); ((bwd, k), W, (bwd, k))] X Y)|].
      repeat split; solve_in.
  - intros E left s l a b c h H; destruct H as [[d i] l X Y|[d i] l X Y];
      intros C I [L1 L2] Hl; unfold consistent in C; simpl in C; subst d;
      (destruct l as [|[[[d j] Z] s'] [|? ?]]; [| |simpl in Hl; lia]).
    + exists (FA printed i X Y L1); reflexivity.
    + specialize (I _ _ _ (or_introl eq_refl)); subst s'.
      specialize (L2 _ _ _ (or_introl eq_refl)); destruct d.
      * exists (FB printed i j X Y Z L1 L2); reflexivity.
      * exists (FBx printed i j X Y Z L1 L2); reflexivity.
    + exists (BA printed i X Y L1); reflexivity.
    + specialize (I _ _ _ (or_introl eq_refl)); subst s'.
      specialize (L2 _ _ _ (or_introl eq_refl)); destruct d.
      * exists (BBx printed i j X Y Z L1 L2); reflexivity.
      * exists (BB printed i j X Y Z L1 L2); reflexivity.
  - intros g X Y Z; split; [|split]; intros r; binv r; cyc.
  - intros i j X Y Z c; split.
    + intros [r]; binv r; cyc.
      simpl in *; destruct x, x0; try discriminate; auto 6.
    + intros (Hi & Hj & ->); constructor; apply FB; destruct Hi, Hj; subst; reflexivity.
  - intros g x E G c m H; apply ccg_der, der_nonempty in H.
    intros ->; exact (H eq_refl).
Qed.

(* ---------- Statement 2 --------------------------------------------------- *)

Lemma lift_B : forall E X Y (l : list arg), l <> [] ->
  exists t : cl ((csem E Y -> csem E X) -> csem E (ext_in Y l) -> csem E (ext_out X l)),
    only_B t /\ size t = 2 * length l - 1 /\ lift l = ev t.
Proof.
  intros E X Y l; induction l as [|[[s Z] s'] l IH]; intros H; [contradiction|].
  destruct l as [|a l].
  - destruct s as [[] ?], s' as [[] ?];
      exists (cB (csem E Z) (csem E Y) (csem E X)); repeat split.
  - destruct IH as (t & H1 & H2 & H3); [discriminate|].
    set (P := csem E Y -> csem E X) in *.
    set (Q := csem E (ext_in Y (a :: l))) in *.
    set (R := csem E (ext_out X (a :: l))) in *.
    pose (u := cApp _ _ (cApp _ _ (cB P (Q -> R) ((csem E Z -> Q) -> csem E Z -> R))
                                  (cB (csem E Z) Q R)) t).
    assert (Hu : only_B u /\ size u = 2 * length (((s, Z), s') :: a :: l) - 1).
    { split; [simpl; auto|]. unfold u; cbn [size]; rewrite H2; cbn [length]; unfold arg; lia. }
    destruct Hu as [Hu1 Hu2].
    destruct s as [[] ?], s' as [[] ?]; exists u; (split; [exact Hu1|split; [exact Hu2|]]);
      change (ev u) with (fun f (g : csem E Z -> Q) z => ev t f (g z));
      rewrite <- H3; reflexivity.
Qed.

Lemma by_B : forall P Q R : Type,
  by_comb (Q -> R) (P -> Q) (P -> R) (fun f g x => f (g x)).
Proof. intros P Q R; apply (by_term _ _ _ (cB P Q R)); simpl; auto. Qed.

(* fn. 15, p. 14: BBB. *)
Lemma by_BBB : forall P W Q R : Type,
  by_comb (Q -> R) (P -> W -> Q) (P -> W -> R) (fun f g z w => f ((g z) w)).
Proof.
  intros P W Q R.
  apply (by_term _ _ _ (cApp _ _ (cApp _ _
    (cB (Q -> R) ((W -> Q) -> W -> R) ((P -> W -> Q) -> P -> W -> R))
    (cB P (W -> Q) (W -> R))) (cB W Q R))); simpl; auto.
Qed.

Theorem combinators : combinators_statement.
Proof.
  split; [exact lift_B|split].
  - intros E a b c r; destruct r; simpl.
    + exact (by_app (csem E Y) (csem E X)).
    + exact (by_app (csem E Y) (csem E X)).
    + exact (by_B (csem E Z) (csem E Y) (csem E X)).
    + exact (by_B (csem E Z) (csem E Y) (csem E X)).
    + exact (by_B (csem E Z) (csem E Y) (csem E X)).
    + exact (by_B (csem E Z) (csem E Y) (csem E X)).
    + exact (by_BBB (csem E Z) (csem E W) (csem E Y) (csem E X)).
    + exact (by_BBB (csem E Z) (csem E W) (csem E Y) (csem E X)).
  - intros E i j k X Y Z; exists (cS (csem E Z) (csem E Y) (csem E X)); split; reflexivity.
Qed.

(* ---------- Statement 3 --------------------------------------------------- *)

Section Bridge.
Variable E : Type.
Notation I := (interp E).

Lemma env_split_app : forall (G1 G2 : list (formula atom)) (r1 : env I G1) (r2 : env I G2),
  env_split I G1 (env_app I r1 r2) = (r1, r2).
Proof.
  induction G1 as [|A G1 IH]; simpl; intros; destruct r1; [reflexivity|].
  simpl; rewrite IH; reflexivity.
Qed.

(* A string of Atlas formulas together with its environment. *)
Definition den (s : sigT (env I)) (A : formula atom) (m : Lambek.sem I A) : Prop :=
  exists d : Deriv true (projT1 s) A, denote I d (projT2 s) = m.

Definition ecat (G : list (sign E)) : sigT (env I) := existT (env I) (erased G) (env_of G).

Lemma ecat_nil : forall G : list (sign E),
  ecat G = existT (env I) (erased G ++ []) (env_app I (env_of G) (tt : env I [])).
Proof.
  induction G as [|s G IH]; [reflexivity|].
  exact (f_equal (fun q : sigT (env I) =>
    existT (env I) (erase (scat s) :: projT1 q) (projT2 s, projT2 q)) IH).
Qed.

Lemma ecat_app : forall G1 G2 : list (sign E),
  ecat (G1 ++ G2) =
  existT (env I) (erased G1 ++ erased G2 ++ [])
    (env_app I (env_of G1) (env_app I (env_of G2) (tt : env I []))).
Proof.
  intros G1 G2; induction G1 as [|s G1 IH]; [exact (ecat_nil G2)|].
  exact (f_equal (fun q : sigT (env I) =>
    existT (env I) (erase (scat s) :: projT1 q) (projT2 s, projT2 q)) IH).
Qed.

Lemma den_cut1 : forall G A C (m : Lambek.sem I A) h,
  den (ecat G) A m ->
  (exists r : Deriv true [A] C, denote I r (m, tt) = h) -> den (ecat G) C h.
Proof.
  intros G A C m h [d Hd] [r Hr]; rewrite ecat_nil.
  exists (d_cut [] [] d r); cbn [projT1 projT2 denote env_split app].
  rewrite env_split_app; simpl in Hd |- *; rewrite Hd; exact Hr.
Qed.

Lemma den_cut2 : forall G1 G2 A B C (ma : Lambek.sem I A) (mb : Lambek.sem I B) h,
  den (ecat G1) A ma -> den (ecat G2) B mb ->
  (exists r : Deriv true [A; B] C, denote I r (ma, (mb, tt)) = h) ->
  den (ecat (G1 ++ G2)) C h.
Proof.
  intros G1 G2 A B C ma mb h [d1 H1] [d2 H2] [r Hr]; rewrite ecat_app.
  assert (K : exists d : Deriv true (erased G1 ++ [B]) C,
             denote I d (env_app I (env_of G1) ((mb, tt) : env I [B])) = h).
  { exists (d_cut [] [B] d1 r); cbn [denote env_split app].
    rewrite env_split_app; simpl in H1 |- *; rewrite H1; exact Hr. }
  destruct K as [d Hd]; exists (d_cut (erased G1) [] d2 d); cbn [projT1 projT2 denote].
  rewrite env_split_app, env_split_app; simpl in H2 |- *; rewrite H2; exact Hd.
Qed.

(* Each rule that is not crossed is a derivable Atlas sequent whose [denote] is
   the printed interpretation. *)
Lemma rule_den : forall g a b c (r : bin g a b c), crossed r = false ->
  forall (ma : csem E a) (mb : csem E b),
  exists d : Deriv true [erase a; erase b] (erase c),
    denote I d (ma, (mb, tt)) = bin_sem E r ma mb.
Proof.
  intros g a b c r; destruct r; simpl; intros Hc ma mb; try discriminate.
  - exists (d_slL [] [] (erase X) (d_ax (erase Y)) (d_ax (erase X))); reflexivity.
  - exists (d_bsL [] [] (erase X) (d_ax (erase Y)) (d_ax (erase X))); reflexivity.
  - exists (@d_slR _ true [sl (erase X) (erase Y); sl (erase Y) (erase Z)] _ _
      (d_slL [] [] (erase X) (d_slL [] [] (erase Y) (d_ax (erase Z)) (d_ax (erase Y)))
        (d_ax (erase X))) (cons_not_nil _ _)); reflexivity.
  - exists (@d_bsR _ true [bs (erase Z) (erase Y); bs (erase Y) (erase X)] _ _
      (d_bsL [] [bs (erase Y) (erase X)] (erase Y) (d_ax (erase Z))
        (d_bsL [] [] (erase X) (d_ax (erase Y)) (d_ax (erase X)))) (cons_not_nil _ _));
      reflexivity.
  - exists (@d_slR _ true [sl (erase X) (erase Y); sl (sl (erase Y) (erase W)) (erase Z)] _ _
      (@d_slR _ true [sl (erase X) (erase Y); sl (sl (erase Y) (erase W)) (erase Z); erase Z] _ _
        (d_slL [sl (erase X) (erase Y)] [erase W] (sl (erase Y) (erase W)) (d_ax (erase Z))
          (d_slL [] [] (erase X)
            (d_slL [] [] (erase Y) (d_ax (erase W)) (d_ax (erase Y))) (d_ax (erase X))))
        (cons_not_nil _ _)) (cons_not_nil _ _)); reflexivity.
Qed.
End Bridge.

Theorem lambek_bridge : lambek_bridge_statement.
Proof.
  intros g E G c m H; change (den E (ecat E G) (erase c) m).
  induction H.
  - exists (d_ax (erase c)); reflexivity.
  - destruct H as [H|H]; [discriminate|].
    eapply den_cut2; [exact IHccg1|exact IHccg2|]; apply rule_den; exact H.
  - eapply den_cut1; [exact IHccg|].
    exists (@d_slR _ true [erase (At a)] _ _ (d_bsL [] [] (erase T) (d_ax (erase (At a)))
      (d_ax (erase T))) (cons_not_nil _ _)); reflexivity.
  - eapply den_cut1; [exact IHccg|].
    exists (@d_bsR _ true [erase (At a)] _ _ (d_slL [] [] (erase T) (d_ax (erase (At a)))
      (d_ax (erase T))) (cons_not_nil _ _)); reflexivity.
Qed.

(* ---------- Statement 4 --------------------------------------------------- *)

Ltac by_failed_search :=
  intros H; apply (derivable_b_spec atom_eq_dec) in H; vm_compute in H; discriminate.
Ltac by_search := apply (derivable_b_spec atom_eq_dec); vm_compute; reflexivity.

(* The Atlas decision procedure on all primitive instances at once. *)
Definition atoms : list atom := [aNP; aNom; aDat; aAcc; aPP; aN; aS; aSub; aVP].
Definition all_atoms (p : atom -> bool) : bool := forallb p atoms.
Lemma all_atoms_spec : forall p, all_atoms p = true -> forall a, p a = true.
Proof.
  intros p H a; apply (proj1 (forallb_forall p atoms) H); destruct a; simpl; auto 10.
Qed.
Definition no_der (G : list cat) (c : cat) : bool :=
  negb (derivable_b atom_eq_dec (map erase G) (erase c)).
Lemma no_der_spec : forall G c, no_der G c = true -> ~ Lder G c.
Proof.
  intros G c H K; apply (derivable_b_spec atom_eq_dec) in K.
  unfold no_der in H; rewrite K in H; discriminate.
Qed.

Theorem not_lambek : not_lambek_statement.
Proof.
  split; [|split; [|split]].
  - intros x y z w; split; [|split]; apply no_der_spec.
    + refine (all_atoms_spec _ (all_atoms_spec (fun y => all_atoms (fun z =>
        no_der [x // y; y \\ z] (x \\ z))) _ y) z).
      revert x; apply all_atoms_spec; vm_compute; reflexivity.
    + refine (all_atoms_spec _ (all_atoms_spec (fun y => all_atoms (fun z =>
        no_der [y // z; x \\ y] (x // z))) _ y) z).
      revert x; apply all_atoms_spec; vm_compute; reflexivity.
    + refine (all_atoms_spec _ (all_atoms_spec _ (all_atoms_spec (fun y => all_atoms (fun z =>
        all_atoms (fun w => no_der [x // y; (y \\ w) // z] ((x \\ w) // z)))) _ y) z) w).
      revert x; apply all_atoms_spec; vm_compute; reflexivity.
  - by_search.
  - intros X Y Z p Hz; split; intros [d];
      pose proof (count_invariant atom_eq_dec _ _ _ d p) as K;
      cbn [map erase count_ctx fold_right count] in K; lia.
  - by_search.
Qed.

(* ---------- Statements 5 and 6 -------------------------------------------- *)


Theorem english : english_statement.
Proof.
  intros E conj' i Hi marcel me you compl friends prove conjecture disprove
    might think result introduce.
  assert (Hs : sub i Star = true) by (destruct i; reflexivity).
  (* "Marcel proved": >T, then >B, as in (20). *)
  assert (SV : forall e v, ccg printed false E [np E e; tv E i v] (aS // aNP) (fun x => v x e)).
  { intros e v.
    exact (ccg_bin printed false E [_] [_] _ _ _ _ _ (FB printed i Dot aS (IV i) aNP Hi eq_refl)
      (or_intror eq_refl) (ccg_FT _ _ _ [_] aNP aS i e eq_refl (ccg_lex _ _ _ aNP e))
      (ccg_lex _ _ _ (TV i) v)). }
  (* "you think Marcel proved" *)
  assert (SVSV : ccg printed false E [np E you; thinkc E i think; np E marcel; tv E i prove]
      (aS // aNP) (fun x => think (prove x marcel) you)).
  { pose proof (ccg_bin printed false E [_] [_] _ _ _ _ _ (FB printed i Dia aS (IV i) aS Hi eq_refl)
      (or_intror eq_refl) (ccg_FT _ _ _ [_] aNP aS i you eq_refl (ccg_lex _ _ _ aNP you))
      (ccg_lex _ _ _ (Fw Dia (IV i) aS) think)) as YT.
    exact (ccg_bin printed false E [_; _] [_; _] _ _ _ _ _
      (FB printed Dia Dot aS aS aNP eq_refl eq_refl) (or_intror eq_refl) YT (SV marcel prove)). }
  (* X and X, for X = S/NP *)
  assert (CO : forall G1 G2 (p q : E -> Prop),
      ccg printed false E G1 (aS // aNP) p -> ccg printed false E G2 (aS // aNP) q ->
      ccg printed false E (G1 ++ [and_snp E conj'] ++ G2) (aS // aNP)
        (fun x => conj' (q x) (p x))).
  { intros G1 G2 p q H1 H2.
    pose proof (ccg_bin printed false E [_] G2 _ _ _ _ _
      (FA printed Star (Bw Star (aS // aNP) (aS // aNP)) (aS // aNP) eq_refl)
      (or_intror eq_refl) (ccg_lex _ _ _ _ (projT2 (and_snp E conj'))) H2) as K.
    exact (ccg_bin printed false E G1 (_ :: G2) _ _ _ _ _
      (BA printed Star (aS // aNP) (aS // aNP) eq_refl) (or_intror eq_refl) H1 K). }
  assert (AP : forall G (p : E -> Prop) e, ccg printed false E G (aS // aNP) p ->
      ccg printed false E (G ++ [np E e]) aS (p e)).
  { intros G p e H.
    exact (ccg_bin printed false E G [_] _ _ _ _ _ (FA printed Dot aS aNP eq_refl)
      (or_intror eq_refl) H (ccg_lex _ _ _ aNP e)). }
  split; [|split; [|split; [|split]]].
  - pose proof (ccg_bin printed false E [_] [_] _ _ _ _ _
      (FB printed Dot Dot (IV i) aVP aNP eq_refl eq_refl) (or_intror eq_refl)
      (ccg_lex _ _ _ (IV i // aVP) might) (ccg_lex _ _ _ (aVP // aNP) prove)) as K1.
    pose proof (ccg_bin printed false E [_] [_; _] _ _ _ _ _
      (FA printed Star (Bw Star (TV i) (TV i)) (TV i) eq_refl) (or_intror eq_refl)
      (ccg_lex _ _ _ _ (projT2 (and_tv E conj' i))) K1) as K2.
    pose proof (ccg_bin printed false E [_] [_; _; _] _ _ _ _ _
      (BA printed Star (TV i) (TV i) eq_refl) (or_intror eq_refl)
      (ccg_lex _ _ _ (TV i) conjecture) K2) as K3.
    pose proof (ccg_bin printed false E [_; _; _; _] [_] _ _ _ _ _
      (FA printed Dot (IV i) aNP eq_refl) (or_intror eq_refl) K3
      (ccg_lex _ _ _ aNP compl)) as K4.
    exact (ccg_bin printed false E [_] [_; _; _; _; _] _ _ _ _ _
      (BA printed i aS aNP Hs) (or_intror eq_refl) (ccg_lex _ _ _ aNP marcel) K4).
  - exact (AP _ _ compl (CO _ _ _ _ (SV marcel prove) (SV me disprove))).
  - exact (AP _ _ compl (CO _ _ _ _ (SV me conjecture) SVSV)).
  - pose proof (ccg_bin printed false E [_] [_; _; _; _; _; _; _] _ _ _ _ _
      (FA printed Star (Bw Star aN aN) (aS // aNP) eq_refl) (or_intror eq_refl)
      (ccg_lex _ _ _ _ (projT2 (that_ E))) (CO _ _ _ _ (SV me conjecture) SVSV)) as K.
    exact (ccg_bin printed false E [_] [_; _; _; _; _; _; _; _] _ _ _ _ _
      (BA printed Star aN aN eq_refl) (or_intror eq_refl) (ccg_lex _ _ _ aN result) K).
  - split; [|by_failed_search].
    pose proof (ccg_bin printed true E [_] [_] _ _ _ _ _
      (FB2 printed i Dot Dot aS (IV i) aPP aNP Hi eq_refl eq_refl) (or_introl eq_refl)
      (ccg_lex _ _ _ (Fw i aS (IV i)) (fun p : E -> Prop => p me))
      (ccg_lex _ _ _ ((IV i // aPP) // aNP) (fun x y z => introduce y x z))) as K1.
    pose proof (ccg_bin printed true E [_; _] [_] _ _ _ _ _
      (BBx printed Dot Dot aS (aS // aPP) aNP eq_refl eq_refl) (or_introl eq_refl) K1
      (ccg_lex _ _ _ (aS \\ (aS // aPP)) (fun q : E -> Prop => q marcel))) as K2.
    exact (ccg_bin printed true E [_; _; _] [_] _ _ _ _ _
      (BA printed Dot aS (aS // aNP) eq_refl) (or_introl eq_refl) K2
      (ccg_lex _ _ _ (aS \\ (aS // aNP)) (fun r : E -> Prop => r friends))).
Qed.

(* A case-marked NP raised by >T and applied, as in (71) and (73). *)
Lemma raise_apply : forall E (a : atom) (e : csem E (At a)) T G (F : csem E (At a) -> csem E T),
  raisable a = true -> ccg printed true E G (T \\ a) F ->
  ccg printed true E (@sg E (At a) e :: G) T (F e).
Proof.
  intros E a e T G F Ha H.
  exact (ccg_bin printed true E [_] G _ _ _ _ _ (FA printed Dot T (T \\ a) eq_refl)
    (or_introl eq_refl) (ccg_FT _ _ _ [_] a T Dot e Ha (ccg_lex _ _ _ (At a) e)) H).
Qed.

(* The verb cluster grows to the right by >B2x and closes by >Bx; the noun
   phrases are then taken one by one. *)
Lemma cluster : forall E (a : E) (p : E -> E -> Prop) l X Gv
    (F : (E -> Prop) -> csem E X),
  ccg printed true E Gv (X // aVP) F ->
  ccg printed true E
    (map (fun q => dat E (snd q)) l ++ [acc E a] ++ Gv
       ++ map (fun q => vinf E (fst q)) l ++ [vlast E p])
    X (F (nest l (p a))).
Proof.
  intros E a p l; induction l as [|[v d] l IH]; intros X Gv F H.
  - apply (raise_apply E aAcc a X (Gv ++ [vlast E p]) (fun z => F (p z))); [reflexivity|].
    exact (ccg_bin printed true E Gv [_] _ _ _ _ _
      (FBx printed Dot Dot X aVP aAcc eq_refl eq_refl) (or_introl eq_refl) H
      (ccg_lex _ _ _ (aVP \\ aAcc) p)).
  - assert (K : ccg printed true E (Gv ++ [vinf E v]) ((X \\ aDat) // aVP)
                  (fun q d => F (v q d))).
    { exact (ccg_bin printed true E Gv [_] _ _ _ _ _
        (FB2x printed Dot Dot Dot X aVP aDat aVP eq_refl eq_refl eq_refl)
        (or_introl eq_refl) H (ccg_lex _ _ _ ((aVP \\ aDat) // aVP) v)). }
    specialize (IH _ _ _ K); rewrite <- app_assoc in IH.
    exact (raise_apply E aDat d X _ _ eq_refl IH).
Qed.

Lemma no_crossfree : forall E (G : list (sign E)) c, ~ derivable (erased G) (erase c) ->
  forall g m, ~ ccg g false E G c m.
Proof.
  intros E G c N g m H; destruct (lambek_bridge g E G c m H) as [d _]; exact (N (inhabits d)).
Qed.

Theorem crossing : crossing_statement.
Proof.
  split; [|split].
  - intros E mer hans huus help paint G.
    assert (N : ~ derivable (erased G) (erase aSub)) by by_failed_search.
    split; [|split; [exact N|exact (no_crossfree E G aSub N)]].
    apply (raise_apply E aNom mer aSub _ (fun s => help (paint huus) hans s)); [reflexivity|].
    apply (raise_apply E aDat hans (aSub \\ aNom) _ (help (paint huus))); [reflexivity|].
    exact (cluster E huus paint [] ((aSub \\ aNom) \\ aDat) [_] help (ccg_lex _ _ _ _ _)).
  - intros E mer chind hans huus lett help paint G.
    assert (N : ~ derivable (erased G) (erase aSub)) by by_failed_search.
    split; [|split; [exact N|exact (no_crossfree E G aSub N)]].
    apply (raise_apply E aNom mer aSub _ (fun s => lett (help (paint huus) hans) chind s));
      [reflexivity|].
    apply (raise_apply E aAcc chind (aSub \\ aNom) _ (lett (help (paint huus) hans)));
      [reflexivity|].
    exact (cluster E huus paint [(help, hans)] ((aSub \\ aNom) \\ aAcc) [_] lett
      (ccg_lex _ _ _ _ _)).
  - intros E s d a v0 l p.
    apply (raise_apply E aNom s aSub _ (fun s => v0 (nest l (p a)) d s)); [reflexivity|].
    apply (raise_apply E aDat d (aSub \\ aNom) _ (v0 (nest l (p a)))); [reflexivity|].
    exact (cluster E a p l ((aSub \\ aNom) \\ aDat) [_] v0 (ccg_lex _ _ _ _ _)).
Qed.

(* ---------- Statements 7 and 8 -------------------------------------------- *)

Lemma der4 : forall g x s t u v c, der g x [s; t; u; v] c ->
  exists a b c0, inhabited (bin g a b c0) /\ up c0 c /\
    ((up s a /\ der g x [t; u; v] b) \/ (der g x [s; t] a /\ der g x [u; v] b)
     \/ (der g x [s; t; u] a /\ up v b)).
Proof.
  intros g x s t u v c H; destruct (der_split _ _ _ _ H) as
    (G1 & G2 & a & b & c0 & A1 & A2 & A3 & A4 & A5 & A6 & A7); [simpl; lia|].
  exists a, b, c0; split; [auto|split; [auto|]].
  destruct G1 as [|p [|q [|r [|r' G1]]]]; [contradiction| | | |].
  - injection A1 as <- <-; left; split; auto; eapply der1; eauto.
  - injection A1 as <- <- <-; right; left; split; auto.
  - injection A1 as <- <- <- <-; right; right; split; auto; eapply der1; eauto.
  - destruct G1, G2; try contradiction; discriminate.
Qed.

Ltac cy := unfold TV, IV in *; intros; subst; try discriminate; try by_size;
  repeat (match goal with
  | H : Fw _ _ _ = Fw _ _ _ |- _ => injection H; clear H; intros
  | H : Bw _ _ _ = Bw _ _ _ |- _ => injection H; clear H; intros
  | H : At _ = At _ |- _ => injection H; clear H; intros
  end; subst; try discriminate; try by_size).
Ltac unup H := let a := fresh "a" in let T := fresh "T" in let i := fresh "i" in
  destruct H as [H|(a & T & i & ? & ? & [H|H])]; cy.
Ltac unbin H := destruct H as [H]; binv H; cy.
(* Replace [der _ _ [s; t] c] by the finitely many shapes of c. *)
Ltac two H := let a := fresh "a" in let b := fresh "b" in let c0 := fresh "c0" in
  let U1 := fresh "U" in let U2 := fresh "U" in let R := fresh "R" in let U3 := fresh "U" in
  apply der2 in H; destruct H as (a & b & c0 & U1 & U2 & R & U3);
  unup U1; unup U2; unbin R; unup U3.

Lemma gave_neg : forall g m n, der g true
  [aS // IV Dot; Fw m (TV Dot) aNP; aS \\ (aS // aNP); Bw n aS (Fw n aS aNP)] aS ->
  m = n /\ ok g m Dia = true /\ ok g m Cross = true.
Proof.
  intros g m n H.
  assert (H12 : forall c, der g true [aS // IV Dot; Fw m (TV Dot) aNP] c ->
    c = Fw m (aS // aNP) aNP /\ ok g m Dia = true) by (intros c K; two K; auto).
  assert (H23 : forall c, ~ der g true [Fw m (TV Dot) aNP; aS \\ (aS // aNP)] c)
    by (intros c K; two K).
  assert (H34 : forall c, ~ der g true [aS \\ (aS // aNP); Bw n aS (Fw n aS aNP)] c)
    by (intros c K; two K).
  assert (H123 : forall c, der g true
      [aS // IV Dot; Fw m (TV Dot) aNP; aS \\ (aS // aNP)] c ->
      c = Fw m aS aNP /\ ok g m Dia = true /\ ok g m Cross = true).
  { intros c K; apply der3 in K; destruct K as (a & b & c0 & R & U & [[_ K]|[K V]]);
      [destruct (H23 _ K)|].
    apply H12 in K; destruct K as [-> K]; unup V; unbin R; unup U; auto. }
  assert (H234 : forall c, ~ der g true
      [Fw m (TV Dot) aNP; aS \\ (aS // aNP); Bw n aS (Fw n aS aNP)] c).
  { intros c K; apply der3 in K; destruct K as (a & b & c0 & R & U & [[_ K]|[K V]]);
      [destruct (H34 _ K)|destruct (H23 _ K)]. }
  apply der4 in H; destruct H as (a & b & c0 & R & U & [[_ K]|[[_ K]|[K V]]]);
    [destruct (H234 _ K)|destruct (H34 _ K)|].
  apply H123 in K; destruct K as (-> & K1 & K2); unup V; unbin R; unup U; auto.
Qed.

Lemma siyah_neg : forall m, der printed true [Fw m aNom aNom; aS \\ aNom; At aNom] aS ->
  sub m Cross = true.
Proof.
  intros m H; apply der3 in H; destruct H as (a & b & c0 & R & U & [[V K]|[K V]]).
  - two K.
  - two K; assumption.
Qed.

Lemma think_that_shape : forall g m c, der g true [Fw m aS aS; aS \\ aNP] c ->
  c = aS \\ aNP /\ ok g m Cross = true.
Proof. intros g m c H; two H; auto. Qed.

Lemma who_neg : forall g m c, ~ der g true
  [Fw Star (Bw Star aN aN) (aS // aNP); Fw m aS aS; aS \\ aNP] c.
Proof.
  intros g m c H; apply der3 in H; destruct H as (a & b & c0 & R & U & [[V K]|[K V]]).
  - apply think_that_shape in K; destruct K as [-> _]; unup V; unbin R.
  - two K.
Qed.

Lemma gave_pos : forall g E give me book friend m, ok g m Dia = true -> ok g m Cross = true ->
  ccg g true E (gave_str E m m give me book friend) aS (give book friend me).
Proof.
  intros g E give me book friend m Hd Hx.
  assert (S1 : forall n, ok g Dot n = true) by (destruct g, n; reflexivity).
  assert (S2 : ok g m Star = true) by (destruct g, m; reflexivity).
  pose proof (ccg_bin g true E [_] [_] _ _ _ _ _
    (FB2 g Dot m Dot aS (IV Dot) aNP aNP (S1 Dia) Hd (S1 Dia)) (or_introl eq_refl)
    (ccg_lex _ _ _ (aS // IV Dot) (fun p : E -> Prop => p me))
    (ccg_lex _ _ _ (Fw m (TV Dot) aNP) (fun x y z => give y x z))) as K1.
  pose proof (ccg_bin g true E [_; _] [_] _ _ _ _ _
    (BBx g Dot m aS (aS // aNP) aNP (S1 Cross) Hx) (or_introl eq_refl) K1
    (ccg_lex _ _ _ (aS \\ (aS // aNP)) (fun q : E -> Prop => q book))) as K2.
  exact (ccg_bin g true E [_; _; _] [_] _ _ _ _ _
    (BA g m aS (Fw m aS aNP) S2) (or_introl eq_refl) K2
    (ccg_lex _ _ _ (Bw m aS (Fw m aS aNP)) (fun r : E -> Prop => r friend))).
Qed.

Lemma siyah_pos : forall g E black came cat' m, ok g m Cross = true ->
  ccg g true E (siyah_str E m black came cat') aS (came (black cat')).
Proof.
  intros g E black came cat' m Hx.
  assert (S1 : ok g Dot Cross = true) by (destruct g; reflexivity).
  assert (S2 : ok g m Star = true) by (destruct g, m; reflexivity).
  pose proof (ccg_bin g true E [_] [_] _ _ _ _ _
    (BBx g Dot m aS aNom aNom S1 Hx) (or_introl eq_refl)
    (ccg_lex _ _ _ (Fw m aNom aNom) black) (ccg_lex _ _ _ (aS \\ aNom) came)) as K.
  exact (ccg_bin g true E [_; _] [_] _ _ _ _ _ (FA g m aS aNom S2) (or_introl eq_refl) K
    (ccg_lex _ _ _ aNom cat')).
Qed.

Theorem modal_control : modal_control_statement.
Proof.
  split; [|split].
  - intros E give me book friend m; split; [split|].
    + intros [p H]; apply ccg_der, gave_neg in H; destruct H as (_ & H1 & H2).
      destruct m; simpl in *; congruence.
    + intros ->; eexists; apply gave_pos; reflexivity.
    + apply gave_pos; reflexivity.
  - intros E black came cat' m; split; [split|].
    + intros [p H]; apply ccg_der in H; exact (siyah_neg m H).
    + intros H; eexists; apply siyah_pos; exact H.
    + apply siyah_pos; reflexivity.
  - intros E t vp m; split; [split|].
    + intros [p H]; apply ccg_der in H; exact (proj2 (think_that_shape _ _ _ H)).
    + intros H; eexists.
      exact (ccg_bin printed true E [_] [_] _ _ _ _ _
        (FBx printed m Dot aS aS aNP H eq_refl) (or_introl eq_refl)
        (ccg_lex _ _ _ (Fw m aS aS) t) (ccg_lex _ _ _ (aS \\ aNP) vp)).
    + intros g p H; apply ccg_der in H; exact (who_neg g m _ H).
Qed.

(* The retired first version of statement 7 is false. *)
Theorem modal_control_v1_false : ~ modal_control_v1_statement.
Proof.
  intros [H _].
  pose proof (proj2 (H unit (fun _ _ _ => True) tt tt tt Dia)) as K.
  apply ccg_der, gave_neg in K; destruct K as [K _]; discriminate.
Qed.

Lemma scrambled_neg : forall i, der printed true [TV i; At aNP; At aNP] aS ->
  sub i Cross = true.
Proof.
  intros i H; apply der3 in H; destruct H as (a & b & c0 & R & U & [[V K]|[K V]]).
  - unup V; unup U; unbin R; two K; simpl in *; assumption.
  - unup U; two K; unup V; unbin R.
Qed.

Theorem scrambled_order : scrambled_order_statement.
Proof.
  intros E prove marcel compl.
  assert (R : forall i, sub i Cross = true ->
    forall G1 G2, ccg printed true E G1 (Fw i aS (IV i)) (fun f : E -> Prop => f marcel) ->
    ccg printed true E G2 (IV i \\ TV i) (fun p : E -> E -> Prop => p compl) ->
    ccg printed true E (tv E i prove :: G1 ++ G2) aS (prove compl marcel)).
  { intros i Hi G1 G2 H1 H2.
    pose proof (ccg_bin printed true E G1 G2 _ _ _ _ _
      (FBx printed i Dot aS (IV i) (TV i) Hi eq_refl) (or_introl eq_refl) H1 H2) as K.
    exact (ccg_bin printed true E [_] (G1 ++ G2) _ _ _ _ _
      (BA printed Dot aS (TV i) eq_refl) (or_introl eq_refl) (ccg_lex _ _ _ (TV i) prove) K). }
  assert (P : forall i, sub i Cross = true ->
    ccg printed true E [tv E i prove; np E marcel; np E compl] aS (prove compl marcel)).
  { intros i Hi; apply (R i Hi [_] [_]).
    - exact (ccg_FT _ _ _ [_] aNP aS i marcel eq_refl (ccg_lex _ _ _ aNP marcel)).
    - exact (ccg_BT _ _ _ [_] aNP (IV i) Dot compl eq_refl (ccg_lex _ _ _ aNP compl)). }
  split; [exact (P Dot eq_refl)|split; [|split]].
  - apply (R Dot eq_refl [_] [_]); apply ccg_lex.
  - intros i; split; [|intros Hi; eexists; exact (P i Hi)].
    intros [p H]; apply ccg_der in H; exact (scrambled_neg i H).
  - by_failed_search.
Qed.

Print Assumptions principles.
Print Assumptions combinators.
Print Assumptions lambek_bridge.
Print Assumptions not_lambek.
Print Assumptions english.
Print Assumptions crossing.
Print Assumptions modal_control.
Print Assumptions scrambled_order.
Print Assumptions modal_control_v1_false.
