(* R3 implementation round: proofs of B1-B7 of R3_Bayesian_spec.v.
   Claude, 15 November 2026.  Not integrated.  The statement file is
   unchanged; every theorem here is typed by a definition from it. *)

From Coq Require Import List Bool QArith Arith.
Import ListNotations.
Require Import RSA.
Import QSum.
Require Import R3_Bayesian_spec.
Import R3.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Supporting results                                                  *)
(* ------------------------------------------------------------------ *)

Lemma mass_ext {W : Type} (prior : W -> Q) (ws : list W) (H H' : W -> bool) :
  (forall w, In w ws -> H w = H' w) -> mass prior ws H == mass prior ws H'.
Proof.
  intros E. unfold mass. apply qsum_map_ext_in. intros w Hw.
  rewrite (E w Hw). reflexivity.
Qed.

Lemma mass_nonneg {W : Type} (prior : W -> Q) (ws : list W) (H : W -> bool) :
  nonneg prior ws -> 0 <= mass prior ws H.
Proof.
  intros Hn. unfold mass. apply qsum_nonneg. intros q Hq.
  apply in_map_iff in Hq. destruct Hq as (w & <- & Hw).
  destruct (H w); [apply Hn; exact Hw | apply Qle_refl].
Qed.

Lemma mass_le {W : Type} (prior : W -> Q) (ws : list W) (H H' : W -> bool) :
  nonneg prior ws -> (forall w, In w ws -> H w = true -> H' w = true) ->
  mass prior ws H <= mass prior ws H'.
Proof.
  intros Hn Himp. unfold mass. apply qsum_le_in. intros w Hw.
  destruct (H w) eqn:E.
  - rewrite (Himp w Hw E). apply Qle_refl.
  - destruct (H' w); [apply Hn; exact Hw | apply Qle_refl].
Qed.

Lemma mass_split {W : Type} (prior : W -> Q) (ws : list W) (A H : W -> bool) :
  mass prior ws (fun w => A w && H w) +
  mass prior ws (fun w => negb (A w) && H w) == mass prior ws H.
Proof.
  unfold mass. rewrite <- qsum_plus. apply qsum_map_ext_in. intros w _.
  destruct (A w), (H w); simpl; ring.
Qed.

Lemma add_div (a b h : Q) : ~ h == 0 -> a + b == h -> a / h + b / h == 1.
Proof.
  intros nz E.
  assert (K : a / h + b / h == (a + b) / h) by (field; exact nz).
  rewrite K, E. unfold Qdiv. apply Qmult_inv_r. exact nz.
Qed.

Lemma qsum_pos_exists (l : list Q) :
  (forall x, In x l -> 0 <= x) -> 0 < qsum l -> exists x, In x l /\ 0 < x.
Proof.
  induction l as [|a t IH]; intros Hn Hpos.
  - exfalso. exact (Qlt_irrefl 0 Hpos).
  - destruct (Qlt_le_dec 0 a) as [h|h].
    + exists a. split; [left; reflexivity | exact h].
    + assert (a0 : a == 0)
        by (apply Qle_antisym; [exact h | apply Hn; left; reflexivity]).
      destruct IH as (x & Hx & xpos).
      * intros x Hx. apply Hn. right. exact Hx.
      * change (0 < a + qsum t) in Hpos. rewrite a0 in Hpos.
        rewrite Qplus_0_l in Hpos. exact Hpos.
      * exists x. split; [right; exact Hx | exact xpos].
Qed.

(* A sum over pairs is an iterated sum. *)
Lemma qsum_list_prod {W X : Type} (F : W * X -> Q) (ws : list W) (xs : list X) :
  qsum (map F (list_prod ws xs)) ==
  qsum (map (fun w => qsum (map (fun x => F (w, x)) xs)) ws).
Proof.
  induction ws as [|a t IH].
  - reflexivity.
  - change (list_prod (a :: t) xs)
      with (map (fun y => (a, y)) xs ++ list_prod t xs).
    rewrite map_app, qsum_app, map_map, IH. reflexivity.
Qed.

Lemma mass_scale_inner {X : Type} (p : Q) (iw : X -> Q) (xs : list X)
  (b : X -> bool) :
  qsum (map (fun x => if b x then p * iw x else 0) xs) == p * mass iw xs b.
Proof.
  unfold mass. rewrite <- qsum_scale. apply qsum_map_ext_in. intros x _.
  destruct (b x); ring.
Qed.

Lemma mass_joint {W X : Type} (prior : W -> Q) (iw : X -> Q) (ws : list W)
  (xs : list X) (Hb : W * X -> bool) :
  mass (joint prior iw) (list_prod ws xs) Hb ==
  qsum (map (fun w => prior w * mass iw xs (fun x => Hb (w, x))) ws).
Proof.
  unfold mass at 1. rewrite qsum_list_prod. apply qsum_map_ext_in.
  intros w _. exact (mass_scale_inner (prior w) iw xs (fun x => Hb (w, x))).
Qed.

(* The arithmetic core of B7, for one configuration. *)
Lemma num_point (theta p c n : Q) :
  0 <= p -> 0 <= n -> n <= c -> theta < n / c ->
  theta * (p * c) <= p * n /\ (0 < p * c -> theta * (p * c) < p * n).
Proof.
  intros Hp Hn Hnc Hlt.
  destruct (Qlt_le_dec 0 c) as [cpos|cle].
  - assert (T : theta * c < n).
    { assert (E : n == n / c * c) by (field; apply ne_of_lt; exact cpos).
      rewrite E. apply Qmult_lt_compat_r; assumption. }
    split.
    + setoid_replace (theta * (p * c)) with (theta * c * p) by ring.
      setoid_replace (p * n) with (n * p) by ring.
      apply Qmult_le_compat_r; [apply Qlt_le_weak; exact T | exact Hp].
    + intros Hpc.
      assert (ppos : 0 < p).
      { destruct (Qlt_le_dec 0 p) as [h|h]; [exact h|]. exfalso.
        assert (p0 : p == 0) by (apply Qle_antisym; assumption).
        rewrite p0 in Hpc. assert (Z : 0 * c == 0) by ring.
        rewrite Z in Hpc. exact (Qlt_irrefl 0 Hpc). }
      setoid_replace (theta * (p * c)) with (theta * c * p) by ring.
      setoid_replace (p * n) with (n * p) by ring.
      apply Qmult_lt_compat_r; assumption.
  - assert (c0 : c == 0)
      by (apply Qle_antisym; [exact cle | eapply Qle_trans; eassumption]).
    assert (n0 : n == 0)
      by (apply Qle_antisym; [eapply Qle_trans; eassumption | exact Hn]).
    rewrite c0, n0. assert (Z : p * 0 == 0) by ring. split.
    + rewrite Z. setoid_replace (theta * 0) with 0 by ring. apply Qle_refl.
    + intros Hpc. exfalso. rewrite Z in Hpc. exact (Qlt_irrefl 0 Hpc).
Qed.

Lemma point (theta : Q) {X : Type} (iw : X -> Q) (xs : list X)
  (cn vp : X -> bool) (p : Q) :
  nonneg iw xs -> 0 <= p ->
  theta * (p * mass iw xs (fun x => gq theta iw xs cn vp && cn x)) <=
  p * mass iw xs (fun x => vp x && (gq theta iw xs cn vp && cn x)) /\
  (0 < p * mass iw xs (fun x => gq theta iw xs cn vp && cn x) ->
   theta * (p * mass iw xs (fun x => gq theta iw xs cn vp && cn x)) <
   p * mass iw xs (fun x => vp x && (gq theta iw xs cn vp && cn x))).
Proof.
  intros Hi Hp. destruct (gq theta iw xs cn vp) eqn:G.
  - assert (E1 : mass iw xs (fun x => true && cn x) == mass iw xs cn)
      by (apply mass_ext; intros; reflexivity).
    assert (E2 : mass iw xs (fun x => vp x && (true && cn x)) ==
                 mass iw xs (fun x => vp x && cn x))
      by (apply mass_ext; intros; reflexivity).
    rewrite E1, E2. apply num_point.
    + exact Hp.
    + apply mass_nonneg. exact Hi.
    + apply mass_le; [exact Hi|]. intros x _ E.
      apply andb_true_iff in E. exact (proj2 E).
    + unfold gq in G. apply negb_true_iff in G.
      apply Qnot_le_lt. intros Hle. apply Qle_bool_iff in Hle.
      unfold prob in G. rewrite Hle in G. discriminate G.
  - assert (E1 : mass iw xs (fun x => false && cn x) == 0)
      by (unfold mass; apply qsum_zero_of; intros; reflexivity).
    assert (E2 : mass iw xs (fun x => vp x && (false && cn x)) == 0)
      by (unfold mass; apply qsum_zero_of; intros x _; destruct (vp x);
          reflexivity).
    rewrite E1, E2. assert (Z : p * 0 == 0) by ring. split.
    + rewrite Z. setoid_replace (theta * 0) with 0 by ring. apply Qle_refl.
    + intros Hpc. exfalso. rewrite Z in Hpc. exact (Qlt_irrefl 0 Hpc).
Qed.

(* ------------------------------------------------------------------ *)
(* The statements                                                      *)
(* ------------------------------------------------------------------ *)

Theorem B1 : B1_entailed_is_certain.
Proof.
  intros W prior ws A H Hn Hpos Hent. unfold prob.
  assert (E : mass prior ws (fun w => A w && H w) == mass prior ws H).
  { apply mass_ext. intros w Hw. destruct (H w) eqn:Hh.
    - rewrite (Hent w Hw Hh). reflexivity.
    - apply andb_false_r. }
  rewrite E. unfold Qdiv. apply Qmult_inv_r. apply ne_of_lt. exact Hpos.
Qed.

Theorem B2 : B2_monotone.
Proof.
  intros W prior ws A B H Hn Hpos Himp. unfold prob, Qdiv.
  apply Qmult_le_compat_r.
  - apply mass_le; [exact Hn|]. intros w Hw E.
    apply andb_true_iff in E. destruct E as [Ea Eh].
    apply andb_true_iff. split; [apply Himp; assumption | exact Eh].
  - apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hpos.
Qed.

Theorem B3 : B3_complement.
Proof.
  intros W prior ws A H Hn Hpos. unfold prob. split.
  - apply Qdiv_nonneg; apply mass_nonneg; exact Hn.
  - apply add_div; [apply ne_of_lt; exact Hpos | apply mass_split].
Qed.

Theorem B4 : B4_chain.
Proof.
  intros W prior ws A H1 H2 Hn Hpos.
  assert (Hpos1 : 0 < mass prior ws H1).
  { eapply Qlt_le_trans; [exact Hpos|]. apply mass_le; [exact Hn|].
    intros w _ E. apply andb_true_iff in E. exact (proj1 E). }
  assert (E1 : mass prior ws (fun w => A w && (H1 w && H2 w)) ==
               mass prior ws (fun w => A w && H2 w && H1 w)).
  { apply mass_ext. intros w _. destruct (A w), (H1 w), (H2 w); reflexivity. }
  assert (E2 : mass prior ws (fun w => H2 w && H1 w) ==
               mass prior ws (fun w => H1 w && H2 w)).
  { apply mass_ext. intros w _. apply andb_comm. }
  unfold prob. cbv beta. rewrite E1, E2.
  field. split; apply ne_of_lt; assumption.
Qed.

Theorem B5 : B5_literal_listener_is_conditioning.
Proof.
  intros W U ws meaning prior u A. unfold prob.
  transitivity
    (qsum (map (fun w => (if A w && meaning u w then prior w else 0) /
                         mass prior ws (meaning u)) ws)).
  - unfold mass at 1. apply qsum_map_ext_in. intros w _.
    destruct (A w); simpl.
    + unfold L0. rewrite normalize_spec. unfold L0_raw. reflexivity.
    + unfold Qdiv. ring.
  - exact (qsum_div W (mass prior ws (meaning u))
             (fun w => if A w && meaning u w then prior w else 0) ws).
Qed.

Theorem B6 : B6_uniform_is_counting.
Proof.
  intros X xs cn vp. unfold prob, mass.
  rewrite (qsum_indicator X (fun x => vp x && cn x) 1 xs).
  rewrite (qsum_indicator X cn 1 xs).
  rewrite !Qmult_1_l. reflexivity.
Qed.

Theorem B7 : B7_quantifier_supports_instance.
Proof.
  intros theta W X ws xs prior iw cn vp Hp Hi H Hpos. unfold prob.
  apply Qlt_shift_div_l; [exact Hpos|].
  assert (ED : mass (joint prior iw) (list_prod ws xs) H ==
               qsum (map (fun w => prior w * mass iw xs
                            (fun x => gq theta iw xs (cn w) (vp w) && cn w x))
                         ws))
    by exact (mass_joint prior iw ws xs H).
  assert (EN : mass (joint prior iw) (list_prod ws xs)
                 (fun p => vp (fst p) (snd p) && H p) ==
               qsum (map (fun w => prior w * mass iw xs
                            (fun x => vp w x &&
                               (gq theta iw xs (cn w) (vp w) && cn w x)))
                         ws))
    by exact (mass_joint prior iw ws xs (fun p => vp (fst p) (snd p) && H p)).
  rewrite ED in Hpos. rewrite ED, EN. rewrite <- qsum_scale.
  destruct (qsum_pos_exists _
              (fun d Hd =>
                 match proj1 (in_map_iff _ _ _) Hd with
                 | ex_intro _ w (conj E Hw) =>
                     eq_ind _ (fun q => 0 <= q)
                       (Qmult_le_0_compat _ _ (Hp w Hw)
                          (mass_nonneg iw xs _ Hi)) _ E
                 end) Hpos) as (d & Hd & dpos).
  apply in_map_iff in Hd. destruct Hd as (w0 & <- & Hw0).
  apply (qsum_le_lt_in W _ _ ws w0).
  - intros w Hw.
    exact (proj1 (point theta iw xs (cn w) (vp w) (prior w) Hi (Hp w Hw))).
  - exact Hw0.
  - exact (proj2 (point theta iw xs (cn w0) (vp w0) (prior w0) Hi (Hp w0 Hw0))
             dpos).
Qed.

Print Assumptions B1.  Print Assumptions B2.  Print Assumptions B3.
Print Assumptions B4.  Print Assumptions B5.  Print Assumptions B6.
Print Assumptions B7.
