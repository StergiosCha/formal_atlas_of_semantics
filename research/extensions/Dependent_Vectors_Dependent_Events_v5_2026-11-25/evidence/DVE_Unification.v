Require Import ZArith Lia.

(* ========================================================================== *)
(*  DVE_Unification.v — the five results added in version 5 of the working    *)
(*  paper "Dependent Events and Located Vectors".                             *)
(*  SCRATCH (standard library only).  Not reviewed, not integrated.           *)
(* ========================================================================== *)
(*
   SOURCES
     [ZW]  Zwarts, J. and Y. Winter (2000). Vector space semantics: a
           model-theoretic analysis of locative prepositions.  Journal of
           Logic, Language and Information 9, 169-211.  Definitions 1-5 and
           10, pp. 174-191, read in the published text.
     [P]   The working paper, version 5 (25 November 2026), Lemma 1 and
           Propositions 6, 7, 8 and 10.

   WHAT IS PROVED
       fibre_constancy                 [P] Lemma 1
       closest_length_unique           [P] Proposition 6, first sentence
       measure_on_endpoints            [P] Proposition 6, the equivalence
       no_participantwise_test         [P] Proposition 7
       cons_P_iff_lift                 [P] Proposition 8
       event_layer_conservative        [P] the remark after Proposition 8
       monotone_through_event          [P] Proposition 10, first part
       clause_i, upward_with_measure   [P] Proposition 10 (i)
       Line.measure_phrase_destroys_point_monotonicity
                                       [P] the estate and the house
       Line.upward_measure_keeps_point_monotonicity
                                       [P] the same regions, "more than ten"
     Instances: Line.ten_outside_house, Line.centre_two_closest,
     Plane.two_people, Space.three_people.

   ENCODING CHOICES (ours)
     - Sets are predicates.  A region is a predicate on points, a set of
       located vectors a predicate on vectors.
     - Proposition 6 is stated for any type of vectors with an end-point
       map, a length in an antisymmetric order, and a predicate picking the
       boundary vectors of the region.  [ZW Def 4] is the case of a
       Euclidean space.  No real numbers are used.
     - A measure set is a set of vectors closed under equality of length
       [ZW Def 2].
     - Proposition 7 is stated for any type with an addition and a
       subtraction satisfying the two translation laws used in the proof,
       and any set M of displacements that never contains both u and u + u.
       "Exactly ten metres" in a Euclidean space is an instance.  The
       instances below use integer coordinates and squared length: 100 in
       the plane for two people, 50 in space for three, since the plane has
       no equilateral triangle with integer corners.
     - Proposition 10 (ii) is the definition of point monotonicity
       [ZW Def 5] and has no separate theorem.
     - In the line model a region is a closed interval of integers and its
       boundary is taken to be its two end-points.
*)

(* -------------------------------------------------------------------------- *)
(*  Lemma 1: fibre constancy                                                  *)
(* -------------------------------------------------------------------------- *)
Section Fibre.
Variables T J O : Type.
Variable rho : T -> J.
Variable q : T -> O.

Definition constant_on_fibres : Prop :=
  forall t t', rho t = rho t' -> q t = q t'.

Definition search_is_test : Prop :=
  forall (K : O -> Prop) (t : T),
    (exists t', rho t' = rho t /\ K (q t')) <-> K (q t).

Theorem fibre_constancy : constant_on_fibres <-> search_is_test.
Proof.
  split.
  - intros Hc K t. split.
    + intros [t' [Hr Hk]]. rewrite <- (Hc t' t Hr). exact Hk.
    + intro Hk. exists t. split; [reflexivity | exact Hk].
  - intros Hs t t' Hr.
    destruct (Hs (fun o => o = q t') t) as [H _].
    apply H. exists t'. split; [symmetry; exact Hr | reflexivity].
Qed.
End Fibre.

(* -------------------------------------------------------------------------- *)
(*  Proposition 6: length is constant over an end-point                       *)
(* -------------------------------------------------------------------------- *)
Section Closest.
Variables Pt Vc L : Type.
Variable endp : Vc -> Pt.
Variable len : Vc -> L.
Variable le : L -> L -> Prop.
Variable bvec : Vc -> Prop.
Hypothesis le_antisym : forall a b, le a b -> le b a -> a = b.

(* [ZW Def 4]: a boundary vector no longer than any boundary vector with the
   same end-point. *)
Definition closest (v : Vc) : Prop :=
  bvec v /\ forall w, bvec w -> endp w = endp v -> le (len v) (len w).

Theorem closest_length_unique :
  forall v w, closest v -> closest w -> endp v = endp w -> len v = len w.
Proof.
  intros v w [Bv Hv] [Bw Hw] He. apply le_antisym.
  - apply Hv; [exact Bw | symmetry; exact He].
  - apply Hw; [exact Bv | exact He].
Qed.

(* [ZW Def 2] *)
Definition measure_set (M : Vc -> Prop) : Prop :=
  forall v w, len v = len w -> M v -> M w.

Theorem measure_on_endpoints :
  forall (M W : Vc -> Prop) (p : Pt),
    measure_set M ->
    (forall v, W v -> closest v) ->
    (exists v, W v /\ endp v = p) ->
    ((exists v, W v /\ endp v = p /\ M v) <->
     (forall v, W v -> endp v = p -> M v)).
Proof.
  intros M W p HM HW [v0 [W0 E0]]. split.
  - intros [v [Wv [Ev Mv]]] w Ww Ew. apply (HM v w); [| exact Mv].
    apply closest_length_unique.
    + apply HW; exact Wv.
    + apply HW; exact Ww.
    + rewrite Ev, Ew. reflexivity.
  - intro H. exists v0. split; [exact W0 | split; [exact E0 | apply H; assumption]].
Qed.
End Closest.

(* -------------------------------------------------------------------------- *)
(*  Proposition 8: one conservativity condition                               *)
(* -------------------------------------------------------------------------- *)
Section Conservativity.
Variables Pt Vc : Type.
Variable start : Vc -> Pt.

Definition prep : Type := (Pt -> Prop) -> Vc -> Prop.

(* [ZW Def 10] *)
Definition cons_P (P : prep) : Prop := forall A v, P A v -> A (start v).

Definition lift (P : prep) (A : Pt -> Prop) (W : Vc -> Prop) : Prop :=
  exists v, W v /\ P A v.

Definition restrict (A : Pt -> Prop) (W : Vc -> Prop) : Vc -> Prop :=
  fun v => W v /\ A (start v).

Definition cons_along (Op : (Pt -> Prop) -> (Vc -> Prop) -> Prop) : Prop :=
  forall A W, Op A W <-> Op A (restrict A W).

Theorem cons_P_iff_lift : forall P : prep, cons_P P <-> cons_along (lift P).
Proof.
  intro P. split.
  - intros Hc A W. split.
    + intros [v [Hw Hp]]. exists v.
      split; [split; [exact Hw | exact (Hc A v Hp)] | exact Hp].
    + intros [v [[Hw _] Hp]]. exists v. split; assumption.
  - intros Hl A v Hp.
    assert (Hv : lift P A (fun w => w = v)).
    { exists v. split; [reflexivity | exact Hp]. }
    apply (proj1 (Hl A (fun w => w = v))) in Hv.
    destruct Hv as [w [[Hw Ha] _]]. rewrite <- Hw. exact Ha.
Qed.
End Conservativity.

Definition det (D : Type) : Type := (D -> Prop) -> (D -> Prop) -> Prop.

Definition cons_D {D : Type} (Q : det D) : Prop :=
  forall A B, Q A B <-> Q A (fun x => B x /\ A x).

(* Determiner conservativity is the case of the identity map. *)
Lemma cons_D_is_cons_along_id :
  forall (D : Type) (Q : det D), cons_D Q <-> cons_along D D (fun x => x) Q.
Proof. intros D Q. split; intro H; exact H. Qed.

Section EventLayer.
Variable X : Type.
Variable E : X -> Type.

Definition pairs : Type := {x : X & E x}.

Definition hit (R : pairs -> Prop) : X -> Prop :=
  fun x => exists e : E x, R (existT _ x e).

Definition ext_scope (Q : det X) : Prop :=
  forall A B B', (forall x, B x <-> B' x) -> (Q A B <-> Q A B').

Definition lift_det (Q : det X) : (X -> Prop) -> (pairs -> Prop) -> Prop :=
  fun A R => Q A (hit R).

Theorem event_layer_conservative :
  forall Q : det X, ext_scope Q -> cons_D Q ->
    cons_along X pairs (@projT1 X E) (lift_det Q).
Proof.
  intros Q Hext Hc A R. unfold lift_det.
  assert (Heq : forall x, (hit R x /\ A x) <->
                          hit (restrict X pairs (@projT1 X E) A R) x).
  { intro x. unfold hit, restrict. split.
    - intros [[e Hr] Ha]. exists e. split; [exact Hr | exact Ha].
    - intros [e [Hr Ha]]. split; [exists e; exact Hr | exact Ha]. }
  split; intro H.
  - apply (proj1 (Hext A _ _ Heq)). apply (proj1 (Hc A (hit R))). exact H.
  - apply (proj2 (Hc A (hit R))). apply (proj2 (Hext A _ _ Heq)). exact H.
Qed.
End EventLayer.

(* -------------------------------------------------------------------------- *)
(*  Proposition 10: monotonicity through the event                            *)
(* -------------------------------------------------------------------------- *)
Section Polarity.
Variables X Pt : Type.
Variable E : X -> Type.
Variable T : forall x, E x -> Prop.
Variable loc : forall x, E x -> Pt -> Prop.

Definition scope (R : Pt -> Prop) (x : X) : Prop :=
  exists e : E x, T x e /\ forall p, loc x e p -> R p.

Lemma scope_mono :
  forall R R' : Pt -> Prop, (forall p, R p -> R' p) ->
    forall x, scope R x -> scope R' x.
Proof.
  intros R R' HR x [e [Ht Hl]]. exists e. split; [exact Ht |].
  intros p Hp. apply HR. apply Hl. exact Hp.
Qed.

Definition up_scope (Q : det X) : Prop :=
  forall A B B', (forall x, B x -> B' x) -> Q A B -> Q A B'.

Definition down_scope (Q : det X) : Prop :=
  forall A B B', (forall x, B x -> B' x) -> Q A B' -> Q A B.

Theorem monotone_through_event :
  forall (Q : det X) (A : X -> Prop) (R R' : Pt -> Prop),
    (forall p, R p -> R' p) ->
    (up_scope Q -> Q A (scope R) -> Q A (scope R')) /\
    (down_scope Q -> Q A (scope R') -> Q A (scope R)).
Proof.
  intros Q A R R' HR. split; intros HQ H.
  - exact (HQ A _ _ (scope_mono R R' HR) H).
  - exact (HQ A _ _ (scope_mono R R' HR) H).
Qed.

Variable Vc : Type.
Variable endp : Vc -> Pt.

Definition ends (W : Vc -> Prop) (p : Pt) : Prop := exists v, W v /\ endp v = p.

Lemma clause_i :
  forall M M' PG : Vc -> Prop, (forall v, M v -> M' v) ->
    forall p, ends (fun v => M v /\ PG v) p -> ends (fun v => M' v /\ PG v) p.
Proof.
  intros M M' PG HM p [v [[Hm Hp] He]]. exists v.
  split; [split; [apply HM; exact Hm | exact Hp] | exact He].
Qed.

Corollary upward_with_measure :
  forall (Q : det X) (A : X -> Prop) (M M' PG : Vc -> Prop),
    up_scope Q -> (forall v, M v -> M' v) ->
    Q A (scope (ends (fun v => M v /\ PG v))) ->
    Q A (scope (ends (fun v => M' v /\ PG v))).
Proof.
  intros Q A M M' PG HQ HM.
  apply (proj1 (monotone_through_event Q A _ _ (clause_i M M' PG HM)) HQ).
Qed.
End Polarity.

(* -------------------------------------------------------------------------- *)
(*  Proposition 7: no participant-wise test for "apart"                        *)
(* -------------------------------------------------------------------------- *)
Section Apart.
Variable V : Type.
Variables add sub : V -> V -> V.
Variable M : V -> Prop.
Hypothesis sub_translate : forall p q t, sub (add q t) (add p t) = sub q p.
Hypothesis sub_shift : forall p q, sub (add q (sub q p)) p = add (sub q p) (sub q p).
Hypothesis M_not_double : forall u, M u -> ~ M (add u u).

Definition Apart (n : nat) (p : nat -> V) : Prop :=
  forall i j, i < n -> j < n -> i <> j -> M (sub (p j) (p i)).

Theorem no_participantwise_test :
  forall (n : nat) (p : nat -> V), 2 <= n -> Apart n p ->
    ~ exists U : nat -> V -> Prop,
        forall p', Apart n p' <-> (forall i, i < n -> U i (p' i)).
Proof.
  intros n p Hn Hp [U HU].
  set (t := sub (p 1) (p 0)).
  set (p' := fun i => add (p i) t).
  assert (Hp' : Apart n p').
  { intros i j Hi Hj Hij. unfold p'. rewrite sub_translate. apply Hp; assumption. }
  pose proof (proj1 (HU p) Hp) as Up.
  pose proof (proj1 (HU p') Hp') as Up'.
  set (m := fun i => match i with O => p 0 | S _ => p' i end).
  assert (Hm : Apart n m).
  { apply (proj2 (HU m)). intros i Hi. unfold m.
    destruct i; [apply Up | apply Up']; exact Hi. }
  assert (H01 : M (sub (m 1) (m 0))) by (apply Hm; lia).
  unfold m, p', t in H01. rewrite sub_shift in H01.
  apply (M_not_double (sub (p 1) (p 0))); [apply Hp; lia | exact H01].
Qed.
End Apart.

(* -------------------------------------------------------------------------- *)
(*  The line model: closest vectors to a closed interval of integers          *)
(* -------------------------------------------------------------------------- *)
Module Line.
Local Open Scope Z_scope.

Definition vec : Type := (Z * Z)%type.          (* start-point, displacement *)
Definition startp (v : vec) : Z := fst v.
Definition endp (v : vec) : Z := fst v + snd v.
Definition len (v : vec) : Z := Z.abs (snd v).
Definition bvec (lo hi : Z) (v : vec) : Prop := startp v = lo \/ startp v = hi.

Definition cl (lo hi : Z) : vec -> Prop :=
  closest Z vec Z endp len Z.le (bvec lo hi).
Definition ext (lo hi : Z) (v : vec) : Prop := cl lo hi v /\ ~ (lo <= endp v <= hi).
Definition outside_e (lo hi p : Z) : Prop := exists v, ext lo hi v /\ endp v = p.
Definition measured_outside_e (M : vec -> Prop) (lo hi p : Z) : Prop :=
  exists v, ext lo hi v /\ M v /\ endp v = p.
Definition ten (v : vec) : Prop := len v = 10.
Definition more_than_ten (v : vec) : Prop := len v > 10.

Lemma ten_is_measure_set : measure_set vec Z len ten.
Proof. intros v w H Hv. unfold ten in *. rewrite <- H. exact Hv. Qed.

Ltac line := unfold ext, cl, closest, bvec, ten, more_than_ten, startp, endp, len in *; cbn [fst snd] in *.

(* [P] the house occupying [0, 20]: the end-points ten metres outside. *)
Example ten_outside_house :
  forall p, measured_outside_e ten 0 20 p <-> p = -10 \/ p = 30.
Proof.
  intro p. split.
  - intros [[s u] [[[Bv _] Hout] [Mv Ev]]]. line. lia.
  - intros [Hp | Hp]; subst p.
    + exists (0, -10). line. repeat split; try lia;
      intros [s u] Hb He; cbn [fst snd] in *; lia.
    + exists (20, 10). line. repeat split; try lia;
      intros [s u] Hb He; cbn [fst snd] in *; lia.
Qed.

(* The centre of [0, 20] has two closest vectors, of one length. *)
Example centre_two_closest :
  cl 0 20 (0, 10) /\ cl 0 20 (20, -10) /\
  endp (0, 10) = endp (20, -10) /\ (0, 10) <> (20, -10) /\
  len (0, 10) = len (20, -10).
Proof.
  line. repeat split; try lia; try discriminate;
    intros [s u] Hb He; cbn [fst snd] in *; lia.
Qed.

(* "outside" is downward point-monotone on these two regions: the house
   [40, 60] lies on the estate [0, 100]. *)
Lemma outside_estate_outside_house :
  forall p, outside_e 0 100 p -> outside_e 40 60 p.
Proof.
  intros p [[s u] [[_ Hout] Ev]]. line. subst p.
  destruct (Z_lt_le_dec (s + u) 40) as [Hlt | Hge].
  - exists (40, s + u - 40). line. repeat split; try lia;
    intros [s' u'] Hb He; cbn [fst snd] in *; lia.
  - exists (60, s + u - 60). line. repeat split; try lia;
    intros [s' u'] Hb He; cbn [fst snd] in *; lia.
Qed.

(* With an upward monotone measure phrase the modified "outside" stays
   downward point-monotone, as the classification of distance predicates in
   Mador-Haim and Winter (2015, (34)) predicts. *)
Lemma upward_measure_keeps_point_monotonicity :
  forall p, measured_outside_e more_than_ten 0 100 p ->
            measured_outside_e more_than_ten 40 60 p.
Proof.
  intros p [[s u] [[[Bv _] Hout] [Mv Ev]]]. line. subst p.
  destruct (Z_lt_le_dec (s + u) 40) as [Hlt | Hge].
  - exists (40, s + u - 40). line. repeat split; try lia;
    intros [s' u'] Hb He; cbn [fst snd] in *; lia.
  - exists (60, s + u - 60). line. repeat split; try lia;
    intros [s' u'] Hb He; cbn [fst snd] in *; lia.
Qed.

Theorem measure_phrase_destroys_point_monotonicity :
  (forall p, outside_e 0 100 p -> outside_e 40 60 p) /\
  measured_outside_e ten 0 100 110 /\
  ~ measured_outside_e ten 40 60 110 /\
  (exists v, ext 40 60 v /\ endp v = 110 /\ len v = 50).
Proof.
  split; [exact outside_estate_outside_house |]. split; [| split].
  - exists (100, 10). line. repeat split; try lia;
    intros [s u] Hb He; cbn [fst snd] in *; lia.
  - intros [[s u] [[[Bv _] _] [Mv Ev]]]. line. lia.
  - exists (60, 50). line. repeat split; try lia;
    intros [s u] Hb He; cbn [fst snd] in *; lia.
Qed.
End Line.

(* -------------------------------------------------------------------------- *)
(*  Instances of Proposition 7                                                *)
(* -------------------------------------------------------------------------- *)
Module Plane.
Local Open Scope Z_scope.

Definition V : Type := (Z * Z)%type.
Definition add (a b : V) : V := (fst a + fst b, snd a + snd b).
Definition sub (a b : V) : V := (fst a - fst b, snd a - snd b).
Definition ten (u : V) : Prop := fst u * fst u + snd u * snd u = 100.

Lemma sub_translate : forall p q t, sub (add q t) (add p t) = sub q p.
Proof. intros [a b] [c d] [e f]. unfold sub, add. cbn [fst snd]. f_equal; lia. Qed.

Lemma sub_shift : forall p q, sub (add q (sub q p)) p = add (sub q p) (sub q p).
Proof. intros [a b] [c d]. unfold sub, add. cbn [fst snd]. f_equal; lia. Qed.

Lemma ten_not_double : forall u, ten u -> ~ ten (add u u).
Proof. intros [a b]. unfold ten, add. cbn [fst snd]. nia. Qed.

Definition pair_of_people (i : nat) : V :=
  match i with O => (0, 0) | S _ => (10, 0) end.

(* Two people ten metres apart: no test on each position separately. *)
Example two_people :
  Apart V sub ten 2 pair_of_people /\
  ~ exists U : nat -> V -> Prop,
      forall p', Apart V sub ten 2 p' <-> (forall i, (i < 2)%nat -> U i (p' i)).
Proof.
  assert (H : Apart V sub ten 2 pair_of_people).
  { intros i j Hi Hj Hij.
    destruct i as [|[|i]]; destruct j as [|[|j]]; try lia; reflexivity. }
  split; [exact H |].
  apply (no_participantwise_test V add sub ten sub_translate sub_shift ten_not_double 2%nat pair_of_people);
    [lia | exact H].
Qed.
End Plane.

Module Space.
Local Open Scope Z_scope.

Definition V : Type := (Z * Z * Z)%type.
Definition x (a : V) : Z := fst (fst a).
Definition y (a : V) : Z := snd (fst a).
Definition z (a : V) : Z := snd a.
Definition add (a b : V) : V := (x a + x b, y a + y b, z a + z b).
Definition sub (a b : V) : V := (x a - x b, y a - y b, z a - z b).
Definition side (u : V) : Prop := x u * x u + y u * y u + z u * z u = 50.

Lemma sub_translate : forall p q t, sub (add q t) (add p t) = sub q p.
Proof.
  intros [[a b] c] [[d e] f] [[g h] i]. unfold sub, add, x, y, z. cbn [fst snd].
  f_equal; [f_equal |]; lia.
Qed.

Lemma sub_shift : forall p q, sub (add q (sub q p)) p = add (sub q p) (sub q p).
Proof.
  intros [[a b] c] [[d e] f]. unfold sub, add, x, y, z. cbn [fst snd].
  f_equal; [f_equal |]; lia.
Qed.

Lemma side_not_double : forall u, side u -> ~ side (add u u).
Proof. intros [[a b] c]. unfold side, add, x, y, z. cbn [fst snd]. nia. Qed.

Definition corners (i : nat) : V :=
  match i with
  | O => (5, 5, 0)
  | S O => (5, 0, 5)
  | S (S _) => (0, 5, 5)
  end.

(* Three people pairwise the same distance apart. *)
Example three_people :
  Apart V sub side 3 corners /\
  ~ exists U : nat -> V -> Prop,
      forall p', Apart V sub side 3 p' <-> (forall i, (i < 3)%nat -> U i (p' i)).
Proof.
  assert (H : Apart V sub side 3 corners).
  { intros i j Hi Hj Hij.
    destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; try lia; reflexivity. }
  split; [exact H |].
  apply (no_participantwise_test V add sub side sub_translate sub_shift side_not_double 3%nat corners);
    [lia | exact H].
Qed.
End Space.

Print Assumptions fibre_constancy.
Print Assumptions closest_length_unique.
Print Assumptions measure_on_endpoints.
Print Assumptions cons_P_iff_lift.
Print Assumptions cons_D_is_cons_along_id.
Print Assumptions event_layer_conservative.
Print Assumptions monotone_through_event.
Print Assumptions upward_with_measure.
Print Assumptions no_participantwise_test.
Print Assumptions Line.ten_outside_house.
Print Assumptions Line.centre_two_closest.
Print Assumptions Line.measure_phrase_destroys_point_monotonicity.
Print Assumptions Line.upward_measure_keeps_point_monotonicity.
Print Assumptions Plane.two_people.
Print Assumptions Space.three_people.
