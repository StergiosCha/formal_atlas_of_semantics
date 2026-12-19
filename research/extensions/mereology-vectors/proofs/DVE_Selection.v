(* Proposition 4 of "Dependent Events and Located Vectors".
   A is the entire nominal restrictor, B the scope, and G the proposed
   positive witness. Predicates represent extensions on an arbitrary domain. *)
From Coq Require Import Lists.List Vectors.Vector Arith.PeanoNat Lia.
Import ListNotations.

Section Extensions.
Context {D : Type}.
Local Notation pred := (D -> Prop).
Local Notation det := (pred -> pred -> Prop).

Definition included (P R : pred) := forall x, P x -> R x.
Definition same_extension (P R : pred) := forall x, P x <-> R x.
Definition meet (P R : pred) : pred := fun x => P x /\ R x.
Definition agree_on (A B C : pred) := forall x, A x -> (B x <-> C x).

Definition extensional (Q : det) := forall A A' B B',
  same_extension A A' -> same_extension B B' -> (Q A B <-> Q A' B').
Definition conservative (Q : det) := forall A B C,
  agree_on A B C -> (Q A B <-> Q A C).
Definition upward_scope (Q : det) := forall A B C,
  included B C -> Q A B -> Q A C.

Definition positive (Q : det) (A B : pred) :=
  exists G : pred, included G (meet A B) /\ Q A G.

(* An admissible G can be reused in any scope containing its members. *)
Lemma transport_selection Q A B C :
  included (meet A B) (meet A C) -> positive Q A B -> positive Q A C.
Proof.
  intros H [G [HG HQ]]. exists G. split.
  - intros x Hx. apply H, HG, Hx.
  - exact HQ.
Qed.

Theorem positive_selection_iff (Q : det) :
  (forall A B, Q A B <-> positive Q A B) <->
  conservative Q /\ upward_scope Q.
Proof.
  split.
  - intro correct. split.
    + intros A B C agree. rewrite (correct A B), (correct A C).
      split; apply transport_selection; unfold included, meet, agree_on in *;
        firstorder.
    + intros A B C grows yes. apply (proj2 (correct A C)).
      apply (transport_selection Q A B C).
      * intros x [noun scope]. split; [exact noun | exact (grows x scope)].
      * apply (proj1 (correct A B)), yes.
  - intros [cons up] A B. split.
    + intro yes. exists (meet A B). split.
      * intros x Hx. exact Hx.
      * assert (agree : agree_on A B (meet A B)).
        { unfold agree_on, meet. firstorder. }
        apply (proj1 (cons A B (meet A B) agree)), yes.
    + intros [G [inside yes]]. apply (up A G B); [|exact yes].
      intros x Hx. exact (proj2 (inside x Hx)).
Qed.

Definition clipping_correct (Q : det) :=
  forall A B, Q A B <-> Q A (meet A B).

Theorem clipping_iff_conservative (Q : det) :
  extensional Q -> (clipping_correct Q <-> conservative Q).
Proof.
  intros ext. split.
  - intros clips A B C agree. rewrite (clips A B), (clips A C).
    apply ext; unfold same_extension, meet, agree_on in *; firstorder.
  - intros cons A B. apply cons. unfold agree_on, meet. firstorder.
Qed.

Theorem three_amounts_of_scope_information (Q : det) (ext : extensional Q) :
  (forall A A' B B', same_extension A A' -> same_extension B B' ->
     (Q A B <-> Q A' B')) /\
  (clipping_correct Q <-> conservative Q) /\
  ((forall A B, Q A B <-> positive Q A B) <->
     conservative Q /\ upward_scope Q).
Proof.
  split; [exact ext |]. split.
  - apply clipping_iff_conservative, ext.
  - apply positive_selection_iff.
Qed.

(* An actual vector carries its length in its type. Duplicate individuals
   cannot pad a witness. Decidability is required only in the finite result. *)
Definition support {n} (v : Vector.t D n) : pred :=
  fun x => List.In x (Vector.to_list v).
Definition vector_positive (Q : det) (A B : pred) :=
  exists n (v : Vector.t D n), List.NoDup (Vector.to_list v) /\
    included (support v) (meet A B) /\ Q A (support v).
Definition decidable_extension (P : pred) :=
  exists test : D -> bool, forall x, test x = true <-> P x.

Lemma transport_vector Q A B C :
  included (meet A B) (meet A C) -> vector_positive Q A B -> vector_positive Q A C.
Proof.
  intros H [n [v [distinct [inside yes]]]].
  exists n, v. split; [exact distinct |]. split; [|exact yes].
  intros x Hx. apply H, inside, Hx.
Qed.

Section FiniteRoster.
Variable roster : list D.
Hypothesis distinct_roster : List.NoDup roster.
Hypothesis complete_roster : forall x, List.In x roster.
Variable decide_equal : forall x y : D, {x = y} + {x <> y}.

Lemma decidable_support {n} (v : Vector.t D n) : decidable_extension (support v).
Proof.
  exists (fun x => if in_dec decide_equal x (Vector.to_list v) then true else false).
  intro x. unfold support. destruct (in_dec decide_equal x (Vector.to_list v));
    intuition discriminate.
Qed.

Lemma list_intersection (A B : pred) :
  decidable_extension A -> decidable_extension B ->
  exists n (v : Vector.t D n), List.NoDup (Vector.to_list v) /\
    same_extension (support v) (meet A B).
Proof.
  intros [a Ha] [b Hb].
  set (test := fun x => andb (a x) (b x)).
  set (members := List.filter test roster).
  exists (List.length members), (Vector.of_list members).
  unfold support. rewrite Vector.to_list_of_list_opp. split.
  - apply List.NoDup_filter, distinct_roster.
  - intro x. unfold members, test, meet.
    rewrite List.filter_In, Bool.andb_true_iff, Ha, Hb.
    specialize (complete_roster x). tauto.
Qed.

Definition conservative_on_decidable (Q : det) :=
  forall A B C, decidable_extension A -> decidable_extension B ->
    decidable_extension C -> agree_on A B C -> (Q A B <-> Q A C).
Definition upward_on_decidable (Q : det) :=
  forall A B C, decidable_extension A -> decidable_extension B ->
    decidable_extension C -> included B C -> Q A B -> Q A C.

Theorem finite_vector_selection_iff (Q : det) :
  (forall A B, decidable_extension A -> decidable_extension B ->
     (Q A B <-> vector_positive Q A B)) <->
  conservative_on_decidable Q /\ upward_on_decidable Q.
Proof.
  split.
  - intro correct. split.
    + intros A B C dA dB dC agree. rewrite (correct A B dA dB), (correct A C dA dC).
      split; apply transport_vector; unfold included, meet, agree_on in *; firstorder.
    + intros A B C dA dB dC grows yes. apply (proj2 (correct A C dA dC)).
      apply (transport_vector Q A B C).
      * intros x [noun scope]. split; [exact noun | exact (grows x scope)].
      * apply (proj1 (correct A B dA dB)), yes.
  - intros [cons up] A B dA dB. split.
    + intro yes. destruct (list_intersection A B dA dB) as [n [v [distinct cover]]].
      exists n, v. split; [exact distinct |]. split.
      * intros x Hx. apply (proj1 (cover x)), Hx.
      * assert (agree : agree_on A B (support v)).
        { intros x noun. rewrite (cover x). unfold meet. tauto. }
        apply (proj1 (cons A B (support v) dA dB (decidable_support v) agree)), yes.
    + intros [n [v [_ [inside yes]]]].
      apply (up A (support v) B dA (decidable_support v) dB); [|exact yes].
      intros x Hx. exact (proj2 (inside x Hx)).
Qed.
End FiniteRoster.
End Extensions.

(* Cardinal meanings, given independently of positive selection. A listing
   is exhaustive and counts each individual once. In a majority assertion
   the denominator is the entire noun, irrespective of the proposed group. *)
Section CardinalMeanings.
Context {D : Type}.
Local Notation pred := (D -> Prop).

Definition enumerates (P : pred) (xs : list D) :=
  List.NoDup xs /\ forall x, List.In x xs <-> P x.

Definition cardinal_reading (rule : nat -> nat -> Prop) (A B : pred) :=
  exists noun hits, enumerates A noun /\ enumerates (meet A B) hits /\
    rule (List.length noun) (List.length hits).

Lemma cardinal_bound (P R : pred) xs ys :
  enumerates P xs -> enumerates R ys -> included P R ->
  List.length xs <= List.length ys.
Proof.
  intros [distinct covers] [_ covers'] incl.
  apply List.NoDup_incl_length; [exact distinct |].
  intros x Hx. apply (proj2 (covers' x)), incl, (proj1 (covers x)), Hx.
Qed.

Lemma cardinal_unique (P : pred) xs ys :
  enumerates P xs -> enumerates P ys -> List.length xs = List.length ys.
Proof.
  intros Hx Hy. apply Nat.le_antisymm; eapply cardinal_bound;
    eauto; intros x H; exact H.
Qed.

Lemma cardinal_reading_value rule (A B : pred) noun hits :
  enumerates A noun -> enumerates (meet A B) hits ->
  (cardinal_reading rule A B <-> rule (List.length noun) (List.length hits)).
Proof.
  intros Hnoun Hhits. split.
  - intros [ns [hs [Hn [Hh yes]]]].
    rewrite <- (cardinal_unique A ns noun Hn Hnoun),
            <- (cardinal_unique (meet A B) hs hits Hh Hhits). exact yes.
  - intro yes. exists noun, hits. split; [exact Hnoun |]. split; assumption.
Qed.

Lemma cardinal_conservative rule : conservative (@cardinal_reading rule).
Proof.
  intros A B C agree.
  assert (transfer : forall X Y : pred, agree_on A X Y ->
    cardinal_reading rule A X -> cardinal_reading rule A Y).
  { intros X Y eq [noun [hits [Hnoun [[distinct covered] yes]]]].
    exists noun, hits. split; [exact Hnoun |]. split; [|exact yes].
    split; [exact distinct |]. intro x. rewrite (covered x).
    unfold meet. specialize (eq x). tauto. }
  split; apply transfer; unfold agree_on in *; firstorder.
Qed.

Theorem increasing_cardinal_rule_vectors
  (roster : list D) (distinct : List.NoDup roster)
  (complete : forall x, List.In x roster)
  (decide_equal : forall x y : D, {x = y} + {x <> y})
  (rule : nat -> nat -> Prop)
  (increases : forall n k j, k <= j -> rule n k -> rule n j) :
  forall A B, decidable_extension A -> decidable_extension B ->
    (cardinal_reading rule A B <-> vector_positive (cardinal_reading rule) A B).
Proof.
  apply (proj2 (finite_vector_selection_iff roster distinct complete
                  decide_equal (cardinal_reading rule))). split.
  - intros A B C _ _ _ agree. apply cardinal_conservative, agree.
  - intros A B C dA _ dC incl [noun [hits [Hn [Hh yes]]]].
    destruct (list_intersection roster distinct complete A C dA dC)
      as [n [v [nd cover]]].
    assert (larger : enumerates (meet A C) (Vector.to_list v)).
    { split; [exact nd |exact cover]. }
    exists noun, (Vector.to_list v). split; [exact Hn |]. split; [exact larger |].
    apply (increases _ (List.length hits)); [|exact yes].
    apply (cardinal_bound (meet A B) (meet A C)); [exact Hh |exact larger |].
    intros x [noun_x scope_x]. split; [exact noun_x | apply incl, scope_x].
Qed.

Definition at_least (k : nat) (_ hits : nat) := k <= hits.
Definition strict_majority (noun hits : nat) := noun < 2 * hits.
Definition exactly (k : nat) (_ hits : nat) := hits = k.

Corollary at_least_three_and_most
  (roster : list D) (distinct : List.NoDup roster)
  (complete : forall x, List.In x roster)
  (decide_equal : forall x y : D, {x = y} + {x <> y}) :
  forall A B, decidable_extension A -> decidable_extension B ->
    (cardinal_reading (at_least 3) A B <->
       vector_positive (cardinal_reading (at_least 3)) A B) /\
    (cardinal_reading strict_majority A B <->
       vector_positive (cardinal_reading strict_majority) A B).
Proof.
  intros A B dA dB. split;
    apply (increasing_cardinal_rule_vectors roster distinct complete decide_equal);
    try assumption; unfold at_least, strict_majority; intros; lia.
Qed.
End CardinalMeanings.

Module FourStudents.
(* All four crossed. Compare the whole class with an explicit vector of
   three crossers and with the empty vector. *)
Definition class := [0;1;2;3].
Definition student (x : nat) := List.In x class.
Definition crossed (_ : nat) := True.

Lemma class_distinct : List.NoDup class.
Proof. unfold class. repeat constructor; cbn; intuition congruence. Qed.
Lemma students_listed : enumerates student class.
Proof. split; [apply class_distinct | intro x; reflexivity]. Qed.
Lemma crossers_listed : enumerates (meet student crossed) class.
Proof. split; [apply class_distinct |]. unfold meet, student, crossed. tauto. Qed.

Lemma qualifying_sublist (group : list nat) (distinct : List.NoDup group)
  (inside : List.incl group class) :
  enumerates (meet student (fun x => List.In x group)) group.
Proof.
  split; [exact distinct |]. unfold meet, student.
  intro x. specialize (inside x). tauto.
Qed.

Lemma sublist_certificate (group : list nat) (distinct : List.NoDup group)
  (inside : List.incl group class) (rule : nat -> nat -> Prop) :
  rule 4 (List.length group) -> vector_positive (cardinal_reading rule) student crossed.
Proof.
  intro yes. exists (List.length group), (Vector.of_list group).
  unfold support. rewrite Vector.to_list_of_list_opp. split; [exact distinct |]. split.
  - intros x Hx. split; [apply inside, Hx |exact I].
  - apply (proj2 (cardinal_reading_value rule _ _ class group students_listed
                   (qualifying_sublist group distinct inside))), yes.
Qed.

Example exactly_three_false_positive :
  vector_positive (cardinal_reading (exactly 3)) student crossed /\
  ~ cardinal_reading (exactly 3) student crossed.
Proof.
  split.
  - apply (sublist_certificate [0;1;2]).
    + repeat constructor; cbn; intuition congruence.
    + unfold List.incl, class. cbn. tauto.
    + reflexivity.
  - rewrite (cardinal_reading_value _ _ _ _ _ students_listed crossers_listed).
    discriminate.
Qed.

Example no_students_false_positive :
  vector_positive (cardinal_reading (exactly 0)) student crossed /\
  ~ cardinal_reading (exactly 0) student crossed.
Proof.
  split.
  - apply (sublist_certificate []).
    + constructor.
    + intros x H. contradiction.
    + reflexivity.
  - rewrite (cardinal_reading_value _ _ _ _ _ students_listed crossers_listed).
    discriminate.
Qed.
End FourStudents.

Print Assumptions three_amounts_of_scope_information.
Print Assumptions positive_selection_iff.
Print Assumptions finite_vector_selection_iff.
Print Assumptions at_least_three_and_most.
Print Assumptions FourStudents.exactly_three_false_positive.
Print Assumptions FourStudents.no_students_false_positive.

