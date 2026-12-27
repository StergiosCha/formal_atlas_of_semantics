(* TrainSpec proofs. The checker decides the supplied tree and endpoints. *)
Require Import List Arith Lia TrainSpec.
Require mtt_ranta.Ranta.
Import ListNotations.
Set Implicit Arguments.
Section Routes.
Context {City Leg : Type}.
Variables origin dest : Leg -> City.
Variables depart arrive : Leg -> nat.
Local Notation OK := (valid origin dest depart arrive).
Local Notation Next := (transfer origin dest depart arrive).
Local Notation Chain := (follows origin dest depart arrive).
Local Notation Has := (Train origin dest depart arrive).
Local Notation Test := (flat origin dest depart arrive).

Lemma end_join (xs ys : list Leg) (a b : Leg) :
  ending a (xs ++ b :: ys) = ending b ys.
Proof. revert a. induction xs; simpl; auto. Qed.

Lemma follows_join (xs ys : list Leg) (a b : Leg) :
  Chain a (xs ++ b :: ys) <->
    Chain a xs /\ Next (ending a xs) b /\ Chain b ys.
Proof.
  revert a. induction xs as [|x xs IH]; intro a; simpl.
  - tauto.
  - rewrite (IH x). tauto.
Qed.

Theorem adjacency : adjacency_statement origin dest depart arrive.
Proof.
  intro t. induction t as [a|l [El Vl] r [Er Vr]].
  - simpl. split; [reflexivity|tauto].
  - simpl. split.
    + rewrite end_join. exact Er.
    + rewrite follows_join, El, Vl, Vr. tauto.
Qed.

Lemma typed_valid : forall A C t, Has A C t ->
  A = origin (first t) /\ C = dest (final t) /\ OK t.
Proof.
  intros A C t H. induction H; simpl in *; unfold transfer, Before in *; intuition congruence.
Qed.

Definition reconstruct (t : @plan Leg) :
    OK t -> Has (origin (first t)) (dest (final t)) t.
Proof.
  induction t as [a|l L r R].
  - intro. apply service.
  - simpl. intros [Vl [Vr [Eq Lt]]].
    specialize (L Vl). specialize (R Vr). rewrite <- Eq in R.
    exact (Connect L R Lt).
Defined.

Theorem reconstruction : reconstruction_statement origin dest depart arrive.
Proof.
  intros A C t. destruct (adjacency t) as [E [F G]]. split.
  - intro H. destruct (typed_valid H) as [HA [HC V]].
    unfold visible, flat. rewrite E. auto.
  - unfold visible, flat. rewrite E. intros [-> [-> H]].
    apply reconstruct. apply G. exact H.
Defined.

Theorem regroup : regroup_statement origin dest depart arrive.
Proof.
  intros t u Eq A C.
  destruct (reconstruction A C t) as [Ft Gt].
  destruct (reconstruction A C u) as [Fu Gu].
  split.
  - intro H. apply Gu. rewrite <- Eq. apply Ft. exact H.
  - intro H. apply Gt. rewrite Eq. apply Fu. exact H.
Defined.

Variable eqC : forall a b : City, {a = b} + {a <> b}.

Definition chain_dec (xs : list Leg) : forall a, {Chain a xs} + {~ Chain a xs}.
Proof.
  induction xs as [|b xs IH]; intro a; simpl.
  - left; trivial.
  - unfold transfer. destruct (eqC (dest a) (origin b)) as [E|E].
    + destruct (lt_dec (arrive a) (depart b)) as [L|L].
      * destruct (IH b) as [H|H]. left; auto. right; tauto.
      * right; tauto.
    + right; tauto.
Defined.

Definition flat_dec A C (xs : list Leg) : {Test A C xs} + {~ Test A C xs}.
Proof.
  destruct xs as [|a xs]; simpl.
  - right; auto.
  - destruct (eqC A (origin a)), (eqC C (dest (ending a xs))), (chain_dec xs a);
      [left|right|right|right|right|right|right|right]; tauto.
Defined.

End Routes.
Section Checker.
Context {City Leg : Type}.
Variables origin dest : Leg -> City.
Variables depart arrive : Leg -> nat.
Definition check_connection : check_statement origin dest depart arrive.
Proof.
  intros dec A C t.
  pose (maps := reconstruction origin dest depart arrive A C t).
  destruct (flat_dec origin dest depart arrive dec A C (visible t)) as [V|N].
  - left. exact (snd maps V).
  - right. intro H. exfalso. apply N. exact (fst maps H).
Defined.
End Checker.

(* Exercises of the printed route with our made-up timetable. *)
Definition town_eq (a b : town) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition journey := Train start stop leaves reaches.
Example printed_trip : journey Gothenburg Hamburg trip.
Proof.
  refine (Connect (@service _ _ start stop leaves reaches T487) (@service _ _ start stop leaves reaches T36) _).
  unfold Before. simpl. lia.
Defined.

Example onward_trip :
  journey Gothenburg Berlin
    (change (direct T487) (change (direct T36) (direct Onward))).
Proof.
  apply (fst (regroup start stop leaves reaches same_words Gothenburg Berlin)).
  refine (Connect printed_trip (@service _ _ start stop leaves reaches Onward) _). unfold Before. simpl. lia.
Defined.

Example simultaneous : Ranta.rnot (journey Gothenburg Hamburg
    (change (direct T487) (direct Early))).
Proof. intro H. exfalso. pose proof (typed_valid H). cbv [valid first final transfer start stop reaches leaves] in *. intuition lia. Qed.
Example wrong_station : Ranta.rnot (journey Gothenburg Hamburg
    (change (direct T487) (direct Wrong))).
Proof. intro H. exfalso. pose proof (typed_valid H). cbv [valid first final transfer start stop reaches leaves] in *. intuition discriminate. Qed.
Example wrong_destination : Ranta.rnot (journey Gothenburg Berlin trip).
Proof. intro H. exfalso. destruct (typed_valid H) as [_ [E _]]. discriminate. Qed.

Definition accepted (t : @plan train_id) : bool :=
  match check_connection start stop leaves reaches town_eq Gothenburg Hamburg t with
  | inl _ => true | inr _ => false
  end.
Example checker_demo :
  accepted trip = true /\
  accepted (change (direct T487) (direct Early)) = false /\
  accepted (change (direct T487) (direct Wrong)) = false.
Proof. vm_compute. repeat split. Qed.
Check shown_services. Print Assumptions shown_services.
Check same_words. Print Assumptions same_words.
Check end_join. Print Assumptions end_join.
Check follows_join. Print Assumptions follows_join.
Check adjacency. Print Assumptions adjacency.
Check typed_valid. Print Assumptions typed_valid.
Check reconstruct. Print Assumptions reconstruct.
Check reconstruction. Print Assumptions reconstruction.
Check regroup. Print Assumptions regroup.
Check chain_dec. Print Assumptions chain_dec.
Check flat_dec. Print Assumptions flat_dec.
Check check_connection. Print Assumptions check_connection.
Check printed_trip. Print Assumptions printed_trip.
Check onward_trip. Print Assumptions onward_trip.
Check simultaneous. Print Assumptions simultaneous.
Check wrong_station. Print Assumptions wrong_station.
Check wrong_destination. Print Assumptions wrong_destination.
Check checker_demo. Print Assumptions checker_demo.
