(* Statement checkpoint. Chatzikyriakidis and Luo, CSLP 2012, revised
   proceedings 2013, sec. 3.3, author's PDF pp. 10-12, (32)-(39),
   and Appendix A.2, p. 17. What witnesses can collective "and" pass
   to "meet", and when do their slots identify different humans?
   Sundholm 1989, pp. 7-8, (23), via Ranta_GQ.most_wit.
   Chatzikyriakidis and Luo 2020, sec. 5.3.3, pp. 115-116, definition
   5.6, via Numerals_IC.at_least. Our existential lexical entries,
   meeting interpretation and finite models are specified below. *)
From Coq Require Import Lists.List Vectors.Vector Vectors.Fin Arith Lia.
Require mtt_ranta.Ranta_GQ mtt_ranta.Donkey_Sums mtt_ranta.Numerals_IC.
Import ListNotations.
Module V := Vector.
Module G := mtt_ranta.Ranta_GQ.
Module D := mtt_ranta.Donkey_Sums.
Module N := mtt_ranta.Numerals_IC.

(* Section 3.3 (35), (37), (39). In (37) the two readings of "and"
   receive types. Concatenation and the order in which the quantified
   phrases take scope are particular interpretations supplied here. *)
Definition group_quantifier (A : Type) (n : nat) :=
  (V.t A n -> Prop) -> Prop.

Definition lift_group {A H : Type} {n} (f : A -> H)
  (q : group_quantifier A n) : group_quantifier H n :=
  fun k => q (fun xs => k (V.map f xs)).

Definition collective_and {H : Type} {n m}
  (q : group_quantifier H n) (r : group_quantifier H m)
  : group_quantifier H (n + m) :=
  fun k => q (fun xs => r (fun ys => k (V.append xs ys))).

Definition join_roles {A B H : Type} {n m} (f : A -> H) (g : B -> H)
  (xs : V.t A n) (ys : V.t B m) : V.t H (n + m) :=
  V.append (V.map f xs) (V.map g ys).

(* Our existential reading of a numeral: select n different objects from
   the noun extension. The vector has exact length n. The sentence does
   not exclude more objects satisfying the scope. *)
Definition numeral {A : Type} (n : nat) (available : list A)
  : group_quantifier A n :=
  fun k => exists v : V.t A n,
    List.NoDup (V.to_list v) /\ List.incl (V.to_list v) available /\ k v.

(* Section 3.3 (33). The lexical entry for "meet" takes a vector of
   length k+2. Our extensional interpretation accepts a group when one
   recorded meeting contains every member. Other attendees are allowed. *)
Definition attends_one {H : Type} {n} (meetings : list (list H)) (v : V.t H n) :=
  exists e, List.In e meetings /\ List.incl (V.to_list v) e.
Definition meet {H : Type} (meetings : list (list H)) (k : nat)
  (v : V.t H (k + 2)) : Prop := attends_one meetings v.

(* The equality permits "meet" to be applied at the output arity of
   the two quantified expressions. It is reflexivity for 3+5 = 6+2. *)
Definition collective_meeting {H : Type} {n m}
  (q : group_quantifier H n) (r : group_quantifier H m)
  (events : list (list H)) k (size : n + m = k + 2) :=
  collective_and q r (fun v =>
    meet events k (eq_rect (n + m) (V.t H) v (k + 2) size)).

(* This count uses the existing book numeral to count different noun
   objects in the extension. No identity of proofs of membership is used. *)
Definition role_count_at {A H : Type} n (available : list A) (f : A -> H)
  (e : list H) :=
  N.at_least n (fun a : A => a) (@eq A)
    (fun a => List.In a available /\ List.In (f a) e).

(* Q1. The same event must witness both counts. Roles may overlap.
   The size equality types the application to collective "meet". *)
Definition one_meeting_statement : Prop :=
  forall (A B H : Type) n m (left : list A) (right : list B)
    (f : A -> H) (g : B -> H) (events : list (list H)) k (size : n + m = k + 2),
  (collective_meeting (lift_group f (numeral n left)) (lift_group g (numeral m right))
     events k size <->
   exists e, List.In e events /\ role_count_at n left f e /\ role_count_at m right g e).

(* Q2. Compare people after coercion. The optional relation on humans
   is the chosen criterion of identity. The disjointness condition is
   local to the two selected witnesses. The Atlas distinct relation
   tests each earlier entry against each later one. *)
Definition apart_across {A B H : Type} (f : A -> H) (g : B -> H)
  (same : H -> H -> Prop) (xs : list A) (ys : list B) : Prop :=
  forall x y, List.In x xs -> List.In y ys -> ~ same (f x) (g y).

Definition joint_distinctness_statement : Prop :=
  forall (A B H : Type) n m (xs : V.t A n) (ys : V.t B m)
    (f : A -> H) (g : B -> H) (same : H -> H -> Prop),
  N.distinct (fun h : H => h) same (V.to_list (join_roles f g xs ys)) <->
    N.distinct f same (V.to_list xs) /\ N.distinct g same (V.to_list ys) /\
    apart_across f g same (V.to_list xs) (V.to_list ys).

(* Q3. Sundholm (23), via the existing Ranta_GQ proof objects.
   Transport the *selected* lists into a joint vector. Their majority
   thresholds apply to their own domains. No pooled majority is claimed.
   Local injectivity is enough to transport their within-list NoDup. *)
Definition witness_members {A : Type} {dom : list A} {P : A -> Type}
  (w : @G.most_wit A dom P) := projT1 w.

Definition injective_on {A H : Type} (f : A -> H) (xs : list A) :=
  forall x y, List.In x xs -> List.In y xs -> f x = f y -> x = y.

Definition sundholm_transport_statement : Prop :=
  forall (A B H : Type) (left : list A) (right : list B)
    (P : A -> Type) (Q : B -> Type) (f : A -> H) (g : B -> H)
    (u : @G.most_wit A left P) (v : @G.most_wit B right Q),
  let xs := witness_members u in let ys := witness_members v in
  let joined := V.to_list (join_roles f g (V.of_list xs) (V.of_list ys)) in
  injective_on f xs -> injective_on g ys ->
  (List.NoDup joined <-> apart_across f g (@eq H) xs ys).

(* Model for (36). The two role types have respectively three and five
   inhabitants. Fin.t gives each a separate local numbering. *)
Definition position {n} (x : Fin.t n) : nat := proj1_sig (Fin.to_nat x).
Definition roster (n : nat) := D.fin_list n.
Definition first_group : V.t (Fin.t 3) 3 := V.of_list (roster 3).
Definition second_group : V.t (Fin.t 5) 5 := V.of_list (roster 5).
Definition left_human (x : Fin.t 3) := position x.
Definition right_human (offset : nat) (x : Fin.t 5) := offset + position x.
Definition group_of_eight offset :=
  join_roles left_human (right_human offset) first_group second_group.
Definition distinct_people {n} (v : V.t nat n) :=
  List.length (List.nodup Nat.eq_dec (V.to_list v)).
Definition report offset (events : list (list nat)) :=
  collective_meeting (lift_group left_human (numeral 3 (roster 3)))
    (lift_group (right_human offset) (numeral 5 (roster 5))) events 6 eq_refl.

(* Same noun extensions and eight slots in both cases. The interpretation
   of the second coercion changes, identifying one participant. *)
Example eight_slots_eight_people :
  V.to_list (group_of_eight 3) = [0;1;2;3;4;5;6;7] /\
  distinct_people (group_of_eight 3) = 8.
Proof. split; reflexivity. Qed.

Example eight_slots_seven_people :
  V.to_list (group_of_eight 2) = [0;1;2;2;3;4;5;6] /\
  List.length (V.to_list (group_of_eight 2)) = 8 /\
  distinct_people (group_of_eight 2) = 7.
Proof. repeat split; reflexivity. Qed.

Example separate_groups_are_internally_distinct :
  List.NoDup (V.to_list first_group) /\ List.NoDup (V.to_list second_group).
Proof.
  change (List.NoDup (D.fin_list 3) /\ List.NoDup (D.fin_list 5)).
  split; apply D.fin_list_NoDup.
Qed.

Example both_role_coercions_are_injective_in_the_overlap_model :
  (forall x y, left_human x = left_human y -> x = y) /\
  (forall x y, right_human 2 x = right_human 2 y -> x = y).
Proof.
  split; intros x y h; apply Fin.to_nat_inj.
  - exact h.
  - unfold right_human in h. now apply Nat.add_cancel_l in h.
Qed.

Example a_different_role_can_pick_out_the_same_person :
  left_human (Fin.FS (Fin.FS Fin.F1)) = right_human 2 Fin.F1.
Proof. reflexivity. Qed.

Definition eight_person_meeting := [0;1;2;3;4;5;6;7].
Definition seven_person_meeting := [0;1;2;3;4;5;6].
Definition separate_meetings := [[0;1;2]; [3;4;5;6;7]].

(* Both positive reports use the numerical lexical entries, with explicit
   witnesses from each noun type. This tactic only supplies those witnesses. *)
Ltac choose_rosters :=
  unfold report, collective_meeting, collective_and, lift_group, numeral;
  exists first_group; split; [apply (proj1 separate_groups_are_internally_distinct)|];
  split; [intros ? _; apply D.fin_list_complete|];
  exists second_group; split; [apply (proj2 separate_groups_are_internally_distinct)|];
  split; [intros ? _; apply D.fin_list_complete|].

Example the_sentence_holds_at_the_eight_person_meeting :
  report 3 [eight_person_meeting].
Proof.
  choose_rosters. exists eight_person_meeting. split; [now left|].
  apply List.incl_refl.
Qed.

Example the_collective_reading_allows_an_additional_attendee :
  report 3 [eight_person_meeting ++ [8]].
Proof.
  choose_rosters. exists (eight_person_meeting ++ [8]). split; [now left|].
  apply List.incl_appl, List.incl_refl.
Qed.

Example the_overlap_model_still_licenses_a_collective_meeting :
  report 2 [seven_person_meeting].
Proof.
  choose_rosters. exists seven_person_meeting. split; [now left|].
  change (List.incl [0;1;2;2;3;4;5;6] [0;1;2;3;4;5;6]).
  unfold List.incl. cbn. tauto.
Qed.

Example that_same_meeting_cannot_have_eight_distinct_witnesses :
  forall xs : V.t nat 8, meet [seven_person_meeting] 6 xs ->
    ~ List.NoDup (V.to_list xs).
Proof.
  intros xs [e [[<- | []] attends]] nd.
  pose proof (List.NoDup_incl_length nd attends) as bound.
  rewrite V.length_to_list in bound. cbn in bound. lia.
Qed.

Example the_two_groups_can_each_meet :
  attends_one separate_meetings (V.map left_human first_group) /\
  attends_one separate_meetings (V.map (right_human 3) second_group).
Proof.
  split.
  - exists [0;1;2]. split; [now left|apply List.incl_refl].
  - exists [3;4;5;6;7]. split; [right; now left|apply List.incl_refl].
Qed.

(* This rules out every licensed choice of witnesses, including all
   reorderings of each roster. In the first meeting person 3 is missing.
   In the second meeting person 0 is missing. *)
Example separate_meetings_do_not_make_the_sentence_true :
  ~ report 3 separate_meetings.
Proof.
  intros [xs [ndx [inx [ys [ndy [iny [event [recorded together]]]]]]]].
  change (List.incl
    (V.to_list (V.append (V.map left_human xs) (V.map (right_human 3) ys))) event)
    in together.
  rewrite V.to_list_append, !V.to_list_map in together.
  assert (full_left : List.incl (roster 3) (V.to_list xs)).
  { apply List.NoDup_length_incl; auto. rewrite V.length_to_list. reflexivity. }
  assert (full_right : List.incl (roster 5) (V.to_list ys)).
  { apply List.NoDup_length_incl; auto. rewrite V.length_to_list. reflexivity. }
  destruct recorded as [first | [second | []]]; subst event.
  - assert (absent : List.In (right_human 3 Fin.F1) [0;1;2]).
    { apply together, List.in_or_app. right. apply List.in_map, full_right, D.fin_list_complete. }
    cbn in absent. intuition discriminate.
  - assert (absent : List.In (left_human Fin.F1) [3;4;5;6;7]).
    { apply together, List.in_or_app. left. apply List.in_map, full_left, D.fin_list_complete. }
    cbn in absent. intuition discriminate.
Qed.

Example the_existing_numeral_gives_both_counts_at_the_seven_person_meeting :
  role_count_at 3 (roster 3) left_human seven_person_meeting /\
  role_count_at 5 (roster 5) (right_human 2) seven_person_meeting.
Proof.
  split.
  - exists (roster 3). split; [reflexivity|]. split.
    + apply List.NoDup_iff_ForallOrdPairs, D.fin_list_NoDup.
    + apply List.Forall_forall. intros a listed. split; [exact listed|].
      pose proof (List.in_map left_human (roster 3) a listed) as present.
      change (List.In (left_human a) [0;1;2]) in present.
      unfold seven_person_meeting. cbn in present |- *. tauto.
  - exists (roster 5). split; [reflexivity|]. split.
    + apply List.NoDup_iff_ForallOrdPairs, D.fin_list_NoDup.
    + apply List.Forall_forall. intros a listed. split; [exact listed|].
      pose proof (List.in_map (right_human 2) (roster 5) a listed) as present.
      change (List.In (right_human 2 a) [2;3;4;5;6]) in present.
      unfold seven_person_meeting. cbn in present |- *. tauto.
Qed.

Example the_joint_criterion_separates_the_two_models :
  N.distinct (fun x : nat => x) (@eq nat) (V.to_list (group_of_eight 3)) /\
  ~ N.distinct (fun x : nat => x) (@eq nat) (V.to_list (group_of_eight 2)).
Proof.
  split.
  - apply List.NoDup_iff_ForallOrdPairs. change (List.NoDup (List.seq 0 8)).
    apply List.seq_NoDup.
  - unfold N.distinct. intro distinct.
    apply (proj2 (List.NoDup_iff_ForallOrdPairs _)) in distinct.
    change (List.NoDup [0;1;2;2;3;4;5;6]) in distinct.
    rewrite !List.NoDup_cons_iff in distinct. cbn in distinct. tauto.
Qed.

(* Sundholm (23), pp. 7-8. Two explicit values of the Atlas witness
   type. In each domain two of three qualify. Only two of the four
   different people in the pooled domain qualify. This is our model. *)
Definition eligible (h : nat) := Nat.ltb h 2.
Definition domain_left := [0;1;2].
Definition domain_right := [0;1;3].
Definition domain_union := [0;1;2;3].

Ltac supply_majority_witness :=
  exists [0;1]; split; split;
  [ change (List.NoDup (List.seq 0 2)); apply List.seq_NoDup
  | unfold List.incl; cbn; tauto
  | cbn; lia
  | intros x [<- | [<- | []]]; reflexivity ].

Definition left_majority : @G.most_wit nat domain_left (fun x => eligible x = true).
Proof. supply_majority_witness. Defined.
Definition right_majority : @G.most_wit nat domain_right (fun x => eligible x = true).
Proof. supply_majority_witness. Defined.

Example sundholm_witnesses_overlap_after_coordination :
  let xs := V.of_list (witness_members left_majority) in
  let ys := V.of_list (witness_members right_majority) in
  let joined := join_roles (fun x : nat => x) (fun x : nat => x) xs ys in
  V.to_list joined = [0;1;0;1] /\ distinct_people joined = 2.
Proof. split; reflexivity. Qed.

Example disjoint_images_keep_the_same_four_witness_entries_distinct :
  let xs := V.of_list (witness_members left_majority) in
  let ys := V.of_list (witness_members right_majority) in
  let joined := join_roles (fun x : nat => x) (fun x => 3 + x) xs ys in
  V.to_list joined = [0;1;3;4] /\ distinct_people joined = 4.
Proof. split; reflexivity. Qed.

Example two_majorities_can_cover_exactly_half_the_union :
  @G.most_c nat domain_left eligible /\ @G.most_c nat domain_right eligible /\
  @G.half_c nat domain_union eligible /\ ~ @G.most_c nat domain_union eligible.
Proof.
  split; [exact (@G.most_wit_counts nat domain_left eligible left_majority)|].
  split; [exact (@G.most_wit_counts nat domain_right eligible right_majority)|].
  cbv [domain_union eligible G.most_c G.half_c G.cnt]. cbn. lia.
Qed.
