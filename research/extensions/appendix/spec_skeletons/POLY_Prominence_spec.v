(* Greek polydefinites: statement checkpoint, 22 November 2026.
   Chatzikyriakidis and Spathas, Polydefinites as Markers of Prominence,
   second submission, section 4, pp. 23-26, especially (63)-(64).
   General laws are statements. Only the finite examples have proofs.
   See POLY_CONNECTION_SPEC.md for provenance and modelling choices. *)
From Coq Require Import List Arith.PeanoNat Bool Sorting.Permutation.
Import ListNotations.

Inductive form := Monadic | Polydefinite.

(* Section 4, pp. 23-24: the relevant individuals have already been
   selected and ranked by Pord. Decidable equality and stable ordering
   among the other individuals are our executable choices. *)
Definition mark {E : Type} (eq_dec : forall a b : E, {a = b} + {a <> b})
    (target : E) (rank : list E) : list E :=
  match rank with
  | [] => [target]
  | head :: _ => if eq_dec target head then rank else target :: remove eq_dec target rank
  end.

(* Section 4, pp. 23-24 and p. 26, (67)-(70). Input to the ranking step.
   Entry can be licensed by reactivation or a novel definite with
   existential import. Licensing belongs upstream. Appending a newly
   relevant individual before comparing the two forms is our convention. *)
Inductive anchor (E : Type) :=
| Ranked (x : E) | AdmitReferent (x : E) | NoParticular.
Arguments Ranked {E} _.
Arguments AdmitReferent {E} _.
Arguments NoParticular {E}.

Section Interpretation.
  Context {E : Type} (eq_dec : forall a b : E, {a = b} + {a <> b}).
  Definition establish (input : anchor E) (rank : list E) : option (E * list E) :=
    match input with
    | Ranked x => if in_dec eq_dec x rank then Some (x, rank) else None
    | AdmitReferent x =>
        Some (x, if in_dec eq_dec x rank then rank else rank ++ [x])
    | NoParticular => None
    end.

  Definition interpret (f : form) (input : anchor E) (rank : list E) :=
    match establish input rank with
    | None => None
    | Some (x, prepared) =>
        Some (x, match f with Monadic => prepared | Polydefinite => mark eq_dec x prepared end)
    end.
End Interpretation.

(* Ordinary content is supplied by a common continuation, as in the
   paper's pp. 20, 22-23. None records lack of an individual reading. *)
Definition assertion {E} (p : E -> Prop) (reading : option (E * list E)) : option Prop :=
  option_map (fun xr => p (fst xr)) reading.
Definition head_after {E} (reading : option (E * list E)) : option E :=
  match reading with Some (_, rank) => hd_error rank | None => None end.

(* Section 1, pp. 1-2, footnote 2, and section 4, p. 24:
   simplified restrictive alternatives in the supplied relevant domain. *)
Definition has_contrast {E} (noun adj : E -> bool) (relevant : list E) :=
  existsb (fun x => noun x && negb (adj x)) relevant.

(* The paper's footnote 2, pp. 1-2, requires a noun referent lacking the
   adjective. Appendix C, p. 19, instead prints P(y) and ~P(y) about
   a single predicate. Use two independent lexical predicates here.
   "Successful" below means that this fragment returned an interpretation. *)
Definition requires_restrictive_alternative {E}
    (eq_dec : forall a b : E, {a = b} + {a <> b})
    (noun adj : E -> bool) (rank : list E) : Prop :=
  forall x after, noun x = true -> adj x = true ->
    interpret eq_dec Polydefinite (Ranked x) rank = Some (x, after) ->
    exists y, In y rank /\ noun y = true /\ adj y = false.

(* Proposed general statements, all type-checked only. *)
Definition ordinary_content_statement : Prop :=
  forall E (eq_dec : forall a b : E, {a = b} + {a <> b}) input rank,
    option_map (@fst E (list E)) (interpret eq_dec Polydefinite input rank) =
      option_map (@fst E (list E)) (interpret eq_dec Monadic input rank) /\
    forall p, assertion p (interpret eq_dec Polydefinite input rank) =
              assertion p (interpret eq_dec Monadic input rank).

Definition head_and_change_statement : Prop :=
  forall E (eq_dec : forall a b : E, {a = b} + {a <> b}) input rank x prepared,
    establish eq_dec input rank = Some (x, prepared) ->
    head_after (interpret eq_dec Polydefinite input rank) = Some x /\
    (interpret eq_dec Polydefinite input rank = interpret eq_dec Monadic input rank
     <-> hd_error prepared = Some x).

Definition relevant_individuals_statement : Prop :=
  forall E (eq_dec : forall a b : E, {a = b} + {a <> b}) x rank,
    NoDup rank -> In x rank -> Permutation rank (mark eq_dec x rank).

Definition stable_others_statement : Prop :=
  forall E (eq_dec : forall a b : E, {a = b} + {a <> b}) x rank,
    remove eq_dec x (mark eq_dec x rank) = remove eq_dec x rank.

Definition repeated_mark_statement : Prop :=
  forall E (eq_dec : forall a b : E, {a = b} + {a <> b}) x rank,
    mark eq_dec x (mark eq_dec x rank) = mark eq_dec x rank.

(* Finite source instances. These are our choices of pre-utterance orders,
   identity, group referents and descriptive predicates. Section 4 leaves
   the selection of Lrel open, pp. 24-25. *)
Inductive referent := PAOK | WhiteTower | Square
                    | YoungCats | OlderCats | Shrubs | Jeep | Natalia | NewCar.
Definition referent_eq (a b : referent) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition read_form := @interpret referent referent_eq.
Definition is_tower (x : referent) := match x with WhiteTower => true | _ => false end.
Definition is_white (x : referent) := match x with WhiteTower => true | _ => false end.
Definition is_cat_group (x : referent) :=
  match x with YoungCats | OlderCats => true | _ => false end.
Definition is_young_group (x : referent) := match x with YoungCats => true | _ => false end.

(* Context (32), sentence (33), pp. 8-9. The proper name stands for
   Thessaloniki. The metonymic interpretation is supplied, not derived. *)
Definition paok_rank := [PAOK; WhiteTower].
Definition chant (f : form) := read_form f (Ranked WhiteTower) paok_rank.
Example chant_preserves_reference_and_changes_head :
  option_map (@fst referent (list referent)) (chant Monadic) = Some WhiteTower /\
  option_map (@fst referent (list referent)) (chant Polydefinite) = Some WhiteTower /\
  head_after (chant Monadic) = Some PAOK /\ head_after (chant Polydefinite) = Some WhiteTower.
Proof. repeat split; reflexivity. Qed.
Example chant_needs_no_nonwhite_tower :
  has_contrast is_tower is_white paok_rank = false /\
  chant Polydefinite = Some (WhiteTower, [WhiteTower; PAOK]).
Proof. split; reflexivity. Qed.
Example truth_of_a_continuation_is_preserved :
  assertion (fun x => x = WhiteTower) (chant Monadic) =
  assertion (fun x => x = WhiteTower) (chant Polydefinite).
Proof. reflexivity. Qed.
Example already_first_in_singleton :
  read_form Polydefinite (Ranked WhiteTower) [WhiteTower] =
  Some (WhiteTower, [WhiteTower]).
Proof. reflexivity. Qed.
Example already_first_among_alternatives :
  read_form Polydefinite (Ranked WhiteTower) [WhiteTower; PAOK; Square] =
  Some (WhiteTower, [WhiteTower; PAOK; Square]).
Proof. reflexivity. Qed.
Example no_second_promotion :
  mark referent_eq WhiteTower (mark referent_eq WhiteTower paok_rank) = [WhiteTower; PAOK].
Proof. reflexivity. Qed.
Example finite_witness_for_bridge_contract :
  let after := mark referent_eq WhiteTower paok_rank in
  NoDup paok_rank /\ In WhiteTower paok_rank /\
  hd_error after = Some WhiteTower /\ NoDup after /\
  remove referent_eq WhiteTower after = remove referent_eq WhiteTower paok_rank.
Proof.
  cbv. repeat split.
  - repeat constructor; simpl; intuition discriminate.
  - auto.
  - repeat constructor; simpl; intuition discriminate.
Qed.

(* Section 1, (3)-(4), pp. 1-2, with both young and older cats.
   Each cohort is represented as one plural discourse referent. *)
Example young_cats_restrictive :
  has_contrast is_cat_group is_young_group [OlderCats; YoungCats] = true /\
  read_form Polydefinite (Ranked YoungCats) [OlderCats; YoungCats] =
    Some (YoungCats, [YoungCats; OlderCats]).
Proof. split; reflexivity. Qed.
Example restrictive_witness_in_cats_but_no_requirement_in_chant :
  (exists y, In y [OlderCats; YoungCats] /\ is_cat_group y = true /\ is_young_group y = false) /\
  ~ requires_restrictive_alternative referent_eq is_tower is_white paok_rank.
Proof.
  split.
  - exists OlderCats. simpl. auto.
  - intros required.
    destruct (required WhiteTower [WhiteTower; PAOK] eq_refl eq_refl eq_refl)
      as [y [_ [tower lacking_white]]].
    destruct y; discriminate.
Qed.

(* Section 2, (29)-(31), p. 8. We supply a recovered referent and make
   no prediction here about the rating difference with a relative clause. *)
Example recall_reactivates_shrubs :
  read_form Monadic (AdmitReferent Shrubs) [Jeep] = Some (Shrubs, [Jeep; Shrubs]) /\
  read_form Polydefinite (AdmitReferent Shrubs) [Jeep] = Some (Shrubs, [Shrubs; Jeep]).
Proof. split; reflexivity. Qed.

(* Section 2, (34)-(35), p. 9, and section 4, p. 26. The difference
   here is explicit licensing by the input. Ranking alone does not
   establish that the new car exists. *)
Example novel_car_needs_an_introduction :
  read_form Polydefinite (Ranked NewCar) [Natalia] = None /\
  read_form Polydefinite (AdmitReferent NewCar) [Natalia] =
    Some (NewCar, [NewCar; Natalia]).
Proof. split; reflexivity. Qed.
Example no_individual_to_rank :
  read_form Polydefinite NoParticular [Natalia] = None.
Proof. reflexivity. Qed.
Example entry_into_an_empty_ranking :
  read_form Polydefinite (AdmitReferent NewCar) [] = Some (NewCar, [NewCar]).
Proof. reflexivity. Qed.
Example licensed_reentry_does_not_duplicate :
  read_form Polydefinite (AdmitReferent WhiteTower) paok_rank = chant Polydefinite.
Proof. reflexivity. Qed.

(* Diagnostic 1, ours. The extant theorem equates the delivered ranking
   to whatever its make_first returns, extras/PolydefiniteSemantics.v
   lines 523-550. Instantiate just that equation with an inert update. *)
Definition run_with {E} (op : E -> list E -> list E) (x : E) (rank : list E) :=
  (x, op x rank).
Definition keep_rank {E} (_ : E) (rank : list E) := rank.
Example inert_rule_satisfies_output_equation_and_misses_target :
  snd (run_with keep_rank WhiteTower paok_rank) = keep_rank WhiteTower paok_rank /\
  hd_error (snd (run_with keep_rank WhiteTower paok_rank)) <> Some WhiteTower.
Proof. split; [reflexivity | discriminate]. Qed.

(* Diagnostic 2, ours. These rivals return the same individuals and
   the target is first in each. Equation (64) does not specify the order
   between PAOK and the square. Each rival is tested on this input. *)
Definition reverse_others {E} (eq_dec : forall a b : E, {a = b} + {a <> b})
    (x : E) (rank : list E) :=
  match rank with
  | [] => [x]
  | h :: _ => if eq_dec x h then rank else x :: rev (remove eq_dec x rank)
  end.
Example same_head_different_other_rank :
  let before := [PAOK; Square; WhiteTower] in
  mark referent_eq WhiteTower before = [WhiteTower; PAOK; Square] /\
  reverse_others referent_eq WhiteTower before = [WhiteTower; Square; PAOK].
Proof. split; reflexivity. Qed.

(* Section 3.3, (56)-(58), pp. 18-20, and the alleged perpetrator in
   (39)-(40), p. 12. A single noun slot is filled by the overt noun.
   These terms represent the semantic input to LINK evaluation. They do
   not implement tree growth, word order or general DS unification. *)
Inductive noun := Perpetrator | Witness.
Inductive description := Nominal (n : noun) | Reported (p : description)
                       | Joint (p q : description).
Inductive adjective_slot := MissingNoun | Alleged (slot : adjective_slot).
Fixpoint fill_noun (slot : adjective_slot) (n : noun) : description :=
  match slot with
  | MissingNoun => Nominal n
  | Alleged inner => Reported (fill_noun inner n)
  end.
Definition close_apposition (p q : description) := Joint p q.

(* Our finite model has one allegation by a human source. Its content
   identifies the suspect as the perpetrator of the second crime. In
   this possible outcome it is a false allegation. The source leaves
   actual guilt open. Distinct predicates keep the noun slot observable. *)
Inductive news_person := Suspect | OtherPerson.
Inductive standpoint := Actual | InAllegation.
Definition lexical_fact (w : standpoint) (n : noun) (x : news_person) : bool :=
  match w, n, x with
  | Actual, Perpetrator, OtherPerson | InAllegation, Perpetrator, Suspect => true
  | Actual, Witness, Suspect | InAllegation, Witness, OtherPerson => true
  | _, _, _ => false
  end.
Fixpoint holds (w : standpoint) (p : description) (x : news_person) : bool :=
  match p with
  | Nominal n => lexical_fact w n x
  | Reported q => holds InAllegation q x
  | Joint left_desc right_desc => holds w left_desc x && holds w right_desc x
  end.
Definition person_eq (a b : news_person) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition reported_suspect_run (f : form) :=
  let desc := match f with
              | Monadic => Reported (Nominal Perpetrator)
              | Polydefinite => fill_noun (Alleged MissingNoun) Perpetrator
              end in
  option_map (fun xr => (holds Actual desc (fst xr), snd xr))
    (interpret person_eq f (Ranked Suspect) [OtherPerson; Suspect]).
Example alleged_perpetrator_changes_head_without_entailing_guilt :
  reported_suspect_run Monadic = Some (true, [OtherPerson; Suspect]) /\
  reported_suspect_run Polydefinite = Some (true, [Suspect; OtherPerson]) /\
  holds Actual (Nominal Perpetrator) Suspect = false.
Proof. repeat split; reflexivity. Qed.
Example substituting_another_noun_changes_reported_content :
  holds Actual (fill_noun (Alleged MissingNoun) Perpetrator) Suspect = true /\
  holds Actual (fill_noun (Alleged MissingNoun) Witness) Suspect = false.
Proof. split; reflexivity. Qed.
Example conjoining_actual_perpetrator_loses_the_reading :
  let reported := fill_noun (Alleged MissingNoun) Perpetrator in
  holds Actual reported Suspect = true /\
  holds Actual (close_apposition reported (Nominal Perpetrator)) Suspect = false.
Proof. split; reflexivity. Qed.

(* Section 4, (69)-(70), p. 26: a fixed cat versus whichever cat is
   smallest on an occasion. Our finite "seldom" means strictly fewer
   than half of three occasions. This threshold is illustrative.
   The contextual fixed cat and the three local minima are supplied. *)
Inductive cat_id := Ginger | Tabby | Tortoiseshell.
Definition cat_eqb (a b : cat_id) :=
  match a, b with
  | Ginger, Ginger | Tabby, Tabby | Tortoiseshell, Tortoiseshell => true
  | _, _ => false
  end.
Record occasion := { smallest_here : cat_id; petted : cat_id }.
Definition occasions :=
  [{| smallest_here := Ginger; petted := Ginger |};
   {| smallest_here := Tabby; petted := Tabby |};
   {| smallest_here := Tortoiseshell; petted := Tortoiseshell |}].
Definition matching_occasions (choose : occasion -> cat_id) :=
  length (filter (fun o => cat_eqb (choose o) (petted o)) occasions).
Definition seldom_in_scene (choose : occasion -> cat_id) :=
  Nat.ltb (2 * matching_occasions choose) (length occasions).
(* Observe what the particular-referent fragment can pass to "seldom".
   Giving a monadic description an occasion-dependent interpretation is
   an additional reading licensed in (69), interpreted by smallest_here.
   Only the individual-reading route is implemented by interpret. *)
Definition cat_dec (a b : cat_id) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition seldom_of_returned_cat (f : form) (input : anchor cat_id) (rank : list cat_id) :=
  option_map (fun xr => seldom_in_scene (fun _ => fst xr)) (interpret cat_dec f input rank).
Example particular_cat_in_both_forms :
  seldom_of_returned_cat Monadic (Ranked Ginger) [Tabby; Ginger] = Some true /\
  seldom_of_returned_cat Polydefinite (Ranked Ginger) [Tabby; Ginger] = Some true /\
  seldom_of_returned_cat Polydefinite NoParticular [Tabby; Ginger] = None /\
  seldom_in_scene smallest_here = false.
Proof. repeat split; reflexivity. Qed.
Example seldom_separates_the_two_readings :
  matching_occasions (fun _ => Ginger) = 1 /\ matching_occasions smallest_here = 3 /\
  seldom_in_scene (fun _ => Ginger) = true /\ seldom_in_scene smallest_here = false.
Proof. repeat split; reflexivity. Qed.
Example changing_minimum_supplies_no_single_cat :
  ~ exists x, forall o, In o occasions -> smallest_here o = x.
Proof.
  intros [x H].
  assert (h1 : Ginger = x) by (apply (H {| smallest_here := Ginger; petted := Ginger |}); simpl; auto).
  assert (h2 : Tabby = x) by (apply (H {| smallest_here := Tabby; petted := Tabby |}); simpl; auto).
  congruence.
Qed.
