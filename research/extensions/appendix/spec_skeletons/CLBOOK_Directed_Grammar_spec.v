(* Statement checkpoint. Chatzikyriakidis & Luo, Formal Semantics in
   Modern Type Theories (2020), section 7.3, pp. 168-170, Fig. 7.3,
   Table 7.3, (7.49)-(7.50), and pp. 170-171, (7.51)-(7.54).
   Does the surface derivation recover the
   interpretation of "Every student walks" in the authors' ontology?
   Our indexed categories implement the lexical uses in this one table.
   We use the book companion's quantifier and its student-to-animal map. *)
From Coq Require Import List.
Require Coq_book_ontology.
Import ListNotations.
Module Book := Coq_book_ontology.

Inductive sort := Student | Animal | Stone.
Record model := {
  students : Set;
  animals : Set;
  stones : Set;
  as_animal : students -> animals
}.
Definition domain (m : model) (x : sort) : Set :=
  match x with Student => students m | Animal => animals m | Stone => stones m end.
Inductive sub : sort -> sort -> Type :=
  | same_sort (x : sort) : sub x x
  | student_animal : sub Student Animal.
Definition coerce (m : model) {x y} (f : sub x y) : domain m x -> domain m y :=
  match f in sub a b return domain m a -> domain m b with
  | same_sort _ => fun u => u
  | student_animal => as_animal m
  end.

(* Table 7.3. A noun category carries its selected lexical sort, so
   applying "every" to a noun also fixes the domain of the expected VP. *)
Inductive cat := CN (x : sort) | DetEvery | VP (x : sort) | NeedsVP (x : sort) | Snt.
Definition meaning (m : model) k : Type :=
  match k with
  | CN _ => unit
  | DetEvery => forall x : sort, (domain m x -> Prop) -> Prop
  | VP x => domain m x -> Prop
  | NeedsVP x => (domain m x -> Prop) -> Prop
  | Snt => Prop
  end.
Inductive token := every | noun (x : sort) | walks.
Inductive phrase : cat -> Type :=
  | det : phrase DetEvery
  | cn (x : sort) : phrase (CN x)
  | walk : phrase (VP Animal)
  | apply_pi (x : sort) : phrase DetEvery -> phrase (CN x) -> phrase (NeedsVP x)
  | restrict_vp (x y : sort) : sub x y -> phrase (VP y) -> phrase (VP x)
  | apply_right (x : sort) : phrase (NeedsVP x) -> phrase (VP x) -> phrase Snt.
Fixpoint denote (m : model) {k} (p : phrase k) (walking : animals m -> Prop) : meaning m k :=
  match p in phrase c return meaning m c with
  | det => fun x => Book.all (domain m x)
  | cn _ => tt
  | walk => walking
  | apply_pi x d _ => denote m d walking x
  | restrict_vp _ _ c q => fun u => denote m q walking (coerce m c u)
  | apply_right _ q v => denote m q walking (denote m v walking)
  end.
Fixpoint words {k} (p : phrase k) : list token :=
  match p with
  | det => [every] | cn x => [noun x] | walk => [walks]
  | apply_pi _ d x => words d ++ words x
  | restrict_vp _ _ _ q => words q
  | apply_right _ q v => words q ++ words v
  end.
Definition walk_for x : option (phrase (VP x)) :=
  match x as u return option (phrase (VP u)) with
  | Student => Some (restrict_vp Student Animal student_animal walk)
  | Animal => Some walk
  | Stone => None
  end.
Definition parse (ws : list token) : option (phrase Snt) :=
  match ws with
  | [every; noun x; walks] =>
      option_map (apply_right x (apply_pi x det (cn x))) (walk_for x)
  | _ => None
  end.
Definition table_tree :=
  apply_right Student (apply_pi Student det (cn Student))
    (restrict_vp Student Animal student_animal walk).

Definition table_interpretation_statement : Prop :=
  forall (m : model) (walking : animals m -> Prop),
    exists tree, parse [every; noun Student; walks] = Some tree /\
      words tree = [every; noun Student; walks] /\
      (denote m tree walking <-> forall x : students m, walking (as_animal m x)).
Definition parse_and_linearize_statement : Prop :=
  forall ws tree, parse ws = Some tree -> words tree = ws.

Definition book_model := Build_model Book.Student Book.Animal unit
  (fun x => Book.ha (Book.sh1 x)).
Example table_in_the_original_ontology :
  forall walking : Book.Animal -> Prop,
  denote book_model table_tree walking <->
    Book.all Book.Student (fun x => walking (Book.ha (Book.sh1 x))).
Proof. intro walking. reflexivity. Qed.
Example printed_word_order :
  parse [every; noun Student; walks] = Some table_tree /\
  words table_tree = [every; noun Student; walks].
Proof. split; reflexivity. Qed.

(* Our finite model and controls for order and selectional restrictions. *)
Inductive creature := Pupil (who : bool) | OtherAnimal.
Definition school := Build_model bool creature unit Pupil.
Definition pupils_walk a := match a with Pupil _ => True | OtherAnimal => False end.
Example restricting_the_subject_changes_the_truth_value :
  denote school table_tree pupils_walk /\
  ~ denote school (apply_right Animal (apply_pi Animal det (cn Animal)) walk) pupils_walk.
Proof. split; [intro pupil; exact I | intro h; exact (h OtherAnimal)]. Qed.
Example word_order_and_sort_mismatch :
  parse [noun Student; every; walks] = None /\
  parse [every; noun Stone; walks] = None /\ ~ inhabited (sub Stone Animal).
Proof. split; [reflexivity|]. split; [reflexivity | intros [f]; inversion f]. Qed.

(* Section 7.3, pp. 170-171, (7.51)-(7.54). These two entries model
   which readings an order licenses. The book leaves the relative-clause
   parse implicit. The finite sky and the word lists below are ours. *)
Inductive head := student | stars.
Inductive order := prenominal | postnominal.
Inductive adjective : head -> Type :=
  | diligent : adjective student
  | visible : adjective stars.
Inductive lexeme := student_word | diligent_word | who_word | is_word
                  | stars_word | visible_word.
Definition surface {h} (a : adjective h) (o : order) : list lexeme :=
  match a, o with
  | diligent, prenominal => [diligent_word; student_word]
  | diligent, postnominal => [student_word; who_word; is_word; diligent_word]
  | visible, prenominal => [visible_word; stars_word]
  | visible, postnominal => [stars_word; visible_word]
  end.
Inductive reading := plain | at_stage.
Definition readings {h} (a : adjective h) (o : order) : list reading :=
  match a, o with
  | diligent, _ => [plain]
  | visible, prenominal => [plain; at_stage]
  | visible, postnominal => [at_stage]
  end.
Definition qualifies {A : Type} (pred : A -> Prop) (stage : Prop -> Prop)
  (r : reading) (x : A) :=
  match r with plain => pred x | at_stage => stage (pred x) end.
Definition modified_noun {A : Type} (pred : A -> Prop) (stage : Prop -> Prop)
  (r : reading) := {x : A | qualifies pred stage r x}.

Example diligent_has_one_reading_in_both_orders :
  surface diligent prenominal <> surface diligent postnominal /\
  readings diligent prenominal = [plain] /\ readings diligent postnominal = [plain].
Proof. split; [discriminate|]. split; reflexivity. Qed.
Example visible_allows_both_readings_before_the_noun :
  readings visible prenominal = [plain; at_stage] /\ readings visible postnominal = [at_stage].
Proof. split; reflexivity. Qed.

Inductive sky := clear | clouded.
Definition current_sky (s : sky) (p : Prop) := s = clear /\ p.
Definition star_visible_in_principle (_ : unit) := True.
Example a_clouded_sky_separates_the_two_readings :
  inhabited (modified_noun star_visible_in_principle (current_sky clouded) plain) /\
  ~ inhabited (modified_noun star_visible_in_principle (current_sky clouded) at_stage).
Proof.
  split.
  - constructor. exists tt. exact I.
  - intros [[s [impossible _]]]. discriminate.
Qed.
Example the_same_star_can_satisfy_the_stage_reading :
  inhabited (modified_noun star_visible_in_principle (current_sky clear) at_stage).
Proof. constructor. exists tt. split; [reflexivity|exact I]. Qed.
