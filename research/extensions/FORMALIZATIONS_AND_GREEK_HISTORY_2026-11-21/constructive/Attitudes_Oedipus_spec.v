(* Statement checkpoint, 21 Nov 2026. Ranta 1994, sections 7.4-7.6,
   pp. 151-155. Chatzikyriakidis and Luo 2017, pp. 74-75 (99)-(105).
   Chatzikyriakidis and Luo 2020, section 4.5.4, pp. 96-97 (4.73)-(4.79).
   The general statements are proposed review targets. The closed examples
   and the separate representation of object descriptions are ours. *)

(* Ranta p. 155 and the 2017 article (102)-(103). We restrict the
   conclusion to a proposition formed outside the agent's telescope.
   Later declarations may depend on the proof of an earlier declaration. *)
Inductive telescope : Type :=
| empty
| declare (premise : Prop) (rest : premise -> telescope).

Fixpoint bind_context (G : telescope) (P : Prop) : Prop :=
  match G with
  | empty => P
  | declare premise rest => forall u : premise, bind_context (rest u) P
  end.

(* The published 2017 formula (104) marks the actual-world conjunct with
   the global context. Context binding on closed input is our implementation
   of that marking. The book's (4.79) uses P(x) as its second conjunct. *)
Definition intention_2017 {E : Type} (global : telescope)
    (intentions : E -> telescope) (s : E) (P : Prop) : Prop :=
  bind_context (intentions s) P /\ bind_context global P.
Definition intention_2020 {E : Type} (collections : E -> Prop -> Prop)
    (s : E) (P : Prop) : Prop := collections s P /\ P.

Definition context_consequence_statement : Prop :=
  forall (G : telescope) (P Q : Prop),
    (P -> Q) -> bind_context G P -> bind_context G Q.

(* Our bridge for the printed operators: use the 2017 intention context
   itself as the membership rule and evaluate the fulfilled action in an
   empty global context. This is a specialization of the 2020 parameter. *)
Definition context_as_collection_statement : Prop :=
  forall (E : Type) (D : E -> telescope) (s : E) (P : Prop),
    intention_2017 empty D s P <->
    intention_2020 (fun h Q => bind_context (D h) Q) s P.

Section Substitution.
Variable Person : Type.
Variable married : Person -> Person -> Prop.
Variables oedipus son_of_laius jocaste mother_of_oedipus : Person.
Variable global : telescope.
Variable intentions : Person -> telescope.
Variable collections : Person -> Prop -> Prop.

(* Subject and object substitution in the common host scope. We leave
   each relevant identity as an ordinary premise, never a global axiom. *)
Definition subject_substitution_statement : Prop :=
  oedipus = son_of_laius ->
  (intention_2017 global intentions oedipus (married oedipus jocaste) <->
   intention_2017 global intentions son_of_laius (married son_of_laius jocaste)) /\
  (intention_2020 collections oedipus (married oedipus jocaste) <->
   intention_2020 collections son_of_laius (married son_of_laius jocaste)).

Definition object_substitution_statement : Prop :=
  jocaste = mother_of_oedipus ->
  (intention_2017 global intentions oedipus (married oedipus jocaste) <->
   intention_2017 global intentions oedipus (married oedipus mother_of_oedipus)) /\
  (intention_2020 collections oedipus (married oedipus jocaste) <->
   intention_2020 collections oedipus (married oedipus mother_of_oedipus)).

(* A different premise: logical equivalence of two proposition arguments.
   The displayed principle is sufficient, not asserted to be necessary for
   a particular collection. The entity identities above do not use it. *)
Definition equivalence_under_propext_statement : Prop :=
  (forall P Q : Prop, (P <-> Q) -> P = Q) ->
  forall (P Q : Prop), (P <-> Q) ->
    (intention_2020 collections oedipus P <-> intention_2020 collections oedipus Q).
End Substitution.

Module Oedipus.
(* Our two-person model of the two replacement tests (99)-(100),
   (4.73)-(4.74). Descriptions are kept only where explicitly typed. *)
Inductive person := king | queen.
Inductive subject_description := by_oedipus | by_son_of_laius.
Inductive object_description := by_jocaste | by_mother.
Definition subject_ref (_ : subject_description) := king.
Definition object_ref (_ : object_description) := queen.
Definition married (s o : person) : Prop :=
  match s, o with king, queen => True | _, _ => False end.
Definition action s d := married s (object_ref d).

(* One reported proposition as a premise, and a concrete collection over
   ordinary host propositions. Both source-level operators can now be run
   on the same descriptions after ordinary reference. *)
Definition context (_ : person) :=
  declare (married king queen) (fun _ => empty).
Definition collection (s : person) (P : Prop) := bind_context (context s) P.

Example ordinary_object_replacement :
  intention_2017 empty context king (action king by_jocaste) /\
  intention_2017 empty context king (action king by_mother) /\
  intention_2020 collection king (action king by_jocaste) /\
  intention_2020 collection king (action king by_mother).
Proof. cbv. tauto. Qed.

(* A diagnostic alternative supplied by us. The agent's entry retains the
   description of the object. Fulfilment still uses the ordinary referent. *)
Definition entered (s : person) (o : object_description) : Prop :=
  match s, o with king, by_jocaste => True | _, _ => False end.
Definition structured (name : subject_description) (d : object_description) :=
  entered (subject_ref name) d /\ action (subject_ref name) d.

Example structured_subject_and_object_test :
  subject_ref by_oedipus = subject_ref by_son_of_laius /\
  object_ref by_jocaste = object_ref by_mother /\
  structured by_oedipus by_jocaste /\
  structured by_son_of_laius by_jocaste /\
  action king by_mother /\ ~ structured by_oedipus by_mother.
Proof. cbv. tauto. Qed.

(* Can a collection on the ordinary proposition reproduce the enriched
   reading at both object descriptions? This example quantifies over every
   host collection in one fixed finite interpretation. *)
Example structured_reading_cannot_factor_here :
  ~ exists H : person -> Prop -> Prop,
      forall d, structured by_oedipus d <-> intention_2020 H king (action king d).
Proof.
  intros [H reflects].
  pose proof (proj1 (reflects by_jocaste) (conj I I)) as by_name.
  exact (proj1 (proj2 (reflects by_mother) by_name)).
Qed.
End Oedipus.

Module BeliefExample.
(* Our one-entry fragment of Ranta pp. 153-155. The labels permit literal
   inspection of what is entered. Binding the telescope expresses potential
   belief. Ranta's fuller ordering of actual givenness is outside this test. *)
Inductive label := saw | heard | saw_and_heard.
Definition listed (l : label) : Prop :=
  match l with saw_and_heard => True | _ => False end.
Definition content (vision hearing : bool) (l : label) : Prop :=
  match l with
  | saw => vision = true
  | heard => hearing = true
  | saw_and_heard => vision = true /\ hearing = true
  end.
Definition report v h := declare (content v h saw_and_heard) (fun _ => empty).
Example projection_from_one_entry :
  listed saw_and_heard /\ ~ listed saw /\
  (forall v h, bind_context (report v h) (content v h saw)) /\
  content true true saw_and_heard /\
  ~ bind_context empty (content false true saw).
Proof.
  split. { exact I. }
  split. { exact (fun impossible => impossible). }
  split. { intros v h pair. exact (proj1 pair). }
  split. { exact (conj eq_refl eq_refl). }
  discriminate.
Qed.
End BeliefExample.

Print context_consequence_statement.
Print context_as_collection_statement.
Print subject_substitution_statement.
Print object_substitution_statement.
Print equivalence_under_propext_statement.
Print Assumptions Oedipus.ordinary_object_replacement.
Print Assumptions Oedipus.structured_subject_and_object_test.
Print Assumptions Oedipus.structured_reading_cannot_factor_here.
Print Assumptions BeliefExample.projection_from_one_entry.
