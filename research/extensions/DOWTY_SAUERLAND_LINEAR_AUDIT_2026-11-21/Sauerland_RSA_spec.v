(* Sauerland, Scalar Implicatures in Complex Sentences. Corpus manuscript
   dated 6 Sept 2001, pp. 13-16, (36)-(43); published 2004. K is
   certainty on an information state. A secondary inference is licensed
   by compatibility with assertion and primaries across possible states.
   The rational listener comparison below is our cross-theory test. *)
From Coq Require Import List Bool QArith.
Require RSA.
Import ListNotations.

Fixpoint subsets {W : Type} (worlds : list W) : list (list W) :=
  match worlds with [] => [[]] | w::ws =>
    let tail := subsets ws in tail ++ map (cons w) tail end.
Definition certain {W} (state : list W) (claim : W -> bool) := forallb claim state.
Definition strict_alt {W} (worlds : list W) (assertion alt : W -> bool) :=
  forallb (fun w => implb (alt w) (assertion w)) worlds &&
  existsb (fun w => assertion w && negb (alt w)) worlds.
Definition admissible {W} (worlds : list W) (assertion : W -> bool)
    (alternatives : list (W -> bool)) (state : list W) :=
  match state with [] => false | _ =>
    certain state assertion &&
    forallb (fun alt => implb (strict_alt worlds assertion alt)
                             (negb (certain state alt))) alternatives end.
Definition secondary {W} (worlds : list W) (assertion : W -> bool)
    (alternatives : list (W -> bool)) (query : W -> bool) :=
  existsb (fun alt => forallb (fun w => Bool.eqb (alt w) (query w)) worlds) alternatives &&
  strict_alt worlds assertion query &&
  existsb (fun state => admissible worlds assertion alternatives state &&
                    certain state (fun w => negb (query w))) (subsets worlds).
(* Alternatives are compared extensionally on the listed worlds. *)
Inductive meal := peas_only | broccoli_only | both.
Inductive utterance := disj | peas | broccoli | conjn.
Definition meals := [peas_only;broccoli_only;both].
Definition utterances := [disj;peas;broccoli;conjn].
Definition means u w :=
  match u,w with disj,_ | peas,peas_only | peas,both | broccoli,broccoli_only
                     | broccoli,both | conjn,both => true | _,_ => false end.
Definition basic := secondary meals (means disj) (map means utterances).

Example weak_without_strong :
  admissible meals (means disj) (map means utterances) meals = true /\
  certain meals (means conjn) = false /\
  certain meals (fun w => negb (means conjn w)) = false.
Proof. repeat split; reflexivity. Qed.

Example exclusivity_license :
  map basic (map means utterances) = [false;false;false;true].
Proof. reflexivity. Qed.

Definition competence_statement : Prop := forall (W : Type) (state : list W) (p : W -> bool),
  (certain state p = true \/ certain state (fun w => negb (p w)) = true) ->
  certain state p = false -> certain state (fun w => negb (p w)) = true.

(* Embedded item (40)-(43). All entails some. The six worlds include the
   case neither disjunct holds, as well as all proper quantities. *)
Inductive quantity := no_peas | some_peas | all_peas.
Definition dinners := list_prod [no_peas;some_peas;all_peas] [false;true].
Inductive operator := either_food | pea_side | broccoli_side | both_foods.
Definition quantify stronger q :=
  match q with no_peas => false | some_peas => negb stronger | all_peas => true end.
Definition embedded (o : operator) (stronger : bool) (w : quantity * bool) :=
  let a := quantify stronger (fst w) in let b := snd w in
  match o with either_food => a || b | pea_side => a
             | broccoli_side => b | both_foods => a && b end.
Definition items := list_prod [either_food;pea_side;broccoli_side;both_foods] [false;true].
Definition alternatives := map (fun key => embedded (fst key) (snd key)) items.
Definition nested_secondary := secondary dinners (embedded either_food false) alternatives.
Example embedded_licensed :
  map nested_secondary alternatives =
    [false;false;false;true;false;false;true;true].
Proof. reflexivity. Qed.

(* The comparison conditions on Kai having at least one of the foods.
   The fully informed RSA speaker chooses among the four listed utterances.
   Uniform prior, equal positive cost weights, exponent 1. The epistemic
   assertion, alternatives and meal truth conditions use the same means. *)
Open Scope Q_scope.
Definition prior (_ : meal) := 1#3.
Definition cost (_ : utterance) := 1.
Definition posterior alpha := RSA.L1 meal utterance meals utterances means prior cost alpha.
Example exclusive_inference_positive_mass_for_both :
  basic (means conjn) = true /\ posterior 1%nat disj both == (5#33) /\
  posterior 1%nat disj peas_only == (14#33) /\
  posterior 1%nat disj broccoli_only == (14#33).
Proof. repeat split; reflexivity. Qed.

Definition positive_mass_statement : Prop := forall alpha,
  (0 < alpha)%nat -> 0 < posterior alpha disj both.
Print competence_statement. Print positive_mass_statement.
Print Assumptions weak_without_strong. Print Assumptions exclusivity_license.
Print Assumptions embedded_licensed. Print Assumptions exclusive_inference_positive_mass_for_both.

