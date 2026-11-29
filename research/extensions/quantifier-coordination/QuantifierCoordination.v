(* Statement checkpoint. Barwise & Cooper (1981), pp. 166, 169-171,
   178-179, 183-184, 209-210; Partee & Rooth (Jan. 1982), pp. 7-8.
   See SPEC.md for the provenance of each proposed result. *)
From Coq Require Import List Bool Arith.
Require Import model_theoretic.GQ_Properties.
Import ListNotations.
Module G := GQ_Properties.

Section FixedUniverse.
Context {U : Type}.
Variable E : list U.
Definition distributes (q : @G.quantifier U) :=
  forall X Y, q (G.inter X Y) = (q X && q Y).
Definition normalized (q : @G.quantifier U) :=
  q G.full = true /\ q G.empty = false.
(* Barwise & Cooper, §4.6 and Appendix C: nonemptiness is required
   separately when the principal filter is to be a proper sieve. *)
Definition generates (B : @G.eset U) (q : @G.quantifier U) :=
  forall X, q X = true <-> G.sub E B X.
Definition nonempty (B : @G.eset U) :=
  exists x, In x E /\ B x = true.

Variable dec : forall x y : U, {x = y} + {x <> y}.
Definition omit (a x : U) := if dec x a then false else true.
Definition kernel (q : @G.quantifier U) (a : U) := negb (q (omit a)).
Definition swap (a b x : U) :=
  if dec x a then b else if dec x b then a else x.
Definition anonymous (q : @G.quantifier U) :=
  forall a b, In a E -> In b E -> forall X, q (fun x => X (swap a b x)) = q X.

Definition classification_statement : Prop :=
  forall q : @G.quantifier U, G.ExtQ E q -> normalized q ->
  (distributes q <-> exists B, nonempty B /\ generates B q).
Definition reconstruction_statement : Prop :=
  forall q : @G.quantifier U, G.ExtQ E q -> normalized q -> distributes q ->
    nonempty (kernel q) /\ generates (kernel q) q /\
    forall B, generates B q -> G.eqset E B (kernel q).
Definition anonymous_statement : Prop :=
  forall q : @G.quantifier U, G.ExtQ E q -> normalized q -> anonymous q ->
  (distributes q <-> forall X, q X = G.every E G.full X).

(* For a noun restriction inside a larger universe, only permutations
   of the individuals in that restriction need be observed. *)
Definition anonymous_on (A : @G.eset U) (q : @G.quantifier U) :=
  forall a b, In a E -> In b E -> A a = true -> A b = true ->
    forall X, q (fun x => X (swap a b x)) = q X.
Definition restricted_universal_statement : Prop :=
  forall A (q : @G.quantifier U), G.ExtQ E q -> normalized q ->
  G.LivesOnQ q A -> anonymous_on A q ->
  (distributes q <-> forall X, q X = G.every E A X).

(* C2 is about the source's lives-on condition. C3 applies at each
   restrictor where the determiner denotes and lives on that restrictor. *)
Definition source_C2_statement : Prop :=
  forall (q : @G.quantifier U) B A, generates B q ->
    (G.LivesOnQ q A <-> G.sub E B A).
Definition partial_D := @G.eset U -> option (@G.quantifier U).
Definition source_C3_statement : Prop :=
  forall (d : partial_D),
  (forall A q, d A = Some q -> G.LivesOnQ q A) ->
  (forall A q, d A = Some q -> exists B, nonempty B /\ generates B q) ->
  forall A q, d A = Some q -> q A = true.
End FixedUniverse.

(* S5(d)/S9: partiality belongs to applying a determiner to a noun.
   The lexical guard is shared by the two occurrences under coordination. *)
Definition both_np {U : Type} (E : list U) (A : @G.eset U) :
    option (@G.quantifier U) :=
  if Nat.eqb (G.card E A) 2 then Some (G.every E A) else None.
Definition apply_np {U : Type} (noun : option (@G.quantifier U)) (X : @G.eset U) :=
  option_map (fun q => q X) noun.
(* S11's discussion on p. 171 suggests Kleene as an optional convention.
   Strong Kleene is our explicit choice for mixed defined/undefined inputs. *)
Definition kleene_and (p q : option bool) : option bool :=
  match p, q with
  | Some false, _ | _, Some false => Some false
  | Some true, Some true => Some true
  | _, _ => None
  end.
Definition shared_reading {U : Type} (noun : option (@G.quantifier U)) X Y :=
  apply_np noun (G.inter X Y).
Definition separate_reading {U : Type} (noun : option (@G.quantifier U)) X Y :=
  kleene_and (apply_np noun X) (apply_np noun Y).

Definition partial_lifting_statement : Prop :=
  forall (U : Type) (noun : option (@G.quantifier U)),
  (forall X Y, shared_reading noun X Y = separate_reading noun X Y) <->
  (forall q, noun = Some q -> distributes q).
Definition both_outcome_statement : Prop :=
  forall (U : Type) (E : list U) (A X Y : @G.eset U),
  let noun := both_np E A in
  shared_reading noun X Y = separate_reading noun X Y /\
  (shared_reading noun X Y = None <-> G.card E A <> 2) /\
  (shared_reading noun X Y = Some true <->
      G.card E A = 2 /\ G.sub E A X /\ G.sub E A Y).
Definition both_cardinality_statement : Prop :=
  forall (U : Type) (E : list U) (A : @G.eset U), NoDup E ->
  (G.card E A = 2 <->
   exists a b, a <> b /\ forall x, (In x E /\ A x = true) <-> x = a \/ x = b).

Definition both_lexical_statement : Prop :=
  forall (U : Type) (E : list U) (A : @G.eset U) q,
  both_np E A = Some q ->
    nonempty E A /\ generates E A q /\ G.LivesOnQ q A /\ q A = true.
Definition every_hypotheses_statement : Prop :=
  forall (U : Type) (dec : forall x y : U, {x = y} + {x <> y})
    (E : list U) (A : @G.eset U), nonempty E A ->
    let q := G.every E A in
    G.ExtQ E q /\ normalized q /\ G.LivesOnQ q A /\ anonymous_on E dec A q /\ distributes q.

(* Our finite models. 0 = trout, 1 = perch, 2 = bream. *)
Definition fishery := [0; 1; 2].
Definition first_two := G.mk [0; 1].
Definition last_two := G.mk [1; 2].
Definition all_fish := @G.full nat.
Example majority_separation :
  shared_reading (Some (G.more_than_half fishery all_fish)) first_two last_two = Some false /\
  separate_reading (Some (G.more_than_half fishery all_fish)) first_two last_two = Some true.
Proof. split; reflexivity. Qed.
Example existential_separation :
  shared_reading (Some (G.some fishery all_fish)) (G.mk [0]) (G.mk [1]) = Some false /\
  separate_reading (Some (G.some fishery all_fish)) (G.mk [0]) (G.mk [1]) = Some true.
Proof. split; reflexivity. Qed.
Example both_two_true :
  shared_reading (both_np fishery first_two) first_two all_fish = Some true /\
  separate_reading (both_np fishery first_two) first_two all_fish = Some true.
Proof. split; reflexivity. Qed.
Example both_two_false :
  shared_reading (both_np fishery first_two) first_two last_two = Some false /\
  separate_reading (both_np fishery first_two) first_two last_two = Some false.
Proof. split; reflexivity. Qed.
Example both_three_undefined :
  shared_reading (both_np fishery all_fish) first_two last_two = None /\
  separate_reading (both_np fishery all_fish) first_two last_two = None.
Proof. split; reflexivity. Qed.
Example repeated_entry_overcounts :
  shared_reading (both_np [0;0] all_fish) all_fish all_fish = Some true /\
  shared_reading (both_np [0] all_fish) all_fish all_fish = None.
Proof. split; reflexivity. Qed.

Definition only_trout (X : @G.eset nat) := X 0.
Example asymmetric_generator_preserves :
  normalized only_trout /\ distributes only_trout /\
  ~ anonymous fishery Nat.eq_dec only_trout.
Proof.
  split; [split; reflexivity |]. split; [intros X Y; reflexivity |].
  intro H. specialize (H 0 1 ltac:(now left) ltac:(right; now left) (G.mk [0])).
  discriminate.
Qed.
Example mixed_kleene_outcome : kleene_and (Some false) None = Some false.
Proof. reflexivity. Qed.
