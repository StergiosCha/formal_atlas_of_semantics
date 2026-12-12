(* A computation model for ONE property arrow. Inputs are records with
   a natural individual and an optional natural data field. Distinct program
   texts may compute the same function. Totality is a semantic condition. *)
From Coq Require Import List Bool Arith Lia Arith.Cantor.
Import ListNotations.

Inductive instruction :=
| Halt (answer : bool)
| Increment (reg target : nat)
| Decrement (reg if_zero if_positive : nat).
Definition program := list instruction.
Definition instruction_number i :=
  match i with
  | Halt b => if b then 1 else 0
  | Increment r j => 2 + 2 * Cantor.to_nat (r,j)
  | Decrement r z j => 3 + 2 * Cantor.to_nat (r,Cantor.to_nat (z,j))
  end.
Fixpoint program_number (p : program) :=
  match p with
  | [] => 0
  | i::tail => S (Cantor.to_nat (instruction_number i,program_number tail))
  end.

Record input := { individual : nat; content : option nat }.
Definition store p := {| individual := 0; content := Some (program_number p) |}.
Definition registers := nat -> nat.
Definition initial r : registers := fun k =>
  match k with
  | 0 => individual r
  | 1 => match content r with None => 0 | Some n => S n end
  | _ => 0
  end.
Definition update (s : registers) reg value : registers :=
  fun k => if k =? reg then value else s k.

Inductive transition := Finished (answer : bool) | Next (pc : nat) (s : registers) | Stuck.
Definition step (p : program) pc s :=
  match nth_error p pc with
  | Some (Halt b) => Finished b
  | Some (Increment k j) => Next j (update s k (S (s k)))
  | Some (Decrement k z j) =>
      match s k with 0 => Next z s | S n => Next j (update s k n) end
  | None => Stuck
  end.
Fixpoint run fuel p pc s : option bool :=
  match fuel with
  | 0 => None
  | S rest => match step p pc s with
    | Finished b => Some b | Next j t => run rest p j t | Stuck => None end
  end.
Definition halts p r b := exists fuel, run fuel p 0 (initial r) = Some b.
Definition total p := forall r, exists b, halts p r b.
Definition realizes (p : program) (g : input -> bool -> Prop) :=
  total p /\ forall r b, halts p r b <-> g r b.
Definition function_graph (g : input -> bool -> Prop) :=
  forall r, exists b, g r b /\ forall b', g r b' -> b' = b.

(* The predicate and graph are the two branches used in the existing
   CooperFullFunctionSpace.no_full_function_space, now at concrete types. *)
Definition diagonal_test r := exists p, r = store p /\ total p /\ halts p r false.
Definition diagonal r b :=
  (diagonal_test r /\ b = true) \/ (~ diagonal_test r /\ b = false).
Definition constant b : program := [Halt b].
Definition diverge : program := [Increment 2 0].
Definition has_code : program := [Decrement 1 1 2; Halt false; Halt true].
Definition bare i := {| individual := i; content := None |}.

Definition numbering_injective_statement : Prop :=
  forall p q, program_number p = program_number q -> p = q.
Definition computation_model_statement : Prop :=
  (forall p, total p -> realizes p (halts p) /\ function_graph (halts p)) /\
  (forall p q, store p = store q -> p = q) /\
  (forall p, total p -> exists b, halts p (store p) b) /\
  (forall b, total (constant b)) /\
  (forall r, ~ exists b, halts diverge r b).
Definition diagonal_exclusion_statement : Prop :=
  (forall (em : forall P : Prop, P \/ ~ P), function_graph diagonal) /\
  ~ exists p, realizes p diagonal.
Definition inspects_storage_statement : Prop :=
  forall r, halts has_code r (match content r with Some _ => true | None => false end).
Definition same_graph_different_objects_statement : Prop :=
  exists p q, p <> q /\ store p <> store q /\ total p /\ total q /\
    forall r b, halts p r b <-> halts q r b.

(* A different catalogue admits just the constant-false program. Its
   external diagonal is decidable by a program that is outside the catalogue.
   The code for [Halt false] is 1, presented to register 1 as S 1. *)
Definition small_test r :=
  exists p, r = store p /\ p = constant false /\ halts p r false.
Definition small_diagonal r b :=
  (small_test r /\ b = true) \/ (~small_test r /\ b = false).
Definition small_decider : program :=
  [Decrement 0 1 5; Decrement 1 5 2; Decrement 1 5 3; Decrement 1 4 5;
   Halt true; Halt false].
Definition small_answer r :=
  match individual r, content r with 0, Some 1 => true | _, _ => false end.
Definition restricted_diagonal_statement : Prop :=
  realizes small_decider small_diagonal /\ ~ realizes (constant false) small_diagonal.

Example stored_program_test : run 2 has_code 0 (initial (store (constant false))) = Some true.
Proof. reflexivity. Qed.
Example bare_program_test : run 2 has_code 0 (initial (bare 0)) = Some false.
Proof. reflexivity. Qed.
Example small_diagonal_test :
  run 5 small_decider 0 (initial (store (constant false))) = Some true /\
  run 5 small_decider 0 (initial (bare 0)) = Some false.
Proof. split; reflexivity. Qed.
