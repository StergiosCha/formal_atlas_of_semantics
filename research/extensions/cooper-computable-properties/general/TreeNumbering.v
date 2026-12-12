(* An effective coding for crossing between finite trees and standard natural
   data. The decoder is total and detects validity. It is independent of
   register-code execution; the simulation uses numeric-leaf registers. *)
From Coq Require Import List Arith Bool Lia Arith.Cantor.
From General Require Import TreeMachine TreeSimulation.

Fixpoint tree_number t : nat :=
  match t with
  | leaf n => 2*n
  | node x y => S (2 * Cantor.to_nat (tree_number x,tree_number y))
  end.
Fixpoint read_number_fuel fuel n :=
  match fuel with
  | 0 => None
  | S f => if Nat.even n then Some (leaf (Nat.div2 n)) else
    let '(x,y) := Cantor.of_nat (Nat.div2 n) in
    match read_number_fuel f x,read_number_fuel f y with
    | Some a,Some b => Some (node a b) | _,_ => None end
  end.
Definition read_number n := read_number_fuel (S n) n.
Definition source_number p := tree_number (quote p).
Definition read_source n := match read_number n with
  | Some t => unquote t | None => None end.

Definition number_round_trip_statement := forall t, read_number (tree_number t)=Some t.
Definition source_number_statement := forall p, read_source (source_number p)=Some p.
Example finite_tree_code : tree_number (node (leaf 0) (leaf 0)) = 1.
Proof. reflexivity. Qed.
Example decode_example : read_number 1 = Some (node (leaf 0) (leaf 0)).
Proof. reflexivity. Qed.

Lemma even_twice n : Nat.even (2*n)=true.
Proof. rewrite Nat.even_mul; reflexivity. Qed.
Lemma even_twice_plus_one n : Nat.even (S(2*n))=false.
Proof. rewrite Nat.even_succ,Nat.odd_mul; reflexivity. Qed.
Lemma div2_twice_plus_one n : Nat.div2 (S (2*n))=n.
Proof. apply Nat.div2_succ_double. Qed.
Lemma number_bound : forall t fuel, tree_number t < fuel ->
 read_number_fuel fuel (tree_number t)=Some t.
Proof.
 induction t as [j|a A b B]; intros [|f] bound; [lia| |lia|].
 - cbn [read_number_fuel tree_number]. rewrite even_twice,Nat.div2_double. reflexivity.
 - cbn [tree_number] in bound. cbn [read_number_fuel tree_number].
   rewrite even_twice_plus_one,div2_twice_plus_one,Cantor.cancel_of_to.
   pose proof (Cantor.to_nat_non_decreasing (tree_number a) (tree_number b)).
   rewrite A,B; [reflexivity|lia|lia].
Qed.
Theorem number_round_trip : number_round_trip_statement.
Proof. intro t; apply number_bound; lia. Qed.
Theorem source_number_round_trip : source_number_statement.
Proof. intro p; unfold read_source,source_number; rewrite number_round_trip; apply quote_roundtrip. Qed.
Theorem numbering_injective a b : tree_number a=tree_number b -> a=b.
Proof. intro E. apply (f_equal read_number) in E; rewrite !number_round_trip in E. congruence. Qed.
