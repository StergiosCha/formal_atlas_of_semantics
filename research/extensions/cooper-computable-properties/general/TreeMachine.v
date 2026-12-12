From Coq Require Import List Arith Bool Lia.
From General Require Export Trees.
Import ListNotations.

Inductive instruction :=
| Stop (src:nat) | Return (literal:tree)
| SetTree (dst:nat) (literal:tree) (next:nat)
| Pair (dst left right next:nat)
| Split (src left_dst right_dst on_leaf on_node:nat)
| Inc (reg next:nat) | Dec (reg on_zero on_pos:nat).
Definition program := list instruction.
Definition registers := nat -> tree.
Definition update (s:registers) (reg:nat) (value:tree) : registers :=
  fun k => if k =? reg then value else s k.
Definition initial (x:tree) : registers := fun k => if k =? 0 then x else leaf 0.
Inductive transition := finished (y:tree) | next (pc:nat) (s:registers) | stuck.
Definition step (p:program) pc (s:registers) :=
  match nth_error p pc with
  | None => stuck
  | Some (Stop r) => finished (s r)
  | Some (Return x) => finished x
  | Some (SetTree r x j) => next j (update s r x)
  | Some (Pair d a b j) => next j (update s d (node (s a) (s b)))
  | Some (Split a d e z j) => match s a with
    | leaf _ => next z s | node x y => next j (update (update s d x) e y) end
  | Some (Inc r j) => match s r with
    | leaf n => next j (update s r (leaf (S n))) | node _ _ => stuck end
  | Some (Dec r z j) => match s r with
    | leaf 0 => next z s | leaf (S n) => next j (update s r (leaf n))
    | node _ _ => stuck end
  end.
Fixpoint run fuel p pc s :=
  match fuel with
  | 0 => None
  | S f => match step p pc s with
    | finished x => Some x | next j t => run f p j t | stuck => None end
  end.
Definition execute fuel p x := run fuel p 0 (initial x).
Definition halts p x y := exists fuel, execute fuel p x = Some y.

Definition quote_instruction i :=
  match i with
  | Stop s => node (leaf 0) (leaf s)
  | Return x => node (leaf 1) x
  | SetTree d x j => node (leaf 2) (node (leaf d) (node x (leaf j)))
  | Pair d a b j => node (leaf 3) (node (leaf d) (node (leaf a) (node (leaf b) (leaf j))))
  | Split a d e z j => node (leaf 4) (node (leaf a) (node (leaf d) (node (leaf e) (node (leaf z) (leaf j)))))
  | Inc r j => node (leaf 5) (node (leaf r) (leaf j))
  | Dec r z j => node (leaf 6) (node (leaf r) (node (leaf z) (leaf j)))
  end.
Definition read_instruction t :=
  match t with
  | node (leaf 0) (leaf s) => Some (Stop s)
  | node (leaf 1) x => Some (Return x)
  | node (leaf 2) (node (leaf d) (node x (leaf j))) => Some (SetTree d x j)
  | node (leaf 3) (node (leaf d) (node (leaf a) (node (leaf b) (leaf j)))) => Some (Pair d a b j)
  | node (leaf 4) (node (leaf a) (node (leaf d) (node (leaf e) (node (leaf z) (leaf j))))) => Some (Split a d e z j)
  | node (leaf 5) (node (leaf r) (leaf j)) => Some (Inc r j)
  | node (leaf 6) (node (leaf r) (node (leaf z) (leaf j))) => Some (Dec r z j)
  | _ => None end.
Fixpoint quote (p:program) := match p with
  | [] => leaf 0 | i::tail => node (quote_instruction i) (quote tail) end.
Fixpoint unquote t := match t with
  | leaf 0 => Some [] | node a b => match read_instruction a, unquote b with
    | Some i, Some tail => Some (i::tail) | _, _ => None end
  | _ => None end.

Definition round_trip_statement := forall p, unquote (quote p) = Some p.
Definition deterministic_statement := forall p x y z, halts p x y -> halts p x z -> y=z.
Definition increasing_fuel_statement := forall f g p pc s x,
 f<=g -> run f p pc s=Some x -> run g p pc s=Some x.

Definition self_store p := node (leaf 0) (quote p).
Definition inspect_source : program := [Split 0 1 2 1 2; Stop 0; Stop 2].
Example read_own_source : execute 2 inspect_source (self_store inspect_source) = Some (quote inspect_source).
Proof. reflexivity. Qed.
Definition select_third : program := [Split 0 1 2 3 1; Split 2 3 4 3 2; Stop 4].
Example inspect_third : execute 3 select_third (node (leaf 8) (node (leaf 9) (leaf 10))) = Some (leaf 10).
Proof. reflexivity. Qed.
Definition wrap_field : program := [Split 0 1 2 4 1; SetTree 3 (leaf 11) 2; Pair 0 3 2 3; Stop 0].
Example wrap_second : execute 4 wrap_field (node (leaf 7) (leaf 8)) = Some (node (leaf 11) (leaf 8)).
Proof. reflexivity. Qed.
Example constant_tree t : execute 1 [Return t] (leaf 0) = Some t.
Proof. reflexivity. Qed.

Theorem quote_roundtrip : round_trip_statement.
Proof.
  intro p. induction p as [|i p IH]; [reflexivity|]. cbn [quote unquote].
  destruct i; cbn [quote_instruction read_instruction]; now rewrite IH.
Qed.
Theorem quote_injective p q : quote p = quote q -> p=q.
Proof. intro H; apply (f_equal unquote) in H; now rewrite !quote_roundtrip in H; injection H. Qed.
Theorem increasing_fuel : increasing_fuel_statement.
Proof.
  intros f. induction f as [|f IH]; intros g p pc s x bound H; [discriminate|].
  destruct g as [|g]; [lia|]. cbn in H |- *.
  destruct (step p pc s); try discriminate; [exact H|].
  eapply IH; [lia|exact H].
Qed.
Theorem deterministic : deterministic_statement.
Proof.
  intros p x y z [f E] [g F]. unfold execute in E,F.
  destruct (Nat.le_ge_cases f g) as [B|B].
  - pose proof (increasing_fuel _ _ _ _ _ _ B E). congruence.
  - pose proof (increasing_fuel _ _ _ _ _ _ B F). congruence.
Qed.
