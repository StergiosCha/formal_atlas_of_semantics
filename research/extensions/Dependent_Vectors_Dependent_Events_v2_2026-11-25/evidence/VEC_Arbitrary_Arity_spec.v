(* Statement checkpoint. Rocq 8.20.1. All constructions in this file are ours.
   Chatzikyriakidis & Luo, CSLP 2012 (2013), sec. 3.3 (32)-(39), author
   pp. 10-12: vectors of participants. Chatzikyriakidis & Luo 2020,
   sec. 7.2, pp. 159-161: participant-dependent events. Ben-Avi & Winter,
   sec. 3.4, author pp. 12-14: group predicates are additional semantic input.
   This file studies the distinct problem of tabulating relation arguments.
   The uses of "most" below refer to Sundholm 1989, pp. 7-8, (23).
   No general proof is supplied at the statement checkpoint. *)
From Coq Require Import Lists.List Vectors.Vector Vectors.Fin Arith.PeanoNat.
Require mtt_ranta.Ranta_GQ.
Import ListNotations.
Module V := Vector.

(* Arguments may differ in arity. The table for arity zero has one bit
   even on the empty domain, as there is exactly one empty tuple. *)
Fixpoint arguments (D Y : Type) (arities : list nat) : Type :=
  match arities with
  | [] => unit
  | r :: rs => ((V.t D r -> Y) * arguments D Y rs)%type
  end.
Fixpoint table (n r : nat) : Type :=
  match r with 0 => bool | S k => V.t (table n k) n end.
Fixpoint tables (n : nat) (s : list nat) : Type :=
  match s with [] => unit | r :: rs => (table n r * tables n rs)%type end.

Fixpoint write_table {D n} (roster : V.t D n) (r : nat)
    : (V.t D r -> bool) -> table n r :=
  match r return (V.t D r -> bool) -> table n r with
  | 0 => fun test => test (V.nil D)
  | S k => fun test => V.map (fun x =>
      write_table roster k (fun rest => test (V.cons D x k rest))) roster
  end.
Fixpoint read_cell {D n} (index : D -> Fin.t n) (r : nat)
    : table n r -> V.t D r -> bool :=
  match r return table n r -> V.t D r -> bool with
  | 0 => fun bit _ => bit
  | S k => fun rows xs =>
      read_cell index k (V.nth rows (index (V.hd xs))) (V.tl xs)
  end.
Fixpoint encode {D n} (roster : V.t D n) (s : list nat)
    : arguments D bool s -> tables n s :=
  match s with
  | [] => fun _ => tt
  | r :: rs => fun a => (write_table roster r (fst a), encode roster rs (snd a))
  end.
Fixpoint decode {D n} (index : D -> Fin.t n) (s : list nat)
    : tables n s -> arguments D Prop s :=
  match s with
  | [] => fun _ => tt
  | r :: rs => fun t =>
      (fun xs => read_cell index r (fst t) xs = true, decode index rs (snd t))
  end.
Fixpoint agrees {D} (s : list nat) : arguments D Prop s -> arguments D Prop s -> Prop :=
  match s with
  | [] => fun _ _ => True
  | r :: rs => fun a b => (forall xs, fst a xs <-> fst b xs) /\ agrees rs (snd a) (snd b)
  end.
Fixpoint represents {D} (s : list nat) : arguments D bool s -> arguments D Prop s -> Prop :=
  match s with
  | [] => fun _ _ => True
  | r :: rs => fun b a =>
      (forall xs, fst b xs = true <-> fst a xs) /\ represents rs (snd b) (snd a)
  end.
Definition extensional {D s} (q : arguments D Prop s -> Prop) :=
  forall a b, agrees s a b -> (q a <-> q b).

(* V1. A right inverse on individuals suffices for reading back their
   tuples. Extensional Q can be noncomputable. No functional extensionality. *)
Definition finite_quantifier_statement : Prop :=
  forall D n (roster : V.t D n) (index : D -> Fin.t n),
    (forall x, V.nth roster (index x) = x) ->
    forall s (q : arguments D Prop s -> Prop), extensional q ->
    forall b a, represents s b a ->
        (q a <-> q (decode index s (encode roster s b))).

(* V2. Conversely, to recover every bit of an arbitrary stored table,
   also cover the slots. Compare at slot tuples, without equality of functions. *)
Definition slot_roundtrip_statement : Prop :=
  forall D n (roster : V.t D n) (index : D -> Fin.t n),
    (forall i, index (V.nth roster i) = i) ->
    forall r (t : table n r) (slots : V.t (Fin.t n) r),
      read_cell (fun i => i) r (write_table roster r (read_cell index r t)) slots =
      read_cell (fun i => i) r t slots.

Definition det (D : Type) := (D -> Prop) -> (D -> Prop) -> Prop.
Definition select_witness {D} (q : det D) (a b : D -> Prop) :=
  exists g : D -> Prop, (forall x, g x -> a x /\ b x) /\ q a g.
(* V3. Here groups are predicates. Listing one as a finite vector also
   needs enumerability of that group. No such extraction is implicit. *)
Definition selection_boundary_statement : Prop :=
  forall D (q : det D),
    (forall a b, q a b <-> select_witness q a b) <->
    ((forall a b, q a b <-> q a (fun x => a x /\ b x)) /\
     (forall a (b c : D -> Prop), (forall x, b x -> c x) -> q a b -> q a c)).

(* V4. O records JOINT spatial configurations admitted by a participant
   tuple. This is true of any set of configurations, including paths.
   The backwards direction tests a singleton configuration. *)
Definition spatial {X Z : Type} (o : X -> Z -> Prop) (r : Z -> Prop) x :=
  exists z, o x z /\ r z.
Definition geometry_observations_statement : Prop :=
  forall X Z (o p : X -> Z -> Prop),
    (forall x z, o x z <-> p x z) <->
    (forall r x, spatial o r x <-> spatial p r x).

Definition people := V.of_list [false; true].
Definition position (b : bool) : Fin.t 2 := if b then Fin.FS Fin.F1 else Fin.F1.
Definition unary (f : bool -> bool) (xs : V.t bool 1) := f (V.hd xs).
Definition binary (f : bool -> bool -> bool) (xs : V.t bool 2) :=
  f (V.hd xs) (V.hd (V.tl xs)).
Definition mixed : arguments bool bool [1;1;2] :=
  (unary (fun _ => true), (unary (fun _ => true),
   (binary (fun a b => andb (negb a) b), tt))).
Definition edge := fst (snd (snd (decode position [1;1;2] (encode people [1;1;2] mixed)))).
Example mixed_signature_direction :
  edge (V.of_list [false;true]) /\ ~ edge (V.of_list [true;false]).
Proof. split; [reflexivity | discriminate]. Qed.
Example diagonal_is_addressable :
  read_cell position 2 (write_table people 2 (binary Bool.eqb)) (V.of_list [true;true]) = true.
Proof. reflexivity. Qed.
Example ternary_order_matters :
  let t := write_table people 3 (fun xs => V.hd (V.tl xs)) in
  read_cell position 3 t (V.of_list [false;true;false]) = true /\
  read_cell position 3 t (V.of_list [true;false;false]) = false.
Proof. split; reflexivity. Qed.
Example nullary_on_empty_domain :
  write_table (V.nil Empty_set) 0 (fun _ => true) = true.
Proof. reflexivity. Qed.
(* The two unary restrictors give people and stations, using separate
   argument slots on the same two labels. Here both restrictors are full.
   These are the two possible bijections of two labels. *)
Definition match_two (a : arguments bool Prop [1;1;2]) : Prop :=
  let students := fst a in let stations := fst (snd a) in
  let near := fst (snd (snd a)) in
  students (V.of_list [false]) /\ students (V.of_list [true]) /\
  stations (V.of_list [false]) /\ stations (V.of_list [true]) /\
  ((near (V.of_list [false;false]) /\ near (V.of_list [true;true])) \/
   (near (V.of_list [false;true]) /\ near (V.of_list [true;false]))).
Definition identity_layout : arguments bool bool [1;1;2] :=
  (unary (fun _ => true), (unary (fun _ => true), (binary Bool.eqb, tt))).
Example matching_after_decode :
  match_two (decode position [1;1;2] (encode people [1;1;2] identity_layout)) /\
  ~ match_two (decode position [1;1;2] (encode people [1;1;2] mixed)).
Proof. vm_compute; intuition discriminate. Qed.
Example duplicate_roster_loses_a_person :
  let ro := V.of_list [false;false] in
  read_cell position 1 (write_table ro 1 (unary (fun x => x))) (V.of_list [true]) = false.
Proof. reflexivity. Qed.
Example inverse_laws_for_two_people :
  (forall x, V.nth people (position x) = x) /\
  (forall i, position (V.nth people i) = i).
Proof.
  split; [intros []; reflexivity | ].
  intro i.
  refine (Fin.caseS' i (fun s => position (V.nth people s) = s) eq_refl _). intro j.
  refine (Fin.caseS' j (fun s => position (V.nth people (Fin.FS s)) = Fin.FS s) eq_refl _).
  intro k. exact (Fin.case0 (fun s => position (V.nth people (Fin.FS (Fin.FS s))) = Fin.FS (Fin.FS s)) k).
Qed.
Example same_atlas_majority_for_three_of_four :
  @mtt_ranta.Ranta_GQ.most_c nat [0;1;2;3] (fun x => Nat.ltb x 3).
Proof. cbv; repeat constructor. Qed.
