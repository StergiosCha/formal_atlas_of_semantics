(* Statement checkpoint. Castoriadis, Human Domains, pp. 378-385.
   Marking, partitions, admissible decompositions and identity need interpretations.
   The numbered conditions below state one such interpretation. All models and
   operations in this file are the formaliser's. See CONNECTION_SPEC.md. *)
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Module Conditions.
(* "Mark e in m" is a primitive binary relation here. The source also has a
   unary use of marking, which the five clauses below do not require. *)
Record Language (O P Cut : Type) := {
  magma : O -> Prop; ensemble : O -> Prop; nothing : O -> Prop;
  marked_in : O -> O -> Prop; contains : O -> P -> Prop;
  admissible : O -> Cut -> Prop; remainder : O -> Cut -> O
}.
Section Clauses.
Context {O P Cut : Type} (L : Language O P Cut).
Local Notation mag := (magma _ _ _ L).
Local Notation ens := (ensemble _ _ _ L).
Local Notation mark := (marked_in _ _ _ L).
Local Notation has := (contains _ _ _ L).
Definition M1 := forall m, mag m -> forall seen : list O,
  (forall e, In e seen -> ens e /\ mark e m) ->
  exists e, ens e /\ mark e m /\ ~ In e seen.
Definition M2 := forall m, mag m -> exists s, mag s /\ mark s m /\ s <> m.
(* A partition may have an arbitrary indexed collection of blocks, represented
   by a predicate on objects. Two distinct nonempty blocks are required. *)
Definition partitions_into_magmas (m : O) (blocks : O -> Prop) :=
  (exists a b, blocks a /\ blocks b /\ a <> b) /\
  (forall b, blocks b -> mag b /\ exists x, has b x) /\
  (forall x, has m x <-> exists b, blocks b /\ has b x) /\
  (forall a b x, blocks a -> blocks b -> has a x -> has b x -> a = b).
Definition M3 := forall m, mag m -> ~ exists blocks, partitions_into_magmas m blocks.
Definition M4 := forall m, mag m -> forall c, admissible _ _ _ L m c ->
  mag (remainder _ _ _ L m c).
Definition M5 := forall o, ~ mag o -> ens o \/ nothing _ _ _ L o.
Definition five_conditions_statement : Prop := M1 /\ M2 /\ M3 /\ M4 /\ M5.
End Clauses.
End Conditions.

Module Stages.
(* A model of restricted marking. Each stage exposes an entire countable
   row of distinct ensembles. The shared anchor prevents a disjoint partition.
   The residual model remembers precisely which older cells survived the cut. *)
Inductive Point := anchor | cell (row column : nat).
Record Region := region { stage : nat; older : nat -> nat -> Prop }.
Definition ext (r : Region) (p : Point) : Prop :=
  match p with
  | anchor => True
  | cell i n => if i <? stage r then older r i n else True
  end.
Definition removed (r : Region) (c : nat -> Prop) (p : Point) : Prop :=
  match p with anchor => False | cell i n => i = stage r /\ c n end.
Definition advance (r : Region) (c : nat -> Prop) : Region :=
  region (S (stage r)) (fun i n => ext r (cell i n) /\ ~ removed r c (cell i n)).
Definition all_columns (_ : nat) := True.
Inductive Object := open_region (r : Region) | piece (row column : nat) | void.
Definition mag o := match o with open_region _ => True | _ => False end.
Definition ens o := match o with piece _ _ => True | _ => False end.
Definition mark e m :=
  match e, m with
  | piece i _, open_region r => i = stage r
  | open_region s, open_region r => s = advance r all_columns
  | _, _ => False end.
Definition has o p := match o with
  | open_region r => ext r p | piece i n => p = cell i n | void => False end.
Definition residue o c := match o with
  | open_region r => open_region (advance r c) | _ => void end.
Definition language : Conditions.Language Object Point (nat -> Prop) :=
  {| Conditions.magma := mag; Conditions.ensemble := ens;
     Conditions.nothing := fun o => o = void; Conditions.marked_in := mark;
     Conditions.contains := has; Conditions.admissible := fun o _ => mag o;
     Conditions.remainder := residue |}.
Definition stages_satisfy_five_statement := Conditions.five_conditions_statement language.
Definition residue_exact_statement := forall r c p,
  ext (advance r c) p <-> ext r p /\ ~ removed r c p.
Definition initial := region 0 (fun _ _ => False).
Definition next := advance initial all_columns.
Example full_row_removed : ~ ext next (cell 0 7).
Proof. cbv. intuition. Qed.
Example new_mark_lacks_inheritance :
  mark (piece 1 7) (open_region next) /\ ~ mark (piece 1 7) (open_region initial).
Proof. split; [reflexivity | discriminate]. Qed.
Example next_row_and_anchor_survive : ext next (cell 1 7) /\ ext next anchor.
Proof. split; exact I. Qed.
Example partial_row_cut :
  ~ ext (advance initial (fun n => n = 7)) (cell 0 7) /\
    ext (advance initial (fun n => n = 7)) (cell 0 8).
Proof. cbv. intuition discriminate. Qed.
End Stages.

Module Exhaustion.
(* D1/D2, pp. 382-383. An ensemble is now interpreted extensionally as a
   predicate. Writing down containment alone does not transfer a mark. *)
Section Argument.
Context {X Scope : Type} (marked : Scope -> (X -> Prop) -> Prop)
        (whole local : Scope) (domain : X -> Prop).
Definition union_of_marks x := exists e, marked whole e /\ e x.
Definition rest x := domain x /\ ~ union_of_marks x.
Definition failed_total_union_statement : Prop :=
  (exists e, marked local e /\ exists x, e x) ->
  (forall e, marked local e -> forall x, e x -> rest x) ->
  (forall e, marked local e -> marked whole e) -> False.
End Argument.
(* Two points. Mark only the first singleton in the whole; marking the
   second singleton becomes possible locally. Both marks are nonempty. *)
Inductive Place := whole_scope | residue_scope.
Definition singleton (a : bool) : bool -> Prop := fun x => x = a.
Definition marks (s : Place) (e : bool -> Prop) : Prop :=
  match s with whole_scope => e = singleton false | residue_scope => e = singleton true end.
Definition universe (_ : bool) := True.
Example first_extraction : union_of_marks marks whole_scope false.
Proof. exists (singleton false); split; reflexivity. Qed.
Example second_point_in_residue : rest marks whole_scope universe true.
Proof.
  split; [exact I | intros [e [E H]]; change (e = singleton false) in E; subst e; discriminate].
Qed.
Example local_mark_only :
  marks residue_scope (singleton true) /\
  singleton true true /\ ~ marks whole_scope (singleton true).
Proof.
  repeat split. intro eq.
  assert (H : singleton false true) by (rewrite <- eq; reflexivity).
  discriminate H.
Qed.
Example every_local_mark_within_residue :
  forall e, marks residue_scope e -> forall x, e x -> rest marks whole_scope universe x.
Proof.
  intros e E x H. change (e = singleton true) in E; subst e.
  unfold singleton in H; subst x. exact second_point_in_residue.
Qed.
End Exhaustion.

Module Family.
(* P. 381. Sector preservation along a finite chain is the analyst's
   interpretation of respecting what a representation brings with it. *)
Inductive chain {X : Type} (step : X -> X -> Prop) (x : X) : X -> Prop :=
| stay : chain step x x
| onward y z : chain step x y -> step y z -> chain step x z.
Definition one_sector_statement := forall (X S : Type) (step : X -> X -> Prop)
    (family : X) (sector : X -> S),
  (forall x, chain step x family) ->
  (forall x y, step x y -> sector x = sector y) ->
  forall x, sector x = sector family.
Inductive Memory := song | meal | family.
Inductive associates : Memory -> Memory -> Prop :=
| singing_at_meal : associates song meal | meal_with_family : associates meal family.
Definition first_topic m := match m with family => true | _ => false end.
Example song_reaches_family : chain associates song family.
Proof. eapply onward; [eapply onward; [apply stay | apply singing_at_meal] | apply meal_with_family]. Qed.
Example topic_partition_loses_a_link :
  first_topic song <> first_topic family /\
  associates meal family /\ first_topic meal <> first_topic family.
Proof. repeat split; try discriminate; constructor. Qed.
End Family.

Module Observations.
(* Pp. 383-384 motivate the stage-relative question; transfer records are ours. *)
Record Transfer := transfer { owner : bool; price : nat; discharges : bool }.
Definition visible t := (owner t, price t).
Definition ordinary := transfer true 7 false.
Definition ritual := transfer true 7 true.
Definition same_visible_all_tests_statement := forall (Y : Type)
    (test : (bool * nat) -> Y) t u, visible t = visible u ->
    test (visible t) = test (visible u).
(* Any index type I, including an infinite one. The collector receives ONLY
   the indexed family of answers; on equal views these families coincide. *)
Definition indexed_closure_statement := forall (I A Y : Type)
    (observe : I -> (bool * nat) -> A) (combine : (I -> A) -> Y) t u,
  visible t = visible u ->
  combine (fun i => observe i (visible t)) = combine (fun i => observe i (visible u)).
Definition no_decoder_statement :=
  ~ exists f : (bool * nat) -> bool, forall t, f (visible t) = discharges t.
Definition enriched t := (visible t, discharges t).
Example transfer_pair :
  visible ordinary = visible ritual /\ discharges ordinary <> discharges ritual.
Proof. split; [reflexivity | discriminate]. Qed.
Example extended_view_reads_both : snd (enriched ordinary) = false /\ snd (enriched ritual) = true.
Proof. split; reflexivity. Qed.

(* Algebraic magmas. Leaves and binary nodes form the absolutely free
   term grammar. No law beyond a total binary operation is assumed. *)
Inductive Term (X : Type) := var (x : X) | mul (l r : Term X).
Arguments var {X}. Arguments mul {X}.
Fixpoint eval {X A} (op : A -> A -> A) (env : X -> A) (t : Term X) :=
 match t with var x => env x | mul l r => op (eval op env l) (eval op env r) end.
Definition term_preservation_statement := forall (X A B : Type)
    (op : A -> A -> A) (viewop : B -> B -> B) (q : A -> B),
  (forall x y, q (op x y) = viewop (q x) (q y)) ->
  forall (env : X -> A) t, q (eval op env t) = eval viewop (fun x => q (env x)) t.
Definition combine x y := transfer (owner x) (price x + price y) (xorb (discharges x) (discharges y)).
Definition combine_visible (x y : bool * nat) := (fst x, snd x + snd y).
Definition leaking x y :=
  transfer (owner x) ((if discharges x then 1 else 0) + price x + price y) (discharges y).
Definition double : Term unit := mul (var tt) (var tt).
Example compatible_operation : forall x y, visible (combine x y) = combine_visible (visible x) (visible y).
Proof. reflexivity. Qed.
Example one_product_exposes_ritual :
  visible ordinary = visible ritual /\
  visible (eval leaking (fun _ => ordinary) double) <> visible (eval leaking (fun _ => ritual) double).
Proof. split; [reflexivity | discriminate]. Qed.
End Observations.

Module StageAlgebra.
Import Stages.
(* Optional structure on the points of the stage model itself. At stage d,
   seeing a numeral n means seeing exactly the markable singleton (d,n).
   None collects the points for which that stage has no singleton name. *)
Definition read_row d p : option nat :=
  match p with anchor => None | cell i n => if i =? d then Some n else None end.
Definition visible_sub (x y : option nat) : option nat :=
  match x,y with Some a, Some b => Some (a-b) | _,_ => None end.
Definition same_row_sub p q : Point :=
  match p,q with cell i a, cell j b => if i =? j then cell i (a-b) else anchor
               | _,_ => anchor end.
Definition row_observation_statement := forall r p n,
  read_row (stage r) p = Some n <->
  exists i, mark (piece i n) (open_region r) /\ has (piece i n) p.
Definition row_product_statement := forall d p q,
  read_row d (same_row_sub p q) = visible_sub (read_row d p) (read_row d q).
Definition stage_term_statement := forall (X : Type) d (e f : X -> Point),
  (forall x, read_row d (e x) = read_row d (f x)) ->
  forall t, read_row d (Observations.eval same_row_sub e t) =
            read_row d (Observations.eval same_row_sub f t).
Definition one_stage_later_statement := forall r n,
  read_row (stage r) anchor = read_row (stage r) (cell (S (stage r)) n) /\
  forall c, read_row (stage (advance r c)) anchor <>
            read_row (stage (advance r c)) (cell (S (stage r)) n).
Definition lower_row p := match p with anchor => anchor | cell i n => cell (pred i) n end.
Definition revealing_product p q := lower_row (same_row_sub p q).
Example nonassociative_on_a_row :
  same_row_sub (same_row_sub (cell 0 5) (cell 0 3)) (cell 0 2) <>
  same_row_sub (cell 0 5) (same_row_sub (cell 0 3) (cell 0 2)).
Proof. discriminate. Qed.
Example changed_product_separates :
  read_row 0 anchor = read_row 0 (cell 1 5) /\
  read_row 0 (revealing_product anchor (cell 1 3)) <>
  read_row 0 (revealing_product (cell 1 5) (cell 1 3)).
Proof. split; [reflexivity | discriminate]. Qed.
(* The successive regions are actually obtainable, starting from the same
   initial region. A product of all row readings uses pointwise equality. *)
Fixpoint trajectory (n : nat) : Region :=
  match n with 0 => initial | S k => advance (trajectory k) all_columns end.
Definition profile p d := read_row (stage (trajectory d)) p.
Definition all_rows_separate_statement :=
  forall p q, (forall d, profile p d = profile q d) -> p = q.
Definition profile_product_statement := forall p q d,
  profile (same_row_sub p q) d = visible_sub (profile p d) (profile q d).
End StageAlgebra.
