(* Mass/count statement checkpoint. The author's #count_mass.v#, sections
   2, 5-9, 11-15, and extras/mass.v:122-157, 164-197, 221-247, 331-339.
   For criterion-relative numerals use Chatzikyriakidis and Luo (2020)
   section 5.3, via the Atlas Numerals_IC implementation. Finite weighted
   portions, unit sizes and threshold choices are our proposed extension.
   This is a finite observational model. No claim of material atomism. *)
From Coq Require Import List Bool Arith.PeanoNat QArith Lqa.
Require mtt_ranta.Numerals_IC.
Module N := mtt_ranta.Numerals_IC.
Import ListNotations.
Open Scope Q_scope.

Inductive dimension := Volume | Weight.
Inductive measure_unit : dimension -> Type :=
| litre : measure_unit Volume | millilitre : measure_unit Volume
| kilogram : measure_unit Weight | gram : measure_unit Weight.
Definition unit_size {d} (u : measure_unit d) : Q :=
  match u with litre | kilogram => 1 | millilitre | gram => 1#1000 end.

(* A cell identifies a non-overlapping portion at a chosen resolution.
   The same cell occurring in two containers cannot contribute twice to
   their union. The carrier represents one substance in a fixed scene. *)
Record scale (d : dimension) (A : Type) := {
  inventory : list A;
  once : NoDup inventory;
  exhaustive : forall a, In a inventory;
  weight : A -> Q;
  positive : forall a, 0 < weight a
}.
Arguments inventory {d A} _.
Arguments weight {d A} _ _.
Definition portion (A : Type) := A -> bool.
Definition part_of {A} (p whole : portion A) : Prop :=
  forall x, p x = true -> whole x = true.
Definition positive_part {A} (p whole : portion A) : Prop :=
  part_of p whole /\ exists x, p x = true.
Definition union {A} (p q : portion A) : portion A := fun x => p x || q x.
Definition inter {A} (p q : portion A) : portion A := fun x => p x && q x.
Definition disjoint {A} (p q : portion A) := forall x, p x = true -> q x = false.
Definition amount {d A} (s : scale d A) (p : portion A) : Q :=
  fold_right (fun x rest => if p x then weight s x + rest else rest) 0 (inventory s).
Definition measures {d A} (s : scale d A) (p : portion A) (u : measure_unit d) (n : Q) :=
  amount s p == n * unit_size u.
Definition some_mass {A} (p : portion A) := exists x, p x = true.
Definition much {d A} (s : scale d A) (p : portion A) (high : Q) := high < amount s p.
(* Positive-amount reading of "a little". Bare "little" can allow zero. *)
Definition a_little {d A} (s : scale d A) (p : portion A) (low : Q) :=
  0 < amount s p /\ amount s p < low.
Definition little {d A} (s : scale d A) (p : portion A) (low : Q) :=
  amount s p < low.
Definition most_mass {d A} (s : scale d A) (whole ok : portion A) :=
  amount s (inter whole (fun x => negb (ok x))) < amount s (inter whole ok).
Definition in_containers {A C} (holds : C -> portion A) (cs : list C) : portion A :=
  fun x => existsb (fun c => holds c x) cs.
Definition spilled {A E} (s : scale Volume A) (events : list E)
    (is_spill : E -> bool) (theme : E -> portion A) :=
  exists e, In e events /\ is_spill e = true /\ measures s (theme e) litre 3.

(* Count readings. The context lists all relevant representatives. The
   caller chooses an identity criterion. A truth-valued predicate over
   classes must also respect that criterion. See Numerals_IC.S14_counting_form. *)
Definition respects {A} (k : A -> A -> bool) (p : A -> bool) :=
  forall x y, k x y = true -> p x = p y.
Definition class_number {A} (k : A -> A -> bool) (domain : list A) (p : A -> bool) :=
  length (N.dedup_by k (filter p domain)).
Definition most_count {A} (k : A -> A -> bool) (domain : list A) (p : A -> bool) :=
  (class_number k domain (fun x => negb (p x)) < class_number k domain p)%nat.
(* The gold witness can vary by book. A single shared gold portion gives
   a separately testable reading, obtained by moving the existential out. *)
Definition heavier_than_some_gold {B G} (gold : list G) (weighs_more : B -> G -> bool)
    (b : B) := existsb (weighs_more b) gold.
Definition majority_heavier {B G} (books : list B) (k : B -> B -> bool)
    (gold : list G) (weighs_more : B -> G -> bool) :=
  let p := heavier_than_some_gold gold weighs_more in
  respects k p /\ most_count k books p.
Definition drinks_from_three {Cup Portion E : Type} (kc : Cup -> Cup -> Prop)
    (holds : Cup -> Portion -> Prop) (coffee : Portion -> Prop)
    (john_drinks : E -> Portion -> Prop) :=
  N.at_least 3 (fun c : Cup => c) kc
    (fun c => exists e x, holds c x /\ coffee x /\ john_drinks e x).
(* Evaluate a collective/distributive predicate of the contextually supplied
   students. Repeating one individual does not create a group of two. *)
Definition collective {A} (k : A -> A -> Prop) (p : list A -> Prop) (group : list A) :=
  (2 <= length group)%nat /\ N.distinct (fun a : A => a) k group /\ p group.
Definition distributive {A} (p : A -> Prop) (group : list A) := Forall p group.
Definition same_three_books {B : Type} (phys info : B -> B -> Prop)
    (picked read : B -> Prop) :=
  N.at_least 3 (fun b : B => b) (fun x y => phys x y \/ info x y)
    (fun b => picked b /\ read b).

(* General statements, for author and cross-review before proof. *)
Definition finite_numeral_statement : Prop :=
  forall A (all : list A) k p n,
  (forall x, In x all) -> N.is_equiv (fun x y => k x y = true) -> respects k p ->
  (N.exactly n (fun x : A => x) (fun x y => k x y = true) (fun x => p x = true)
   <-> class_number k all p = n).
Definition disjoint_addition_statement : Prop :=
  forall d A (s : scale d A) p q, disjoint p q ->
    amount s (union p q) == amount s p + amount s q.
Definition part_monotone_statement : Prop :=
  forall d A (s : scale d A) p whole, part_of p whole -> amount s p <= amount s whole.
Definition unit_conversion_statement : Prop :=
  forall A (s : scale Volume A) p n,
    measures s p litre n <-> measures s p millilitre (1000 * n).
Definition threshold_separation_statement : Prop :=
  forall d A (s : scale d A) p low high, low <= high -> little s p low -> ~ much s p high.
(* Each counted container is a distinct representative. It contributes the
   same positive amount and its contents agree in drinkability throughout. *)
Definition container_majority_bridge_statement : Prop :=
  forall A C (s : scale Volume A) (cs : list C) (k : C -> C -> bool)
    (holds : C -> portion A) (ok : portion A) (good : C -> bool) (v : Q),
    N.is_equiv (fun c d => k c d = true) ->
    N.distinct (fun c : C => c) (fun c d => k c d = true) cs ->
    0 < v ->
    (forall c, In c cs -> amount s (holds c) == v) ->
    (forall c d, In c cs -> In d cs -> k c d = false -> disjoint (holds c) (holds d)) ->
    (forall c x, In c cs -> holds c x = true -> ok x = good c) ->
    (most_count k cs good <-> most_mass s (in_containers holds cs) ok).

(* Our closed scene: three glasses, respectively 1/4, 1/4, and 5/2 litres.
   The first two contain drinkable water. The quantities are our choices. *)
Inductive cell := first | second | third.
Definition cells := [first; second; third].
Definition ceq (x y : cell) : bool :=
  match x,y with first,first | second,second | third,third => true | _,_ => false end.
Definition drinkable (x : cell) := match x with third => false | _ => true end.
Definition water : scale Volume cell.
Proof.
  refine {| inventory := cells; weight := fun x =>
    match x with first | second => 1#4 | third => 5#2 end |}.
  - unfold cells. repeat constructor; simpl; intuition discriminate.
  - intros []; simpl; auto.
  - intros []; reflexivity.
Defined.
Definition all_cells : portion cell := fun _ => true.
Example same_volume_two_units :
  measures water all_cells litre 3 /\ measures water all_cells millilitre 3000.
Proof. split; reflexivity. Qed.
Example volume_not_count :
  most_count ceq cells drinkable /\ ~ most_mass water all_cells drinkable.
Proof. split; [vm_compute; auto | vm_compute; discriminate]. Qed.
Example drinkable_fraction :
  amount water drinkable == 1#2 /\ amount water all_cells == 3 /\
  amount water drinkable / amount water all_cells == 1#6.
Proof. repeat split; reflexivity. Qed.
Example repeated_container :
  amount water (in_containers ceq [first;first]) == 1#4.
Proof. reflexivity. Qed.
Example nonempty_part_depends_on_whole :
  positive_part (ceq first) all_cells /\ ~ positive_part (ceq first) (ceq second).
Proof.
  split.
  - split. easy. exists first. reflexivity.
  - intros [h _]. discriminate (h first eq_refl).
Qed.
Example half_litre_is_little :
  some_mass drinkable /\ little water drinkable 1 /\ ~ much water drinkable 2.
Proof. split. exists first. reflexivity. split; [reflexivity | vm_compute; discriminate]. Qed.
Example all_three_is_much :
  much water all_cells 2 /\ ~ little water all_cells 1.
Proof. split; [reflexivity | vm_compute; discriminate]. Qed.
Example empty_portion_readings :
  let empty : portion cell := fun _ => false in
  little water empty 1 /\ ~ a_little water empty 1 /\ ~ some_mass empty.
Proof.
  split. reflexivity. split.
  - intros [h _]. discriminate h.
  - intros [x h]. discriminate h.
Qed.
Example no_spill_in_empty_history :
  ~ spilled water ([] : list unit) (fun _ => true) (fun _ => all_cells).
Proof. intros [e [h _]]. exact h. Qed.
Example full_spill :
  spilled water [tt] (fun _ => true) (fun _ => all_cells).
Proof. exists tt. split. now left. split; reflexivity. Qed.
Example small_spill :
  ~ spilled water [tt] (fun _ => true) (fun _ => drinkable).
Proof. intros [e [_ [_ size]]]. discriminate size. Qed.
Example two_representatives_one_individual :
  NoDup [false; true] /\ class_number (fun _ _ : bool => true) [false;true] (fun _ => true) = 1%nat.
Proof. split. repeat constructor; simpl; intuition discriminate. reflexivity. Qed.
Example repeated_container_does_not_give_three :
  class_number ceq [first;first;second] (fun _ => true) = 2%nat.
Proof. reflexivity. Qed.

Definition even_fill : scale Volume cell :=
  {| inventory := cells; once := once _ _ water; exhaustive := exhaustive _ _ water;
     weight := fun _ => 1; positive := fun _ => ltac:(reflexivity) |}.
Definition gold : scale Weight cell :=
  {| inventory := cells; once := once _ _ water; exhaustive := exhaustive _ _ water;
     weight := fun x => match x with third => 3 | _ => 1 end;
     positive := fun x => ltac:(destruct x; reflexivity) |}.
Example five_kilos_of_gold : measures gold all_cells kilogram 5 /\ measures gold all_cells gram 5000.
Proof. split; reflexivity. Qed.
Example equal_fills_both_majorities :
  most_count ceq cells drinkable /\ most_mass even_fill (in_containers ceq cells) drinkable.
Proof. split; [vm_compute; auto | reflexivity]. Qed.
Example equal_fill_bridge_premises :
  N.is_equiv (fun x y => ceq x y = true) /\
  N.distinct (fun c : cell => c) (fun c d => ceq c d = true) cells /\
  0 < 1 /\ (forall c, In c cells -> amount even_fill (ceq c) == 1) /\
  (forall c d, In c cells -> In d cells -> ceq c d = false -> disjoint (ceq c) (ceq d)) /\
  (forall c x, In c cells -> ceq c x = true -> drinkable x = drinkable c).
Proof.
  split.
  - split. split.
    + intros []; reflexivity.
    + intros [] []; cbn; congruence.
    + intros [] [] []; cbn; congruence.
  - split.
    + unfold N.distinct, cells. repeat constructor; discriminate.
    + split. reflexivity. split.
      * intros [] _; reflexivity.
      * split.
        -- intros [] [] _ _ h [] e; cbn in *; congruence.
        -- intros [] [] _ h; cbn in *; congruence.
Qed.

(* Two disjoint glasses, both with some drinkable water. The second glass
   also contains the large undrinkable portion. *)
Definition two_glasses (right_glass : bool) : portion cell :=
  if right_glass then fun x => negb (ceq first x) else ceq first.
Example some_in_every_glass_but_minority_by_volume :
  (forall c, exists x, two_glasses c x = true /\ drinkable x = true) /\
  ~ most_mass water (in_containers two_glasses [false;true]) drinkable.
Proof.
  split.
  - intros []; [exists second | exists first]; split; reflexivity.
  - vm_compute. discriminate.
Qed.
Example majority_requires_a_comparison :
  ~ majority_heavier cells ceq [tt] (fun _ _ => false).
Proof. intros [_ h]. vm_compute in h. inversion h. Qed.
Example majority_heavier_witness :
  majority_heavier cells ceq [tt] (fun b _ => drinkable b).
Proof. split. intros [] [] h; cbn in *; congruence. vm_compute; auto. Qed.
Example duplicate_is_no_collective :
  ~ collective (@eq cell) (fun _ => True) [first;first].
Proof.
  intros [_ [distinct _]]. inversion distinct as [|a l different tail]; subst.
  apply Forall_inv in different. exact (different eq_refl).
Qed.
Example occupying_three_cups_does_not_imply_drinking :
  ~ drinks_from_three (Cup:=cell) (Portion:=cell) (E:=unit)
      eq (fun c x => c=x) (fun _ => True) (fun _ _ => False).
Proof.
  intros [xs [size [_ every]]].
  destruct xs as [|c rest]. discriminate size.
  inversion every as [|? ? one _]; subst. destruct one as [e [x [_ [_ F]]]]. exact F.
Qed.

(* Portioning and grinding can preserve material membership while erasing
   object identity. Without a specified scale neither map determines a measure. *)
Definition ground_image {A B} (grind : A -> B) (p : A -> Prop) (b : B) :=
  exists a, p a /\ grind a = b.
Definition grinding_existence_statement : Prop :=
  forall A B (g : A -> B) p, (exists a, p a) <-> exists b, ground_image g p b.
Example grinding_can_merge_objects :
  let g := fun _ : bool => tt in g true = g false /\ true <> false.
Proof. split; congruence. Qed.

(* A counted serving has both its own identity and a portion of material.
   There is no general inverse from a quantity to the containers that supplied it. *)
Example same_quantity_different_servings :
  [first;third] <> [second;third] /\
  amount water (in_containers ceq [first;third]) ==
  amount water (in_containers ceq [second;third]).
Proof. split; [discriminate | reflexivity]. Qed.
