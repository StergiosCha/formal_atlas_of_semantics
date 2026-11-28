(* Finite instance of PL_Covers_spec. The seven nonempty groups are the
   nonzero elements of the Boolean algebra on three atoms. All lexical
   extensions below are explicit choices for the cited examples. *)
From Coq Require Import List Bool.
Require Import PL_Covers_spec AB1_Alternatives_spec KE1_AdditiveKe_spec
  KE2_DoubleAdditive_spec KE2_DoubleAdditive_spec_probe.
Import ListNotations.

Record group := bits { bit_a : bool; bit_b : bool; bit_c : bool }.
Definition empty := bits false false false.
Definition a := bits true false false.
Definition b := bits false true false.
Definition c := bits false false true.
Definition ab := bits true true false.
Definition ac := bits true false true.
Definition bc := bits false true true.
Definition abc := bits true true true.
Definition groups := [a;b;c;ab;ac;bc;abc].
Definition singletons := [a;b;c].

Definition group_eq_dec (x y : group) : {x=y}+{x<>y}.
Proof. decide equality; apply Bool.bool_dec. Defined.
Definition member (xs : list group) (x : group) :=
  if in_dec group_eq_dec x xs then true else false.
Definition nonempty (x : group) := bit_a x || bit_b x || bit_c x.
Definition sum x y :=
  bits (bit_a x || bit_a y) (bit_b x || bit_b y) (bit_c x || bit_c y).
Definition below x y := implb (bit_a x) (bit_a y) &&
                        implb (bit_b x) (bit_b y) && implb (bit_c x) (bit_c y).
Definition overlap x y :=
  (bit_a x && bit_a y) || (bit_b x && bit_b y) || (bit_c x && bit_c y).
Definition atoms_of u := filter (fun x => below x u) singletons.

(* The empty set is usable in the algebra, but cannot be a cover cell. *)
Definition covers (domain : group) (cells : list group) :=
  forallb (fun cell => nonempty cell && below cell domain) cells &&
  forallb (fun atom => existsb (below atom) cells) (atoms_of domain).
Fixpoint disjoint_cells (cells : list group) : bool :=
  match cells with
  | [] => true
  | x::xs => negb (existsb (overlap x) xs) && disjoint_cells xs
  end.

Definition partb cells vp subject :=
  forallb (fun cell => implb (below cell subject) (vp cell)) cells.
Definition finite_part cells vp subject :=
  part (fun x y => below x y = true) (fun x => In x cells)
       (fun x => vp x = true) subject.
Definition greek_names (vp : group -> bool) names :=
  double_ke (fun g (_ : unit) => vp g = true) names tt.

Lemma partb_reads_source_clause : forall cells vp u,
  partb cells vp u = true <-> finite_part cells vp u.
Proof.
  intros cells vp u. unfold partb, finite_part, part. rewrite forallb_forall.
  split.
  - intros h g listed inside. specialize (h g listed). now rewrite inside in h.
  - intros h g listed. destruct (below g u) eqn:inside; cbn.
    + exact (h g listed inside).
    + reflexivity.
Qed.

Lemma greek_list_reads_all_named : forall vp names,
  forallb vp names = true <-> greek_names vp names.
Proof. intros. apply forallb_forall. Qed.

Example link_part_equation : forall x y, below x y = true <-> sum x y = y.
Proof.
  intros [[] [] []] [[] [] []]; vm_compute; split; intro h;
    first [reflexivity | discriminate h].
Qed.
Example sum_is_a_semilattice :
  (forall x y, sum x y = sum y x) /\ (forall x, sum x x = x) /\
  (forall x y z, sum x (sum y z) = sum (sum x y) z).
Proof.
  split; [|split].
  - intros [[] [] []] [[] [] []]; reflexivity.
  - intros [[] [] []]; reflexivity.
  - intros [xa xb xc] [ya yb yc] [za zb zc].
    unfold sum. cbn. now rewrite !orb_assoc.
Qed.

(* All extensional truth tables on the seven nonempty groups, used both
   as covers and as VP extensions. Each group is either left out or
   included, in the fixed order given by groups. *)
Fixpoint powerset (xs : list group) : list (list group) :=
  match xs with
  | [] => [[]]
  | x::rest => let tails := powerset rest in tails ++ map (cons x) tails
  end.
Definition tables := powerset groups.
Definition lawful := filter (covers abc) tables.
Example inventory : length tables = 128 /\ length lawful = 109.
Proof. vm_compute. auto. Qed.

(* A computed equality could otherwise refer to an incomplete list of
   lexical meanings. Restriction of any Boolean VP to these atoms and
   sums produces a row of the table. *)
Lemma filter_in_powerset : forall f xs, In (filter f xs) (powerset xs).
Proof.
  intros f xs. induction xs as [|x xs ih].
  - simpl. auto.
  - cbn. apply in_or_app. destruct (f x).
    + right. now apply in_map.
    + left. exact ih.
Qed.
Lemma table_for_every_vp : forall vp : group -> bool,
  exists row, In row tables /\
    forall g, In g groups -> (In g row <-> vp g = true).
Proof.
  intro vp. exists (filter vp groups). split; [apply filter_in_powerset|].
  intros g hg. rewrite filter_In. tauto.
Qed.

Definition uniform_on_atoms cells u :=
  forallb (fun row =>
    Bool.eqb (partb cells (member row) u)
             (forallb (member row) (atoms_of u))) tables.
Definition same_selected_cells cells u :=
  forallb (fun g =>
    Bool.eqb (member cells g && below g u) (member (atoms_of u) g)) groups.

Example exhaustive_cover_characterization :
  forallb (fun cells => forallb (fun u =>
    Bool.eqb (uniform_on_atoms cells u) (same_selected_cells cells u))
    groups) lawful = true.
Proof. vm_compute. reflexivity. Qed.
Example atomic_reading_for_every_subject :
  covers abc singletons = true /\
  forallb (uniform_on_atoms singletons) groups = true.
Proof. vm_compute. auto. Qed.

(* The bottles, Schwarzschild (167)/(173). Keep the bottles and the VP
   extension fixed. Each bottle can be carried alone, the lot cannot. *)
Definition light := member singletons.
Example bottles :
  covers abc [abc] = true /\ finite_part singletons light abc /\
  ~ finite_part [abc] light abc.
Proof.
  split; [reflexivity|]. split.
  - apply partb_reads_source_clause. reflexivity.
  - intro h. apply partb_reads_source_clause in h. discriminate.
Qed.

(* Slide 15 and our lexical model: only the pair a+b lifted the table
   together. The third person forms the other cell of the global cover. *)
Definition lifted_together := member [ab].
Example collective_only :
  covers abc [ab;c] = true /\ finite_part [ab;c] lifted_together ab /\
  ~ greek_names lifted_together [a;b].
Proof.
  split; [reflexivity|]. split.
  - apply partb_reads_source_clause. reflexivity.
  - intro h. apply greek_list_reads_all_named in h. discriminate.
Qed.

(* Actual imported two-additive packet with mutually available names. *)
Example greek_two_bottles :
  finite_part singletons light (sum a b) /\
  greek_names light [a;b] /\
  defined_true (double_additive (fun g (_ : unit) => light g = true)
                    (fun g => g = b) (fun g => g = a) a b) tt.
Proof.
  split; [apply partb_reads_source_clause; reflexivity|]. split.
  - apply greek_list_reads_all_named. reflexivity.
  - apply double_additive_backward.
    + discriminate.
    + reflexivity.
    + reflexivity.
    + change (greek_names light [a;b]). apply greek_list_reads_all_named.
      reflexivity.
Qed.

Theorem finite_atomic_bridge : forall u vp,
  finite_part singletons vp u <-> greek_names vp (atoms_of u).
Proof.
  intros u vp. unfold finite_part, part, greek_names, double_ke, DIST, atoms_of.
  split.
  - intros holds x inside. apply filter_In in inside. destruct inside as [listed fits].
    exact (holds x listed fits).
  - intros holds x listed fits. apply holds. apply filter_In. now split.
Qed.

(* In this finite algebra the only atomic parts of a+b are a and b.
   Prove agreement for arbitrary predicates, worlds and accessible sets.
   Regard a and b as any two distinct individuals by ranging over the
   three singleton representatives below. *)
Inductive person := first | second | third_person.
Definition singleton p :=
  match p with first => a | second => b | third_person => c end.

Theorem atom_below_pair : forall p q g,
  In g singletons /\ below g (sum (singleton p) (singleton q)) = true <->
  (g = singleton p \/ g = singleton q).
Proof.
  intros p q g. split.
  - intros [[ha|[hb|[hc|[]]]] contained]; subst g;
      destruct p,q; cbn in *; first [left; reflexivity | right; reflexivity | discriminate].
  - intros [h|h]; subst g; destruct p,q; cbn; auto.
Qed.

Theorem finite_two_additives : forall (W : Type) (vp : group -> W -> Prop)
  (Cx Cy : group -> Prop) p q w,
  singleton p <> singleton q -> Cx (singleton q) -> Cy (singleton p) ->
  (part (fun x y => below x y = true) (fun x => In x singletons)
        (fun g => vp g w) (sum (singleton p) (singleton q)) <->
    defined_true (double_additive vp Cx Cy (singleton p) (singleton q)) w).
Proof.
  intros W vp Cx Cy p q w distinct other1 other2.
  split.
  - intro holds. apply double_additive_backward; try assumption.
    intros g [h|[h|[]]]; subst g.
    + destruct (proj2 (atom_below_pair p q _) (or_introl eq_refl)) as [listed fits].
      exact (holds _ listed fits).
    + destruct (proj2 (atom_below_pair p q _) (or_intror eq_refl)) as [listed fits].
      exact (holds _ listed fits).
  - intros h g listed fits.
    pose proof (@double_additive_forward group W vp Cx Cy (singleton p) (singleton q) w h) as both.
    apply both. destruct (proj1 (atom_below_pair p q g) (conj listed fits)) as [h1|h2].
    + left. symmetry. exact h1.
    + right. left. symmetry. exact h2.
Qed.

(* Gillon's example via Schwarzschild (153). a=Rodgers, b=Hammerstein,
   c=Hart. In this model exactly the two named collaborations wrote. *)
Definition collaborations := [ab;ac].
Definition wrote := member collaborations.
Example musical_teams :
  covers abc collaborations = true /\ disjoint_cells collaborations = false /\
  sum ab ac = abc /\ finite_part collaborations wrote abc /\
  greek_names wrote collaborations /\ ~ greek_names wrote singletons /\
  forallb (fun cells => implb (disjoint_cells cells)
                              (negb (partb cells wrote abc))) lawful = true.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply partb_reads_source_clause; reflexivity|].
  split; [apply greek_list_reads_all_named; reflexivity|]. split.
  - intro h. apply greek_list_reads_all_named in h. discriminate.
  - vm_compute. reflexivity.
Qed.

(* Source p.77: the cell containing John extends beyond the subject
   John+Mary. The legal global cover therefore tests only Mary. *)
Example the_crossing_cell : covers abc [ac;b] = true /\
  finite_part [ac;b] (member [b]) ab /\ ~ greek_names (member [b]) [a;b].
Proof.
  split; [reflexivity|]. split.
  - apply partb_reads_source_clause. reflexivity.
  - intro h. apply greek_list_reads_all_named in h. discriminate.
Qed.

(* (174): recursion of translation. (179)-(182): two indexed covers
   give different distributions over the same subject of conjoined VPs.
   A constant cover cannot make the two toy predicates hold on abc. *)
Definition car_lexicon n (g : group) :=
  match n with O => member singletons g = true | S _ => g = abc end.
Definition car_covers n (g : group) :=
  match n with O => In g singletons | S _ => In g [abc] end.
Definition car_reading i n :=
  interpret (fun x y => below x y = true) car_lexicon car_covers
            (distribute i (lexical n)) abc.
Example wrapping_a_vp : translates174 (lexical 0)
    (distribute 1 (distribute 0 (lexical 0))).
Proof. repeat constructor. Qed.
Example car_predicates_different_covers :
  car_reading 0 0 /\ car_reading 1 1 /\
  forallb (fun cells => negb (partb cells (member singletons) abc &&
                               partb cells (member [abc]) abc)) lawful = true.
Proof.
  split.
  - change (finite_part singletons (member singletons) abc).
    apply partb_reads_source_clause. reflexivity.
  - split.
    + intros g [same | []] _. symmetry. exact same.
    + vm_compute. reflexivity.
Qed.

(* Audit full types and globals after closing every declaration. *)
Check partb_reads_source_clause. Print Assumptions partb_reads_source_clause.
Check greek_list_reads_all_named. Print Assumptions greek_list_reads_all_named.
Check link_part_equation. Print Assumptions link_part_equation.
Check sum_is_a_semilattice. Print Assumptions sum_is_a_semilattice.
Check inventory. Print Assumptions inventory.
Check filter_in_powerset. Print Assumptions filter_in_powerset.
Check table_for_every_vp. Print Assumptions table_for_every_vp.
Check exhaustive_cover_characterization. Print Assumptions exhaustive_cover_characterization.
Check atomic_reading_for_every_subject. Print Assumptions atomic_reading_for_every_subject.
Check bottles. Print Assumptions bottles.
Check collective_only. Print Assumptions collective_only.
Check greek_two_bottles. Print Assumptions greek_two_bottles.
Check finite_atomic_bridge. Print Assumptions finite_atomic_bridge.
Check atom_below_pair. Print Assumptions atom_below_pair.
Check finite_two_additives. Print Assumptions finite_two_additives.
Check musical_teams. Print Assumptions musical_teams.
Check the_crossing_cell. Print Assumptions the_crossing_cell.
Check wrapping_a_vp. Print Assumptions wrapping_a_vp.
Check car_predicates_different_covers. Print Assumptions car_predicates_different_covers.
