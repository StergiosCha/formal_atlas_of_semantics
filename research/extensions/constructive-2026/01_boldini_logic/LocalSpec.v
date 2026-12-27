(* Pascal Boldini 1993, pp.56-57 and 60-61. A fixed ambient open U.
   All features have total representatives, observed on V alone.
   Populations are predicates, including those given by a Boolean test. *)
Require mtt_ranta.MTT.
Require Import BarnSpec.

Section Local.
Context {X O : Type}.
Variable inside : O -> X -> Prop.
Definition family := O -> (X -> bool) -> Prop.
Definition below (S T : X -> Prop) := forall x, S x -> T x.
Definition sub (F G : family) := forall v t, F v t -> G v t.
Definition within (u v:O) := forall x, inside u x -> inside v x.
Definition agrees (v:O) (s t:X->bool) := forall x, inside v x -> s x = t x.

(* 4.1-4.2. Covers by an arbitrary family of subopens. Uniqueness
   is local equality on the covered open. *)
Definition restricts (F:family) :=
  forall u v s t, within u v -> F v s -> agrees u s t -> F u t.
Definition cover {I:Type} (v:O) (a:I->O) :=
  (forall i, within (a i) v) /\
  (forall x, inside v x -> exists i, inside (a i) x).
Definition matching {I:Type} (a:I->O) (b:I->X->bool) :=
  forall i j x, inside (a i) x -> inside (a j) x -> b i x = b j x.
Definition glues (F:family) :=
  forall (I:Type) (v:O) (a:I->O) (b:I->X->bool),
    cover v a -> (forall i, F (a i) (b i)) -> matching a b ->
    exists t, F v t /\ forall i, agrees (a i) t (b i).
Definition unique_statement :=
  forall (I:Type) (v:O) (a:I->O) (b:I->X->bool) s t,
  cover v a -> (forall i, agrees (a i) s (b i)) ->
  (forall i, agrees (a i) t (b i)) -> agrees v s t.

(* 5.5.1, 5.5.2. The empty-intersection clause of epsilon is vacuous. *)
Definition eta (G:family) (x:X) :=
  forall v, inside v x -> forall t, G v t -> t x = true.
Variable F : family.
Definition eps (S:X->Prop) : family :=
  fun v t => F v t /\ forall x, inside v x -> S x -> t x = true.
Definition close (S:X->Prop) := eta (eps S).
Definition complete (G:family) := eps (eta G).
Definition inheritance_statement :=
  forall S, sub (eps S) F /\
   (restricts F -> restricts (eps S)) /\ (glues F -> glues (eps S)).
Definition galois_statement :=
  forall S G, sub G F -> (below S (eta G) <-> sub G (eps S)).
Definition closure_statement :=
  (forall S, below S (close S) /\
     (forall x, close (close S) x <-> close S x)) /\
  (forall G, sub G F -> sub G (complete G) /\
     (forall v t, complete (complete G) v t <-> complete G v t)).
Definition monotone_statement :=
  (forall S T, below S T -> below (close S) (close T)) /\
  (forall G H, sub G H -> sub (complete G) (complete H)).

(* Atlas comparison. R y x means that y counts as the same object as x.
   We only need the stated direction of each transport. *)
Variable R:X->X->Prop.
Definition hit (S:X->Prop) x := MTT.some X (fun y => S y /\ R y x).
Definition respects :=
  forall v x y, inside v x -> R y x ->
    inside v y /\ forall t, F v t -> t y = t x.
Definition separates :=
  forall x, exists v t, inside v x /\ F v t /\ t x = false /\
    forall y, inside v y -> ~R y x -> t y = true.
Definition recover_statement :=
  respects -> separates -> forall S x, close S x <-> ~ ~ hit S x.
Definition positive_statement :=
  respects -> separates -> forall S x,
    ((close S x -> hit S x) <-> uniform (hit S x)).
End Local.

Module Books.
Definition one (b:MTT.Book0) := b = true.
Definition wide (_:unit) (_:MTT.Book0) := True.
(* The only new nonempty open is the singleton of the OTHER copy. *)
Inductive area := empty | other | both.
Definition fine (v:area) (x:MTT.Book0) :=
  match v with empty => False | other => x = false | both => True end.
Definition by_work : @family MTT.Book0 unit :=
  fun _ t => forall x y, MTT.info_eq y x -> t y = t x.
Definition by_copy : @family MTT.Book0 unit := fun _ _ => True.
Definition constant_on : @family MTT.Book0 area :=
  fun v t => forall x y, fine v x -> fine v y -> t y = t x.
Definition locality_statement :=
  restricts fine constant_on /\ glues fine constant_on /\
  (forall t, by_work tt t <-> constant_on both t).
Definition books_statement :=
  MTT.count_ge_2 MTT.Book0 MTT.phy_eq /\
  ~ MTT.count_ge_2 MTT.Book0 MTT.info_eq /\
  (forall x, close wide by_work one x) /\
  (forall x, close wide by_copy one x <-> one x) /\
  (forall x, close fine constant_on one x <-> one x).
Example lost : ~ one false.
Proof. discriminate. Qed.
Example same_work : MTT.info_eq true false.
Proof. reflexivity. Qed.
End Books.

(* Nonvacuity controls for the Atlas comparison. The two relations
   use different inventories of tests on exactly the same points. *)
Definition criteria_statement :=
  (respects Books.wide Books.by_work MTT.info_eq /\
    separates Books.wide Books.by_work MTT.info_eq) /\
  (respects Books.wide Books.by_copy MTT.phy_eq /\
    separates Books.wide Books.by_copy MTT.phy_eq) /\
  ~ separates Books.wide Books.by_work MTT.phy_eq /\
  ~ respects Books.fine Books.constant_on MTT.info_eq.
