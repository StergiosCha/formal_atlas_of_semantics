(* VaguenessSpec.v -- statements only.  Proofs are in VaguenessProofs.v.

   Source: C. Kennedy (2007), "Vagueness and Grammar: The Semantics of
   Relative and Absolute Gradable Adjectives", Linguistics and Philosophy
   30: 1-45.  The copy used is the author's draft of 5 April 2006 (62 pages,
   "to appear in Linguistics and Philosophy").  ALL PAGE NUMBERS ARE THOSE
   OF THE DRAFT; examples are cited by the draft's numbers.

   Atlas core reused (pinned at bbd0721):
     atlas/model_theoretic/Scale_Structure.v   in_scale, lower_closed,
       upper_closed, AP_min, AP_max, AP_rel, more, antonym, Doors
   That file already proves the entailments of the comparative for minimum
   and maximum standards (K4), the antonym entailment for one choice of
   standards (K2) and single models for relative adjectives; they are not
   repeated here.

   Degrees are rational numbers.  A scale is a set of degrees.  Everything
   marked "ours" is not in the paper. *)

From Coq Require Import QArith Qabs List Bool.
Require Import Scale_Structure.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Scales and the three senses of pos                                  *)
(* ------------------------------------------------------------------ *)

(* p. 44: a scale is a triple <P, <, dimension>, P a dense set of points.
   The dimension plays no role in what follows and is left out. *)
Definition dense (P : Q -> Prop) : Prop :=
  forall d e, P d -> P e -> d < e -> exists f, P f /\ d < f /\ f < e.
Definition is_min (P : Q -> Prop) (d : Q) : Prop := P d /\ forall e, P e -> d <= e.
Definition is_max (P : Q -> Prop) (d : Q) : Prop := P d /\ forall e, P e -> e <= d.

(* (34) p. 22 and (77a) p. 43: g(x) is at least s(g).  The argument s is the
   value s(g) of the contextual standard function. *)
Definition pos_rel {X : Type} (s : Q) (m : X -> Q) (x : X) : Prop := s <= m x.
(* (53a) p. 34, (77b) p. 43: g(x) is above min(scale(g)). *)
Definition pos_min {X : Type} (P : Q -> Prop) (m : X -> Q) (x : X) : Prop :=
  exists d, is_min P d /\ d < m x.
(* (53b) p. 34, (77c) p. 43: g(x) = max(scale(g)). *)
Definition pos_max {X : Type} (P : Q -> Prop) (m : X -> Q) (x : X) : Prop :=
  exists d, is_max P d /\ m x == d.

Inductive sense := Rel | MinS | MaxS.
Definition holds {X : Type} (P : Q -> Prop) (s : Q) (k : sense) (m : X -> Q) (x : X) : Prop :=
  match k with Rel => pos_rel s m x | MinS => pos_min P m x | MaxS => pos_max P m x end.

(* Ours: every degree of the scale is the degree of some object. *)
Definition attained {X : Type} (P : Q -> Prop) (m : X -> Q) : Prop :=
  forall d, P d -> exists x, m x == d.

(* p. 21, p. 50: s(g) is the minimal degree that represents a significant
   amount.  Sig is the set of significant degrees (ours). *)
Definition least_significant (P Sig : Q -> Prop) (s : Q) : Prop :=
  P s /\ Sig s /\ forall d, P d -> Sig d -> s <= d.

(* Statement 1 (bridge).  (34) p. 22, and p. 21, p. 50.
   (a) If significance is closed upwards and a least significant degree
       exists, (34) says exactly that x has a significant degree.
   (b) Ours.  The Atlas relative positive AP_rel is strict.  On every scale
       of (78), an Atlas standard with some degree above it is not
       equivalent to (34) for any choice of standard: the degrees above it
       are a significance set without a least member.
   (c) Ours.  On any finite list of objects the two forms are
       interchangeable. *)
Definition positive_form_statement : Prop :=
  (forall (X : Type) (P Sig : Q -> Prop) (m : X -> Q) (s : Q) (x : X),
     (forall d e, P d -> P e -> d <= e -> Sig d -> Sig e) ->
     least_significant P Sig s -> P (m x) ->
     (pos_rel s m x <-> Sig (m x))) /\
  (forall (sc : scale) (std d0 : Q),
     in_scale sc std -> in_scale sc d0 -> std < d0 ->
     ~ (exists s, least_significant (in_scale sc) (fun d => std < d) s) /\
     ~ (exists s, forall d, in_scale sc d ->
          (pos_rel s (fun e : Q => e) d <-> AP_rel Q std (fun e => e) d))) /\
  (forall (X : Type) (m : X -> Q) (l : list X) (t : Q),
     (exists s, forall x, In x l -> (pos_rel t m x <-> AP_rel X s m x)) /\
     (exists s, forall x, In x l -> (AP_rel X t m x <-> pos_rel s m x))).

(* ------------------------------------------------------------------ *)
(* Comparison classes as domains, and the partition requirement        *)
(* ------------------------------------------------------------------ *)

(* (28) p. 19: a for-PP restricts the domain of the measure function.  An
   adjective meaning is a domain with a measure on it.  Domains are Boolean
   (ours), so that a standard function can depend on them without a classical
   axiom. *)
Record adj (X : Type) := { dom : X -> bool; deg : X -> Q }.
Arguments dom {X}. Arguments deg {X}.
Definition for_a {X : Type} (N : X -> bool) (g : adj X) : adj X :=
  {| dom := fun x => dom g x && N x; deg := deg g |}.

(* p. 23: the standard must support a partitioning of the domain of the
   predicate into two non-empty sets. *)
Definition partitions {X : Type} (s : Q) (g : adj X) : Prop :=
  (exists x, dom g x = true /\ pos_rel s (deg g) x) /\
  (exists y, dom g y = true /\ ~ pos_rel s (deg g) y).

(* p. 22, the similarity constraint: one has a significant degree if and
   only if the other does. *)
Definition alike {X : Type} (s : Q) (m : X -> Q) (x y : X) : Prop :=
  pos_rel s m x <-> pos_rel s m y.

(* The domain is just {x, y}. *)
Definition only_two {X : Type} (g : adj X) (x y : X) : Prop :=
  forall z, dom g z = true <-> z = x \/ z = y.

Inductive animal := Jumbo | Dumbo | Mickey | Minnie.
Definition size (a : animal) : Q :=
  match a with Jumbo => 50 | Dumbo => 60 | Mickey => 1 | Minnie => 2 end.
Definition elephant (a : animal) : bool :=
  match a with Jumbo | Dumbo => true | _ => false end.
(* The skolem function f_x of (37b): the animals of the same kind as x. *)
Definition like (x y : animal) : bool := eqb (elephant x) (elephant y).
Definition large : adj animal := {| dom := fun _ => true; deg := size |}.

(* Statement 2.  Sections 2.4 and 2.5.
   (a) (22) p. 17, note 18 p. 26: under the partition requirement the
       objects with the least degree in the domain are not A, and those with
       the greatest are; so "A for an N, though the least A of the Ns" is
       contradictory.
   (b) (35) pp. 22-23: if the domain is just {x, y} and the standard
       partitions it, "x is A" and "x is more A than y" are equivalent.
   (c) (36a) pp. 23-24: if x and y are also treated alike there is no such
       standard.
   (d) p. 24 says that the degree of the shorter novel would support a
       partition of the two novels.  With (34) as printed it does not: both
       novels reach it.  With the strict Atlas AP_rel it does.
   (e) (30), (37b) pp. 19, 25; note 17: one standard function s of adjective
       meanings, partitioning each class, makes Dumbo and Minnie both large
       relative to things like them and Jumbo not; no single standard does
       that (it would count Jumbo). *)
Definition comparison_class_statement : Prop :=
  (forall (X : Type) (g : adj X) (s : Q) (x : X),
     partitions s g -> dom g x = true ->
     ((forall y, dom g y = true -> deg g x <= deg g y) -> ~ pos_rel s (deg g) x) /\
     ((forall y, dom g y = true -> deg g y <= deg g x) -> pos_rel s (deg g) x)) /\
  (forall (X : Type) (g : adj X) (s : Q) (x y : X), only_two g x y ->
     (partitions s g -> (pos_rel s (deg g) x <-> more X (deg g) x y)) /\
     ~ (partitions s g /\ alike s (deg g) x y)) /\
  (forall (X : Type) (g : adj X) (x y : X), only_two g x y -> more X (deg g) x y ->
     ~ partitions (deg g y) g /\
     AP_rel X (deg g y) (deg g) x /\ ~ AP_rel X (deg g y) (deg g) y) /\
  (exists s : adj animal -> Q,
     (forall x, partitions (s (for_a (like x) large)) (for_a (like x) large)) /\
     (forall x, pos_rel (s (for_a (like x) large)) size x <-> (x = Dumbo \/ x = Minnie)) /\
     ~ (exists c, forall x, pos_rel c size x <-> (x = Dumbo \/ x = Minnie))).

(* ------------------------------------------------------------------ *)
(* The entailment tests, in general                                    *)
(* ------------------------------------------------------------------ *)

(* "x is more A than y" entails "x is A" / "y is not A".  The comparative
   is the Atlas one, (5b) p. 6. *)
Definition gives_pos {X : Type} (m : X -> Q) (A : X -> Prop) : Prop :=
  forall x y, more X m x y -> A x.
Definition gives_neg {X : Type} (m : X -> Q) (A : X -> Prop) : Prop :=
  forall x y, more X m x y -> ~ A y.

Definition two_objects (b : bool) : Q := if b then 3 # 4 else 1 # 4.

(* Statement 3.  (60)-(63) pp. 36-37.  For a scale P that is dense and has
   all its degrees attained by objects:
   (a) minimum standard: the positive entailment holds and the negative one
       fails (if there are two degrees);
   (b) maximum standard: the negative entailment holds and the positive one
       fails (if there are two degrees);
   (c) relative standard s on the scale: the positive entailment fails
       whenever something is not A; the negative one holds exactly when s is
       the maximum of the scale.  So on a scale without maximum, (62)-(63)
       hold for every such standard, not only in some model;
   (d) ours: the assumption that degrees are attained is needed.  With two
       objects on the open scale and a standard between them, both
       entailments hold for a relative adjective;
   (e) the hypotheses are met on each scale of (78). *)
Definition entailment_tests_statement : Prop :=
  (forall (X : Type) (P : Q -> Prop) (m : X -> Q),
     dense P -> attained P m -> (forall x, P (m x)) ->
     (forall lo d, is_min P lo -> P d -> lo < d ->
        gives_pos m (pos_min P m) /\ ~ gives_neg m (pos_min P m)) /\
     (forall hi d, is_max P hi -> P d -> d < hi ->
        gives_neg m (pos_max P m) /\ ~ gives_pos m (pos_max P m)) /\
     (forall s, P s ->
        ((exists y, ~ pos_rel s m y) -> ~ gives_pos m (pos_rel s m)) /\
        (gives_neg m (pos_rel s m) <-> is_max P s))) /\
  ((forall b, in_scale TotallyOpen (two_objects b)) /\
   gives_pos two_objects (pos_rel (1 # 2) two_objects) /\
   gives_neg two_objects (pos_rel (1 # 2) two_objects)) /\
  (forall sc : scale, dense (in_scale sc) /\
     attained (in_scale sc) (fun d : {q : Q | in_scale sc q} => proj1_sig d) /\
     in_scale sc (1 # 2) /\ exists d, in_scale sc d /\ d < 1 # 2).

(* ------------------------------------------------------------------ *)
(* Interpretive Economy                                                *)
(* ------------------------------------------------------------------ *)

(* p. 48: a sense is an option for a scale if its reference point exists. *)
Definition option_for (P : Q -> Prop) (k : sense) : Prop :=
  match k with
  | Rel => True
  | MinS => exists d, is_min P d
  | MaxS => exists d, is_max P d
  end.
(* Our reading of (86) p. 49, following its use on p. 51: count the
   ingredients of the truth conditions that come from the context rather
   than from the adjective; s is one, min and max of the scale are none. *)
Definition contextual (k : sense) : nat := match k with Rel => 1 | _ => 0 end.
Definition economical (P : Q -> Prop) (k : sense) : Prop :=
  option_for P k /\ forall j, option_for P j -> (contextual k <= contextual j)%nat.

(* Statement 4 (bridge).  Sections 4.2 and 4.3, pp. 48-52.
   (a) For any set of degrees: the relative sense is economical exactly when
       there is neither a minimum nor a maximum, the minimum sense exactly
       when there is a minimum, the maximum sense exactly when there is a
       maximum.
   (b) On the scales of (78), by the Atlas booleans, with the Atlas truth
       conditions AP_min and AP_max.
   (c) p. 52: on a scale with minimum and maximum the maximum sense entails
       the minimum sense, and not conversely if some object lies between.
       Needs two different degrees; on a one-degree scale it fails. *)
Definition interpretive_economy_statement : Prop :=
  (forall P : Q -> Prop,
     (economical P Rel <-> (~ option_for P MinS /\ ~ option_for P MaxS)) /\
     (economical P MinS <-> option_for P MinS) /\
     (economical P MaxS <-> option_for P MaxS)) /\
  (forall sc : scale,
     (economical (in_scale sc) Rel <-> (lower_closed sc = false /\ upper_closed sc = false)) /\
     (economical (in_scale sc) MinS <-> lower_closed sc = true) /\
     (economical (in_scale sc) MaxS <-> upper_closed sc = true) /\
     (forall (X : Type) (m : X -> Q) (x : X),
        (lower_closed sc = true -> (pos_min (in_scale sc) m x <-> AP_min X m x)) /\
        (upper_closed sc = true -> (pos_max (in_scale sc) m x <-> AP_max X m x)))) /\
  (forall (X : Type) (P : Q -> Prop) (m : X -> Q) (lo hi : Q),
     is_min P lo -> is_max P hi ->
     (lo < hi -> forall x, pos_max P m x -> pos_min P m x) /\
     (forall x, lo < m x -> m x < hi -> pos_min P m x /\ ~ pos_max P m x) /\
     (lo == hi -> forall x, m x == hi -> pos_max P m x /\ ~ pos_min P m x)).

(* ------------------------------------------------------------------ *)
(* Antonyms                                                            *)
(* ------------------------------------------------------------------ *)

(* p. 46: antonyms use the same scale with the inverse order. *)
Definition flip (sc : scale) : scale :=
  match sc with LowerClosed => UpperClosed | UpperClosed => LowerClosed | c => c end.

(* "x is not A" and "x is B" are equivalent for every object. *)
Definition complementary (sc : scale) (k j : sense) : Prop :=
  forall (X : Type) (m : X -> Q) (s t : Q) (x : X), in_scale sc (m x) ->
    (~ holds (in_scale sc) s k m x <-> holds (in_scale (flip sc)) t j (antonym X m) x).

(* Statement 5 (bridge to the Atlas antonym).  (58)-(59) pp. 35-36, p. 46,
   (91) p. 52.
   (a) The antonym maps into the flipped scale.
   (b) On a scale closed at exactly one end (bent/straight, pure/impure),
       the senses that Interpretive Economy selects for the two antonyms are
       complementary, as in (58).
   (c) On the totally closed scale all four pairs of absolute senses are
       economical, and a pair is complementary exactly when one is minimum
       and the other maximum.  So (58) needs the choice of p. 35, and "not
       opaque" does not entail "transparent" when both have maximum
       standards (the reading p. 52 calls preferred).
   (d) Ours, on p. 36: relative antonyms with standards s for A and t for
       its antonym, all degrees attained.  Either some object is both or
       some object is neither, so the grey area is not only possible: it is
       there whenever no object is both.  In particular this happens if the
       two standards are the same degree of the scale: then with (34) an
       object at that degree is both A and its antonym. *)
Definition antonym_senses_statement : Prop :=
  (forall (sc : scale) (X : Type) (m : X -> Q) (x : X),
     in_scale (flip sc) (antonym X m x) <-> in_scale sc (m x)) /\
  (forall (sc : scale) (k j : sense), lower_closed sc <> upper_closed sc ->
     economical (in_scale sc) k -> economical (in_scale (flip sc)) j ->
     complementary sc k j) /\
  (forall k j : sense, k <> Rel -> j <> Rel ->
     economical (in_scale TotallyClosed) k /\
     economical (in_scale (flip TotallyClosed)) j /\
     (complementary TotallyClosed k j <-> k <> j)) /\
  (forall (sc : scale) (X : Type) (m : X -> Q) (s t : Q),
     attained (in_scale sc) m -> in_scale sc s -> in_scale (flip sc) t ->
     (exists x, pos_rel s m x /\ pos_rel t (antonym X m) x) \/
     (exists x, ~ pos_rel s m x /\ ~ pos_rel t (antonym X m) x)) /\
  (forall (X : Type) (m : X -> Q) (s : Q) (x : X), m x == s ->
     pos_rel s m x /\ pos_rel (1 - s) (antonym X m) x).

(* ------------------------------------------------------------------ *)
(* What scale(g) is                                                    *)
(* ------------------------------------------------------------------ *)

(* Note 23 p. 34: scale is "just a function from a gradable adjective
   meaning to its range".  Read literally, the range is the set of degrees
   that objects in the domain have. *)
Definition range {X : Type} (g : adj X) (d : Q) : Prop :=
  exists x, dom g x = true /\ deg g x == d.
(* The domain is finite: l lists it. *)
Definition listed {X : Type} (g : adj X) (l : list X) : Prop :=
  forall x, dom g x = true <-> In x l.

(* The Atlas doors, without the shut one. *)
Definition not_shut (d : Doors.door) : bool :=
  match d with Doors.shut => false | _ => true end.
Definition not_wide (d : Doors.door) : bool :=
  match d with Doors.wide => false | _ => true end.
Definition open_adj : adj Doors.door := {| dom := fun _ => true; deg := Doors.openness |}.

(* Statement 6 (ours, on note 23 p. 34 and p. 45).  With scale(g) the set of
   attained degrees, on a finite non-empty domain:
   (a) the range has a minimum and a maximum, so Interpretive Economy never
       selects the relative sense, for any adjective (contrast p. 48);
   (b) the minimum sense says "more A than something in the domain" and the
       maximum sense "nothing in the domain is more A";
   (c) if two degrees differ the range is not dense, against p. 44;
   (d) in the Atlas model without the shut door, the door ajar is open for
       the Atlas AP_min and not open on this reading, against (55c) p. 35;
       and a for-PP changes the maximum sense, against p. 38 ("adds nothing"):
       ajar is not maximally open, and is so among the doors that are not
       wide.
   With scale(g) a fixed set of degrees that the for-PP does not change
   (the Atlas reading), none of this arises. *)
Definition scale_as_range_statement : Prop :=
  (forall (X : Type) (g : adj X) (l : list X) (x0 : X), listed g l -> dom g x0 = true ->
     option_for (range g) MinS /\ option_for (range g) MaxS /\
     ~ economical (range g) Rel /\
     (forall x, dom g x = true ->
        (pos_min (range g) (deg g) x <-> exists y, dom g y = true /\ more X (deg g) x y) /\
        (pos_max (range g) (deg g) x <-> forall y, dom g y = true -> ~ more X (deg g) y x)) /\
     (forall x y, dom g x = true -> dom g y = true -> more X (deg g) x y -> ~ dense (range g))) /\
  (AP_min Doors.door Doors.openness Doors.ajar /\
   ~ pos_min (range (for_a not_shut open_adj)) Doors.openness Doors.ajar /\
   ~ pos_max (range open_adj) Doors.openness Doors.ajar /\
   pos_max (range (for_a not_wide open_adj)) Doors.openness Doors.ajar).

(* ------------------------------------------------------------------ *)
(* The sorites                                                         *)
(* ------------------------------------------------------------------ *)

(* The inductive premise P2 for objects whose degrees differ by at most
   eps: (2), (17), (73). *)
Definition premise2 {X : Type} (eps : Q) (m : X -> Q) (A : X -> Prop) : Prop :=
  forall x y, more X m x y -> m x - m y <= eps -> A x -> A y.

(* Statement 7.  Sections 2.3 (p. 12) and 3.2.5 (pp. 40-42).  Fixed standard.
   (a) p. 12: in any finite series from an A to a non-A there is a step at
       which the standard is crossed.
   (b) On each scale of (78), if all degrees are attained and something is
       not A, P2 is false for every positive step.
   (c) Ours: that assumption is needed.  With a gap between the objects P2
       is true, P1 is true and C is false.
   (d) (74) p. 41: for a maximum standard P2 fails at every instance: no
       object with less than a full one is full.
   (e) (75) pp. 41-42: for a minimum standard the instances that fail are
       exactly those where the second object has the minimal degree. *)
Definition sorites_statement : Prop :=
  (forall (X : Type) (m : X -> Q) (s : Q) (c : nat -> X) (n : nat),
     pos_rel s m (c 0%nat) -> ~ pos_rel s m (c n) ->
     exists i, (i < n)%nat /\ pos_rel s m (c i) /\ ~ pos_rel s m (c (S i))) /\
  (forall (sc : scale) (X : Type) (m : X -> Q) (s eps : Q),
     attained (in_scale sc) m -> (forall x, in_scale sc (m x)) ->
     in_scale sc s -> (exists y, ~ pos_rel s m y) -> 0 < eps ->
     ~ premise2 eps m (pos_rel s m)) /\
  (premise2 (1 # 4) two_objects (pos_rel (1 # 2) two_objects) /\
   pos_rel (1 # 2) two_objects true /\ ~ pos_rel (1 # 2) two_objects false) /\
  (forall (X : Type) (P : Q -> Prop) (m : X -> Q) (x y : X),
     (forall z, P (m z)) -> more X m x y ->
     ~ pos_max P m y /\
     (forall lo, is_min P lo ->
        pos_min P m x /\ (~ pos_min P m y <-> m y == lo))).

(* Statement 8.  The similarity constraint, pp. 22 and 41.  A series c 0,
   ..., c n leads from a clear case to a clear non-case.
   (a) With one standard, treating every two neighbours alike makes the two
       ends alike.  So the constraint cannot hold of all similar pairs in
       one context.
   (b) What the shift of context gives: for a pair x, y and clear cases a, b
       with m b < m a, there is a standard that keeps a A and b not A and
       treats x and y alike, unless x and y themselves reach from b to a.
   (c) So, if no single step does, every instance of P2 is acceptable in
       some context that respects the clear cases, and in no such context
       are all of them.
   (d) Ours, what it does not give: let the standard st i be the one in
       force when step i is considered.  If neighbours are treated alike at
       each step, the first object is A at the first step and the last is
       not A at the last, then some object is A in one context and not A in
       the next: the verdict on one and the same object changes. *)
Definition similarity_statement : Prop :=
  (forall (X : Type) (m : X -> Q) (s : Q) (c : nat -> X) (n : nat),
     (forall i, (i < n)%nat -> alike s m (c i) (c (S i))) -> alike s m (c 0%nat) (c n)) /\
  (forall (X : Type) (m : X -> Q) (a b x y : X), more X m a b ->
     ((exists s, pos_rel s m a /\ ~ pos_rel s m b /\ alike s m x y) <->
      ~ ((m y <= m b /\ m a <= m x) \/ (m x <= m b /\ m a <= m y)))) /\
  (forall (X : Type) (m : X -> Q) (c : nat -> X) (n : nat), more X m (c 0%nat) (c n) ->
     (forall i, (i < n)%nat -> Qabs (m (c i) - m (c (S i))) < m (c 0%nat) - m (c n)) ->
     let clear s := pos_rel s m (c 0%nat) /\ ~ pos_rel s m (c n) in
     (forall i, (i < n)%nat -> exists s, clear s /\ alike s m (c i) (c (S i))) /\
     ~ (exists s, clear s /\ forall i, (i < n)%nat -> alike s m (c i) (c (S i)))) /\
  (forall (X : Type) (m : X -> Q) (c : nat -> X) (st : nat -> Q) (n : nat),
     (forall i, (i <= n)%nat -> alike (st i) m (c i) (c (S i))) ->
     pos_rel (st 0%nat) m (c 0%nat) -> ~ pos_rel (st n) m (c (S n)) ->
     exists i, (i < n)%nat /\ pos_rel (st i) m (c (S i)) /\ ~ pos_rel (st (S i)) m (c (S i))).
