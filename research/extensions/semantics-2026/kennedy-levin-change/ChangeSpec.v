(* ChangeSpec.v -- statements only.  Proofs are in ChangeProofs.v.

   Source: C. Kennedy and B. Levin (2008), "Measure of Change: The
   Adjectival Core of Degree Achievements".  Read in the authors' version
   dated 27 February 2007 (30 pages); page numbers are those of that
   version.  DA = degree achievement, a verb such as "dry" or "widen".

   Atlas files reused (pinned at bbd0721), as they are defined there:
     atlas/model_theoretic/Scale_Structure.v
        scale, in_scale, upper_closed, lower_closed,
        AP_min, AP_max, AP_rel (positive forms), more (comparative)
     atlas/pilots/Davidson1967.v
        reading (action sentences with a list of event modifiers)

   Everything marked "ours" is not in the paper. *)

From Coq Require Import QArith List.
Import ListNotations.
Require Scale_Structure.
Require Davidson1967.
Module K := Scale_Structure.
Module Dv := Davidson1967.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Part A.  Scales and standards.                                       *)
(* ------------------------------------------------------------------ *)

(* Note 8, p. 12: a scale is a set of degrees with an ordering.  Ours:
   degrees are rational numbers and the ordering is <=.  The Atlas scales
   in_scale s are the four intervals between 0 and 1; a scale of inches
   is not one of them, so the general results are stated for any S. *)
Definition is_min (S : Q -> Prop) (d : Q) : Prop := S d /\ forall e, S e -> d <= e.
Definition is_max (S : Q -> Prop) (d : Q) : Prop := S d /\ forall e, S e -> e <= d.
Definition has_min (S : Q -> Prop) : Prop := exists d, is_min S d.
Definition has_max (S : Q -> Prop) : Prop := exists d, is_max S d.

(* Section 3.1, p. 14, and section 3.3, p. 20: with a minimum standard the
   positive form requires a non-minimal degree, with a maximum standard the
   maximal degree.  The paper writes the positive form with "at least"
   ((16) p. 13, (26) p. 19); see statement 6 for what this does to the
   minimum standard. *)
Definition min_std (S : Q -> Prop) (v : Q) : Prop := exists lo, is_min S lo /\ lo < v.
Definition max_std (S : Q -> Prop) (v : Q) : Prop := exists hi, is_max S hi /\ v == hi.

(* P. 14 and p. 20, ours as a definition: Interpretive Economy (18) read
   as "endpoint standards where there are endpoints, a contextual standard
   only where there are none".  The marked contextual readings of note 6
   and p. 20 and the conventional standard of "cool" are left out. *)
Inductive standard := MinStd | MaxStd | Contextual.
Definition available (S : Q -> Prop) (r : standard) : Prop :=
  match r with
  | MinStd => has_min S
  | MaxStd => has_max S
  | Contextual => ~ has_min S /\ ~ has_max S
  end.

(* ------------------------------------------------------------------ *)
(* Part B.  Difference functions and the measure of change.             *)
(* ------------------------------------------------------------------ *)

(* (23) p. 17, clause ii: the degree d when m(x)(t) is at most d, and
   otherwise just like m.  As printed it returns d, not zero. *)
Definition diff {X T : Type} (m : X -> T -> Q) (d : Q) (x : X) (t : T) : Q :=
  if Qle_bool (m x t) d then d else m x t.

(* (23) p. 17, clause i: the scale of the difference function. *)
Definition derived (S : Q -> Prop) (d : Q) : Q -> Prop := fun e => S e /\ d <= e.

(* (3b) p. 3. *)
Definition BECOME {X Event : Type} (init fin : Event -> Q)
  (P : X -> Q -> Prop) (x : X) (e : Event) : Prop :=
  ~ P x (init e) /\ P x (fin e).

Section Change.
Context {X Event : Type}.
(* P. 18: the paper's init and fin return the initial and final temporal
   intervals of an event.  Ours: they return instants, rational numbers. *)
Variables init fin : Event -> Q.
Variable S : Q -> Prop.
Variable m : X -> Q -> Q.

(* (25) p. 18, as printed. *)
Definition moc (x : X) (e : Event) : Q := diff m (m x (init e)) x (fin e).

(* Ours.  The prose of pp. 17-19 speaks of "the amount that x changes" and
   of zero when there is no positive difference.  That is the distance of
   the printed value from the derived minimum. *)
Definition amount (x : X) (e : Event) : Q := moc x e - m x (init e).

(* (27) p. 19 with the two standards of pp. 20-21, read off the derived
   scale of x and e. *)
Definition DA_min (x : X) (e : Event) : Prop :=
  min_std (derived S (m x (init e))) (moc x e).
Definition DA_max (x : X) (e : Event) : Prop :=
  max_std (derived S (m x (init e))) (moc x e).

(* The adjective with a maximum standard: "straight", "dry" (p. 14). *)
Definition pos_max (x : X) (t : Q) : Prop := max_std S (m x t).

(* (32) p. 24: a measure phrase d, on the printed function and (ours) on
   the amount of change. *)
Definition mu_printed (d : Q) (x : X) (e : Event) : Prop := d <= moc x e.
Definition mu_amount (d : Q) (x : X) (e : Event) : Prop := d <= amount x e.

(* (34a) p. 25: the degree equals the maximum of the function's scale. *)
Definition completely (x : X) (e : Event) : Prop :=
  exists hi, is_max (derived S (m x (init e))) hi /\ moc x e == hi.

(* Ours: x changes steadily in e, that is, strictly between any two
   moments of e. *)
Definition steady (x : X) (e : Event) : Prop :=
  forall s t, init e <= s -> s < t -> t <= fin e -> m x s < m x t.
End Change.

(* (34b) p. 25 as printed: min(g) > g(x)(e) >= small(g), and (ours) the
   order the prose suggests, on the amount of change. *)
Definition slightly_printed (lo small v : Q) : Prop := v < lo /\ small <= v.
Definition slightly_amended (small a : Q) : Prop := 0 < a /\ a <= small.

(* Ours: events as time intervals, and their parts.  A proper event takes
   time. *)
Definition ivl : Type := (Q * Q)%type.
Definition ibeg (e : ivl) : Q := fst e.
Definition iend (e : ivl) : Q := snd e.
Definition proper (e : ivl) : Prop := ibeg e < iend e.
Definition part (e' e : ivl) : Prop := ibeg e <= ibeg e' /\ iend e' <= iend e.

(* Ours, for the test of (2) p. 3 and (7)-(8) p. 6.  Progressive: t falls
   inside an event of the kind described through which x changes steadily.
   Perfect: such an event has ended by t.  No modality. *)
Definition progressive {X : Type} (m : X -> Q -> Q) (P : X -> ivl -> Prop)
  (x : X) (t : Q) : Prop :=
  exists e, ibeg e < t /\ t < iend e /\ steady ibeg iend m x e /\ P x e.
Definition perfect {X : Type} (P : X -> ivl -> Prop) (x : X) (t : Q) : Prop :=
  exists e, proper e /\ iend e <= t /\ P x e.

(* ------------------------------------------------------------------ *)
(* Part C.  One small model for the examples and counterexamples.       *)
(* ------------------------------------------------------------------ *)

(* Degrees of dryness on the Atlas scale TotallyClosed.  The shirt is wet
   until 0, dries steadily and is dry from 1 on; the towel dries half as
   much; the rug stays at 1/2; the coat is dry at 0 and gets wet. *)
Inductive thing := shirt | towel | rug | coat.
Definition ramp (t : Q) : Q :=
  if Qle_bool t 0 then 0 else if Qle_bool 1 t then 1 else t.
Definition dry (x : thing) (t : Q) : Q :=
  match x with
  | shirt => ramp t
  | towel => (1 # 2) * ramp t
  | rug => 1 # 2
  | coat => 1 - ramp t
  end.
Definition Closed : Q -> Prop := K.in_scale K.TotallyClosed.
Definition dried_min : thing -> ivl -> Prop := DA_min ibeg iend Closed dry.
Definition dried_max : thing -> ivl -> Prop := DA_max ibeg iend Closed dry.
Definition is_dry : thing -> Q -> Prop := pos_max Closed dry.

(* ------------------------------------------------------------------ *)
(* Part D.  Statements.                                                 *)
(* ------------------------------------------------------------------ *)

(* Statement 1.  (24) p. 18, note 15 p. 21; bridge to Scale_Structure.v.
   (a), (b) On the Atlas scales the standards of Part A are AP_max and
       AP_min of the Atlas.
   (c) "x is wider than c", the positive form of the difference function
       with a minimum standard, is the Atlas comparative "more".
   (d) Note 15: a maximum standard for the comparative would have the
       truth conditions of the positive form.  Proved when c is not itself
       maximal.
   (e) Without that condition it fails: the towel at time 1 would be
       "straighter/drier" than the fully dry shirt. *)
Definition comparative_statement : Prop :=
  (forall (X : Type) (s : K.scale) (m : X -> Q) (x : X),
     K.upper_closed s = true ->
     (max_std (K.in_scale s) (m x) <-> K.AP_max X m x)) /\
  (forall (X : Type) (s : K.scale) (m : X -> Q) (x : X),
     K.lower_closed s = true ->
     (min_std (K.in_scale s) (m x) <-> K.AP_min X m x)) /\
  (forall (X T : Type) (S : Q -> Prop) (m : X -> T -> Q) (x c : X) (t : T),
     (forall y u, S (m y u)) ->
     (min_std (derived S (m c t)) (diff m (m c t) x t) <->
      K.more X (fun y => m y t) x c)) /\
  (forall (X T : Type) (S : Q -> Prop) (m : X -> T -> Q) (x c : X) (t : T),
     (forall y u, S (m y u)) ->
     ~ max_std S (m c t) ->
     (max_std (derived S (m c t)) (diff m (m c t) x t) <-> max_std S (m x t))) /\
  (max_std (derived Closed (dry shirt 1)) (diff dry (dry shirt 1) towel 1) /\
   ~ max_std Closed (dry towel 1)).

(* Statement 2.  Pp. 18, 20-22: why "widen" is only atelic.
   (a) The derived scale always has a minimum, the initial degree.
   (b) It has a maximum exactly when the adjective's scale has one.
   (c) So, by Interpretive Economy, a DA always has the minimum standard,
       never the contextual one, and the maximum standard exactly when the
       adjective's scale has a maximum.
   (d) On the Atlas scales: exactly when the scale is upper closed.
   (e) An adjective on an open scale has only the contextual standard.
   (f) The scale of positive lengths (ours), which is not an Atlas scale,
       is open in this sense. *)
Definition scale_inheritance_statement : Prop :=
  (forall (S : Q -> Prop) (d : Q), S d -> is_min (derived S d) d) /\
  (forall (S : Q -> Prop) (d : Q), S d -> (has_max (derived S d) <-> has_max S)) /\
  (forall (S : Q -> Prop) (d : Q), S d ->
     available (derived S d) MinStd /\ ~ available (derived S d) Contextual /\
     (available (derived S d) MaxStd <-> has_max S)) /\
  (forall (s : K.scale) (d : Q), K.in_scale s d ->
     (available (derived (K.in_scale s) d) MaxStd <-> K.upper_closed s = true)) /\
  (forall r, available (K.in_scale K.TotallyOpen) r <-> r = Contextual) /\
  (forall r, available (fun d => 0 < d) r <-> r = Contextual).

(* Statement 3.  P. 4 on (4b); (12) p. 7; p. 20.  The atelic reading.
   (a) "The soup cooled" with the minimum standard: the soup is cooler at
       the end than at the beginning, with the Atlas "more" over times.
   (b) The same condition as Abusch's (4b): for some standard c, x comes to
       exceed c, with the Atlas AP_rel.
   (c) (5b) p. 5: it does not entail the adjective.  The towel dried and
       did not become dry. *)
Definition atelic_truth_statement : Prop :=
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (x : X) (e : Event),
     (forall y t, S (m y t)) ->
     (DA_min init fin S m x e <-> K.more Q (m x) (fin e) (init e)) /\
     (DA_min init fin S m x e <->
      exists c, S c /\
        BECOME init fin (fun y t => K.AP_rel X c (fun z => m z t) y) x e)) /\
  (dried_min towel (0, 1) /\ ~ is_dry towel 1).

(* Statement 4.  P. 4 ("true of any subevent of an event that it is true
   of"), p. 20; (2) p. 3, (7)-(8) p. 6.  Atelicity as the subinterval
   property.
   (a) The atelic reading holds of every proper part of e exactly when x
       changes steadily through e.
   (b) So the subinterval property needs that condition: the shirt dried
       between 0 and 2, and did not dry between 1 and 2.
   (c) With the atelic reading the progressive entails the perfect.
   (d) With the telic reading it does not: at 1/2 the shirt is drying and
       has not dried.
   (e) On a scale without a maximum the telic reading is never true. *)
Definition subinterval_statement : Prop :=
  (forall (X : Type) (S : Q -> Prop) (m : X -> Q -> Q) (x : X) (e : ivl),
     (forall y t, S (m y t)) ->
     ((forall e', proper e' -> part e' e -> DA_min ibeg iend S m x e') <->
      steady ibeg iend m x e)) /\
  (dried_min shirt (0, 2) /\ proper (1, 2) /\ part (1, 2) (0, 2) /\
   ~ dried_min shirt (1, 2)) /\
  (forall (X : Type) (S : Q -> Prop) (m : X -> Q -> Q) (x : X) (t : Q),
     (forall y u, S (m y u)) ->
     progressive m (DA_min ibeg iend S m) x t ->
     perfect (DA_min ibeg iend S m) x t) /\
  (progressive dry dried_max shirt (1 # 2) /\ ~ perfect dried_max shirt (1 # 2)) /\
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (x : X) (e : Event),
     (forall y t, S (m y t)) -> ~ has_max S -> ~ DA_max init fin S m x e).

(* Statement 5.  Pp. 15, 21, 22-23.  The telic reading.
   (a) Exact truth conditions of (27) with the maximum standard: x is
       maximal at the end or at the beginning.
   (b) If x is not maximal at the beginning, this is "x ends up maximal"
       (p. 21), it is BECOME of the adjective (20), and it entails the
       atelic reading (p. 21).
   (c) Without that condition the claims of p. 21 fail: the coat, dry at 0
       and wet at 1, satisfies the telic reading, not the atelic one, and
       does not end up dry.
   (d) Telicity in the sense of p. 15: if x changes steadily, the telic
       reading fails of every part that ends earlier.
   (e) Ours: it still holds of the parts that end with e.
   (f) "Cool", pp. 22-23, with a conventional standard s: the same
       condition is needed. *)
Definition telic_truth_statement : Prop :=
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (x : X) (e : Event),
     (forall y t, S (m y t)) ->
     (DA_max init fin S m x e <->
        pos_max S m x (fin e) \/ pos_max S m x (init e)) /\
     (~ pos_max S m x (init e) ->
        (DA_max init fin S m x e <-> pos_max S m x (fin e)) /\
        (DA_max init fin S m x e <-> BECOME init fin (pos_max S m) x e) /\
        (DA_max init fin S m x e -> DA_min init fin S m x e))) /\
  (dried_max coat (0, 1) /\ ~ dried_min coat (0, 1) /\ ~ is_dry coat 1) /\
  (forall (X : Type) (S : Q -> Prop) (m : X -> Q -> Q) (x : X) (e : ivl),
     (forall y t, S (m y t)) -> steady ibeg iend m x e ->
     (forall e', proper e' -> part e' e -> iend e' < iend e ->
        ~ DA_max ibeg iend S m x e') /\
     (DA_max ibeg iend S m x e -> proper e ->
      forall s, ibeg e <= s -> s < iend e -> DA_max ibeg iend S m x (s, iend e))) /\
  (forall (X Event : Type) (init fin : Event -> Q) (m : X -> Q -> Q)
          (x : X) (e : Event) (s : Q),
     m x (init e) < s ->
     (s <= moc init fin m x e <->
      BECOME init fin (fun y t => s <= m y t) x e)) /\
  ((1 # 2) <= moc ibeg iend dry coat (0, 1) /\ ~ (1 # 2) <= dry coat 1).

(* Statement 6 (ours; on (26)-(27) p. 19 and p. 21).  The paper writes the
   standard as stnd(g), one degree for the function g, and says that both
   endpoint standards are available for it.
   (a) On the printed function (25) the telic standard is one degree, the
       maximum of the adjective's scale.
   (b) The atelic reading cannot be read off the printed value, whatever
       the condition P on degrees.
   (c) On the amount of change the atelic standard is one degree, zero.
   (d) The telic reading cannot be read off the amount.
   (e) With "at least" as in (26), no degree s gives the atelic reading on
       the amount either; "more than" is needed.
   So the standard has to depend on x and e, as in DA_min and DA_max. *)
Definition one_standard_statement : Prop :=
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (M : Q),
     (forall y t, S (m y t)) -> is_max S M ->
     forall x e, DA_max init fin S m x e <-> moc init fin m x e == M) /\
  (~ exists P : Q -> Prop, forall x e, proper e ->
       (dried_min x e <-> P (moc ibeg iend dry x e))) /\
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q),
     (forall y t, S (m y t)) ->
     forall x e, DA_min init fin S m x e <-> 0 < amount init fin m x e) /\
  (~ exists P : Q -> Prop, forall x e, proper e ->
       (dried_max x e <-> P (amount ibeg iend dry x e))) /\
  (~ exists s : Q, forall x e, proper e ->
       (dried_min x e <-> s <= amount ibeg iend dry x e)).

(* Statement 7.  (12) p. 7, (28)-(34) pp. 23-25.  Measure phrases, slightly.
   (a) On the amount of change, "x V-ed d" for positive d says that x is d
       more at the end than at the beginning, (12), and entails the atelic
       reading.
   (b) Telicity: if x changes steadily by exactly d in e, no shorter part
       of e satisfies the measure phrase.
   (c) "Exactly" is needed because (32) says "at least": the shirt dried by
       1/4 (and more) between 0 and 1 and also between 0 and 1/2.
   (d) As printed, (25) with (32)-(33) is satisfied by any d up to the
       initial degree: a gap that stays 20 inches wide "widened 6 inches".
   (e) As printed, (34b) for "slightly" is never satisfied, whether min(g)
       is the minimum of the adjective's scale or of the derived one.
   (f) With the order reversed, "slightly" has the subinterval property on
       steady change, the atelicity claimed on p. 25. *)
Definition measure_phrase_statement : Prop :=
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (x : X) (e : Event) (d : Q),
     (forall y t, S (m y t)) -> 0 < d ->
     (mu_amount init fin m d x e <-> m x (init e) + d <= m x (fin e)) /\
     (mu_amount init fin m d x e -> DA_min init fin S m x e)) /\
  (forall (X : Type) (m : X -> Q -> Q) (x : X) (e : ivl) (d : Q),
     0 < d -> steady ibeg iend m x e -> amount ibeg iend m x e == d ->
     (forall s t, s == t -> m x s == m x t) ->
     mu_amount ibeg iend m d x e /\
     forall e', proper e' -> part e' e ->
       ibeg e < ibeg e' \/ iend e' < iend e -> ~ mu_amount ibeg iend m d x e') /\
  (steady ibeg iend dry shirt (0, 1) /\
   mu_amount ibeg iend dry (1 # 4) shirt (0, 1) /\
   mu_amount ibeg iend dry (1 # 4) shirt (0, 1 # 2)) /\
  ((forall (X Event : Type) (init fin : Event -> Q) (m : X -> Q -> Q)
           (x : X) (e : Event) (d : Q),
      d <= m x (init e) -> mu_printed init fin m d x e) /\
   (let gap := fun (_ : unit) (_ : Q) => 20 in
    mu_printed ibeg iend gap 6 tt (0, 1) /\ ~ mu_amount ibeg iend gap 6 tt (0, 1))) /\
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (x : X) (e : Event) (lo small : Q),
     (forall y t, S (m y t)) ->
     is_min S lo \/ is_min (derived S (m x (init e))) lo ->
     ~ slightly_printed lo small (moc init fin m x e)) /\
  (forall (X : Type) (m : X -> Q -> Q) (x : X) (e : ivl) (small : Q),
     (forall s t, s == t -> m x s == m x t) ->
     steady ibeg iend m x e ->
     slightly_amended small (amount ibeg iend m x e) ->
     forall e', proper e' -> part e' e ->
       slightly_amended small (amount ibeg iend m x e')).

(* Statement 8 (ours; note 1 p. 2 on causatives, (29a) p. 23, (34a) p. 25).
   Bridge to Davidson1967.v.  The causative "a dried x" is a Davidsonian
   action sentence whose action is "a caused e, and x dried in e".
   (a) Preserved: if x is not maximal when the events that a causes begin,
       the telic causative entails the atelic one, with any sublist of the
       event modifiers; and the telic causative is the atelic one with
       "completely" added to Davidson's list of modifiers.
   (b) Separating: "completely" is not one event predicate for all
       objects.  No predicate P of events alone turns the atelic reading
       into the telic one.  (In (0,1) the shirt and the towel both dry, the
       shirt completely.)
   (c) Instance: with a cause of the event (0,1) alone, the shirt satisfies
       the condition of (a) and the telic causative with a modifier; the
       towel satisfies only the atelic one. *)
Definition causative {X Event : Type} (caused : X -> Event -> Prop)
  (V : X -> Event -> Prop) (a x : X) (e : Event) : Prop := caused a e /\ V x e.

Definition davidson_statement : Prop :=
  (forall (X Event : Type) (init fin : Event -> Q) (S : Q -> Prop)
          (m : X -> Q -> Q) (caused : X -> Event -> Prop) (a x : X)
          (keep full : list (Event -> Prop)),
     (forall y t, S (m y t)) ->
     (forall e, caused a e -> ~ pos_max S m x (init e)) ->
     (incl keep full ->
      Dv.reading X Event (causative caused (DA_max init fin S m)) a x full ->
      Dv.reading X Event (causative caused (DA_min init fin S m)) a x keep) /\
     (Dv.reading X Event (causative caused (DA_max init fin S m)) a x full <->
      Dv.reading X Event (causative caused (DA_min init fin S m)) a x
        (completely init fin S m x :: full))) /\
  (~ exists P : ivl -> Prop, forall x e, proper e ->
       (dried_max x e <-> dried_min x e /\ P e)) /\
  (let caused := fun (_ : thing) (e : ivl) => e = (0, 1) in
   let by_noon := fun e : ivl => iend e <= 1 in
   (forall e, caused rug e -> ~ is_dry shirt (ibeg e)) /\
   Dv.reading thing ivl (causative caused dried_max) rug shirt [by_noon] /\
   Dv.reading thing ivl (causative caused dried_min) rug towel [by_noon] /\
   ~ Dv.reading thing ivl (causative caused dried_max) rug towel []).
