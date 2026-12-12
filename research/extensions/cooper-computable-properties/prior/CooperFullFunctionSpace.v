(* Records that store functions, and function types witnessed by every
   set-theoretic function: the two cannot hold together at one order.

   Source: Robin Cooper, From Perception to Communication (OUP, 2023).
     A4, clause 2, p. 401     f : (T1 -> T2) iff f is a function whose domain is
                              {a | a : T1} and whose range is included in {a | a : T2}
     A11.1, p. 407            a record is a finite labelled set each of whose values
                              is of some type of the same type system
     A11.2, clauses 1-2, p. 409   r : Rec iff r is a record
     A11.2, clauses 5-6, p. 409   r : [l : T] iff r : Rec, <l, a> is in r and a : T
     Chapter 3, (30)-(31)     Ppty = ([x : Ind] -> RecType); signs store properties

   Everything below concerns one order and one possibility. The orders of A10
   classify the types Type^n; they do not separate a function type from the
   records that store its witnesses. *)

Section Diagonal.

  Variable Obj : Type.                         (* the objects of the model *)
  Variables Dom Cod Arr : Obj -> Prop.         (* witnesses of T1, of T2, of (T1 -> T2) *)
  Variable graph : Obj -> Obj -> Obj -> Prop.  (* graph f a b: the pair <a, b> is in f *)
  Variable store : Obj -> Obj.                 (* a witness of T1 that stores its argument *)

  Definition function_on (G : Obj -> Obj -> Prop) : Prop :=
    forall a, Dom a -> exists b, Cod b /\ G a b /\ forall b', G a b' -> b' = b.

  (* The model is read in classical set theory. *)
  Hypothesis classic : forall P : Prop, P \/ ~ P.

  (* Every function from the witnesses of T1 to the witnesses of T2 is an
     object and witnesses (T1 -> T2). *)
  Hypothesis full : forall G, function_on G ->
    exists f, Arr f /\ forall a b, Dom a -> (graph f a b <-> G a b).

  (* Each witness of (T1 -> T2) can be stored in a witness of T1. *)
  Hypothesis stored : forall f, Arr f -> Dom (store f).
  Hypothesis store_injective : forall f g, Arr f -> Arr g -> store f = store g -> f = g.

  (* T2 has two different witnesses. *)
  Variables c0 c1 : Obj.
  Hypothesis Hc0 : Cod c0.
  Hypothesis Hc1 : Cod c1.
  Hypothesis Hne : c0 <> c1.

  Theorem no_full_function_space : False.
  Proof.
    set (D := fun r => exists f, r = store f /\ Arr f /\ graph f r c0).
    set (G := fun a b => (D a /\ b = c1) \/ (~ D a /\ b = c0)).
    assert (HG : function_on G).
    { intros a _. destruct (classic (D a)) as [Ha | Ha].
      - exists c1. split; [exact Hc1 | split; [left; split; [exact Ha | reflexivity] |]].
        intros b' [[_ E] | [N _]]; [exact E | contradiction].
      - exists c0. split; [exact Hc0 | split; [right; split; [exact Ha | reflexivity] |]].
        intros b' [[Y _] | [_ E]]; [contradiction | exact E]. }
    destruct (full G HG) as [d [Hd Hgr]].
    pose proof (stored d Hd) as Hr.
    destruct (classic (D (store d))) as [Y | N].
    - destruct Y as [f [E [Hf Hg]]].
      assert (f = d) by (symmetry; apply store_injective; assumption). subst f.
      apply (Hgr _ _ Hr) in Hg. destruct Hg as [[_ E'] | [N _]].
      + exact (Hne E').
      + apply N. exists d. split; [reflexivity | split; [exact Hd |]].
        apply (Hgr _ _ Hr). right. split; [exact N | reflexivity].
    - apply N. exists d. split; [reflexivity | split; [exact Hd |]].
      apply (Hgr _ _ Hr). right. split; [exact N | reflexivity].
  Qed.

End Diagonal.

(* Cooper's clauses, stated as hypotheses about one system of complex types. *)

Section CooperClauses.

  Variable Obj Typ : Type.
  Variable wit : Typ -> Obj -> Prop.            (* a : T *)
  Variable is_fun : Obj -> Prop.               (* f is a function *)
  Variable graph : Obj -> Obj -> Obj -> Prop.
  Variable Arrow : Typ -> Typ -> Typ.
  Variable RecT : Typ.

  Hypothesis classic : forall P : Prop, P \/ ~ P.

  (* A4, clause 2. *)
  Definition is_function (f : Obj) (T1 T2 : Typ) : Prop :=
    is_fun f /\
    (forall a b, graph f a b -> wit T1 a /\ wit T2 b) /\
    (forall a, wit T1 a -> exists b, graph f a b) /\
    (forall a b b', graph f a b -> graph f a b' -> b = b').

  Hypothesis A4 : forall T1 T2 f, wit (Arrow T1 T2) f <-> is_function f T1 T2.

  (* "Every set-theoretic function": each functional set of pairs from the
     witnesses of T1 to the witnesses of T2 is the graph of some function
     object. This is not part of A4. It is the assumption under test. *)
  Hypothesis all_functions : forall T1 T2 (G : Obj -> Obj -> Prop),
    (forall a b, G a b -> wit T1 a /\ wit T2 b) ->
    (forall a, wit T1 a -> exists b, G a b) ->
    (forall a b b', G a b -> G a b' -> b = b') ->
    exists f, is_fun f /\ forall a b, graph f a b <-> G a b.

  Lemma full_from_clauses : forall T1 T2 (G : Obj -> Obj -> Prop),
    (forall a, wit T1 a -> exists b, wit T2 b /\ G a b /\ forall b', G a b' -> b' = b) ->
    exists f, wit (Arrow T1 T2) f /\ forall a b, wit T1 a -> (graph f a b <-> G a b).
  Proof.
    intros T1 T2 G HG.
    destruct (all_functions T1 T2 (fun a b => wit T1 a /\ G a b)) as [f [Ff Hf]].
    - intros a b [Ha Hab]. split; [exact Ha |].
      destruct (HG a Ha) as [b0 [Hb0 [_ U]]]. rewrite (U b Hab). exact Hb0.
    - intros a Ha. destruct (HG a Ha) as [b0 [_ [Hab _]]]. exists b0. split; assumption.
    - intros a b b' [Ha Hab] [_ Hab']. destruct (HG a Ha) as [b0 [_ [_ U]]].
      rewrite (U b Hab), (U b' Hab'). reflexivity.
    - exists f. split.
      + apply A4. split; [exact Ff | split; [| split]].
        * intros a b H. apply Hf in H. destruct H as [Ha Hab]. split; [exact Ha |].
          destruct (HG a Ha) as [b0 [Hb0 [_ U]]]. rewrite (U b Hab). exact Hb0.
        * intros a Ha. destruct (HG a Ha) as [b0 [_ [Hab _]]]. exists b0. apply Hf. split; assumption.
        * intros a b b' H H'. apply Hf in H. apply Hf in H'. destruct H as [Ha Hab], H' as [_ Hab'].
          destruct (HG a Ha) as [b0 [_ [_ U]]]. rewrite (U b Hab), (U b' Hab'). reflexivity.
      + intros a b Ha. split; intro H.
        * apply Hf in H. destruct H as [_ H]. exact H.
        * apply Hf. split; assumption.
  Qed.

  (* A11.1 for the shapes used: the empty labelled set, and {<l, v>} for one
     fixed ordinary label l, where v is the empty record or a witness of a
     function type. Nothing is assumed about other values. *)
  Variable record : Obj -> Prop.
  Variable empty : Obj.
  Variable one : Obj -> Obj.
  Hypothesis record_empty : record empty.
  Hypothesis record_one_empty : record (one empty).
  Hypothesis record_one_function : forall f T1 T2, wit (Arrow T1 T2) f -> record (one f).
  Hypothesis one_injective : forall f g T1 T2,
    wit (Arrow T1 T2) f -> wit (Arrow T1 T2) g -> one f = one g -> f = g.
  Hypothesis one_empty_not_empty : one empty <> empty.

  (* A11.2, clause 2. *)
  Hypothesis A11_2_Rec : forall r, wit RecT r <-> record r.

  (* 1. The type (Rec -> Rec). *)
  Theorem records_and_all_functions : False.
  Proof.
    assert (E : wit RecT empty) by (apply A11_2_Rec; exact record_empty).
    apply (no_full_function_space Obj (wit RecT) (wit RecT) (wit (Arrow RecT RecT)) graph one
             classic (full_from_clauses RecT RecT)) with (c0 := empty) (c1 := one empty).
    - intros f Hf. apply A11_2_Rec. exact (record_one_function f _ _ Hf).
    - intros f g Hf Hg. exact (one_injective f g _ _ Hf Hg).
    - exact E.
    - apply A11_2_Rec. exact record_one_empty.
    - intro H. exact (one_empty_not_empty (eq_sym H)).
  Qed.

  (* 2. Functions as well-founded sets of ordered pairs. No assumption that
     every function is a witness is used here. "inside a b" reads: a is in the
     transitive closure of b. *)
  Variable inside : Obj -> Obj -> Prop.
  Hypothesis foundation : well_founded inside.
  Hypothesis argument_inside : forall f a b, graph f a b -> inside a f.
  Hypothesis value_inside : forall f T1 T2, wit (Arrow T1 T2) f -> inside f (one f).

  Lemma no_two_cycle : forall a b, inside a b -> inside b a -> False.
  Proof.
    intro a. induction (foundation a) as [a _ IH]. intros b Hab Hba.
    exact (IH b Hba a Hba Hab).
  Qed.

  Theorem no_wellfounded_function_on_records : forall T f, ~ wit (Arrow RecT T) f.
  Proof.
    intros T f Hf.
    assert (Hr : wit RecT (one f)) by (apply A11_2_Rec; exact (record_one_function f _ _ Hf)).
    pose proof (value_inside f _ _ Hf) as Hin.
    apply A4 in Hf. destruct Hf as [_ [_ [Total _]]].
    destruct (Total (one f) Hr) as [b Hb].
    exact (no_two_cycle (one f) f (argument_inside f _ _ Hb) Hin).
  Qed.

  (* 3. The type of properties, Ppty = ([x : Ind] -> RecType). *)
  Variables Ind XInd RecTypeT : Typ.            (* Ind, [x : Ind], RecType *)
  Variable j : Obj.                             (* one individual *)
  Hypothesis Hj : wit Ind j.
  Variable has_x : Obj -> Obj -> Prop.          (* <x, a> is in r *)
  Variable with_j : Obj -> Obj.                 (* {<x, j>, <l, P>}, l an ordinary label other than x *)
  Notation Ppty := (Arrow XInd RecTypeT).
  Hypothesis record_with_j : forall P, wit Ppty P -> record (with_j P).
  Hypothesis has_x_with_j : forall P, wit Ppty P -> has_x (with_j P) j.
  Hypothesis with_j_injective : forall P Q,
    wit Ppty P -> wit Ppty Q -> with_j P = with_j Q -> P = Q.

  (* A11.2, clause 6. *)
  Hypothesis A11_2_field : forall r,
    wit XInd r <-> wit RecT r /\ exists a, has_x r a /\ wit Ind a.

  (* Two different record types (at a positive order, for instance Rec and ERec). *)
  Variables t0 t1 : Obj.
  Hypothesis Ht0 : wit RecTypeT t0.
  Hypothesis Ht1 : wit RecTypeT t1.
  Hypothesis Ht : t0 <> t1.

  Theorem property_type_and_all_functions : False.
  Proof.
    apply (no_full_function_space Obj (wit XInd) (wit RecTypeT) (wit Ppty) graph
             with_j classic (full_from_clauses XInd RecTypeT)) with (c0 := t0) (c1 := t1).
    - intros P HP. apply A11_2_field. split.
      + apply A11_2_Rec. exact (record_with_j P HP).
      + exists j. split; [exact (has_x_with_j P HP) | exact Hj].
    - exact with_j_injective.
    - exact Ht0.
    - exact Ht1.
    - exact Ht.
  Qed.

End CooperClauses.

Print Assumptions no_full_function_space.
Print Assumptions records_and_all_functions.
Print Assumptions property_type_and_all_functions.

Print Assumptions no_wellfounded_function_on_records.
