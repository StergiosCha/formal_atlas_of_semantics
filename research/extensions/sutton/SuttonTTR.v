(* Peter R. Sutton (2024), secs. 4.3-4.10, equations (25)-(41).
   This language fragment extends the Atlas implementation of Cooper (2023),
   A2-A3, A8 and A11. The model interprets the lexical predicates;
   Cooper's library supplies record types, dependent paths and typing. *)
From Coq Require Import List Bool Arith.PeanoNat.
From ttr Require TTR TTR_Model.
Import ListNotations.
Module T := TTR.
Module M := TTR_Model.

Inductive Reading := Copies | Works | Double.
Inductive Scope := OpenStock | Named (pile : nat).
Inductive Question := Individuation | Display (salient_names : list nat).
Inductive Continuation := Unmodified | TorePage | MemorisedPage.

Record Library := library {
  contents : nat -> nat -> Prop;
  in_pile : nat -> nat -> bool;
  insightful_work : nat -> bool;
  damaged_copy : nat -> bool;
  tore_page : nat -> Prop;
  memorised_page : nat -> Prop
}.
(* Observations of the two labels used for counting. The witnesses
   themselves are Cooper records. *)
Record Row := row { physical : nat; informational : nat }.

Inductive Sort := Phys | Info | BaseChoice | Evidence.
Inductive Atom := Copy (x : nat) | Work (i : nat) | Base (r : Reading) | Token (n : nat).
Definition kind a := match a with
  | Copy _ => Phys | Work _ => Info | Base _ => BaseChoice | Token _ => Evidence end.
Inductive Pred := Contents | Insight | Damage | InPile (p : nat) | HasPhysical | HasInformational | Torn | Memorised.
Definition arity k :=
  match k with Contents => [Phys;Info] | Insight | Memorised => [Info]
  | Damage | Torn | InPile _ => [Phys] | HasPhysical | HasInformational => [BaseChoice] end.
Definition physical_base r : Prop := match r with Works => False | _ => True end.
Definition informational_base r : Prop := match r with Copies => False | _ => True end.
Definition fact d k args : Prop :=
  match k,args with
  | Contents,[Copy x;Work i] => contents d x i
  | Insight,[Work i] => insightful_work d i = true
  | Damage,[Copy x] => damaged_copy d x = true
  | InPile p,[Copy x] => in_pile d p x = true
  | HasPhysical,[Base r] => physical_base r
  | HasInformational,[Base r] => informational_base r
  | Torn,[Copy x] => tore_page d x
  | Memorised,[Work i] => memorised_page d i
  | _,_ => False
  end.
Definition is_token (v : T.val Atom) :=
  match v with T.VBase (Token _) => True | _ => False end.
Definition model (d : Library) : M.model Atom Sort Pred :=
  {| M.basic_extension := fun a k => kind a = k;
     M.ptype_extension := fun k args v =>
       map kind args = arity k /\ fact d k args /\ is_token v |}.

(* Numeric identifiers for the source labels. The counting-base property
   type is represented by its observable physical/informational requirements. *)
Definition x_label := 0. Definition i_label := 1. Definition cb_label := 2.
Definition core : T.rty Sort Pred :=
  [(x_label, T.TBase Phys); (i_label,T.TBase Info); (cb_label,T.TBase BaseChoice);
   (3,T.TPty Contents [[x_label];[i_label]]); (4,T.TPty Insight [[i_label]]);
   (5,T.TPty Damage [[x_label]])].
Definition contextual (s : Scope) : T.rty Sort Pred :=
  [(6,T.TPty HasPhysical [[cb_label]]);
   (7,match s with
      | OpenStock => T.TPty HasInformational [[cb_label]]
      | Named p => T.TPty (InPile p) [[x_label]]
      end)].
Definition record_type s := T.TMeet (T.TRec core) (T.TRec (contextual s)).
Definition typed d s (v : T.rec Atom) := M.typing (model d) [] (T.VRec v) (record_type s).
Definition fields (v : T.rec Atom) (t : Row) r :=
  T.rlookup v x_label = Some (T.VBase (Copy (physical t))) /\
  T.rlookup v i_label = Some (T.VBase (Work (informational t))) /\
  T.rlookup v cb_label = Some (T.VBase (Base r)).
Definition make_record k (t : Row) r : T.rec Atom :=
  let e := T.VBase (Token k) in
  [(x_label,T.VBase (Copy (physical t)));
   (i_label,T.VBase (Work (informational t))); (cb_label,T.VBase (Base r));
   (3,e);(4,e);(5,e);(6,e);(7,e);(8,e);(9,e)].
(* (40)-(41). The page predicate and counting requirement are fields
   of the same record that satisfies the noun phrase. *)
Definition action_fields (a : Continuation) : T.rty Sort Pred :=
  match a with
  | Unmodified => []
  | TorePage => [(8,T.TPty Torn [[x_label]]);(9,T.TPty HasPhysical [[cb_label]])]
  | MemorisedPage => [(8,T.TPty Memorised [[i_label]]);(9,T.TPty HasInformational [[cb_label]])]
  end.
Definition qualifies d s r a t := exists v, T.wf_rec Atom v /\ fields v t r /\
  M.typing (model d) [] (T.VRec v) (T.TMeet (record_type s) (T.TRec (action_fields a))).
Definition apart r x y : Prop :=
  match r with
  | Copies => physical x <> physical y
  | Works => informational x <> informational y
  | Double => physical x <> physical y /\ informational x <> informational y
  end.
Definition three d s r a := exists x y z,
  qualifies d s r a x /\ qualifies d s r a y /\ qualifies d s r a z /\
  apart r x y /\ apart r y z /\ apart r x z.

(* Sutton (38): a contextually salient pile property concerns a physical
   pile and the content of the books in it, before damage is asserted. *)
Definition pile_fields p : T.rty Sort Pred :=
  [(x_label,T.TBase Phys);(i_label,T.TBase Info);
   (3,T.TPty Contents [[x_label];[i_label]]);(7,T.TPty (InPile p) [[x_label]])].
Definition coordinates v t :=
  T.rlookup v x_label = Some (T.VBase (Copy (physical t))) /\
  T.rlookup v i_label = Some (T.VBase (Work (informational t))).
Definition pile_row d p t := exists v, T.wf_rec Atom v /\ coordinates v t /\
  M.record_typing (model d) v (pile_fields p).
Definition insight_witness d t := exists e, M.typing (model d)
  [(i_label,T.VBase (Work (informational t)))] e (T.TPty Insight [[i_label]]).
Definition insightful_pile d p :=
  (exists t, pile_row d p t) /\ forall t, pile_row d p t -> insight_witness d t.
Definition cooper_referent d q s : Prop :=
  match q,s with
  | Individuation,OpenStock => True
  | Display names,Named p => In p names /\ insightful_pile d p
  | _,_ => False
  end.

Theorem model_admissible d : M.admissible Atom Sort Pred arity (model d).
Proof.
  split; [intro a; exists (kind a); reflexivity|].
  intros p ds v [H _]. rewrite <- H.
  clear H. induction ds as [|a ds IH]; [constructor|constructor; [reflexivity|exact IH]].
Qed.
Lemma labels_well_formed s : T.wf_rty Sort Pred core /\ T.wf_rty Sort Pred (contextual s).
Proof.
  destruct s; split; compute; repeat constructor; simpl; intuition discriminate.
Qed.
Lemma record_well_formed k t r : T.wf_rec Atom (make_record k t r).
Proof. compute; repeat constructor; simpl; intuition discriminate. Qed.
Lemma encoding_fields k t r : fields (make_record k t r) t r.
Proof. repeat split. Qed.

Definition meaning d s r (t : Row) :=
  contents d (physical t) (informational t) /\ insightful_work d (informational t) = true /\
  damaged_copy d (physical t) = true /\ physical_base r /\
  match s with
  | OpenStock => informational_base r
  | Named p => in_pile d p (physical t) = true
  end.
Lemma construct_record d s r t k : meaning d s r t -> typed d s (make_record k t r).
Proof.
  destruct t as [x i], s, r; unfold meaning, typed, record_type;
    cbn; intuition (congruence || auto).
Qed.

(* Extract the dependent fact from any witness. This also permits width
   extensions and reordered fields as allowed by the imported judgement. *)
Lemma read_fact d v fs lab k paths args :
  M.record_typing (model d) v fs ->
  In (lab,T.TPty k paths) fs -> T.resolve_args Atom v paths = Some args ->
  fact d k args.
Proof.
  intros HT Hin Hargs. apply T.of_rty_iff in HT.
  rewrite Forall_forall in HT. destruct (HT _ Hin) as [w [_ Htyped]].
  change (match T.resolve_args Atom v paths with
          | Some ds => M.ptype_extension (model d) k ds w | None => False end) in Htyped.
  rewrite Hargs in Htyped. exact (proj1 (proj2 Htyped)).
Qed.
Lemma one_path v l a :
  T.rlookup v l = Some (T.VBase a) -> T.resolve_args Atom v [[l]] = Some [a].
Proof. intro H. cbn. unfold T.resolve_arg. cbn. rewrite H. reflexivity. Qed.
Lemma two_paths v l l' a b :
  T.rlookup v l = Some (T.VBase a) -> T.rlookup v l' = Some (T.VBase b) ->
  T.resolve_args Atom v [[l];[l']] = Some [a;b].
Proof. intros H K. cbn. unfold T.resolve_arg. cbn. rewrite H, K. reflexivity. Qed.

Lemma sorted_field d v fs lab sort :
  M.record_typing (model d) v fs -> In (lab,T.TBase sort) fs ->
  exists a, T.rlookup v lab = Some (T.VBase a) /\ kind a = sort.
Proof.
  intros HT Hin. apply T.of_rty_iff in HT. rewrite Forall_forall in HT.
  destruct (HT _ Hin) as [[a|f] [Hlook Htype]]; [exists a; auto|contradiction].
Qed.
Theorem typed_observations d s v : typed d s v -> exists t r, fields v t r.
Proof.
  intros [H _]. change (M.record_typing (model d) v core) in H.
  assert (Hx := sorted_field d v core x_label Phys H (or_introl eq_refl)).
  assert (Hi := sorted_field d v core i_label Info H (or_intror (or_introl eq_refl))).
  assert (Hb := sorted_field d v core cb_label BaseChoice H (or_intror (or_intror (or_introl eq_refl)))).
  destruct Hx as [[x| | |] [Hx Kx]]; try discriminate.
  destruct Hi as [[|i| |] [Hi Ki]]; try discriminate.
  destruct Hb as [[| |r|] [Hb Kb]]; try discriminate.
  exists (row x i),r. unfold fields. cbn. tauto.
Qed.

Lemma recover_meaning d s r t v : typed d s v -> fields v t r -> meaning d s r t.
Proof.
  intros [Hcore Hcontext] [Hx [Hi Hcb]]. destruct t as [x i].
  change (M.record_typing (model d) v core) in Hcore.
  change (M.record_typing (model d) v (contextual s)) in Hcontext.
  pose proof (two_paths _ _ _ _ _ Hx Hi) as Hxi.
  apply one_path in Hx, Hi, Hcb.
  assert (Hcontents : fact d Contents [Copy x;Work i]).
  { eapply (read_fact d v _ 3 Contents [[x_label];[i_label]] _ Hcore); [cbn; tauto|exact Hxi]. }
  assert (Hinsight : fact d Insight [Work i]).
  { eapply (read_fact d v _ 4 Insight [[i_label]] _ Hcore); [cbn; tauto|exact Hi]. }
  assert (Hdamage : fact d Damage [Copy x]).
  { eapply (read_fact d v _ 5 Damage [[x_label]] _ Hcore); [cbn; tauto|exact Hx]. }
  assert (Hphysical : fact d HasPhysical [Base r]).
  { eapply (read_fact d v _ 6 HasPhysical [[cb_label]] _ Hcontext); [cbn; tauto|exact Hcb]. }
  split; [exact Hcontents|]. split; [exact Hinsight|]. split; [exact Hdamage|].
  split; [exact Hphysical|]. destruct s as [|p].
  - exact (read_fact _ _ _ 7 HasInformational [[cb_label]] _ Hcontext
             (or_intror (or_introl eq_refl)) Hcb).
  - exact (read_fact _ _ _ 7 (InPile p) [[x_label]] _ Hcontext
             (or_intror (or_introl eq_refl)) Hx).
Qed.

Definition action_meaning d r a t : Prop :=
  match a with
  | Unmodified => True
  | TorePage => tore_page d (physical t) /\ physical_base r
  | MemorisedPage => memorised_page d (informational t) /\ informational_base r
  end.

Theorem qualified_iff d s r a t :
  qualifies d s r a t <-> meaning d s r t /\ action_meaning d r a t.
Proof.
  split.
  - intros [v [_ [F [HC HA]]]]. split; [exact (recover_meaning _ _ _ _ _ HC F)|].
    destruct F as [Hx [Hi Hb]]. apply one_path in Hx, Hi, Hb.
    change (M.record_typing (model d) v (action_fields a)) in HA.
    destruct a; [exact I| |]; split.
    + exact (read_fact _ _ _ 8 Torn [[x_label]] _ HA (or_introl eq_refl) Hx).
    + exact (read_fact _ _ _ 9 HasPhysical [[cb_label]] _ HA (or_intror (or_introl eq_refl)) Hb).
    + exact (read_fact _ _ _ 8 Memorised [[i_label]] _ HA (or_introl eq_refl) Hi).
    + exact (read_fact _ _ _ 9 HasInformational [[cb_label]] _ HA (or_intror (or_introl eq_refl)) Hb).
  - intros [H HA]. exists (make_record 0 t r).
    split; [apply record_well_formed|]. split; [apply encoding_fields|].
    split; [apply construct_record; exact H|].
    destruct a; cbn in *; tauto.
Qed.

Lemma pile_row_iff d p t :
  pile_row d p t <-> contents d (physical t) (informational t) /\ in_pile d p (physical t) = true.
Proof.
  destruct t as [x i]. split.
  - intros [v [_ [[Hx Hi] HT]]]. split.
    + apply (read_fact d v _ 3 Contents [[x_label];[i_label]] [Copy x;Work i] HT);
        [cbn; tauto|apply two_paths; assumption].
    + apply (read_fact d v _ 7 (InPile p) [[x_label]] [Copy x] HT);
        [cbn; tauto|apply one_path; assumption].
  - intros [Hc Hp]. exists (make_record 0 (row x i) Copies).
    split; [apply record_well_formed|]. split; [split; reflexivity|].
    cbn in *. intuition (congruence || auto).
Qed.
Lemma insight_witness_iff d t : insight_witness d t <-> insightful_work d (informational t) = true.
Proof.
  destruct t. split; [intros [v [_ [Hi _]]]; exact Hi|].
  intro H. exists (T.VBase (Token 0)). cbn. auto.
Qed.

(* The display shelf has three damaged copies of exactly one work. *)
Module DisplayExample.
Definition shelf := library (fun x i => x < 3 /\ i = 0)
  (fun p _ => Nat.eqb p 0) (Nat.eqb 0) (fun x => x <? 3)
  (fun x => x < 3) (fun i => i = 0).
Lemma copy_witness x a : x < 3 -> (a = Unmodified \/ a = TorePage) ->
  qualifies shelf (Named 0) Copies a (row x 0).
Proof.
  intros H [->| ->]; apply qualified_iff;
  unfold meaning, action_meaning, shelf; simpl; rewrite (proj2 (Nat.ltb_lt x 3) H); tauto.
Qed.
Example three_damaged_copies a : a = Unmodified \/ a = TorePage -> three shelf (Named 0) Copies a.
Proof.
  intro Ha. exists (row 0 0),(row 1 0),(row 2 0).
  repeat apply conj; try (apply copy_witness; [repeat constructor|exact Ha]); cbn; discriminate.
Qed.
Example one_work_only s a : ~ three shelf s Double a.
Proof.
  intros [x [y [z [Hx [Hy [_ [[_ Hd] _]]]]]]].
  apply qualified_iff in Hx, Hy. destruct Hx as [[[H1 E1] _] _], Hy as [[[H2 E2] _] _].
  apply Hd. congruence.
Qed.
Example display_count_changes :
  three shelf (Named 0) Copies Unmodified /\ ~ three shelf OpenStock Copies Unmodified /\
  ~ three shelf (Named 0) Copies MemorisedPage.
Proof.
  split; [apply three_damaged_copies; auto|]. split;
  intros [x [y [z [Hx _]]]]; apply qualified_iff in Hx;
  destruct Hx as [H K]; unfold meaning, action_meaning in *; cbn in *; tauto.
Qed.
End DisplayExample.
