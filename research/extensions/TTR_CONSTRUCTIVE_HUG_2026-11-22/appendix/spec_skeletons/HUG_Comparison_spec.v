(* Statement checkpoint. Cooper 2023 sections 1.4.1 and 1.4.3, pp. 18-19,
   22-27, appendix A3.2 pp. 400-401, and section 6.5 pp. 256-257.
   Chatzikyriakidis and Luo 2020 sections 1.4 and 2.2.2, pp. 19-21, 30-32.
   Authors' model choices, interpretations and proposed statements. *)
From Coq Require Import List.
Require Import HUG_Syntax.
Require ttr.TTR ttr.TTR_Model MontaguePTQ.Syntax MontaguePTQ.Models.
Import ListNotations.

Inductive situation := station | park.
Inductive assignment := only_at (where_ : situation) | no_hug.
Inductive marker := boy_marker | dog_marker (which : individual) | scene (s : situation).
Inductive atom := who (i : individual) | evidence (m : marker).
Inductive basic := ind | evidence_sort.
Inductive pred := boy | dog | hug | touch.
Definition value := TTR.val atom.
Definition row := TTR.rec atom.
Definition person (x : individual) : value := TTR.VBase (who x).
Definition witness (m : marker) : value := TTR.VBase (evidence m).
Definition sort_of (a : atom) : basic := match a with who _ => ind | evidence _ => evidence_sort end.
Definition basic_holds (a : atom) (b : basic) := sort_of a = b.
Definition arity (p : pred) : list basic :=
  match p with hug | touch => [ind; ind] | _ => [ind] end.

(* F sets the witnesses of each ptype. Only the extension of hug varies.
   Individuals, noun witnesses, touch and the situation domain stay fixed. *)
Inductive assigned (m : assignment) : pred -> list atom -> value -> Prop :=
| boy_member : assigned m boy [who Leo] (witness boy_marker)
| fido_member : assigned m dog [who Fido] (witness (dog_marker Fido))
| rex_member : assigned m dog [who Rex] (witness (dog_marker Rex))
| hug_member (s : situation) : m = only_at s ->
    assigned m hug [who Leo; who Fido] (witness (scene s))
| touch_member : assigned m touch [who Leo; who Fido] (witness (scene park)).

Definition model (m : assignment) : TTR_Model.model atom basic pred :=
  {| TTR_Model.basic_extension := basic_holds; TTR_Model.ptype_extension := assigned m |}.

Definition x := TTR.Examples.l_x.
Definition y := TTR.Examples.l_y.
Definition c1 := TTR.Examples.l_c1.
Definition c2 := TTR.Examples.l_c2.
Definition e := TTR.Examples.l_e.
Definition reporter : TTR.label := 5.
Definition event_type : TTR.ty basic pred := TTR.TPty hug [[x];[y]].
Definition fields : TTR.rty basic pred :=
  [(x,TTR.TBase ind); (c1,TTR.TPty boy [[x]]); (y,TTR.TBase ind);
   (c2,TTR.TPty dog [[y]]); (e,event_type)].
Definition fields_dog_first : TTR.rty basic pred :=
  [(y,TTR.TBase ind); (c2,TTR.TPty dog [[y]]); (x,TTR.TBase ind);
   (c1,TTR.TPty boy [[x]]); (e,event_type)].
Definition fields_with_reporter := fields ++ [(reporter,TTR.TBase ind)].
Definition make_row (a : individual) (ba : value) (b : individual) (db ev : value) : row :=
  [(x,person a);(c1,ba);(y,person b);(c2,db);(e,ev)].
Definition occurrence (a b : individual) (s : situation) : row :=
  make_row a (witness boy_marker) b (witness (dog_marker b)) (witness (scene s)).
Definition report (r : individual) := occurrence Leo Fido station ++ [(reporter,person r)].
Definition agrees_on (ls : list TTR.label) (r1 r2 : row) :=
  map (TTR.rlookup r1) ls = map (TTR.rlookup r2) ls.
Definition declared_labels := map fst fields.
Definition observe_fields (r : row) := map (TTR.rlookup r) declared_labels.

(* Witnesses for declared terms and hypothetical terms are different inputs.
   Cooper's assignments pre-exist the choice of either input. *)
Definition fibre (m : assignment) (a b : individual) : Type :=
  {v : value | TTR_Model.ptype_extension (model m) hug [who a;who b] v}.
Definition realizes (m : assignment) (S : signature) :=
  forall n : event_name S, fibre m (fst (endpoints S n)) (snd (endpoints S n)).
Definition realizes_context {V} (m : assignment) (env : V -> individual) (G : context V) :=
  forall k : hyp_name G, fibre m (denote env (fst (hyp_atom G k)))
                               (denote env (snd (hyp_atom G k))).
Definition interpret_event {V S G a b} {env : V -> individual} {m}
    (names : realizes m S) (hyps : realizes_context m env G)
    (t : hug_term S G a b) : fibre m (denote env a) (denote env b) :=
  match t with declared _ _ n => names n | assumed _ _ k => hyps k end.

Definition interpret_package {V S G} {env : V -> individual} {m}
    (names : realizes m S) (hyps : realizes_context m env G)
    (r : package S G) : row :=
  let a := denote env (subject r) in
  let b := denote env (object r) in
  make_row a (witness boy_marker) b (witness (dog_marker b))
           (proj1_sig (interpret_event names hyps (event_field r))).

Definition subst_paths_statement : Prop :=
  forall V W (s : V -> term W) (env : W -> individual) (a b : term V) ba db ev,
    let r := make_row (denote (fun i => denote env (s i)) a) ba
                      (denote (fun i => denote env (s i)) b) db ev in
    TTR.resolve_args atom r [[x];[y]] =
      Some [who (denote env (substitute s a)); who (denote env (substitute s b))].
Definition package_sound_statement : Prop :=
  forall V S G (env : V -> individual) m (names : realizes m S)
    (hyps : realizes_context m env G) (r : package S G),
    TTR_Model.record_typing (model m) (interpret_package names hyps r) fields.
Definition exchange_statement : Prop :=
  (forall V S G (r : @package S V G), unexchange (exchange r) = r) /\
  (forall V S G (r : @dog_first S V G), exchange (unexchange r) = r).
Definition label_order_statement : Prop :=
  forall m r, TTR_Model.record_typing (model m) r fields <->
              TTR_Model.record_typing (model m) r fields_dog_first.

(* Truth at a world/time index in the actual Atlas PTQ type domain.
   The binary relation type is an IL semantic type, not PTQ's English TV category.
   No Boolean reflection on arbitrary Prop and no full PTQ model are used.
   Montague 1973, reprint pp. 24-25, Atlas MontaguePTQ.Models.domain. *)
Definition frame : Models.frame :=
  {| Models.entity := individual; Models.world := assignment; Models.time := unit;
     Models.entity_nonempty := inhabits Leo; Models.world_nonempty := inhabits no_hug;
     Models.time_nonempty := inhabits tt; Models.time_le := fun _ _ : unit => True;
     Models.time_refl := fun _ => I; Models.time_trans := fun _ _ _ _ _ => I;
     Models.time_antisym := fun a b _ _ =>
       match a, b return a = b with tt, tt => eq_refl end;
     Models.time_total := fun _ _ => or_introl I |}.
Definition hug_intension : Models.domain frame
    (Syntax.intens (Syntax.arr Syntax.e (Syntax.arr Syntax.e Syntax.t))) :=
  fun i a b =>
    match fst i, a, b with only_at _, Leo, Fido => true | _,_,_ => false end.
Definition relational_truth (m : assignment) (a b : individual) :=
  exists v, TTR_Model.ptype_extension (model m) hug [who a;who b] v.
Definition local_support (m : assignment) (a b : individual) (s : situation) :=
  TTR_Model.ptype_extension (model m) hug [who a;who b] (witness (scene s)).
Definition truth_statement : Prop :=
  forall (i : Models.index frame) a b,
    hug_intension i a b = true <-> relational_truth (fst i) a b.

Definition event_substitution_statement : Prop :=
  forall V W (s : V -> term W) (env : W -> individual) (a b : term V)
    ba db ev m,
    let r := make_row (denote (fun i => denote env (s i)) a) ba
                      (denote (fun i => denote env (s i)) b) db ev in
    TTR_Model.typing (model m) r ev event_type <->
    TTR_Model.ptype_extension (model m) hug
      [who (denote env (substitute s a)); who (denote env (substitute s b))] ev.

(* Closed examples. The cohort of models has the same A, boy and dog.
   Names in these examples were introduced here. *)
Definition closed_env : Empty_set -> individual := empty_elim.
Definition bare_names (m : assignment) : realizes m bare := fun z => match z with end.
Definition empty_hyps (m : assignment) : realizes_context m closed_env (no_hyp Empty_set) :=
  fun z => match z with end.
Definition station_h : realizes (only_at station) with_h :=
  fun _ => exist _ (witness (scene station)) (hug_member _ station eq_refl).
Definition park_h : realizes (only_at park) with_h :=
  fun _ => exist _ (witness (scene park)) (hug_member _ park eq_refl).

Example constant_projects :
  subject named_package = named Leo /\ object named_package = named Fido /\
  event_field named_package = named_hug.
Proof. repeat split; reflexivity. Qed.

Definition open_context : context unit :=
  {| hyp_name := unit; hyp_atom := fun _ => (named Leo,variable tt) |}.
Definition open_event : hug_term bare open_context (named Leo) (variable tt) :=
  assumed bare open_context tt.
Definition dog_subst (d : individual) (_ : unit) : term Empty_set := named d.
Example open_substitution_computes :
  subst_hug (dog_subst Fido) open_event =
  assumed bare (subst_context (dog_subst Fido) open_context) tt.
Proof. reflexivity. Qed.
Example fido_record_typed :
  TTR_Model.record_typing (model (only_at station)) (occurrence Leo Fido station) fields.
Proof. cbv; repeat split; constructor; reflexivity. Qed.
Example rex_event_empty :
  forall v, ~ TTR_Model.ptype_extension (model (only_at station)) hug [who Leo;who Rex] v.
Proof. intros v H; inversion H. Qed.
Example rex_noun_ok_event_fails :
  TTR_Model.typing (model (only_at station)) (occurrence Leo Rex station)
                   (witness (dog_marker Rex)) (TTR.TPty dog [[y]]) /\
  ~ TTR_Model.record_typing (model (only_at station)) (occurrence Leo Rex station) fields.
Proof.
  split; [apply rex_member | intros [_ [_ [_ [_ [H _]]]]]; exact (rex_event_empty _ H)].
Qed.
Example concrete_package_interpreted :
  interpret_package station_h (empty_hyps _) named_package = occurrence Leo Fido station /\
  interpret_package park_h (empty_hyps _) named_package = occurrence Leo Fido park.
Proof. split; reflexivity. Qed.
Example both_presentations :
  unexchange (exchange named_package) = named_package /\
  projT1 (exchange named_package) = named Fido /\
  TTR_Model.record_typing (model (only_at station)) (occurrence Leo Fido station)
    fields_dog_first.
Proof. cbv; repeat split; constructor; reflexivity. Qed.

(* Width in Cooper (20), pp. 23-24. Both base and richer types admit the
   two rows. Observe the sixth field only through the richer interface. *)
Example reports_typed :
  TTR_Model.record_typing (model (only_at station)) (report Maria) fields /\
  TTR_Model.record_typing (model (only_at station)) (report Nikos) fields /\
  TTR_Model.record_typing (model (only_at station)) (report Maria) fields_with_reporter /\
  TTR_Model.record_typing (model (only_at station)) (report Nikos) fields_with_reporter.
Proof. cbv; repeat split; constructor; reflexivity. Qed.
Example functional_reports :
  TTR.wf_rty basic pred fields_with_reporter /\
  TTR.wf_rec atom (report Maria) /\ TTR.wf_rec atom (report Nikos).
Proof. cbv; repeat split; repeat (constructor; [simpl; intuition discriminate|]); constructor. Qed.
Example reporter_observations :
  agrees_on declared_labels (report Maria) (report Nikos) /\
  TTR.rlookup (report Maria) e = Some (witness (scene station)) /\
  TTR.rlookup (report Maria) reporter = Some (person Maria) /\
  TTR.rlookup (report Nikos) reporter = Some (person Nikos) /\
  ~ agrees_on [reporter] (report Maria) (report Nikos).
Proof. repeat split; try reflexivity; discriminate. Qed.
Example cannot_recover_reports :
  ~ exists f : list (option value) -> row,
    f (observe_fields (report Maria)) = report Maria /\
    f (observe_fields (report Nikos)) = report Nikos.
Proof. intros [f [Hm Hn]].
  assert (same : report Maria = report Nikos) by (etransitivity; [symmetry; exact Hm | exact Hn]).
  discriminate.
Qed.

(* Soundness of an event term is given by the two-constructor eliminator
   interpret_event above. Apply it to an actual model of the bare signature. *)
Example bare_no_closed_event :
  ~ inhabited (hug_term bare (no_hyp Empty_set) (named Leo) (named Fido)).
Proof.
  intros [t]. destruct (interpret_event (bare_names no_hug) (empty_hyps no_hug) t) as [v H].
  inversion H; discriminate.
Qed.
Example extended_excludes_empty : ~ inhabited (realizes no_hug with_h).
Proof. intros [f]; destruct (f tt) as [v H]; inversion H; discriminate. Qed.
Example bare_realized_both :
  inhabited (realizes no_hug bare) /\ inhabited (realizes (only_at station) bare).
Proof. split; constructor; apply bare_names. Qed.
Example named_event_realized :
  inhabited (hug_term with_h (no_hyp Empty_set) (named Leo) (named Fido)) /\
  inhabited (realizes (only_at station) with_h).
Proof. split; constructor; [exact named_hug | exact station_h]. Qed.

Example two_sites_same_binary_extension :
  forall a b, hug_intension (only_at station,tt) a b = hug_intension (only_at park,tt) a b.
Proof. reflexivity. Qed.
Example truth_and_support :
  relational_truth (only_at station) Leo Fido /\ relational_truth (only_at park) Leo Fido /\
  ~ relational_truth no_hug Leo Fido /\
  local_support (only_at station) Leo Fido station /\ ~ local_support (only_at station) Leo Fido park /\
  local_support (only_at park) Leo Fido park /\ ~ local_support (only_at park) Leo Fido station.
Proof.
  split; [exists (witness (scene station)); constructor; reflexivity |].
  split; [exists (witness (scene park)); constructor; reflexivity |].
  split; [intros [v H]; inversion H; discriminate |].
  repeat split; try (constructor; reflexivity); intro H; inversion H; congruence.
Qed.

(* A separating test at the level of representations: materialize an
   extension as one assignment per visible label. Simply appending both
   versions violates Cooper's one-field-per-label requirement (p. 23).
   Full record objects and proofs at a smaller interface are distinct
   levels of comparison. *)
Definition as_ttr_report (r : report_expr (package with_h (no_hyp Empty_set)) six) : row :=
  interpret_package station_h (empty_hyps _) (five_fields r) ++ [(reporter,person (select_reporter r))].
Example override_selects_new_reporter :
  five_fields revised_report = five_fields original_report /\
  select_reporter original_report = Maria /\ select_reporter revised_report = Nikos /\
  as_ttr_report revised_report = report Nikos.
Proof. repeat split; reflexivity. Qed.
Example keeping_both_reporters_violates_functionality :
  ~ TTR.wf_rec atom (report Maria ++ [(reporter,person Nikos)]).
Proof.
  intro H. unfold TTR.wf_rec in H.
  change (NoDup [0;2;1;3;4;5;5]) in H.
  apply (@NoDup_remove_2 nat [0;2;1;3;4] [5] 5 H). simpl; tauto.
Qed.

Example finite_models_admissible :
  forall m, TTR_Model.admissible atom basic pred arity (model m).
Proof.
  intro m; split.
  - intro d. exists (sort_of d); reflexivity.
  - intros p ds v H. inversion H; subst; repeat constructor.
Qed.
Example swapped_arguments_fail :
  ~ exists v, TTR_Model.ptype_extension (model (only_at station)) hug [who Fido;who Leo] v.
Proof. intros [v H]; inversion H. Qed.

(* Finite checks of the two realizations of the open sequent. The Rex
   substitution is legitimate syntax. Its resulting hypothesis cannot
   be realized in the station assignment. *)
Definition fido_hyps : realizes_context (only_at station) closed_env
  (subst_context (dog_subst Fido) open_context) := fun _ => station_h tt.
Example substituted_assumption_denotes :
  proj1_sig (interpret_event (bare_names (only_at station)) fido_hyps
             (subst_hug (dog_subst Fido) open_event)) = witness (scene station).
Proof. reflexivity. Qed.
Example rex_hypothesis_unrealizable :
  ~ inhabited (realizes_context (only_at station) closed_env (subst_context (dog_subst Rex) open_context)).
Proof. intros [f]; destruct (f tt) as [v H]; exact (rex_event_empty v H). Qed.

(* Bounded finite instances of relational truth at the actual PTQ indices. *)
Example fixed_index_erasure :
  (hug_intension (only_at station,tt) Leo Fido = true <-> relational_truth (only_at station) Leo Fido) /\
  (hug_intension (no_hug,tt) Leo Fido = true <-> relational_truth no_hug Leo Fido) /\
  (hug_intension (only_at station,tt) Leo Rex = true <-> relational_truth (only_at station) Leo Rex).
Proof.
  split.
  - split; [intro H; exists (witness (scene station)); constructor; reflexivity | reflexivity].
  - split; split; try discriminate.
    + intros [v H]; inversion H; discriminate.
    + intros [v H]; inversion H.
Qed.

(* One finite comparison across all three assignments, the unique time
   and all twenty-five ordered pairs. Inverting assigned also rules out
   unlisted witnesses, including arbitrarily structured TTR values. *)
Example entire_finite_truth_table : truth_statement.
Proof.
  intros [m []] a b. split.
  - destruct m as [[]|]; destruct a, b; cbn; try discriminate;
      intro H; eexists; apply hug_member; reflexivity.
  - intros [v H]. change (assigned m hug [who a; who b] v) in H.
    inversion H; subst; reflexivity.
Qed.
Example bare_no_closed_package :
  ~ inhabited (package bare (no_hyp Empty_set)).
Proof.
  intros [r]. destruct (interpret_event (bare_names no_hug) (empty_hyps no_hug)
                          (event_field r)) as [v H].
  inversion H; discriminate.
Qed.

Example same_term_typed_in_both_models :
  TTR_Model.record_typing (model (only_at station))
    (interpret_package station_h (empty_hyps _) named_package) fields /\
  TTR_Model.record_typing (model (only_at park))
    (interpret_package park_h (empty_hyps _) named_package) fields.
Proof. cbv; repeat split; constructor; reflexivity. Qed.
Example sorted_and_five_fields :
  expand_nouns sorted_named = named_package /\
  event_field (expand_nouns sorted_named) = named_hug /\
  interpret_package station_h (empty_hyps _) (expand_nouns sorted_named) =
    occurrence Leo Fido station.
Proof. repeat split; reflexivity. Qed.

(* Cooper 2023, p. 25 (23): e : hug(x,y) |- e : touch(x,y).
   Holding the two binary extensions fixed leaves the identity of the
   supporting situation open. The counterexample satisfies the weaker
   relational inference. It is excluded when (23) is an empirical rule. *)
Definition typed_at (m : assignment) (p : pred) (a b : individual) (v : value) :=
  TTR_Model.ptype_extension (model m) p [who a;who b] v.
Definition extensional_hug_touch (m : assignment) : Prop :=
  forall a b, (exists v, typed_at m hug a b v) -> exists u, typed_at m touch a b u.
Definition same_situation_hug_touch (m : assignment) : Prop :=
  forall a b v, typed_at m hug a b v -> typed_at m touch a b v.
Example same_people_different_situation :
  extensional_hug_touch (only_at station) /\ ~ same_situation_hug_touch (only_at station).
Proof.
  split.
  - intros a b [v H]. inversion H; subst. eexists; apply touch_member.
  - intro preserve. pose proof (preserve Leo Fido (witness (scene station))
                                  (hug_member _ station eq_refl)) as H.
    inversion H.
Qed.
Example same_situation_instance : same_situation_hug_touch (only_at park).
Proof.
  intros a b v H. inversion H as [ | | | s Hs | ]; subst.
  injection Hs as Hsite; subst. apply touch_member.
Qed.
