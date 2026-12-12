(* The claim to be reviewed. Forms and witnesses are left open in this
   signature. Codes, canonical finite maps, the function graphs and the two
   possibilities are the specified carrier and operations of the model. *)
From Coq Require Import List Arith.
From Programmable Require Import CooperJoint.
Import ListNotations.
Set Implicit Arguments.

Record Fragment (F:ty->nat->bool) (J:nat->world->ty->obj->Prop) : Prop := {
  recognized : forall n w t a, J n w t a -> F t n=true;
  basic_types : forall n w b, F (basic b) n=true /\ forall a,
    J n w (basic b) a <-> match b with Ind=>exists i,a=ind i
      | FunctionNames=>exists f,a=named f | Nothing=>False end;
  basic_disjoint : forall n w b u, ~ J n w (basic b) (code u);
  predicate_arity : forall n w p args, (exists t,atom p args=Some t) <->
                    Forall2 (J n w) (predicate_args p) args;
  predicate_extension : forall n w p xs t, atom p xs=Some t ->
       F t n=true /\ forall a,J n w t a <-> assignment n p w xs a;
  predicate_disjoint : forall n p w xs t, ~ assignment n p w xs (code t);
  functions : forall n w s t, F s n=true -> F t n=true ->
    F (arr s t) n=true /\ forall a,J n w (arr s t) a <->
     exists f,a=named f /\ (forall x,J n w s x <-> apply_name f x<>None) /\
                            (forall x y,apply_name f x=Some y -> J n w t y);
  singletons : forall n w t a, F t n=true -> (exists u,J n w u a) ->
    F (single t a) n=true /\ forall x,J n w (single t a) x <-> J n w t x /\ x=a;
  joins_and_meets : forall n w s u, F s n=true -> F u n=true ->
    F (join s u) n=true /\ F (meet s u) n=true /\
    (forall a,J n w (join s u) a <-> J n w s a \/ J n w u a) /\
    (forall a,J n w (meet s u) a <-> J n w s a /\ J n w u a);
  orders : forall n w,
    (forall t,F t n=true -> F t (S n)=true) /\ F (univ n) (S n)=true /\
    (forall t,J (S n) w (univ n) (code t) <-> F t n=true) /\
    ~ J (S n) w (univ n) (code (univ n));
  universe_objects : forall n w a, J (S n) w (univ n) a <->
                       exists t,a=code t /\ F t n=true;
  predicate_cumulative : forall p xs t n w a, atom p xs=Some t ->
       (J n w t a -> J (S n) w t a);
  dependent_functions : forall k w s f, F s (S k)=true ->
    J (S k) w (arr s (univ k)) (named f) ->
    F (pi s f) (S k)=true /\ forall a,J (S k) w (pi s f) a <->
    exists h,a=named h /\ (forall x,J (S k) w s x <-> apply_name h x<>None) /\
      forall x y,apply_name h x=Some y ->
        exists u,apply_name f x=Some (code u) /\ J (S k) w u y;
  records : forall n w r, J n w Rec r <->
    exists fs,r=record fs /\ forall l a,lookup fs l=Some a -> exists t,J n w t a;
  record_basics : forall n, F Rec n=true /\ F empty_rec n=true /\ F (rec_univ n) (S n)=true;
  empty_records : forall n w r, J n w empty_rec r <-> r=record no_fields;
  record_universes : forall n w a, J (S n) w (rec_univ n) a <->
       exists t,a=code t /\ F t n=true /\ rectype t;
  paths : forall n w p a x,resolve n a p=Some x <-> record_path J n w a p x;
  record_field : forall n w l s t, fresh l s -> F (schema s) n=true -> F t n=true ->
    F (schema (extend l (fixed t) s)) n=true /\ forall r,
      J n w (schema (extend l (fixed t) s)) r <->
      J n w (schema s) r /\ exists x,projection n r l=Some x /\ J n w t x;
  dependent_fields : forall k w l f ps ts s, fresh l s -> F (schema s) (S k)=true ->
    Forall (fun u=>F u (S k)=true) ts -> length ps=length ts ->
    (forall r p,J (S k) w (schema s) r -> In p ps -> resolve (S k) r p <> None) ->
    J (S k) w (arrows ts (univ k)) (named f) ->
    F (schema (extend l (by_paths f ps) s)) (S k)=true /\ forall r,
      J (S k) w (schema (extend l (by_paths f ps) s)) r <->
      J (S k) w (schema s) r /\ exists x xs c,
        projection (S k) r l=Some x /\ arguments (S k) r ps=Some xs /\
        Forall2 (J (S k) w) ts xs /\ apply_many (named f) xs=Some (code c) /\ J (S k) w c x;
  nullary_fields : forall k w l s u, fresh l s -> F (schema s) (S k)=true ->
    J (S k) w (univ k) (code u) ->
    F (schema (extend l (fixed u) s)) (S k)=true /\ forall r,
      J (S k) w (schema (extend l (fixed u) s)) r <->
      J (S k) w (schema s) r /\ exists x,projection (S k) r l=Some x /\ J (S k) w u x;
  manifest_fields : forall n w l s t x, fresh l s -> F (schema s) n=true -> J n w t x ->
    F (schema (extend l (fixed (single t x)) s)) n=true /\ forall r,
      J n w (schema (extend l (fixed (single t x)) s)) r <->
      J n w (schema s) r /\ projection n r l=Some x;
  negation_69 : forall n w t, F t n=true -> F (neg t) n=true /\ forall a,
    J n w (neg t) a <->
      exists u,F u n=true /\ (forall v x,~(J n v t x /\ J n v u x)) /\ J n w u a
}.

Lemma universes_all_objects n w a : W (S n) w (univ n) a <->
  exists t,a=code t /\ formed t n=true.
Proof.
 destruct a; try solve [split; [intros [_ H]; contradiction|intros [t [E _]]; discriminate]].
 rewrite (proj1 (proj2 (proj2 (order_universes n w))) t). split; [eauto|].
 intros [u [eq H]]; now injection eq as ->.
Qed.
Lemma rec_universes_all_objects n w a : W (S n) w (rec_univ n) a <->
  exists t,a=code t /\ formed t n=true /\ rectype t.
Proof.
 destruct a; try solve [split; [intros [_ H]; contradiction|intros [t [E _]]; discriminate]].
 rewrite record_universe. split; [eauto|]. intros [u [eq H]]; now injection eq as ->.
Qed.
Theorem model_satisfies_fragment : Fragment formed W.
Proof.
 constructor.
 - intros n w t a H. exact (proj1 H).
 - exact basic_clause.
 - exact basic_assignment_disjoint.
 - exact predicate_formation.
 - exact predicate_witness.
 - exact predicate_assignment_disjoint.
 - exact arrow_clause.
 - exact single_clause.
 - exact binary_lattice.
 - exact order_universes.
 - exact universes_all_objects.
 - exact predicate_witnesses_cumulative.
 - exact dependent_functions_A10.
 - exact rec_characterization.
 - intro n. split; [reflexivity|]. split; [reflexivity|]. exact (proj1 (proj2 (order_universes n open_case))).
 - exact empty_record_clause.
 - exact rec_universes_all_objects.
 - exact paths_A11.
 - exact plain_record_A11.
 - exact dependent_record_A11.
 - exact nullary_dependent_field.
 - exact manifest_A11.
 - exact cooper_69.
Qed.

(* Existence, including modal variation, semantic nontriviality and the
   empty-function condition, all for the same witness relation J. *)
Theorem joint_model_exists :
 exists F J, Fragment F J /\
  (forall n w,J n w (basic Ind) (ind 0) /\ (forall a,~ J n w void a)) /\
  (forall n w t,F t n=true ->
      ((exists g,J n w (arr t void) g) <-> forall a,~ J n w t a)) /\
  (forall n w t a,J n w t a -> ~ J n w (neg t) a) /\
  (forall n,~ J n open_case (dog 0) (ind 1) /\ ~ J n open_case (neg (dog 0)) (ind 1) /\
            J n settled (dog 0) (ind 1)) /\
  (forall n w,J n w negative_record (dog_record 0 2)) /\
  (forall k w i e,J (S k) w (schema negative_dog_schema) (dog_record i e) <-> J (S k) w (neg (dog i)) (ind e)) /\
  (forall n w x y answer,J (S n) w nested_type (nested_record x y answer) <-> answer=x+y).
Proof.
 exists formed,W. split; [exact model_satisfies_fragment|].
 split; [intros n w; split; [repeat split|intros a [_ H]; exact H]|].
 split; [exact empty_function_exactly|]. split; [exact same_witness_excluded|].
 split; [exact open_evidence_gap|]. split.
 - intros n w. exact (proj2 (proj2 (proj2 (positive_and_negative_evidence n w)))).
 - split; [exact dependent_negated_record|exact nested_dependent_prediction].
Qed.
Print Assumptions joint_model_exists.

(* This consequence is independent of our choice of negation, function names,
   and predicate assignments. It only uses the abstract record clause. *)
Theorem record_reflects_available_values : forall F J, Fragment F J ->
  forall n w a, J n w Rec (record (slot 0 a no_fields)) <-> exists t,J n w t a.
Proof.
 intros F J model n w a. rewrite (@records F J model).
 split.
 - intros [fs [E all]]. injection E as <-. exact (all 0 a eq_refl).
 - intros available. exists (slot 0 a no_fields). split; [reflexivity|].
   intros l x E. destruct l; [now injection E as <-|discriminate].
Qed.
Theorem new_value_new_record : forall F J, Fragment F J ->
 forall n w a, ~ (exists t,J n w t a) -> (exists t,J (S n) w t a) ->
 J (S n) w Rec (record (slot 0 a no_fields)) /\ ~ J n w Rec (record (slot 0 a no_fields)).
Proof.
 intros F J model n w a low high.
 rewrite (@record_reflects_available_values F J model (S n) w a),
         (@record_reflects_available_values F J model n w a). auto.
Qed.
Theorem full_witness_reflection_fails : forall w,
 ~ (forall t a, formed t 0=true -> W 1 w t a -> W 0 w t a).
Proof.
 intros w reflection. destruct (record_admission_changes w) as [absent present].
 exact (absent (reflection Rec type_valued eq_refl present)).
Qed.
Print Assumptions new_value_new_record.

(* Consequences of (69) alone. Let T range over the types of one order.
   Possibilities, objects and types are arbitrary in this section. *)
Section PreclusionConsequences.
  Context {Possibility Object TypeAtOrder : Type}.
  Variable witness : Possibility -> TypeAtOrder -> Object -> Prop.
  Variable negative : TypeAtOrder -> TypeAtOrder.

  Definition incompatible (t u : TypeAtOrder) :=
    forall w a, witness w t a -> witness w u a -> False.
  Definition included (u t : TypeAtOrder) :=
    forall w a, witness w u a -> witness w t a.

  Hypothesis clause69 : forall w t a, witness w (negative t) a <->
    exists u, incompatible t u /\ witness w u a.

  Theorem negation_precludes_its_argument t : incompatible t (negative t).
  Proof.
    intros w a pos negw. apply clause69 in negw as [u [apart evidence]].
    exact (apart w a pos evidence).
  Qed.

  Theorem preclusion_as_inclusion t u :
    incompatible t u <-> included u (negative t).
  Proof.
    split.
    - intros apart w a evidence. apply clause69. now exists u.
    - intros sub w a pos evidence.
      exact (@negation_precludes_its_argument t w a pos (sub w a evidence)).
  Qed.

  Theorem double_negation_introduction t : included t (negative (negative t)).
  Proof.
    apply preclusion_as_inclusion. intros w a negw pos.
    exact (@negation_precludes_its_argument t w a pos negw).
  Qed.

  Theorem triple_negation t w a :
    witness w (negative (negative (negative t))) a <-> witness w (negative t) a.
  Proof.
    split.
    - apply (proj1 (@preclusion_as_inclusion t (negative (negative (negative t))))).
      intros v x pos triple.
      exact (@negation_precludes_its_argument (negative (negative t)) v x
               (@double_negation_introduction t v x pos) triple).
    - apply double_negation_introduction.
  Qed.
End PreclusionConsequences.

(* Semantic consistency, relative to the ambient Rocq theory. At the
   specified observation, the existence of a witness of Nothing is not a
   consequence of the fragment's model clauses. *)
Corollary bottom_is_not_semantically_valid n w :
  ~ (forall F J, Fragment F J -> exists a, J n w void a).
Proof.
  intro valid. destruct joint_model_exists as [F [J [model [nontrivial _]]]].
  destruct (valid F J model) as [a bot].
  exact (proj2 (nontrivial n w) a bot).
Qed.

(* What an object-language calculus would still need. [sound_here] is the
   soundness obligation for its closed typing judgements. The model
   construction supplies the empty interpretation of Nothing. *)
Corollary sound_closed_calculus_omits_bottom (derives_closed : ty -> Prop)
    (sound_here : forall t, derives_closed t -> exists a, W 0 open_case t a) :
  ~ derives_closed void.
Proof.
  intro derivation. destruct (sound_here void derivation) as [a [_ impossible]].
  exact impossible.
Qed.

(* A fixed function graph cannot have two distinct exact domains. If Rec
   gains a witness at the next order, the old endofunctions lose that
   typing, even though the type Rec -> Rec itself remains formed. *)
Theorem growing_record_domain F J (model : Fragment F J) n w r g :
  ~ J n w Rec r -> J (S n) w Rec r ->
  J n w (arr Rec Rec) g -> ~ J (S n) w (arr Rec Rec) g.
Proof.
  intros absent present old new.
  pose proof (proj1 (@record_basics F J model n)) as rec_old.
  pose proof (proj1 (@record_basics F J model (S n))) as rec_new.
  destruct (proj1 (proj2 (@functions F J model n w Rec Rec rec_old rec_old) g) old)
    as [f [E [old_domain _]]].
  destruct (proj1 (proj2 (@functions F J model (S n) w Rec Rec rec_new rec_new) g) new)
    as [h [K [new_domain _]]].
  assert (f=h) by congruence. subst h. apply absent.
  apply (proj2 (old_domain r)). exact (proj1 (new_domain r) present).
Qed.

Corollary record_endofunction_changes_order n w :
  W n w (arr Rec Rec) (named (id_records n)) /\
  ~ W (S n) w (arr Rec Rec) (named (id_records n)).
Proof.
  split; [apply record_identity|].
  apply (@growing_record_domain formed W model_satisfies_fragment n w
           (record (boundary_record n)) (named (id_records n))).
  - intros [_ [ok _]]. exact (Nat.lt_irrefl n (proj1 (boundary_admission n n) ok)).
  - split; [reflexivity|]. split; [|exact I].
    apply boundary_admission. apply Nat.lt_succ_diag_r.
  - apply record_identity.
Qed.
