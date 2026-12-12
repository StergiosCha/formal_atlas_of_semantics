(* Applicative object calculus for the named p.104 property at order S k.
   Terms contain no W-witnesses. Classifier constants carry canonical-program certificates.  Contexts may contain
   model type syntax even when they have no realizing environment. *)
From Coq Require Import List Arith Bool.
From Programmable Require Import CooperJoint.
Import ListNotations.

Inductive term :=
| tvar (i:nat) | tind (i:nat) | tproperty | tclassifier (c:C.classifier)
| tpack (label:nat) (value:term) | tget (label:nat) (receiver:term)
| tapp (operator operand:term) | tlet (value body:term)
| tabsurd (impossible:term)
| tpair (l:nat) (a:term) (j:nat) (b:term).

Definition one_field l t := schema (plain l t no_specs).

Fixpoint eval (k:nat) (rho:list obj) (e:term) : option obj :=
  match e with
  | tvar i => nth_error rho i
  | tind i => Some (ind i)
  | tclassifier c => Some (named (record_test (S k) c))
  | tproperty => Some (named (record_dog (S k)))
  | tpack l a => option_map (fun x => record (slot l x no_fields)) (eval k rho a)
  | tget l a => match eval k rho a with
                | Some r => projection (S k) r l | None => None end
  | tapp f a => match eval k rho f, eval k rho a with
                | Some g, Some x => apply_obj g x | _, _ => None end
  | tlet a b => match eval k rho a with
                | Some x => eval k (x::rho) b | None => None end
  | tpair l a j b =>
      match eval k rho a, eval k rho b with
      | Some x, Some y => Some (record (put_value j y (slot l x no_fields)))
      | _, _ => None end
  | tabsurd _ => None
  end.

Inductive derives (k:nat) : list ty -> term -> ty -> Prop :=
| D_var G i t : nth_error G i = Some t -> derives k G (tvar i) t
| D_ind G i : derives k G (tind i) (basic Ind)
| D_classifier G c : derives k G (tclassifier c) (PropTy k)
| D_property G : derives k G tproperty (PropTy k)
| D_pack G l a t : derives k G a t -> derives k G (tpack l a) (one_field l t)
| D_get G l a t : derives k G a (one_field l t) -> derives k G (tget l a) t
| D_apply G f a s t : derives k G f (arr s t) -> derives k G a s ->
    derives k G (tapp f a) t
| D_let G a b s t : derives k G a s -> derives k (s::G) b t ->
    derives k G (tlet a b) t
| D_absurd G a t : derives k G a void -> derives k G (tabsurd a) t
| D_pair G l a j b s t : l <> j -> derives k G a s -> derives k G b t ->
    derives k G (tpair l a j b) (meet (one_field l s) (one_field j t))
| D_width_left G a s t : derives k G a (meet s t) -> derives k G a s
| D_width_right G a s t : derives k G a (meet s t) -> derives k G a t.

Definition realizes n w G rho := Forall2 (W n w) G rho.

Lemma pack_sound n w l t x : W n w t x ->
  W n w (one_field l t) (record (slot l x no_fields)).
Proof.
  intro H. pose proof (witness_is_eligible H) as A.
  destruct H as [F H]. unfold W,one_field. cbn. rewrite F,A. repeat split.
  exists x. split; [exact (lookup_first l x no_fields)|exact H].
Qed.

Lemma get_sound n w l t r : W n w (one_field l t) r ->
  exists x, projection n r l = Some x /\ W n w t x.
Proof.
  intros [F [_ [[x [P H]] _]]]. exists x. split; [exact P|].
  split; [apply andb_true_iff in F as [F _]; exact F|exact H].
Qed.

Lemma apply_sound n w s t g x : W n w (arr s t) g -> W n w s x ->
  exists y, apply_obj g x = Some y /\ W n w t y.
Proof.
  intros A X. pose proof (proj1 A) as F. apply andb_true_iff in F as [S T].
  apply (proj2 (arrow_clause n w s t S T) g) in A.
  destruct A as [f [-> [D R]]]. apply (proj1 (D x)) in X.
  destruct (apply_name f x) as [y|] eqn:E; [|contradiction].
  exists y. split; [exact E|exact (R x y E)].
Qed.

Lemma variable_sound n w G rho : realizes n w G rho ->
  forall i t, nth_error G i = Some t ->
  exists x, nth_error rho i = Some x /\ W n w t x.
Proof.
  intro H. induction H; intros [|i] t E; cbn in E |- *; try discriminate.
  - inversion E; subst. eauto.
  - eauto.
Qed.

Lemma field_sound n w l t fs x : W n w Rec (record fs) ->
  lookup fs l = Some x -> W n w t x -> W n w (one_field l t) (record fs).
Proof.
  intros [_ [A _]] L [F H]. unfold W,one_field. cbn [formed spec_ok holds satisfies].
  rewrite F. repeat split; auto. exists x. split; [|exact H].
  unfold projection. cbn in A. now rewrite A.
Qed.

Lemma meet_witness n w s t a : W n w (meet s t) a <-> W n w s a /\ W n w t a.
Proof. unfold W. cbn. rewrite andb_true_iff. tauto. Qed.

Lemma pair_sound n w l j s t x y : l <> j -> W n w s x -> W n w t y ->
  W n w (meet (one_field l s) (one_field j t)) (record (put_value j y (slot l x no_fields))).
Proof.
  intros distinct X Y.
  assert (R : W n w Rec (record (put_value j y (slot l x no_fields)))).
  { apply add_typed_value; [|eauto]. pose proof (witness_is_eligible X) as A.
    change (true=true /\ (eligible x n && true = true) /\ True). now rewrite A. }
  apply meet_witness. split.
  - eapply field_sound; [exact R| |exact X]. rewrite lookup_put.
    apply Nat.eqb_neq in distinct. rewrite distinct. apply lookup_first.
  - eapply field_sound; [exact R| |exact Y]. now rewrite lookup_put,Nat.eqb_refl.
Qed.

From Programmable Require Import CooperProperty ComputableProperty.

Theorem derivation_sound k G e t : derives k G e t ->
  forall w rho, realizes (S k) w G rho ->
  exists x, eval k rho e = Some x /\ W (S k) w t x.
Proof.
  intro D. induction D; intros w rho env; cbn.
  - eapply variable_sound; eauto.
  - exists (ind i). repeat split.
  - exists (named (record_test (S k) c)). split; [reflexivity|apply classifier_typed].
  - exists (named (record_dog (S k))). split; [reflexivity|apply property_typed].
  - destruct (IHD w rho env) as [x [E H]]. rewrite E.
    exists (record (slot l x no_fields)). split; [reflexivity|now apply pack_sound].
  - destruct (IHD w rho env) as [r [E H]]. rewrite E. now apply get_sound.
  - destruct (IHD1 w rho env) as [g [F A]], (IHD2 w rho env) as [x [X B]].
    rewrite F,X. eapply apply_sound; eauto.
  - destruct (IHD1 w rho env) as [x [E H]]. rewrite E.
    apply IHD2. now constructor.
  - destruct (IHD w rho env) as [x [_ [_ H]]]. destruct x; contradiction.
  - destruct (IHD1 w rho env) as [x [X A]], (IHD2 w rho env) as [y [Y B]].
    rewrite X,Y. eexists; split; [reflexivity|]. eapply pair_sound; eauto.
  - destruct (IHD w rho env) as [x [E H]]. apply meet_witness in H as [L R]. eauto.
  - destruct (IHD w rho env) as [x [E H]]. apply meet_witness in H as [L R]. eauto.
Qed.

Corollary no_closed_bottom k e : ~ derives k [] e void.
Proof.
  intro D. destruct (derivation_sound k [] e void D open_case [] (Forall2_nil _)) as [x [_ [_ H]]].
  destruct x; contradiction.
Qed.

(* Bind the stored property, then recover it from the record to apply it. *)
Definition stored_application i :=
  tlet (tpack 2 tproperty) (tapp (tget 2 (tvar 0)) (tpack 0 (tind i))).

Example live_store k : derives k [] (tpack 2 tproperty) (Store k).
Proof. apply D_pack, D_property. Qed.

Theorem live_derivation k i : derives k [] (stored_application i) (rec_univ k).
Proof.
  unfold stored_application. eapply D_let; [apply live_store|].
  eapply D_apply with (s:=Arg).
  - apply D_get with (l:=2), D_var. reflexivity.
  - apply D_pack, D_ind.
Qed.

Theorem live_evaluation k i : eval k [] (stored_application i) = Some (code (Res i)).
Proof. reflexivity. Qed.

(* The two occurrences of variable zero denote the same, unmodified record. *)
Definition content_record i := tpair 0 (tind i) 2 tproperty.
Definition same_record_application i :=
  tlet (content_record i) (tapp (tget 2 (tvar 0)) (tvar 0)).

Lemma content_record_derives k G i :
  derives k G (content_record i) (meet Arg (Store k)).
Proof. apply D_pair; [discriminate|apply D_ind|apply D_property]. Qed.

Theorem same_record_derivation k i :
  derives k [] (same_record_application i) (rec_univ k).
Proof.
  unfold same_record_application. eapply D_let; [apply content_record_derives|].
  eapply D_apply with (s:=Arg).
  - apply D_get with (l:=2). eapply D_width_right with (s:=Arg).
    apply D_var. reflexivity.
  - eapply D_width_left with (t:=Store k). apply D_var. reflexivity.
Qed.

Theorem same_record_evaluation k i :
  eval k [] (same_record_application i) = Some (code (Res i)).
Proof. reflexivity. Qed.

Theorem same_record_empty_result k w :
  derives k [] (same_record_application 1) (rec_univ k) /\
  eval k [] (same_record_application 1) = Some (code (Res 1)) /\
  W (S k) w (rec_univ k) (code (Res 1)) /\
  forall y, ~ W (S k) w (Res 1) y.
Proof.
  split; [apply same_record_derivation|]. split; [apply same_record_evaluation|].
  destruct (empty_result_still_returned k w) as [_ [_ result]]. exact result.
Qed.

Theorem content_record_evaluation k i :
  eval k [] (content_record i) = Some (property_bearing_argument (S k) i).
Proof. reflexivity. Qed.
