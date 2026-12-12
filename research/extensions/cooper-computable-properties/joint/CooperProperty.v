From Coq Require Import List Arith.
From Programmable Require Import CooperJoint CooperExistence.
Set Implicit Arguments.

Definition stored_property n := record (slot 2 (named (record_dog n)) no_fields).
Definition argument i := record (slot 0 (ind i) no_fields).
Definition evidence e := record (slot 1 e no_fields).

Lemma property_apply : forall n r i, projection n r 0 = Some (ind i) ->
 apply_name (record_dog n) r = Some (code (Res i)).
Proof.
 intros n [j|f|fs|t|] i H; try discriminate.
 change (match projection n (record fs) 0 with Some (ind j) => Some (code (Res j)) | _ => None end = Some (code (Res i))).
 now rewrite H.
Qed.

Lemma property_graph : forall n r y, apply_name (record_dog n) r = Some y <->
 exists i, projection n r 0 = Some (ind i) /\ y = code (Res i).
Proof.
 intros n r y; split.
 - destruct r as [| |fs| |]; try discriminate. cbn [apply_name].
   destruct (projection n (record fs) 0) as [v|] eqn:P; try discriminate.
   destruct v; try discriminate. intros [= <-]. eauto.
 - intros [i [P ->]]. now apply property_apply.
Qed.

Lemma argument_characterization : forall n w r,
 W n w Arg r <-> exists i, projection n r 0 = Some (ind i).
Proof.
 intros n w r. change ((true=true /\ record_ok n r /\
    (exists x, projection n r 0 = Some x /\ holds (basic Ind) n w x) /\ True) <-> exists i, projection n r 0 = Some (ind i)).
 split.
 - intros [_ [_ [[x [P h]] _]]]. destruct x; try contradiction; eauto.
 - intros [i P]. pose proof (@projection_valid n r 0 (ind i) P) as V.
   split; [reflexivity|]. split; [exact (proj1 V)|].
   split; [exists (ind i); split; [exact P|exact I]|exact I].
Qed.

Theorem property_domain : forall n w r, W n w Arg r <-> apply_name (record_dog n) r <> None.
Proof.
 intros n w r. rewrite argument_characterization. split.
 - intros [i P]. rewrite (@property_apply n r i P). discriminate.
 - destruct (apply_name (record_dog n) r) as [v|] eqn:E; [|tauto].
   intros _. apply property_graph in E. destruct E as [i [P _]]. eauto.
Qed.

Theorem result_characterization : forall n w i r,
 W n w (Res i) r <-> W n w Rec r /\ exists e, projection n r 1 = Some e /\ W n w (dog i) e.
Proof. intros. unfold W, Res, Rec; simpl; firstorder. Qed.

Theorem property_typed : forall k w,W (S k) w (PropTy k) (named (record_dog (S k))).
Proof.
 intros k w. unfold PropTy. destruct (@arrow_clause (S k) w Arg (rec_univ k)
   eq_refl (proj1 (proj2 (order_universes k w)))) as [_ A].
 apply A. exists (record_dog (S k)). split; [reflexivity|]. split; [apply property_domain|].
 intros x y E. apply property_graph in E. destruct E as [i [_ ->]].
 apply record_universe. split; [reflexivity|exact I].
Qed.

Theorem property_storage : forall k w, W (S k) w (Store k) (stored_property (S k)).
Proof.
 intros k w. pose proof (property_typed k w) as [F H].
 unfold W, Store, stored_property. cbn [formed spec_ok].
 rewrite F. split; [reflexivity|]. split; [reflexivity|].
 split; [exists (named (record_dog (S k))); split; [reflexivity|exact H]|exact I].
Qed.

Theorem property_field_input : forall n w i, W n w Arg (argument i) /\
 apply_name (record_dog n) (argument i) = Some (code (Res i)).
Proof.
 intros. split; [apply argument_characterization; exists i|]; reflexivity.
Qed.

Theorem empty_result_still_returned : forall k w, W (S k) w Arg (argument 1) /\
 apply_name (record_dog (S k)) (argument 1) = Some (code (Res 1)) /\
 W (S k) w (rec_univ k) (code (Res 1)) /\ forall y, ~ W (S k) w (Res 1) y.
Proof.
 intros k w. destruct (property_field_input (S k) w 1) as [A G].
 split; [exact A|]. split; [exact G|]. split.
 - apply record_universe. split; [reflexivity|exact I].
 - intros y H. apply result_characterization in H.
   destruct H as [_ [e [_ [_ h]]]]. destruct e; simpl in h; intuition discriminate.
Qed.

Theorem inhabited_result : forall n w, W n w (Res 0) (evidence (ind 0)).
Proof.
 intros. apply result_characterization; split.
 - repeat split; reflexivity.
 - exists (ind 0). split; [reflexivity|]. split; [reflexivity|].
   split; [reflexivity|left; reflexivity].
Qed.

Print Assumptions property_typed.
Print Assumptions empty_result_still_returned.

(* Store the property as a record field, retrieve it, and apply it.
   The very same order is used at storage, projection and application. *)
Theorem apply_stored_property : forall k w r i,
 projection (S k) r 0 = Some (ind i) ->
 W (S k) w (Store k) (stored_property (S k)) /\
 exists p, projection (S k) (stored_property (S k)) 2 = Some p /\
    W (S k) w (PropTy k) p /\ apply_obj p r = Some (code (Res i)).
Proof.
 intros k w r i P. split; [apply property_storage|].
 exists (named (record_dog (S k))). split; [reflexivity|].
 split; [apply property_typed|exact (@property_apply (S k) r i P)].
Qed.

Theorem stored_field_with_empty_result : forall k w,
 exists p, projection (S k) (stored_property (S k)) 2 = Some p /\
 W (S k) w (PropTy k) p /\
 apply_obj p (argument 1) = Some (code (Res 1)) /\
 forall y, ~W (S k) w (Res 1) y.
Proof.
 intros k w. destruct (@apply_stored_property k w (argument 1) 1 eq_refl) as [_ [p [P [T A]]]].
 destruct (empty_result_still_returned k w) as [_ [_ [_ E]]]. eauto 8.
Qed.

Print Assumptions apply_stored_property.
Print Assumptions stored_field_with_empty_result.

Definition property_bearing_argument n i :=
 record (slot 0 (ind i) (slot 1 (named (record_dog n)) no_fields)).

Theorem property_bearing_argument_applies : forall k w i,
 let r := property_bearing_argument (S k) i in
 W (S k) w Arg r /\ W (S k) w (Store k) r /\
 projection (S k) r 0 = Some (ind i) /\
 apply_name (record_dog (S k)) r = Some (code (Res i)) /\
 exists p, projection (S k) r 2 = Some p /\ W (S k) w (PropTy k) p /\
           apply_obj p r = Some (code (Res i)).
Proof.
 intros k w i r. assert (P : projection (S k) r 0 = Some (ind i)) by reflexivity.
 split; [apply argument_characterization; eauto|]. split.
 - pose proof (property_typed k w) as [F H]. unfold W, Store.
   cbn [formed spec_ok]. rewrite F. split; [reflexivity|]. split; [reflexivity|].
   split; [exists (named (record_dog (S k))); split; [reflexivity|exact H]|exact I].
 - split; [exact P|]. split; [now apply property_apply|].
   exists (named (record_dog (S k))). split; [reflexivity|].
   split; [apply property_typed|exact (@property_apply (S k) r i P)].
Qed.

Theorem property_bearing_argument_empty : forall k w,
 let r := property_bearing_argument (S k) 1 in
 W (S k) w Arg r /\ W (S k) w (Store k) r /\
 exists p, projection (S k) r 2 = Some p /\ W (S k) w (PropTy k) p /\
   apply_obj p r = Some (code (Res 1)) /\ W (S k) w (rec_univ k) (code (Res 1)) /\
   forall y, ~W (S k) w (Res 1) y.
Proof.
 intros k w r. destruct (property_bearing_argument_applies k w 1) as [D [S [_ [_ [p [L [T A]]]]]]].
 destruct (empty_result_still_returned k w) as [_ [_ [U E]]]. eauto 12.
Qed.

(* Witness of an old-language negative judgment changed by the larger carrier. *)
Theorem extended_empty_graph_absent : forall k w,
 ~W (S k) w (arr (PropTy k) void) (named empty_fn).
Proof.
 intros k w [_ [D _]]. pose proof (property_typed k w) as [_ P].
 apply D in P. apply P. reflexivity.
Qed.

Print Assumptions property_bearing_argument_applies.
Print Assumptions property_bearing_argument_empty.
Print Assumptions extended_empty_graph_absent.
