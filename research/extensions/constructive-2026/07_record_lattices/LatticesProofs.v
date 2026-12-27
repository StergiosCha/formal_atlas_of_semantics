From Coq Require Import List Bool Arith.
Require Import LatticesSpec.
Import ListNotations RecordLattices.
Theorem typing_exact : typing_statement.
Proof.
 intros r F. unfold typed,TTR_Model.record_typing.
 rewrite TTR.of_rty_iff, Forall_forall. split.
 - intros H l b Hin. specialize (H (l,TTR.TBase b)).
   assert (I:In (l,TTR.TBase b) (field_types F)).
   { apply (in_map (fun lb:nat*bool => (fst lb,@TTR.TBase bool unit (snd lb)))) in Hin. exact Hin. }
   specialize (H I). destruct H as [v [Hv HT]]. destruct v; cbn in HT;
   [subst;exact Hv|contradiction].
 - intros H x Hx. apply in_map_iff in Hx. destruct Hx as [[l b] [<- Hin]].
   exists (TTR.VBase b). split; [apply H;exact Hin|reflexivity].
Qed.
Lemma lookup_realize : forall F l b,
 NoDup(map fst F) -> In(l,b)F -> TTR.rlookup (realize F) l=Some(TTR.VBase b).
Proof.
 induction F as [|[k c] F IH]; intros l b N H; [contradiction|].
 inversion N as [|? ? Fresh ND]; subst. destruct H as [H|H].
 - inversion H; subst. cbn. rewrite Nat.eqb_refl. reflexivity.
 - cbn. destruct (Nat.eqb k l) eqn:E.
   + apply Nat.eqb_eq in E; subst. exfalso; apply Fresh.
     apply in_map with (f:=@fst nat bool) in H. exact H.
   + apply IH;auto.
Qed.
Lemma labels_realize : forall F, map fst (realize F)=map fst F.
Proof. intro F; unfold realize; rewrite map_map; reflexivity. Qed.
Theorem realization : realization_statement.
Proof.
 intros F H. split.
 - apply typing_exact. intros l b Hin. apply lookup_realize;auto.
 - unfold TTR.wf_rec; rewrite labels_realize; exact H.
Qed.
Lemma lookup_app_present : forall (r s:record) l v,
 TTR.rlookup r l=Some v -> TTR.rlookup (r++s) l=Some v.
Proof.
 induction r as [|[k u] r IH]; intros s l v H; cbn in *; [discriminate|].
 destruct (Nat.eqb k l); auto.
Qed.
Lemma lookup_realize_absent : forall F (r:record) l,
 ~In l (map fst F) -> TTR.rlookup (realize F++r) l=TTR.rlookup r l.
Proof.
 induction F as [|[k b] F IH]; intros r l H; cbn;auto.
 destruct (Nat.eqb k l) eqn:E.
 - apply Nat.eqb_eq in E;subst;exfalso;apply H;left;reflexivity.
 - apply IH. intros Hin; apply H;right;exact Hin.
Qed.
Theorem incremental : incremental_statement.
Proof.
 intros A B r NA Fr H. apply typing_exact in H. apply typing_exact.
 intros l b Hin. apply in_app_iff in Hin. destruct Hin as [Ha|Hb].
 - apply lookup_app_present. apply lookup_realize;auto.
 - rewrite lookup_realize_absent; [apply H;exact Hb|].
   intros Hin. apply in_map_iff in Hin. destruct Hin as [[k c] [E Hin]]. cbn in E;subst.
   exact (Fr l c b Hin Hb).
Qed.
Lemma wellformed_fields : forall F, NoDup(map fst F) ->
 TTR.wf_ty bool unit (TTR.TRec(field_types F)).
Proof.
 intros F H. apply TTR.wf_ty_rec_iff. split.
 - unfold TTR.wf_rty,field_types. rewrite map_map.
   change (NoDup(map fst F));exact H.
 - apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
   destruct Hx as [[l b] [<- Hx]];exact I.
Qed.
Lemma unit_eq : forall a b:unit, reflect (a=b) true.
Proof. intros [] [];constructor;reflexivity. Qed.
Theorem merge_witness : merge_statement.
Proof.
 intros A B r H. unfold merged,TTR_Model.typing,typed,TTR_Model.record_typing.
 apply TTR.merge_sound; [apply Bool.eqb_spec|apply unit_eq|apply wellformed_fields;exact H].
Qed.
Lemma common_member : forall p A B, In p (common A B) <-> In p A /\ In p B.
Proof.
 intros p A B. unfold common. rewrite filter_In.
 destruct (in_dec pair_eq_dec p B);simpl;intuition discriminate.
Qed.
Theorem lattice_bounds : lattice_statement.
Proof.
 unfold lattice_statement, precise, incl. intros A B H.
 setoid_rewrite common_member. setoid_rewrite in_app_iff. firstorder.
Qed.
Theorem candidate_update : candidate_statement.
Proof.
 intros r A B. pose proof typing_exact as TX. unfold typing_statement in TX. rewrite !TX. split.
 - unfold requirements. split.
   + intro H;split;intros l b Hin;apply H;apply in_app_iff;auto.
   + intros [HA HB] l b Hin;apply in_app_iff in Hin;destruct Hin;auto.
 - intros [H|H] l b Hin;apply common_member in Hin;apply H;tauto.
Qed.
Theorem conflict : conflict_statement.
Proof.
 intros A B l HA HB r H. apply typing_exact in H.
 assert (L:TTR.rlookup r l=Some(TTR.VBase true)).
 { apply H;apply in_app_iff;auto. }
 assert (R:TTR.rlookup r l=Some(TTR.VBase false)).
 { apply H;apply in_app_iff;auto. }
 congruence.
Qed.
Theorem join_not_disjunction : separation_statement.
Proof. unfold separation_statement; vm_compute; intuition discriminate. Qed.
Check typing_exact. Print Assumptions typing_exact.
Check realization. Print Assumptions realization.
Check incremental. Print Assumptions incremental.
Check merge_witness. Print Assumptions merge_witness.
Check lattice_bounds. Print Assumptions lattice_bounds.
Check candidate_update. Print Assumptions candidate_update.
Check conflict. Print Assumptions conflict.
Check join_not_disjunction. Print Assumptions join_not_disjunction.
Check two_steps_witness. Print Assumptions two_steps_witness.
Check inconsistent_fields. Print Assumptions inconsistent_fields.
Print typing_statement. Print realization_statement. Print incremental_statement.
Print merge_statement. Print lattice_statement. Print candidate_statement.
Print conflict_statement. Print separation_statement.

Theorem functional_incremental : functional_incremental_statement.
Proof.
 intros A B r NA F NR Dis H. split.
 - apply incremental;auto.
 - unfold TTR.wf_rec in *. rewrite map_app,labels_realize.
   apply NoDup_app;auto. intros l Hin. apply in_map_iff in Hin.
   destruct Hin as [[k b] [E Hin]]. cbn in E;subst. apply (Dis l b Hin).
Qed.
Lemma lookup_realize_member : forall A l b,
 TTR.rlookup (realize A) l=Some(TTR.VBase b) -> In(l,b) A.
Proof.
 induction A as [|[k c] A IH];intros l b H;cbn in H;[discriminate|].
 destruct (Nat.eqb k l) eqn:E.
 - apply Nat.eqb_eq in E. inversion H;subst;left;reflexivity.
 - right;apply IH;exact H.
Qed.
Lemma subtype_sound : forall A B,
 precise A B -> forall r,typed r A ->typed r B.
Proof.
 intros A B P r H. apply typing_exact in H. apply typing_exact.
 intros l b Hb. apply H;apply P;exact Hb.
Qed.
Theorem subtype_exact : subtype_statement.
Proof.
 intros A B N;split;[|apply subtype_sound].
 intros H [l b] Hin.
 pose proof (H (realize A) (proj1 (realization A N))) as K.
 apply typing_exact in K. apply lookup_realize_member. apply K;exact Hin.
Qed.
Theorem common_is_minimal : minimal_statement.
Proof.
 intros A B H NA NB;split.
 - intros [HA HB]. apply (subtype_exact A H NA) in HA.
   apply (subtype_exact B H NB) in HB.
   apply subtype_sound. intros p Hp. apply common_member;split;auto.
 - intros HH;split;intros r Hr;apply HH;
   apply (proj2 (candidate_update r A B));auto.
Qed.
Check functional_incremental. Print Assumptions functional_incremental.
Check subtype_exact. Print Assumptions subtype_exact.
Check common_is_minimal. Print Assumptions common_is_minimal.
Print functional_incremental_statement. Print subtype_statement. Print minimal_statement.
