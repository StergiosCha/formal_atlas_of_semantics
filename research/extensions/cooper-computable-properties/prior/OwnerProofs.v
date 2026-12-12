From Coq Require Import List Bool Arith Lia.
From Checkpoint Require Import OwnerStatements.
Import ListNotations.

Theorem model_admissible : model_admissible_statement.
Proof.
  intros w. split.
  - intros d. exists (kind d); reflexivity.
  - intros p ds v H. destruct ds as [|[d|d] [|b bs]];
      try (destruct v; contradiction).
    + constructor; [reflexivity | constructor].
Qed.

Theorem projection_bridge : projection_bridge_statement.
Proof.
  intros r l. induction r as [|[k v] tl IH]; [reflexivity|].
  cbn. destruct (Nat.eqb k l); [reflexivity|exact IH].
Qed.

Lemma compiled_entries : forall rows d,
    first_hit atom_eqb (Person d) (map entry rows) =
    option_map (fun oe => encode (T.VRec (owner_record (fst oe) (snd oe))))
               (first_hit Nat.eqb d rows).
Proof.
  intros rows d. induction rows as [|[k [o e]] tl IH]; [reflexivity|].
  cbn. destruct (Nat.eqb k d); auto.
Qed.

Lemma owner_evaluation : forall rows r,
  run_owner rows r =
  match read_dog r with
  | Some d => option_map (fun oe => encode (T.VRec (owner_record (fst oe) (snd oe))))
                         (first_hit Nat.eqb d rows)
  | None => None
  end.
Proof.
  intros rows r. unfold run_owner, owner_body. cbn [execute].
  rewrite projection_bridge. unfold read_dog. destruct (T.rlookup r x) as [[[d|e]|extra]|].
  - apply compiled_entries.
  - cbn. destruct rows as [|[k [o t]] tl]; [reflexivity|].
    induction tl as [|[j [u v]] rest IH]; cbn in *; auto.
  - cbn. destruct extra; [reflexivity|]. destruct p; reflexivity.
  - reflexivity.
Qed.

Theorem richer_records_agree : richer_records_agree_statement.
Proof. intros rows r s H; rewrite !owner_evaluation, H; reflexivity. Qed.

Lemma typed_owner : forall w d o e, M.record_typing (model w) (owner_record o e) (owner_type d)
                                    <-> owns_evidence w o d e.
Proof. intros; cbn; tauto. Qed.

Lemma typed_dog_fields : forall w r, dog_input w r ->
  exists d de, read_dog r = Some d /\ dog_evidence w d de.
Proof.
  intros w r [_ H]. unfold M.record_typing, T.of_rty, dog_type in H. cbn in H.
  unfold T.resolve_arg in H. cbn in H. unfold x,ev in H.
  destruct (T.rlookup r 0) as [[[d|wrong]|extra]|] eqn:Hx;
    cbn in H; try solve [intuition discriminate].
  destruct (T.rlookup r 2) as [[[v|t]|rest]|] eqn:He;
    cbn in H; try solve [intuition discriminate].
  exists d,t. split; [unfold read_dog,x; now rewrite Hx|tauto].
Qed.

Lemma canonical_dog : forall w d e, dog_evidence w d e -> dog_input w (dog_record d e).
Proof.
  intros w d e H. split.
  - unfold T.wf_rec, dog_record; cbn. repeat constructor; simpl; intuition discriminate.
  - cbn. tauto.
Qed.

Theorem owner_characterization : owner_characterization_statement.
Proof.
  intros w rows. split.
  - intros run d de Hd. destruct (run _ (canonical_dog w d de Hd))
      as (d' & o & e & Hkey & Hout & Htyped).
    change (Some d = Some d') in Hkey. injection Hkey as <-.
    fold (run_owner rows (dog_record d de)) in Hout.
    rewrite owner_evaluation in Hout. cbn [read_dog dog_record T.rlookup x Nat.eqb] in Hout.
    destruct (first_hit Nat.eqb d rows) as [[a b]|] eqn:Hrow; [|discriminate].
    injection Hout as Ho He. subst. exists o,e. split; [reflexivity|].
    now apply (proj1 (typed_owner w d o e)).
  - intros H r Hr. destruct (typed_dog_fields w r Hr) as (d & de & Hd & Hde).
    destruct (H _ _ Hde) as (o & e & Hrow & Hvalid).
    exists d,o,e. split; [exact Hd|]. split.
    + fold (run_owner rows r). rewrite owner_evaluation,Hd,Hrow. reflexivity.
    + now apply (proj2 (typed_owner w d o e)).
Qed.

Theorem legacy_conservative : legacy_conservative_statement.
Proof. intros A eqb f a. reflexivity. Qed.

Theorem strictly_more_expressive : strictly_more_expressive_statement.
Proof.
  split; [intros []; reflexivity|]. intros [f H].
  unfold L.apply in H. destruct (L.get bool f L.Lambda) as [ty|],
    (L.get bool f L.Body) as [b|]; try (specialize (H true); discriminate).
  assert (K : forall a, L.fill bool (L.Atom bool a) [L.Body] b = L.Atom bool (negb a))
    by (intro a; specialize (H a); congruence).
  destruct (L.atom_to_atom_presented bool b negb K) as [Id|[v Const]].
  - specialize (Id true); discriminate.
  - specialize (Const true) as C1. specialize (Const false); cbn in *; congruence.
Qed.

Theorem proposed_witness_examples : proposed_witness_examples_statement.
Proof.
  unfold proposed_witness_examples_statement. pose proof owner_characterization as HC. unfold owner_characterization_statement in HC. rewrite !HC.
  split.
  - intros d de [Hd He]. destruct d as [|[|d]]; [exists 2,20|exists 3,21|lia]; repeat split.
  - split; intro HH.
    + destruct (HH 2 12) as (o&e&K&_); [cbn; lia|discriminate].
    + destruct (HH 0 10) as (o&e&K&Z); [cbn; lia|].
      cbn in K,Z. injection K as <- <-. lia.
Qed.

Theorem infinite_table_limit : infinite_table_limit_statement.
Proof.
  intros [rows H]. apply owner_characterization in H.
  set (bound := fold_right Nat.max 0 (map fst rows)).
  destruct (H (S bound) 0 eq_refl) as (o&e&K&_).
  assert (B : forall ds q, fold_right Nat.max 0 (map fst ds) < q ->
                           first_hit Nat.eqb q ds = (@None (nat*nat))).
  { induction ds as [|[k v] tl IH]; intros q Hq; [reflexivity|].
    simpl in *. assert (k <? q = true) by (apply Nat.ltb_lt; lia).
    destruct (k =? q) eqn:E; [apply Nat.eqb_eq in E; lia|apply IH; lia]. }
  rewrite B in K; [discriminate|unfold bound; lia].
Qed.

Theorem iwcs_agreement : iwcs_agreement_statement.
Proof.
  intros A ind chase dog answer. cbv zeta. intro H. split; [|reflexivity].
  cbn. assert (E : L.fill A answer [L.Body; L.Arg 1] dog = dog)
    by (apply (L.closed_inert A answer dog [] [L.Body;L.Arg 1] H); discriminate).
  now rewrite E.
Qed.
