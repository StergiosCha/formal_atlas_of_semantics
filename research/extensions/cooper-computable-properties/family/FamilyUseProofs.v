From Coq Require Import List Arith.
From General Require Import JointCodec TreeMachine RepresentationStatements RepresentationProofs
  WitnessPrograms WitnessProgramProofs.
From Family Require Import FamilyUse.
Import ListNotations.

Lemma named_family_typed k w p f :
  sound_program k p -> named_graph_at k f p ->
  J.W (S k) w (J.arr J.Arg (J.univ k)) (J.named f).
Proof.
  intros Safe Graph.
  apply (proj2 (J.arrow_clause (S k) w J.Arg (J.univ k) eq_refl
    (proj1 (proj2 (J.order_universes k w))))).
  exists f. split; [reflexivity|]. split.
  - intro x. rewrite <-(input_alignment k w x).
    rewrite (graph_domain k (program_value k p) (proj2 (stored_property k p) Safe) x).
    split.
    + intros [y App]. apply Graph in App. congruence.
    + intro Live. destruct (J.apply_name f x) as [y|] eqn:Run; [|contradiction].
      exists y. apply Graph, Run.
  - intros x y Run. apply Graph in Run. apply stored_application in Run.
    destruct Run as [t [-> [_ [[Form _] _]]]].
    apply (proj1 (proj2 (proj2 (J.order_universes k w)))). exact Form.
Qed.

Theorem named_field : named_field_statement.
Proof.
  intros k w p f l path base Safe Graph Fresh Form Path.
  assert (Types : Forall (fun t => J.formed t (S k) = true) [J.Arg])
    by (repeat constructor).
  assert (Paths : forall r q, J.W (S k) w (J.schema base) r ->
    In q [path] -> J.resolve (S k) r q <> None).
  { intros r q H [<-|[]]. exact (Path r H). }
  pose proof (named_family_typed k w p f Safe Graph) as Family.
  split.
  - exact (conj Fresh (conj Form (conj Types (conj eq_refl (conj Paths Family))))).
  - intro r. unfold field_schema.
    rewrite (proj2 (@J.dependent_record_A11 k w l f [path] [J.Arg] base
                     Fresh Form Types eq_refl Paths Family)).
    split; intros [Base Data]; split; [exact Base| |exact Base|].
    + destruct Data as [y [xs [t [Field [Args [Typed [Call Witness]]]]]]].
      cbn [J.arguments] in Args.
      destruct (J.resolve (S k) r path) as [x|] eqn:At; try discriminate.
      injection Args as <-. inversion Typed; subst.
      exists y,x,t. split; [exact Field|]. split; [reflexivity|].
      split; [assumption|]. split; [|exact Witness].
      apply Graph. cbn [J.apply_many J.apply_obj] in Call.
      destruct (J.apply_name f x) as [z|] eqn:Run; [|discriminate].
      now injection Call as ->.
    + destruct Data as [y [x [t [Field [At [Typed [App Witness]]]]]]].
      exists y,[x],t. split; [exact Field|]. split.
      * cbn [J.arguments]. now rewrite At.
      * split; [now constructor|]. split; [|exact Witness].
        apply Graph in App. cbn [J.apply_many J.apply_obj]. now rewrite App.
Qed.

(* The result has just one labelled dog field. Its encoding can be inverted
   constructively even though encoding injectivity for arbitrary old types
   is proved with an explicit excluded-middle premise. *)
Lemma dog_code_unique t i : encode_ty t = encode_ty (J.Res i) -> t = J.Res i.
Proof.
  destruct t; try discriminate.
  destruct s as [|gap inner tail|]; try discriminate.
  destruct inner; try discriminate. destruct tail; try discriminate.
  intro E. now injection E as -> ->.
Qed.

Theorem dog_named_graph k : named_graph_at k (J.record_dog (S k)) dog_program.
Proof.
  intros r y. rewrite stored_application, P.property_graph.
  split.
  - intros [t [-> [[i Proj] [_ Run]]]].
    exists i. split; [exact Proj|]. f_equal. apply dog_code_unique.
    eapply TM.deterministic; [exact Run|exact (dog_ok (S k) r i Proj)].
  - intros [i [Proj ->]]. exists (J.Res i). split; [reflexivity|].
    split; [now exists i|]. split; [split; [reflexivity|exact I]|].
    exact (dog_ok (S k) r i Proj).
Qed.

Lemma resolves_argument k w r : J.W (S k) w (J.schema argument_field) r ->
  J.resolve (S k) r [0] <> None.
Proof.
  intros [_ [_ [[v [At _]] _]]]. change (J.projection (S k) r 0 = Some v) in At. cbn [J.resolve]. now rewrite At.
Qed.

Theorem dog_field : dog_field_statement.
Proof.
  intros k w. pose proof (dog_named_graph k) as Graph.
  destruct (witness_programs k) as [_ [Safe _]].
  destruct (named_field k w dog_program (J.record_dog (S k)) 1 [0] argument_field
    Safe Graph ltac:(cbv; intuition discriminate) eq_refl (resolves_argument k w)) as [Intro Clause].
  split; [exact Graph|]. split; [exact Intro|]. intros i e.
  unfold dog_evidence_type. rewrite Clause. split.
  - intros [_ [y [x [t [Field [At [_ [App Witness]]]]]]]].
    apply Graph in App.
    unfold with_evidence in Field,At.
    cbn [J.resolve J.projection J.fields_ok P.argument] in At,Field.
    destruct (J.eligible e (S k)) eqn:Eligible; try discriminate.
    injection Field as <-. injection At as <-.
    change (Some (J.code (J.Res i)) = Some (J.code t)) in App.
    now injection App as <-.
  - intro Witness.
    assert (Eligible : J.eligible e (S k) = true) by (eapply J.witness_is_eligible; eassumption).
    assert (Zero : J.projection (S k) (with_evidence i e) 0 = Some (P.argument i)).
    { change ((if J.eligible e (S k) && true then Some (P.argument i) else None) = Some (P.argument i))%bool.
      now rewrite Eligible. }
    assert (One : J.projection (S k) (with_evidence i e) 1 = Some e).
    { change ((if J.eligible e (S k) && true then Some e else None) = Some e)%bool.
      now rewrite Eligible. }
    pose proof (proj1 (P.property_field_input (S k) w i)) as Arg.
    split.
    + split; [reflexivity|]. split.
      * change (J.eligible e (S k) && true = true)%bool. now rewrite Eligible.
      * split; [exists (P.argument i); split; [exact Zero|exact (proj2 Arg)]|exact I].
    + exists e,(P.argument i),(J.Res i). split; [exact One|].
      split; [cbn [J.resolve]; now rewrite Zero|]. split; [exact Arg|].
      split; [apply Graph; reflexivity|exact Witness].
Qed.

Theorem returning_dependent_type : returning_dependent_type_statement.
Proof.
  intros k w t p. assert (Form : available (S k) t) by (split; [reflexivity|exact I]).
  split; [apply stored_property; exact (constant_ok _ _ Form)|]. split.
  - intros r R. apply stored_application. exists t. split; [reflexivity|].
    split; [exact R|]. split; [exact Form|exists 1; reflexivity].
  - destruct (dog_field k w) as [_ [_ Field]]. split.
    + apply Field. apply P.inhabited_result.
    + intros e H. apply Field in H. exact (proj2 (proj2 (proj2 (P.empty_result_still_returned k w))) e H).
Qed.

Lemma identity_cannot_type_field mode w ts :
  ~J.introduction 0 w 1 (O.base_fields mode J.id_ind) J.id_ind [[0]] ts.
Proof.
  intros [_ [_ [Forms [Len [_ Family]]]]].
  destruct ts as [|t [|u tail]]; try discriminate. inversion Forms; subst.
  apply (proj2 (@J.arrow_clause 1 w t (J.univ 0) ltac:(assumption) eq_refl)) in Family.
  destruct Family as [h [Eq [_ Range]]]. injection Eq as <-.
  exact (proj2 (Range (J.ind 0) (J.ind 0) eq_refl)).
Qed.

Theorem actual_unlicensed_outputs : actual_unlicensed_outputs_statement.
Proof.
  split; split; try apply identity_cannot_type_field.
  - apply I.direct_self_result.
  - apply I.type_self_result.
Qed.
