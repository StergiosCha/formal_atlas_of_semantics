From Coq Require Import List Arith Bool.
From General Require Import JointCodec CodecProofs TreeMachine RepresentationStatements RepresentationProofs
 EnlargedArrow EnlargedArrowProofs FixedCalculus.
From Programmable Require CooperExistence.
Import ListNotations.

Lemma denotes_eligible k w s a : denotes k w s a -> J.eligible a (S k)=true.
Proof.
 induction s as [t| |l t IH|u IH v IH']; cbn.
 - apply J.witness_is_eligible.
 - intros [H|[p [-> _]]]; [exact (J.witness_is_eligible H)|reflexivity].
 - intros [H _]; exact (J.witness_is_eligible H).
 - tauto.
Qed.
Lemma arg_field k w r : denotes k w (Has 0 (Old (J.basic J.Ind))) r -> J.W (S k) w J.Arg r.
Proof.
 intros [_ [v [P H]]]. apply P.argument_characterization. apply J.ind_shape in H as [i ->].
 eauto.
Qed.
Lemma typed_pair k w l j x y u v : l<>j -> denotes k w u x -> denotes k w v y ->
 denotes k w (Both (Has l u) (Has j v)) (J.record (J.put_value j y (J.slot l x J.no_fields))).
Proof.
 intros Ne X Y. pose proof (denotes_eligible _ _ _ _ X) as Ex.
 pose proof (denotes_eligible _ _ _ _ Y) as Ey.
 assert (R : J.W (S k) w J.Rec (J.record (J.put_value j y (J.slot l x J.no_fields)))).
 { apply J.add_typed_value.
   - change (true=true /\ (J.eligible x (S k) && true=true) /\ True). now rewrite Ex.
   - apply J.eligible_is_typed; exact Ey. }
 destruct R as [F [Good T]]. cbn [J.record_ok] in Good. cbn [denotes].
 split; (split; [exact (conj F (conj Good T))|]).
 - exists x; split; [|exact X]. cbn [J.projection]; rewrite Good,J.lookup_put.
   apply Nat.eqb_neq in Ne. rewrite Ne; apply J.lookup_first.
 - exists y; split; [|exact Y]. cbn [J.projection]; now rewrite Good,J.lookup_put,Nat.eqb_refl.
Qed.

Lemma lookup_env k w G rho : env k w G rho -> forall i t,
 nth_error G i=Some t -> exists a,nth_error rho i=Some a /\ denotes k w t a.
Proof.
 intro A; induction A; intros [|i] t E; cbn in E |- *; try discriminate;
 [injection E as <-; eauto|eapply IHA; eassumption].
Qed.
Lemma env_old k w G rho : env k w (map Old G) rho -> L.realizes (S k) w G rho.
Proof.
 revert rho. induction G as [|t G IH]; intros rho E; inversion E; subst; constructor; assumption || (apply IH; assumption).
Qed.

Theorem total_soundness : total_soundness_statement.
Proof.
 intros k G e t D. induction D; intros w rho R.
 - destruct (lookup_env _ _ _ _ R _ _ H) as [a [Lk T]]. exists a; split; [now constructor|exact T].
 - exists (J.ind i). split; [constructor|repeat split].
 - exists (program_value k p). split; [constructor|right; apply stored_property,program_adequate;auto].
 - exists (J.named (J.record_dog (S k))). split; [constructor|apply P.property_typed].
 - destruct (L.derivation_sound _ _ _ _ H w rho (env_old _ _ _ _ R)) as [a [E A]].
   exists a; split; [now constructor|exact A].
 - destruct (IHD w rho R) as [a [E A]]. exists a;split;[exact E|left;exact A].
 - destruct (IHD1 w rho R) as [x [E X]],(IHD2 w rho R) as [y [F Y]].
   eexists; split; [eapply E_pair; eassumption|eapply typed_pair; eassumption].
 - destruct (IHD w rho R) as [a [E [A _]]]. eauto.
 - destruct (IHD w rho R) as [a [E [_ B]]]. eauto.
 - destruct (IHD w rho R) as [a [E [_ [v [P0 V]]]]]. exists v; split;
     [eapply E_get; eassumption|exact V].
 - destruct (IHD w rho R) as [a [E A]]. exists a; split; [exact E|now apply arg_field].
 - destruct (IHD1 w rho R) as [f' [E F]],(IHD2 w rho R) as [x [A X]].
   destruct (sound_application k w f' x F X) as [y [Call T]].
   exists y;split;[eapply E_apply; eassumption|exact T].
 - destruct (IHD1 w rho R) as [x [E X]]. destruct (IHD2 w (x::rho)) as [y [F Y]];
     [constructor; assumption|exists y;split;[eapply E_let;eassumption|exact Y]].
 - destruct (IHD w rho R) as [x [_ [_ False0]]]. contradiction.
Qed.

Lemma raw_deterministic : C.X.classical_cases -> forall k f r x y,
 raw_call k f r x -> raw_call k f r y -> x=y.
Proof.
 intros em k f r x y. destruct f as [i|g|fs|t|]; cbn [raw_call].
 all: try solve [congruence].
 all: intros [p [s [F [-> Run]]]] [q [t0 [F' [-> Run']]]];
      assert (p=q) by congruence; subst q; f_equal;
      apply (proj1 (codec_faithful em)); eapply TM.deterministic; eassumption.
Qed.
Lemma eval_unique : C.X.classical_cases -> forall k rho e x,
 evaluates k rho e x -> forall y, evaluates k rho e y -> x=y.
Proof.
 intros em k rho e x D. induction D; intros ans F; inversion F; subst; try congruence;
   repeat match goal with
    | H : forall y, evaluates _ ?rho ?e y -> ?x=y,
      K : evaluates _ ?rho ?e ?y |- _ =>
       first [constr_eq x y; fail 1|let E:=fresh in pose proof (H y K) as E; subst y]
   end; try congruence; eauto using raw_deterministic.
Qed.
Theorem all_runs_sound : all_runs_sound_statement.
Proof.
 intros em k G e t D w rho a R Eval.
 destruct (total_soundness _ _ _ _ D _ _ R) as [b [E T]].
 now rewrite (eval_unique em _ _ _ _ Eval _ E).
Qed.
Theorem closed_consistency : closed_consistency_statement.
Proof.
 intros k e D. destruct (total_soundness k [] e _ D J.open_case [] (Forall2_nil _)) as [a [_ [_ E]]].
 exact E.
Qed.
Theorem semantic_consistency : semantic_consistency_statement.
Proof.
 split; [apply CooperExistence.model_satisfies_fragment|]. split.
 - intros k w i; split; [repeat split|intros a [_ E]; exact E].
 - split; [apply total_soundness|apply closed_consistency].
Qed.
Theorem self_term_correct : self_term_statement.
Proof.
 intros k w p i Tot Safe. assert (D:derives k [] (self_term p i) (Old (J.rec_univ k))).
 { eapply D_let with (u:=Both (Has 0 (Old (J.basic J.Ind))) (Has 2 Property)).
   - apply D_pair; [discriminate|constructor|now apply D_program].
   - apply D_apply; [apply D_get with (l:=2);eapply D_right;apply D_var; reflexivity|
     apply D_arg; eapply D_left;apply D_var;reflexivity]. }
 split; [exact D|]. split.
 - intros t [_ [_ Run]]. unfold self_term. eapply E_let with (x:=bearing k i p).
   + exact (E_pair k [] 0 2 (Individual i) (Program p) (J.ind i) (program_value k p)
                 (E_ind k [] i) (E_prog k [] p)).
   + eapply E_apply with (f':=program_value k p) (x:=bearing k i p).
     * eapply E_get with (x:=bearing k i p); [apply E_var|]; reflexivity.
     * apply E_var; reflexivity.
     * apply raw_stored. exists t; auto.
 - exact (total_soundness k [] _ _ D w [] (Forall2_nil _)).
Qed.
