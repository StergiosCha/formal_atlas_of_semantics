From Coq Require Import Arith Bool.
From General Require Import JointCodec CodecProofs TreeMachine RepresentationStatements RepresentationProofs EnlargedArrow.
From Programmable Require CooperCalculus.

Lemma legacy_graph k w g :
 J.W (S k) w (J.PropTy k) (J.named g) <->
 (forall r,input_at k r <-> J.apply_name g r <> None) /\
 (forall r y,J.apply_name g r=Some y -> J.W (S k) w (J.rec_univ k) y).
Proof.
 pose proof (proj2 (J.arrow_clause (S k) w J.Arg (J.rec_univ k) eq_refl
    (proj1 (proj2 (J.order_universes k w)))) (J.named g)) as A.
 split.
 - intro W. apply A in W as [h [E [D R]]]; injection E as <-. split; [|exact R].
   intro r; rewrite (input_alignment k w r); apply D.
 - intros [D R]. apply A. exists g. split; [reflexivity|]. split; [|exact R].
   intro r; rewrite <- (input_alignment k w r); apply D.
Qed.

Lemma raw_stored k p r y : raw_call k (program_value k p) r y <->
 exists t, y=J.code t /\ TM.halts p (encode_obj r) (encode_ty t).
Proof.
 split.
 - intros [q [t [E B]]]; rewrite readback in E; injection E as <-; eauto.
 - intros [t B]; exists p,t; split; [apply readback|exact B].
Qed.
Theorem legacy_inclusion : legacy_inclusion_statement.
Proof. intros k w f F; left; exact F. Qed.
Theorem legacy_boundary : legacy_boundary_statement.
Proof. intros k w p [_ H]; exact H. Qed.

Theorem sound_application : sound_application_statement.
Proof.
 intros k w f r [F|[p [-> S]]] R.
 - destruct f; try solve [destruct F as [_ H]; contradiction].
   destruct (proj1 (legacy_graph _ _ _) F) as [D Ran].
   apply input_alignment in R. apply D in R. destruct (J.apply_name f r) as [y|] eqn:E;
    [exists y; split; [exact E|now apply (Ran r)]|contradiction].
 - apply input_alignment in R. destruct (S r R) as [t [A H]].
   exists (J.code t). split; [apply raw_stored; eauto|now apply output_alignment].
Qed.

Theorem no_wrong_results : no_wrong_results_statement.
Proof.
 intros em k w f r y [F|[p [-> S]]] R G.
 - destruct f; try solve [destruct F as [_ H]; contradiction].
   apply legacy_graph in F as [_ Ran]. apply (Ran r); exact G.
 - apply raw_stored in G as [t [-> H]]. apply input_alignment in R.
   destruct (S _ R) as [u [A B]].
   assert (t=u) by (apply (proj1 (codec_faithful em)); eapply TM.deterministic; eassumption).
   subst t; now apply output_alignment.
Qed.

Theorem arrow_characterization : arrow_characterization_statement.
Proof.
 intros em k w f; split.
 - intros W. split.
   + destruct W as [F|[p [-> S]]].
     * destruct f; try solve [destruct F as [_ E]; contradiction]. exact I.
     * exists p; reflexivity.
   + split.
     * intro r. split.
       -- intro D. destruct (sound_application _ _ _ _ W (proj1 (input_alignment k w r) D)) as [y [G T]].
          exists y. destruct f; exact G || (split; assumption).
       -- intros [y H]. destruct f; try exact (proj1 H).
          destruct W as [F|[p [E _]]]; [|discriminate].
          apply legacy_graph in F as [D _]. apply D. cbn [arrow_graph J.apply_obj] in H. congruence.
     * split.
       -- intros r y G. destruct W as [F|[p [-> S]]].
          ++ destruct f; try solve [destruct F as [_ E]; contradiction].
             apply legacy_graph in F as [_ Ran]. exact (Ran r _ G).
          ++ destruct G as [D H]. apply (no_wrong_results em k w (program_value k p) r y);
             [right; now apply stored_property|now apply input_alignment|exact H].
       -- intros r y z G H. destruct W as [F|[p [-> S]]].
          ++ destruct f; try solve [destruct F as [_ E]; contradiction]. cbn [arrow_graph] in G,H. congruence.
          ++ destruct G as [_ G], H as [_ H]. apply raw_stored in G as [t [-> E]].
             apply raw_stored in H as [u [-> E']]. f_equal; apply (proj1 (codec_faithful em)).
             eapply TM.deterministic; eassumption.
 - intros [Pres [Dom [Ran Unique]]]. destruct f as [i|g|fs|t|];
   [exfalso;destruct Pres as [p E];discriminate| | |exfalso;destruct Pres as [p E];discriminate|
    exfalso;destruct Pres as [p E];discriminate].
   + left. apply legacy_graph. split.
     * intro r. rewrite Dom. split.
       -- intros [y H]. cbn [arrow_graph J.apply_obj] in H. congruence.
       -- intro D. destruct (J.apply_name g r) as [y|] eqn:E; [exists y;exact E|contradiction].
     * intros r y E. exact (Ran r y E).
   + destruct Pres as [p E]. rewrite E in *. right. apply stored_property. intros r D.
     destruct (proj1 (Dom r) D) as [y G]. pose proof (Ran r y G) as T.
     destruct G as [_ G]; apply raw_stored in G as [t [-> H]].
     exists t; split; [now apply (proj2 (output_alignment k w t))|exact H].
Qed.
