From Coq Require Import List.
From Checkpoint Require MachineProofs.
From General Require Import JointCodec.

Lemma list_encoding_inj {A} (f:A->tree) (H:forall a b,f a=f b -> a=b) :
 forall xs ys, encode_list f xs=encode_list f ys -> xs=ys.
Proof.
 induction xs as [|x xs IH]; intros [|y ys] E; try reflexivity; try discriminate.
 injection E as V R. f_equal; [apply H|apply IH]; assumption.
Qed.
Lemma paths_inj ps qs : encode_paths ps=encode_paths qs -> ps=qs.
Proof.
 apply list_encoding_inj, list_encoding_inj. intros x y E; congruence.
Qed.
Lemma fn_inj (em:C.X.classical_cases) f g : encode_fn f=encode_fn g -> f=g.
Proof.
 destruct f,g; cbn; intro E; try reflexivity; try discriminate;
   try solve [injection E as N; now subst].
 change (node (leaf 3) (node (leaf order) (leaf (C.number_of test))) =
         node (leaf 3) (node (leaf order0) (leaf (C.number_of test0)))) in E.
 injection E as N P. subst order0. apply MachineProofs.numbering_injective in P.
 f_equal. apply (C.same_answers_same_code em). intro r.
 apply C.answer_spec. rewrite P. apply C.answer_correct.
Qed.
Lemma base_inj b c : encode_base b=encode_base c -> b=c.
Proof. destruct b,c; congruence || (intros; discriminate). Qed.
Lemma world_inj b c : encode_world b=encode_world c -> b=c.
Proof. destruct b,c; congruence || (intros; discriminate). Qed.

Theorem codec_faithful : codec_faithful_statement.
Proof.
 intro em. apply J.all_mut; intros;
 match goal with
 | |- ?lhs = ?rhs => destruct rhs
 end; cbn [encode_ty encode_obj encode_fields encode_specs tag numeral_tag] in *;
 try discriminate; try reflexivity;
 match goal with E: _ = _ |- _ => injection E; clear E end;
 intros; f_equal; eauto using fn_inj,base_inj,world_inj,paths_inj.
Qed.
