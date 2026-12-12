From Coq Require Import List Arith Bool Lia.
From General Require Import JointCodec TreeMachine TreeNumbering RepresentationStatements RepresentationProofs WitnessPrograms.
Import ListNotations.

Lemma arg_shape n r i : J.projection n r 0=Some (J.ind i) ->
 exists fs, r=J.record (J.slot 0 (J.ind i) fs).
Proof.
 destruct r as [| |fs| |]; try discriminate.
 cbn [J.projection]. destruct (J.fields_ok fs n); try discriminate.
 destruct fs as [|[|l] a fs]; try discriminate. intros [= ->]. eauto.
Qed.
Lemma dog_ok n r i : J.projection n r 0=Some (J.ind i) ->
 halts dog_program (encode_obj r) (encode_ty (J.Res i)).
Proof. intro P0. apply arg_shape in P0 as [fs ->]. exists 13; reflexivity. Qed.
Lemma constant_ok k t : available k t -> sound_program k (constant_type t).
Proof. intros A r _. exists t. split; [exact A|exists 1; reflexivity]. Qed.
Definition valid_return y := y=encode_ty J.Arg \/ y=encode_ty J.Rec.

Lemma value_branch v s : s 5=encode_obj v ->
 exists fuel out, run fuel third_program 7 s=Some out /\ valid_return out.
Proof.
 intro V. destruct v as [[|[|i]]|f|fields|t|]; simpl in V;
   try (exists 7,(encode_ty J.Rec); split; [cbn;rewrite V; reflexivity|right;reflexivity]);
   try (exists 7,(encode_ty J.Arg); split; [cbn;rewrite V; reflexivity|left;reflexivity]).
Qed.

Lemma step_then p pc s j t y : step p pc s=next j t ->
 (exists fuel,run fuel p j t=Some y) -> exists fuel,run fuel p pc s=Some y.
Proof. intros E [f F]; exists (S f); cbn [run]; now rewrite E. Qed.

Lemma scan_gap g : forall k (s:registers) v tail out,
 s 3=leaf g -> s 2=leaf k -> s 5=encode_obj v -> s 1=encode_fields tail ->
 (forall s', s' 1=encode_fields tail -> s' 2=leaf (k-S g) ->
     exists f y, run f third_program 2 s'=Some y /\ valid_return y) ->
 out=encode_ty J.Rec ->
 exists f y, run f third_program 4 s=Some y /\ valid_return y.
Proof.
 induction g as [|g IH]; intros k s v tail out G K V T Next E; subst out.
 - destruct k as [|k].
   + assert (S4 : step third_program 4 s=next 6 s) by (cbn; now rewrite G).
     assert (S6 : step third_program 6 s=next 7 s) by (cbn; now rewrite K).
     destruct (value_branch _ _ V) as [f [y [Run R]]]. exists (S (S f)),y.
     split; [cbn [run]; now rewrite S4,S6|exact R].
   + set (s' := update s 2 (leaf k)).
     assert (S4 : step third_program 4 s=next 6 s) by (cbn; now rewrite G).
     assert (S6 : step third_program 6 s=next 2 s') by (cbn; now rewrite K).
     destruct (Next s' T) as [f [y [Run R]]].
     { unfold s',update. cbn. f_equal; lia. }
     exists (S (S f)),y. split; [cbn [run]; now rewrite S4,S6|exact R].
 - set (s' := update s 3 (leaf g)).
   assert (S4 : step third_program 4 s=next 5 s') by (cbn; now rewrite G).
   destruct k as [|k].
   + assert (S5 : step third_program 5 s'=next 13 s') by (cbn; change (s 2=leaf 0) in K; now rewrite K).
     exists 3,(encode_ty J.Rec). split; [cbn [run]; now rewrite S4,S5|right;reflexivity].
   + set (s'' := update s' 2 (leaf k)).
     assert (S5 : step third_program 5 s'=next 4 s'') by (cbn; now rewrite K).
     destruct (IH k s'' v tail (encode_ty J.Rec) eq_refl eq_refl V T) as [f [y [Run R]]].
     { intros t T' K'. apply Next; [exact T'|]. rewrite K'. f_equal; lia. }
     { reflexivity. }
     exists (S (S f)),y. split; [cbn [run]; now rewrite S4,S5|exact R].
Qed.

Lemma scan_total fs : forall (k:nat) (s:registers), s 1=encode_fields fs -> s 2=leaf k ->
 exists fuel y, run fuel third_program 2 s=Some y /\ valid_return y.
Proof.
 induction fs as [|g v fs IH]; intros k s F K.
 - exists 2,(encode_ty J.Rec); split; [cbn; now rewrite F|right;reflexivity].
 - set (s' := update (update s 3 (leaf g)) 4 (node (encode_obj v) (encode_fields fs))).
   set (s'' := update (update s' 5 (encode_obj v)) 1 (encode_fields fs)).
   assert (S2:step third_program 2 s=next 3 s') by (cbn; now rewrite F).
   assert (S3:step third_program 3 s'=next 4 s'') by reflexivity.
   destruct (scan_gap g k s'' v fs (encode_ty J.Rec) eq_refl K eq_refl eq_refl)
     as [f [out [Run R]]]; [apply IH|reflexivity|].
   exists (S (S f)),out; split; [cbn [run]; now rewrite S2,S3|exact R].
Qed.

Lemma third_total k : sound_program k third_program.
Proof.
 intros r [i X]. apply arg_shape in X as [fs ->]. set (fields := J.slot 0 (J.ind i) fs).
 set (s := initial (encode_obj (J.record fields))).
 set (s' := update (update (update s 9 (leaf 2)) 1 (encode_fields fields)) 2 (leaf 3)).
 destruct (scan_total fields 3 s' eq_refl eq_refl) as [f [out [Run [->| ->]]]].
 - exists J.Arg. split; [split; [reflexivity|exact I]|exists (S (S f)); exact Run].
 - exists J.Rec. split; [split; [reflexivity|exact I]|exists (S (S f)); exact Run].
Qed.

Theorem witness_programs : examples_claim.
Proof.
 intro k. split; [apply constant_ok; split; [reflexivity|exact I]|]. split.
 - intros r [i R]. exists (J.Res i); split; [split; [reflexivity|exact I]|exact (dog_ok _ _ _ R)].
 - split; [apply third_total|]. split; [intros; eapply dog_ok; eassumption|].
   intros i c; split; [reflexivity|]. split; [reflexivity|]. split.
   + split; [exists i;reflexivity|]. split; [split;[reflexivity|exact I]|exists 45;reflexivity].
   + split; [exists i;reflexivity|]. split; [split;[reflexivity|exact I]|exists 45;reflexivity].
Qed.
