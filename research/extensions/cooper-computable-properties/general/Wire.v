(* Native serialization. Base-three digits describe a postfix construction:
   1 pushes leaf zero, 2 increments the top leaf, 3 pairs the top two trees.
   Sibling subtrees and digits are emitted in reverse postfix order. *)
From Coq Require Import List Arith Lia.
From General Require Import TreeMachine.
Import ListNotations.
Definition digit (d a:nat) := 3*a+d.
Fixpoint successors n a := match n with 0 => a | S k => successors k (digit 2 a) end.
Fixpoint emit t a :=
 match t with
 | leaf n => digit 1 (successors n a)
 | node l r => emit l (emit r (digit 3 a)) end.
Definition wire_number t := emit t 0.

Inductive reaches (p:program) : nat -> registers -> nat -> registers -> Prop :=
| reach_refl pc s : reaches p pc s pc s
| reach_more pc s j t z u : step p pc s = next j t ->
    reaches p j t z u -> reaches p pc s z u.
Lemma reach_trans p a s b t c u : reaches p a s b t -> reaches p b t c u -> reaches p a s c u.
Proof. intros H. induction H; eauto using reaches. Qed.
Lemma reach_finish p a s b t x : reaches p a s b t -> step p b t=finished x ->
 exists f, run f p a s=Some x.
Proof.
 intros H. induction H; intro F.
 - exists 1. cbn. now rewrite F.
 - destruct (IHreaches F) as [f E]. exists (S f). cbn. now rewrite H.
Qed.

(* Macro computes 3*old(1)+d in reg 1, clobbering reg 5 only. *)
Definition digit_block a d ret : program :=
 [SetTree 5 (leaf d) (S a); Dec 1 (a+5) (a+2);
  Inc 5 (a+3); Inc 5 (a+4); Inc 5 (S a);
  Pair 1 5 5 (a+6); Split 1 1 5 ret ret].
Definition encoder : program :=
 [Pair 0 0 1 1; Split 0 2 0 2 3; Stop 1; Split 2 3 4 4 5;
  Dec 2 7 14; Pair 0 3 0 6; Pair 0 4 0 21] ++
 digit_block 7 1 1 ++ digit_block 14 2 4 ++ digit_block 21 3 1.
Definition encoder_statement := forall x, halts encoder x (leaf (wire_number x)).
Example native_encoder_example : execute 1500 encoder (node (leaf 0) (leaf 0)) =
 Some (leaf (wire_number (node (leaf 0) (leaf 0)))).
Proof. reflexivity. Qed.

Lemma reg_same s r x : update s r x r=x.
Proof. unfold update; now rewrite Nat.eqb_refl. Qed.
Lemma reg_other s r x k : k<>r -> update s r x k=s k.
Proof. intro D. unfold update. apply Nat.eqb_neq in D. now rewrite D. Qed.

(* A local closure proof uses the instruction table of the 7-instruction
   block, so all three instances share the arithmetic argument. *)
Definition at_block p a d ret := forall k, k<7 ->
 nth_error p (a+k) = nth_error (digit_block a d ret) k.

Lemma digit_loop p a d ret (B:at_block p a d ret) :
 forall n v s, s 1=leaf n -> s 5=leaf v ->
 exists t, reaches p (S a) s ret t /\ t 1=leaf (3*n+v) /\
 forall k, k<>1 -> k<>5 -> t k=s k.
Proof.
 induction n as [|n IH]; intros v s N V.
 - set (s1 := update s 1 (node (s 5) (s 5))).
   set (t := update (update s1 1 (leaf v)) 5 (leaf v)).
   exists t. split.
   + eapply reach_more. { unfold step. replace (S a) with (a+1) by lia. rewrite B by lia.
                          cbn [digit_block nth_error]. now rewrite N. }
     eapply reach_more. { unfold step. rewrite B by lia. reflexivity. }
     eapply reach_more. { unfold step. rewrite B by lia. cbn [digit_block nth_error].
                          unfold s1,t. cbn [update Nat.eqb]. now rewrite V. }
     unfold t,s1. rewrite V. apply reach_refl.
   + split; [reflexivity|]. intros k D E. unfold t,s1.
     now rewrite !reg_other by assumption.
 - set (s1 := update s 1 (leaf n)).
   set (s2 := update s1 5 (leaf (S v))).
   set (s3 := update s2 5 (leaf (S (S v)))).
   set (s4 := update s3 5 (leaf (S (S (S v))))).
   assert (steps : reaches p (S a) s (S a) s4).
   { eapply reach_more. { unfold step. replace (S a) with (a+1) by lia. rewrite B by lia.
                          cbn [digit_block nth_error]. now rewrite N. }
     eapply reach_more. { unfold step. rewrite B by lia. cbn [digit_block nth_error update Nat.eqb].
                          now rewrite V. }
     eapply reach_more. { unfold step. rewrite B by lia. reflexivity. }
     eapply reach_more. { unfold step. rewrite B by lia. reflexivity. }
     apply reach_refl. }
   destruct (IH (S(S(S v))) s4 eq_refl eq_refl) as [t [R [A K]]].
   exists t. split; [eauto using reach_trans|]. split.
   + rewrite A. f_equal; lia.
   + intros k D E. rewrite K by assumption. unfold s4,s3,s2,s1.
     now rewrite !reg_other by assumption.
Qed.

Lemma digit_native p a d ret (B:at_block p a d ret) s n : s 1=leaf n ->
 exists t,reaches p a s ret t /\ t 1=leaf (digit d n) /\
 forall k,k<>1 -> k<>5 -> t k=s k.
Proof.
 intro N. set (s1:=update s 5 (leaf d)).
 destruct (digit_loop p a d ret B n d s1 N eq_refl) as [t [R [A K]]].
 exists t. split.
 - eapply reach_more; [|exact R]. unfold step. replace a with (a+0) at 1 by lia.
   rewrite B by lia. reflexivity.
 - split; [exact A|]. intros k D E. rewrite K by assumption. now apply reg_other.
Qed.

Ltac block_instance := unfold at_block; intros k B;
 do 7 (destruct k as [|k]; [reflexivity|]); lia.
Lemma digit_one : at_block encoder 7 1 1. Proof. block_instance. Qed.
Lemma digit_two : at_block encoder 14 2 4. Proof. block_instance. Qed.
Lemma digit_three : at_block encoder 21 3 1. Proof. block_instance. Qed.
Ltac table := unfold step; cbn [encoder digit_block app nth_error].

Lemma emit_leaf_native : forall n s a tail, s 2=leaf n -> s 1=leaf a -> s 0=tail ->
 exists t,reaches encoder 4 s 1 t /\ t 0=tail /\ t 1=leaf (digit 1 (successors n a)).
Proof.
 induction n as [|n IH]; intros s a tail N A T.
 - destruct (digit_native _ _ _ _ digit_one s a A) as [t [R [Y K]]].
   exists t. split; [|split; [rewrite K by discriminate; exact T|exact Y]].
   eapply reach_more; [table; now rewrite N|exact R].
 - set (s1:= update s 2 (leaf n)).
   destruct (digit_native _ _ _ _ digit_two s1 a A) as [u [D [B K]]].
   assert (C:u 2=leaf n) by (rewrite K by discriminate; reflexivity).
   assert (H:u 0=tail) by (rewrite K by discriminate; exact T).
   destruct (IH u _ tail C B H) as [t [R [Z Y]]].
   exists t. split; [|auto]. eapply reach_more.
   + table. now rewrite N.
   + eapply reach_trans; [exact D|exact R].
Qed.

Lemma emit_native : forall x s a tail, s 0=node x tail -> s 1=leaf a ->
 exists t, reaches encoder 1 s 1 t /\ t 0=tail /\ t 1=leaf (emit x a).
Proof.
 induction x as [n|l L r R]; intros s a tail X A.
 - set (u:=update (update s 2 (leaf n)) 0 tail).
   destruct (emit_leaf_native n u a tail eq_refl A eq_refl) as [t [G [Z Y]]].
   exists t. split; [|auto]. eapply reach_more; [table; now rewrite X|].
   eapply reach_more; [table; reflexivity|exact G].
 - set (s1:=update (update s 2 (node l r)) 0 tail).
   set (s2:=update (update s1 3 l) 4 r).
   set (s3:=update s2 0 (node l tail)).
   set (s4:=update s3 0 (node r (node l tail))).
   assert (M:reaches encoder 1 s 21 s4).
   { eapply reach_more; [table; now rewrite X|].
     eapply reach_more; [table; reflexivity|]. eapply reach_more; [table; reflexivity|].
     eapply reach_more; [table; reflexivity|]. apply reach_refl. }
   destruct (digit_native _ _ _ _ digit_three s4 a A) as [v [D [B K]]].
   assert (C:v 0=node r (node l tail)) by (rewrite K by discriminate; reflexivity).
   destruct (R v _ _ C B) as [u [E [P Q]]].
   destruct (L u _ _ P Q) as [t [F [Z Y]]].
   exists t. split; [|auto]. eauto using reach_trans.
Qed.

Theorem native_encoder : encoder_statement.
Proof.
 intro t. set (s:=update (initial t) 0 (node t (leaf 0))).
 destruct (emit_native t s 0 (leaf 0) eq_refl eq_refl) as [u [E [P Q]]].
 assert (start : reaches encoder 0 (initial t) 1 s).
 { eapply reach_more; [reflexivity|apply reach_refl]. }
 eapply reach_finish with (b:=2) (t:=u); [|table; now rewrite Q].
 eapply reach_trans; [exact start|]. eapply reach_trans; [exact E|].
 eapply reach_more; [table; now rewrite P|apply reach_refl].
Qed.

Definition decoder : program :=
 [Dec 0 1 3; Split 1 3 4 20 2; Stop 3; SetTree 2 (leaf 0) 4;
  Dec 0 8 5; Dec 0 11 6; Dec 0 15 7; Inc 2 4;
  Pair 1 0 1 9; Pair 0 2 2 10; Split 0 0 2 0 0;
  Split 1 3 1 20 12; Inc 3 13; Pair 1 3 1 9; Stop 0;
  Split 1 3 1 20 16; Split 1 4 1 20 17; Pair 3 4 3 18; Pair 1 3 1 9].
Definition decoder_statement := forall t, halts decoder (leaf (wire_number t)) t.
Example native_decoder_example : execute 1500 decoder (leaf (wire_number (node (leaf 0) (leaf 0)))) =
 Some (node (leaf 0) (leaf 0)).
Proof. reflexivity. Qed.

Inductive op := zero_leaf | successor_leaf | pair_trees.
Definition tag op := match op with zero_leaf => 1 | successor_leaf => 2 | pair_trees => 3 end.
Definition branch op := match op with zero_leaf => 8 | successor_leaf => 11 | pair_trees => 15 end.
Ltac dec_table := unfold step; cbn [branch decoder nth_error].
Lemma quotient_loop : forall a op s q,
 s 0=leaf (3*a+Nat.pred (tag op)) -> s 2=leaf q ->
 exists t, reaches decoder 4 s (branch op) t /\ t 0=leaf 0 /\
 t 2=leaf (q+a) /\ t 1=s 1.
Proof.
 induction a as [|a IH]; intros op s q N Q.
 - rewrite Nat.add_0_r. destruct op; cbn in N |- *.
   + exists s. repeat split; auto. eapply reach_more; [dec_table; now rewrite N|apply reach_refl].
   + exists (update s 0 (leaf 0)). repeat split; auto.
     eapply reach_more; [dec_table; now rewrite N|]. eapply reach_more; [reflexivity|apply reach_refl].
   + exists (update (update s 0 (leaf 1)) 0 (leaf 0)). repeat split; auto.
     eapply reach_more; [dec_table; now rewrite N|]. eapply reach_more; [reflexivity|].
     eapply reach_more; [reflexivity|apply reach_refl].
 - set (v:=3*a+Nat.pred(tag op)).
   replace (3*S a+Nat.pred(tag op)) with (S(S(S v))) in N by (unfold v; lia).
   set (s1:=update s 0 (leaf (S(S v)))).
   set (s2:=update s1 0 (leaf (S v))).
   set (s3:=update s2 0 (leaf v)).
   set (u:=update s3 2 (leaf (S q))).
   assert (F:reaches decoder 4 s 4 u).
   { eapply reach_more; [dec_table; now rewrite N|]. eapply reach_more; [reflexivity|].
     eapply reach_more; [reflexivity|]. eapply reach_more.
     { dec_table. cbn [update Nat.eqb]. now rewrite Q. } apply reach_refl. }
   destruct (IH op u (S q) eq_refl eq_refl) as [t [G [A [B C]]]].
   exists t. split; [eauto using reach_trans|]. split; [exact A|].
   split; [rewrite B; f_equal; lia|exact C].
Qed.

Lemma read_op op a s : s 0=leaf (digit (tag op) a) ->
 exists t, reaches decoder 0 s (branch op) t /\ t 0=leaf 0 /\ t 2=leaf a /\ t 1=s 1.
Proof.
 intro N. set (v:=3*a+Nat.pred(tag op)). replace (digit (tag op) a) with (S v) in N
   by (destruct op; unfold digit,v,tag; cbn; lia).
 set (u:=update (update s 0 (leaf v)) 2 (leaf 0)).
 destruct (quotient_loop a op u 0 eq_refl eq_refl) as [t [G [A [B C]]]].
 exists t. split; [|auto]. eapply reach_more; [dec_table; now rewrite N|].
 eapply reach_more; [reflexivity|exact G].
Qed.
Lemma read_tail s a : s 2=leaf a ->
 exists t,reaches decoder 9 s 0 t /\ t 0=leaf a /\ t 1=s 1.
Proof.
 intro Q. eexists. split.
 - eapply reach_more; [reflexivity|]. eapply reach_more; [reflexivity|apply reach_refl].
 - split; [exact Q|reflexivity].
Qed.

Lemma read_zero s a v : s 0=leaf (digit 1 a) -> s 1=v ->
 exists t, reaches decoder 0 s 0 t /\ t 0=leaf a /\ t 1=node (leaf 0) v.
Proof.
 intros N V. destruct (read_op zero_leaf a s N) as [u [G [Z [A B]]]].
 set (u1:=update u 1 (node (u 0) (u 1))).
 destruct (read_tail u1 a A) as [t [H [P Q]]].
 exists t. split.
 - eapply reach_trans; [exact G|]. eapply reach_more; [reflexivity|exact H].
 - split; [exact P|]. change (t 1=node (leaf 0) v). rewrite Q. unfold u1.
   rewrite reg_same,Z,B,V. reflexivity.
Qed.

Lemma read_succ s a n v : s 0=leaf (digit 2 a) -> s 1=node (leaf n) v ->
 exists t,reaches decoder 0 s 0 t /\ t 0=leaf a /\ t 1=node (leaf (S n)) v.
Proof.
 intros N V. destruct (read_op successor_leaf a s N) as [u [G [Z [A B]]]].
 rewrite V in B. set (u1:=update (update u 3 (leaf n)) 1 v).
 set (u2:=update u1 3 (leaf (S n))). set (u3:=update u2 1 (node (leaf (S n)) v)).
 destruct (read_tail u3 a A) as [t [H [P Q]]].
 exists t. split; [|auto]. eapply reach_trans; [exact G|].
 eapply reach_more; [dec_table; now rewrite B|]. eapply reach_more; [reflexivity|].
 eapply reach_more; [reflexivity|exact H].
Qed.

Lemma read_pair s a l r v : s 0=leaf (digit 3 a) -> s 1=node r (node l v) ->
 exists t,reaches decoder 0 s 0 t /\ t 0=leaf a /\ t 1=node (node l r) v.
Proof.
 intros N V. destruct (read_op pair_trees a s N) as [u [G [Z [A B]]]]. rewrite V in B.
 set (u1:=update (update u 3 r) 1 (node l v)).
 set (u2:=update (update u1 4 l) 1 v).
 set (u3:=update u2 3 (node l r)). set (u4:=update u3 1 (node (node l r) v)).
 destruct (read_tail u4 a A) as [t [H [P Q]]].
 exists t. split; [|auto]. eapply reach_trans; [exact G|].
 eapply reach_more; [dec_table; now rewrite B|]. eapply reach_more; [reflexivity|].
 eapply reach_more; [reflexivity|]. eapply reach_more; [reflexivity|exact H].
Qed.

Lemma read_successors : forall n s a m tail, s 0=leaf (successors n a) -> s 1=node (leaf m) tail ->
 exists t,reaches decoder 0 s 0 t /\ t 0=leaf a /\ t 1=node (leaf (n+m)) tail.
Proof.
 induction n as [|n IH]; intros s a m tail E P.
 - exists s. auto using reach_refl.
 - destruct (IH s (digit 2 a) m tail E P) as [u [R [A B]]].
   destruct (read_succ u a (n+m) tail A B) as [t [F [C D]]].
   exists t. eauto using reach_trans.
Qed.
Lemma decode_emit : forall x s a tail, s 0=leaf (emit x a) -> s 1=tail ->
 exists t,reaches decoder 0 s 0 t /\ t 0=leaf a /\ t 1=node x tail.
Proof.
 induction x as [n|l L r R]; intros s a tail E P.
 - destruct (read_zero s (successors n a) tail E P) as [u [F [A B]]].
   destruct (read_successors n u a 0 tail A B) as [t [G [C D]]].
   rewrite Nat.add_0_r in D. exists t. eauto using reach_trans.
 - destruct (L s (emit r (digit 3 a)) tail E P) as [u [F [A B]]].
   destruct (R u (digit 3 a) (node l tail) A B) as [v [G [C D]]].
   destruct (read_pair v a l r tail C D) as [t [H [J K]]].
   exists t. eauto using reach_trans.
Qed.
Theorem native_decoder : decoder_statement.
Proof.
 intro x. destruct (decode_emit x (initial (leaf (wire_number x))) 0 (leaf 0) eq_refl eq_refl)
   as [u [G [A B]]]. eapply reach_finish; [eapply reach_trans; [exact G|]|].
 - eapply reach_more; [dec_table; now rewrite A|]. eapply reach_more; [dec_table; now rewrite B|].
   apply reach_refl.
 - reflexivity.
Qed.
Theorem wire_injective x y : wire_number x=wire_number y -> x=y.
Proof.
 intro E. pose proof (native_decoder x) as X. rewrite E in X.
 exact (deterministic _ _ _ _ X (native_decoder y)).
Qed.
