(* Sequential composition with disjoint scratch register banks. Invalid
   branch targets in the first program jump outside the complete image. *)
From Coq Require Import List Arith Bool Lia.
From General Require Import TreeMachine.
Import ListNotations.

Definition even_bank r := 2*r.
Definition odd_bank r := match r with 0 => 0 | S n => 2*n+3 end.
Definition first_pc n trap j := if j <? n then S j else trap.
Definition rename (r j:nat->nat) i :=
 match i with
 | Stop a => Stop (r a) | Return x => Return x
 | SetTree a x k => SetTree (r a) x (j k)
 | Pair d a b k => Pair (r d) (r a) (r b) (j k)
 | Split a d e z k => Split (r a) (r d) (r e) (j z) (j k)
 | Inc a k => Inc (r a) (j k) | Dec a z k => Dec (r a) (j z) (j k)
 end.
Definition exit1 n := S n.
Definition entry2 n := S (exit1 n).
Definition first_op n trap i := match i with
 | Stop r => Pair 0 (even_bank r) (even_bank r) (exit1 n)
 | Return x => SetTree 0 x (entry2 n)
 | _ => rename even_bank (first_pc n trap) i end.
Definition second_op n := rename odd_bank (fun pc => entry2 n+pc).
Definition then_program (p q:program) :=
 let n:=length p in let trap:=entry2 n+length q in
 SetTree 1 (leaf 0) (first_pc n trap 0) ::
 map (first_op n trap) p ++
 (Split 0 0 1 (entry2 n) (entry2 n) :: map (second_op n) q).
Definition link_statement := forall p q x y z, halts p x y -> halts q y z ->
 halts (then_program p q) x z.
Example pipeline : execute 8 (then_program [Return (leaf 8)] [Inc 0 1; Stop 0])
 (leaf 29)=Some (leaf 9).
Proof. reflexivity. Qed.

Definition transition_of i s := step [i] 0 s.
Lemma fetch p pc i s : nth_error p pc=Some i -> step p pc s=transition_of i s.
Proof. intro E. unfold step,transition_of. now rewrite E. Qed.
Definition runs p pc s y := exists fuel,run fuel p pc s=Some y.
Lemma one_more p pc s j u y : step p pc s=next j u -> runs p j u y -> runs p pc s y.
Proof. intros E [f H]. exists (S f). cbn. now rewrite E. Qed.
Lemma one_last p pc s y : step p pc s=finished y -> runs p pc s y.
Proof. intro E. exists 1. cbn. now rewrite E. Qed.
Definition agreement (m:nat->nat) (s t:registers) := forall r,t (m r)=s r.
Lemma rename_write m s t r x : (forall a b,m a=m b -> a=b) ->
 agreement m s t -> agreement m (update s r x) (update t (m r) x).
Proof.
 intros inj H k. unfold update. destruct (Nat.eqb_spec k r) as [->|D].
 - now rewrite Nat.eqb_refl.
 - destruct (Nat.eqb_spec (m k) (m r)) as [E|]; [exfalso; auto|apply H].
Qed.

Lemma transport_next (m j:nat->nat) (inv:registers->Prop)
 (inj:forall a b,m a=m b -> a=b)
 (safe:forall t r x, inv t -> inv (update t (m r) x)) i s t pc u :
 agreement m s t -> inv t -> transition_of i s=next pc u ->
 exists v, transition_of (rename m j i) t=next (j pc) v /\ agreement m u v /\ inv v.
Proof.
 intros A B. destruct i; cbn [rename transition_of step nth_error]; try discriminate.
 - intros [= <- <-]. eauto 6 using rename_write.
 - intros [= <- <-]. rewrite !A. eauto 6 using rename_write.
 - rewrite A. destruct (s src); intros [= <- <-]; eauto 8 using rename_write.
 - rewrite A. destruct (s reg); try discriminate. intros [= <- <-]. eauto 6 using rename_write.
 - rewrite A. destruct (s reg) as [[|n]|]; try discriminate; intros [= <- <-];
   eauto 6 using rename_write.
Qed.
Lemma transport_finish m j i s t x : agreement m s t ->
 transition_of i s=finished x -> transition_of (rename m j i) t=finished x.
Proof.
 intros A. destruct i; cbn [rename transition_of step nth_error]; try discriminate; auto.
 - rewrite A. auto.
 - destruct (s src); discriminate.
 - destruct (s reg); discriminate.
 - destruct (s reg) as [[|n]|]; discriminate.
Qed.
Lemma even_inj a b : even_bank a=even_bank b -> a=b.
Proof. unfold even_bank; lia. Qed.
Lemma odd_inj a b : odd_bank a=odd_bank b -> a=b.
Proof. destruct a,b; unfold odd_bank; lia. Qed.
Definition unused t := forall i,t (odd_bank (S i))=leaf 0.
Lemma keep_unused s r x : unused s -> unused (update s (even_bank r) x).
Proof. intros H i. unfold update. destruct (Nat.eqb_spec (odd_bank (S i)) (even_bank r));
 [unfold odd_bank,even_bank in *; lia|apply H]. Qed.

Lemma first_fetch p q pc i : nth_error p pc=Some i ->
 nth_error (then_program p q) (first_pc (length p) (entry2 (length p)+length q) pc)=
 Some (first_op (length p) (entry2 (length p)+length q) i).
Proof.
 intro H. assert (L:pc<length p) by (apply nth_error_Some; congruence).
 unfold first_pc. apply Nat.ltb_lt in L as B. rewrite B. cbn [then_program nth_error].
 rewrite nth_error_app1 by (rewrite length_map; exact L). now rewrite nth_error_map,H.
Qed.
Lemma exit_fetch p q : nth_error (then_program p q) (exit1 (length p))=
 Some (Split 0 0 1 (entry2 (length p)) (entry2 (length p))).
Proof. cbn [then_program exit1 nth_error]. rewrite nth_error_app2, length_map;
 [rewrite Nat.sub_diag; reflexivity|now rewrite length_map]. Qed.
Lemma second_fetch p q pc i : nth_error q pc=Some i ->
 nth_error (then_program p q) (entry2 (length p)+pc)=Some (second_op (length p) i).
Proof.
 intro H. change (nth_error (map (first_op (length p) (entry2 (length p)+length q)) p ++ Split 0 0 1 (entry2 (length p)) (entry2 (length p)) :: map (second_op (length p)) q) (S(length p+pc)) = Some (second_op (length p) i)).
 rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
 replace (S(length p+pc)-length p) with (S pc) by lia. cbn [nth_error].
 now rewrite nth_error_map,H.
Qed.

Lemma second_run p q : forall fuel pc s z, run fuel q pc s=Some z ->
 forall t,agreement odd_bank s t -> runs (then_program p q) (entry2(length p)+pc) t z.
Proof.
 induction fuel as [|f IH]; intros pc s z E t A; [discriminate|].
 cbn [run] in E. destruct (nth_error q pc) as [i|] eqn:N.
 2:{ unfold step in E. now rewrite N in E. }
 rewrite (fetch _ _ _ _ N) in E.
 pose proof (fetch _ _ _ t (second_fetch p q _ _ N)) as T.
 destruct (transition_of i s) as [x|j u|] eqn:O; try discriminate.
 - injection E as <-. apply one_last. rewrite T. now apply transport_finish with (s:=s).
 - destruct (transport_next odd_bank (fun j=>entry2(length p)+j) (fun _=>True)
     odd_inj ltac:(auto) i s t j u A I O) as [v [F [B _]]].
   eapply one_more; [rewrite T; exact F|]. eapply IH; eauto.
Qed.

Lemma first_next n trap i s t j u : agreement even_bank s t -> unused t ->
 transition_of i s=next j u ->
 exists v, transition_of (first_op n trap i) t=next (first_pc n trap j) v /\
 agreement even_bank u v /\ unused v.
Proof.
 intros A U E. pose proof (transport_next _ (first_pc n trap) unused even_inj
  keep_unused i s t j u A U E) as R.
 destruct i; try discriminate; exact R.
Qed.

Lemma second_initial t x : unused t -> t 0=x -> agreement odd_bank (initial x) t.
Proof. intros U Z [|i]; [exact Z|apply U]. Qed.

Lemma first_run p q : forall fuel pc s x, run fuel p pc s=Some x ->
 forall t z, agreement even_bank s t -> unused t -> halts q x z ->
 runs (then_program p q) (first_pc (length p) (entry2(length p)+length q) pc) t z.
Proof.
 induction fuel as [|f IH]; intros pc s x E t z A U H; [discriminate|].
 cbn [run] in E. destruct (nth_error p pc) as [i|] eqn:N.
 2:{ unfold step in E. now rewrite N in E. }
 rewrite (fetch _ _ _ _ N) in E.
 pose proof (fetch _ _ _ t (first_fetch p q _ _ N)) as T.
 destruct (transition_of i s) as [y|j u|] eqn:O; try discriminate.
 - injection E as <-. destruct H as [g G].
   assert (go : forall v,unused v -> v 0=y -> runs (then_program p q) (entry2(length p)) v z).
   { intros v B Z. rewrite <- (Nat.add_0_r (entry2 (length p))).
     eapply second_run; [exact G|now apply second_initial]. }
   destruct i; cbn [transition_of step nth_error] in O; try discriminate.
   + injection O as <-. eapply one_more; [rewrite T; reflexivity|].
     eapply one_more; [rewrite (fetch _ _ _ _ (exit_fetch p q)); reflexivity|].
     apply go; [|apply A]. intros k. unfold update. cbn [Nat.eqb odd_bank].
     unfold unused in U. specialize (U k). unfold odd_bank in U.
     repeat match goal with |- context [?x =? ?a] =>
       destruct (Nat.eqb_spec x a); [lia|] end. exact U.
   + injection O as <-. eapply one_more; [rewrite T; reflexivity|].
     apply go; [|reflexivity]. change (unused (update t (even_bank 0) literal)).
     now apply keep_unused.
   + destruct (s src); discriminate.
   + destruct (s reg); discriminate.
   + destruct (s reg) as [[|n]|]; discriminate.
 - destruct (first_next (length p) (entry2(length p)+length q) i s t j u A U O) as [v [F [B V]]].
   eapply one_more; [rewrite T; exact F|]. eapply IH; eauto.
Qed.
Theorem link : link_statement.
Proof.
 intros p q x y z [f H] G. eapply one_more; [reflexivity|].
 eapply first_run; [exact H| | |exact G].
 - intros [|r]; [reflexivity|]. unfold update,initial,even_bank.
   destruct (Nat.eqb_spec (2*S r) 1); [lia|]. destruct (Nat.eqb_spec (2*S r) 0); [lia|reflexivity].
 - intros r. unfold update,initial,odd_bank.
   destruct (Nat.eqb_spec (2*r+3) 1); [lia|]. destruct (Nat.eqb_spec (2*r+3) 0); [lia|reflexivity].
Qed.
