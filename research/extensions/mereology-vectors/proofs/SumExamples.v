(* Link reprint pp.130-131. A positive instance, a distinction between
   finite and arbitrary star, and a concrete material interpretation. *)
Require Import Mereology Hovda Infinite_spec Infinite Link_spec AtomicSums.
From Coq Require Import NArith Lia List.
Lemma pair_order : Order sub.
Proof. unfold Order,Trans,sub. intuition congruence. Qed.
Lemma pair_atoms : HasAtoms sub.
Proof.
 intros [];[exists Left|exists Right|exists Left];unfold Atomic, sub;intuition congruence.
Qed.
Lemma pair_strong : Strong sub.
Proof.
 assert (a:Atomic sub Left) by (unfold Atomic,sub;intuition congruence).
 assert (b:Atomic sub Right) by (unfold Atomic,sub;intuition congruence).
 intros x y h. destruct x.
 - apply (atom_overlap _ _ _ a). apply h;now left.
 - apply (atom_overlap _ _ _ b). apply h;now left.
 - pose proof (atom_overlap _ _ _ a (h Left (or_intror eq_refl))) as l.
   pose proof (atom_overlap _ _ _ b (h Right (or_intror eq_refl))) as r.
   unfold sub in *. intuition congruence.
Qed.
Lemma pair_binary : BinaryFusion sub Link_spec.combine.
Proof.
 intros x y. split.
 - intros a [->| ->];destruct x,y;unfold sub;simpl;auto.
 - intros u h. destruct u as [| |] eqn:eu;[| |exists x;split;[now left|exists x;split;[now right|now left]]];rewrite <- eu in *; assert (s:sub u x \/ sub u y).
   all: try solve [destruct x,y,u;unfold sub in *;simpl in *;intuition congruence].
   all: destruct s as [l|r];[exists x|exists y];split;try (unfold Pair;auto);
   exists u;split;auto;now left.
Qed.
Lemma pair_joins : Joins sub Link_spec.combine.
Proof. intros x y. exact (fusion_to_lub _ (proj1 (proj2 pair_order)) pair_strong _ _ (pair_binary x y)). Qed.
Example all_people : FinStar Link_spec.combine (Atomic sub) Both.
Proof.
 apply (step Link_spec.combine (Atomic sub) Left Right);constructor;unfold Atomic,sub;intuition congruence.
Qed.
(* On Hovda's infinite model, finite star cannot produce the top.
   Yet all singletons taken together do fuse to the top. *)
Example infinite_star_gap :
 CompleteStar inc (Atomic inc) 0%N /\ ~FinStar plus (Atomic inc) 0%N.
Proof.
 assert (ha:HasAtoms inc).
 { intro x. exists (single (N.log2 x)). split;[|apply inc_bit;apply some_bit].
   intros u h. apply (proj2 (proj2 order_inc));[auto|apply inc_bit].
   pose proof (h _ (some_bit u)) as onebit. apply one in onebit. rewrite onebit. apply some_bit. }
 split.
 - apply (arbitrary_star _ _ order_inc ha);[intros a h;auto|intros a [aa ax];auto].
 - assert (nz:forall x, FinStar plus (Atomic inc) x -> x<>0%N).
   { intros x h. induction h as [x ax|x y hx ix hy iy].
     - intros ->. specialize (ax 1%N (fun _ _ => or_introl eq_refl)). discriminate.
     - unfold plus. rewrite (proj2 (N.eqb_neq _ _) ix),(proj2 (N.eqb_neq _ _) iy).
       intro e. apply N.lor_eq_0_iff in e. tauto. }
   exact (fun h=>nz _ h eq_refl).
Qed.

(* The same stock model on both sides. A deck covers its entire stock
   of 52 positions. A card covers just one. No token is both. *)
Open Scope nat_scope.
Inductive Token := Deck (d:bool) | Card (d:bool) (n:nat).
Definition stock := List.seq 0 52.
Definition decks := Deck true :: Deck false :: nil.
Definition cards := List.map (Card true) stock ++ List.map (Card false) stock.
Definition realizes t d n := n<52 /\ (t=Deck d \/ t=Card d n).
Definition matter ts d n := exists t, List.In t ts /\ realizes t d n.
Lemma disjoint_tokens : List.NoDup cards /\ List.NoDup decks.
Proof.
 assert (distinct:forall l, List.NoDup l -> forall d, List.NoDup (List.map (Card d) l)).
 { intros l h. induction h;intro d;simpl;constructor;auto.
   intro k. apply in_map_iff in k. destruct k as [z [e hz]]. congruence. }
 assert (app:forall l r:list Token, NoDup l -> NoDup r ->
     (forall x, List.In x l -> List.In x r -> False) -> NoDup (l++r)).
 { intros l r h. induction h;intros nr sep;cbn;auto. constructor.
   - rewrite in_app_iff. intros [h1|h1];[contradiction|exact (sep x (or_introl eq_refl) h1)].
   - apply IHh;auto. intros a ha. apply sep;now right. }
 split.
 - apply app;try (apply distinct;apply seq_NoDup).
   intros t ht hf. apply in_map_iff in ht,hf.
   destruct ht as [u [a _]],hf as [v [b _]]. congruence.
 - repeat constructor;simpl;intuition discriminate.
Qed.
Example two_decks :
 length decks=2 /\ length cards=104 /\ NoDup cards /\ NoDup decks /\
 (forall d n, matter decks d n <-> matter cards d n).
Proof.
 split;[auto|]. split;[reflexivity|].
 destruct disjoint_tokens. split;auto. split;auto.
 intros d n. split.
 - intros [t [_ [h _]]]. exists (Card d n). split;[|unfold realizes;auto].
   unfold cards. rewrite in_app_iff. destruct d;[left|right];apply in_map;apply in_seq;lia.
 - intros [t [_ [h _]]]. exists (Deck d). split;[destruct d;simpl;auto|unfold realizes;auto].
Qed.
