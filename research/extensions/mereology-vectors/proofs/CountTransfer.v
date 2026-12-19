(* Atlas strengthening for exhaustive counts. (47) and (50) alone
   give a local bijection. No choice function, global uniqueness, CUM,
   decidable equality or excluded middle is needed for this proof. *)
From Coq Require Import List Setoid.
Require Import DVE_Selection Mereology Link_spec AtomicSums SumExamples
 Krifka_spec Krifka KrifkaExamples Vectors_spec VectorSums.
Section FiniteImage.
Context {A B:Type} (t:A->B->Prop).
Definition image (l:list A) b := exists a, List.In a l /\ t a b.
Lemma list_image : forall l:list A, NoDup l ->
 (forall a, List.In a l -> exists b,t a b) ->
 (forall a b c, List.In a l -> t a b -> t a c -> b=c) ->
 (forall a d b, List.In a l -> List.In d l -> t a b -> t d b -> a=d) ->
 exists m,enumerates (image l) m /\ length m=length l.
Proof.
 intros l nd. induction nd as [|a l fresh nd ih];intros ex fun' inj.
 - exists nil. split;[split;[constructor|intro b;unfold image;firstorder]|auto].
 - destruct (ex a (or_introl eq_refl)) as [b ab].
   destruct (ih (fun d h=>ex d (or_intror h))
     (fun d u v h=>fun' d u v (or_intror h))
     (fun d e u h i=>inj d e u (or_intror h) (or_intror i))) as [m [[dm em] len]].
   exists (b::m). split;[|simpl;now rewrite len]. split.
   + constructor;[|auto]. intro inside. apply em in inside. destruct inside as [d [hd db]].
     apply fresh. now rewrite (inj a d b (or_introl eq_refl) (or_intror hd) ab db).
   + intro c. split.
     * intros [<-|h];[exists a;split;[now left|auto]|].
       apply em in h. destruct h as [d [hd dc]]. exists d;split;[now right|auto].
     * intros [d [[<-|hd] dc]].
       -- left;exact (fun' _ _ _ (or_introl eq_refl) ab dc).
       -- right;apply em;exists d;auto.
Qed.
End FiniteImage.

Section Local.
Context {A E:Type} (R:A->A->Prop) (S:E->E->Prop) (t:A->E->Prop)
 (ord:Order R) (os:Order S) (ue:UE R S t) (uo:UO R S t).
Lemma corresponding_atoms x e : t x e -> (Atomic R x <-> Atomic S e).
Proof.
 intro h. split.
 - intros ax f fe. destruct (uo x e f h fe) as [y [[yx yf] _]].
   rewrite (ax y yx) in yf. destruct (ue x x e h (proj1 ord x)) as [w [_ uni]].
   transitivity w;[symmetry|];apply uni;split;auto;apply (proj1 os).
 - intros ae y yx. destruct (ue x y e h yx) as [f [[fe yf] _]].
   rewrite (ae f fe) in yf. destruct (uo x e e h (proj1 os e)) as [w [_ uni]].
   transitivity w;[symmetry|];apply uni;split;auto;apply (proj1 ord).
Qed.
Lemma count_forward x e : t x e -> forall n,Count R n x -> Count S n e.
Proof.
 intros h n [l [[nd el] <-]]. set (loc:=fun a f=>S f e /\ t a f).
 assert (exists m,enumerates (image loc l) m /\ length m=length l) as m.
 { apply list_image;auto.
   - intros a ha. apply el in ha. destruct (ue x a e h (proj2 ha)) as [w [hw _]]. now exists w.
   - intros a f g ha u v. apply el in ha. destruct (ue x a e h (proj2 ha)) as [w [_ uni]].
     transitivity w;[symmetry|];apply uni;auto.
   - intros a b f ha hb [fe af] [_ bf]. apply el in ha,hb. unfold atoms in ha,hb.
     destruct (uo x e f h fe) as [w [_ uni]].
     transitivity w;[symmetry|];apply uni;split;tauto. }
 destruct m as [m [[dm em] len]]. exists m. split;auto. split;auto.
 intro f. rewrite em. split.
 - intros [a [ha [fe af]]]. apply el in ha. destruct ha as [aa ax]. split;[now apply (corresponding_atoms _ _ af)|auto].
 - intros [atm fe]. destruct (uo _ _ _ h fe) as [a [[ax af] _]].
   exists a. split;[apply el;split;[now apply (corresponding_atoms _ _ af)|auto]|split;auto].
Qed.
End Local.
Theorem local_equinumerosity A E (R:A->A->Prop) (S:E->E->Prop) t :
 Order R -> Order S -> UE R S t -> UO R S t ->
 forall x e, t x e -> forall n,Count R n x <-> Count S n e.
Proof.
 intros ord os ue uo x e h n. split.
 - exact (count_forward _ _ _ ord os ue uo x e h n).
 - exact (count_forward S R (fun e x=>t x e) os ord (fun u v a=>uo a u v) (fun u a b=>ue a b u) e x h n).
Qed.

Theorem numeral_without_cum : numeral_statement.
Proof.
 intros A E R S t ord os ha ss ue uo P n e f [x [[v [d [vx _]]] xe]] [y [[w [dw [wy _]]] yf]].
 apply (count_quantized S os ha ss n e f).
 - apply (count_forward R S t ord os ue uo x e xe).
   now apply (distinct_count A R ord n v x vx).
 - apply (count_forward R S t ord os ue uo y f yf).
   now apply (distinct_count A R ord n w y wy).
Qed.

Example two_apples : projects (@eq PairSum) (Numeral sub (fun _=>True) 2) Both /\
 Qua sub (projects (@eq PairSum) (Numeral sub (fun _=>True) 2)).
Proof.
 split.
 - exists Both. split;[|auto]. apply (numeral_count _ pair_order pair_atoms).
   split;[exact (proj1 (proj2 (proj2 (proj2 reordering_and_repetition))))|intros a h;auto].
 - destruct eating as [[m [uo [_ [ue _]]]] _].
   apply (numeral_without_cum _ _ _ _ _ pair_order pair_order pair_atoms pair_strong ue uo).
Qed.
Example rival_still_preserves_numerals : ~Transfers in3 sub rival /\
 (forall P n,Qua sub (projects rival (Numeral in3 P n))).
Proof.
 split.
 - intro tr. exact (proj2 loses_quantization (tr _ (proj1 loses_quantization))).
 - destruct strictly_incremental as [_ [uo [_ [ue _]]]].
   exact (numeral_without_cum _ _ _ _ _ (proj1 (part_laws _ _ fruit_parts))
    pair_order pair_atoms pair_strong ue uo).
Qed.
