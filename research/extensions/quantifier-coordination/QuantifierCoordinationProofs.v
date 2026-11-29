(* Isolated proof pass. See QuantifierCoordination.v and SPEC.md. *)
From Coq Require Import List Bool Arith Lia.
Require Import model_theoretic.GQ_Properties QuantifierCoordination.
Import ListNotations.

Lemma bool_observe (a b : bool) : (a = true <-> b = true) -> a = b.
Proof. destruct a, b; intuition discriminate. Qed.

Section Classification.
Context {U : Type}.
Variable E : list U.
Variable dec : forall x y : U, {x = y} + {x <> y}.

(* Write a scope as the intersection of all the co-singletons corresponding
   to its missing members. The empty intersection is the full scope. *)
Fixpoint expand (xs : list U) (X : @G.eset U) : @G.eset U :=
  match xs with
  | [] => G.full
  | a::tail => if X a then expand tail X
                else G.inter (omit dec a) (expand tail X)
  end.

Lemma expand_at xs X y :
  expand xs X y = (if in_dec dec y xs then X y else true).
Proof.
  induction xs as [|a xs ih].
  - cbn. reflexivity.
  - change ((if X a then expand xs X else G.inter (omit dec a) (expand xs X)) y =
      (if in_dec dec y (a::xs) then X y else true)).
    destruct (X a) eqn:ha; unfold G.inter, omit; rewrite ih;
      destruct (dec y a) as [-> | nea];
      repeat match goal with |- context[in_dec dec ?z ?l] => destruct (in_dec dec z l) end;
      cbn [andb]; simpl in *; intuition congruence.
Qed.

Lemma accepts_expansion q : q G.full = true -> distributes q ->
  forall xs X, q (expand xs X) = true <->
  forall a, In a xs -> X a = false -> q (omit dec a) = true.
Proof.
  intros top law xs. induction xs as [|a xs ih]; intro X.
  - cbn. split; [intuition | now intros].
  - cbn [expand]. destruct (X a) eqn:ha.
    + rewrite ih. split.
      * intros tail z [<-|inside] missing; [congruence|now apply tail].
      * intros h z inside missing. apply h; [now right|exact missing].
    + rewrite law, andb_true_iff, ih. split.
      * intros [head tail] z [<-|inside] missing; [exact head|now apply tail].
      * intro h. split; [apply h; [now left|exact ha]|].
        intros z inside missing. apply h; [now right|exact missing].
Qed.

Lemma recovered_generator q : G.ExtQ E q -> q G.full = true -> distributes q ->
  generates E (kernel dec q) q.
Proof.
  intros ext top law X. assert (same : q X = q (expand E X)).
  { apply ext. intros x hx. rewrite expand_at. destruct (in_dec dec x E); tauto. }
  rewrite same, (accepts_expansion q top law). unfold G.sub, kernel.
  split; intros h x inside.
  - destruct (X x) eqn:hx; [trivial|].
    rewrite (h x inside hx). discriminate.
  - destruct (q (omit dec x)) eqn:hq; [trivial|].
    specialize (h x inside). rewrite hq in h. specialize (h eq_refl). congruence.
Qed.

Lemma generator_unique (q : @G.quantifier U) (A B : @G.eset U) :
  generates E A q -> generates E B q -> G.eqset E A B.
Proof.
  intros a b.
  assert (ab : G.sub E A B) by (apply (proj1 (a B)), (proj2 (b B)), G.sub_refl).
  assert (ba : G.sub E B A) by (apply (proj1 (b A)), (proj2 (a A)), G.sub_refl).
  intros x member. apply bool_observe. split; [apply ab|apply ba]; exact member.
Qed.

Lemma generator_exists q (B : @G.eset U) :
  q G.empty = false -> generates E B q -> nonempty E B.
Proof.
  intros bot rep. destruct (existsb B E) eqn:has.
  - apply existsb_exists in has. exact has.
  - exfalso. assert (q G.empty = true).
    { apply (proj2 (rep _)). intros x hx bx.
      assert (existsb B E = true) by (apply existsb_exists; now exists x).
      congruence. }
    congruence.
Qed.

Lemma principal_distributes q (B : @G.eset U) : generates E B q -> distributes q.
Proof.
  intros rep X Y. apply bool_observe. rewrite andb_true_iff. unfold generates in rep.
  rewrite (rep (G.inter X Y)), (rep X), (rep Y).
  unfold G.sub, G.inter. split.
  - intro h. split; intros x inside bx; specialize (h x inside bx);
      apply andb_true_iff in h; tauto.
  - intros [hx hy] x inside bx. apply andb_true_iff. auto.
Qed.

Theorem finite_reconstruction : reconstruction_statement E dec.
Proof.
  intros q ext [top bot] law.
  pose proof (recovered_generator q ext top law) as rep.
  split; [exact (generator_exists q _ bot rep)|].
  split; [exact rep|]. intros B other. exact (generator_unique q _ _ other rep).
Qed.

Theorem finite_classification : classification_statement E.
Proof.
  intros q ext norm. split.
  - intro law. destruct (finite_reconstruction q ext norm law) as [has [rep _]].
    exists (kernel dec q). tauto.
  - intros [B [_ rep]]. now apply (principal_distributes q B).
Qed.

Lemma omit_after_swap a b x : omit dec a (swap dec a b x) = omit dec b x.
Proof.
  unfold omit, swap.
  destruct (dec x a) as [-> | xa].
  - destruct (dec a b); destruct (dec b a); congruence.
  - destruct (dec x b) as [-> | xb].
    + destruct (dec a a); congruence.
    + destruct (dec x a); congruence.
Qed.

Lemma uniform_omissions q : G.ExtQ E q -> anonymous E dec q ->
  forall a b, In a E -> In b E -> q (omit dec a) = q (omit dec b).
Proof.
  intros ext anon a b ha hb.
  rewrite <- (anon a b ha hb (omit dec a)). apply ext.
  intros x _. apply omit_after_swap.
Qed.

Theorem anonymous_universal : anonymous_statement E dec.
Proof.
  intros q ext norm anon. split.
  - intro law. destruct (finite_reconstruction q ext norm law)
        as [[a [ain ka]] [rep _]].
    intros X. apply bool_observe. rewrite (rep X), G.every_spec. unfold G.sub.
    split; intros h x inside prem.
    + apply h; [exact inside|]. unfold kernel in *.
      now rewrite <- (uniform_omissions q ext anon a x ain inside).
    + apply h; [exact inside|reflexivity].
  - intro universal. apply (principal_distributes q G.full).
    intros X. rewrite universal. apply G.every_spec.
Qed.
End Classification.

Section SourceAndRestriction.
Context {U : Type}.
Variable E : list U.

Theorem principal_lives_on : source_C2_statement E.
Proof.
  intros q B A rep. split.
  - intro live.
    pose proof (proj2 (rep B) (G.sub_refl E B)) as qb.
    rewrite (live B) in qb.
    pose proof (proj1 (rep (G.inter B A)) qb) as included.
    intros x inside bx.
    specialize (included x inside bx). unfold G.inter in included.
    apply andb_true_iff in included. tauto.
  - intros included X. apply bool_observe. rewrite (rep X), (rep (G.inter X A)).
    unfold G.sub, G.inter. split.
    + intros h x inside bx. apply andb_true_iff. auto.
    + intros h x inside bx. specialize (h x inside bx).
      apply andb_true_iff in h. tauto.
Qed.

Theorem definite_positive_when_defined : source_C3_statement E.
Proof.
  intros d lives definite A q defined. destruct (definite A q defined) as [B [_ rep]].
  apply (proj2 (rep A)).
  exact (proj1 (principal_lives_on q B A rep) (lives A q defined)).
Qed.

Variable dec : forall x y : U, {x = y} + {x <> y}.
Theorem anonymous_on_restrictor : restricted_universal_statement E dec.
Proof.
  intros A q ext norm live anon. split.
  - intro law. destruct (finite_reconstruction E dec q ext norm law)
       as [[a [ain ka]] [rep _]].
    assert (included : G.sub E (kernel dec q) A)
      by exact (proj1 (principal_lives_on q _ A rep) live).
    intros X. apply bool_observe. rewrite (rep X), G.every_spec.
    split; intros h x inside hx.
    + apply h; [exact inside|]. unfold kernel in *.
      assert (omits : q (omit dec a) = q (omit dec x)).
      { rewrite <- (anon a x ain inside (included a ain ka) hx (omit dec a)).
        apply ext. intros z _. apply omit_after_swap. }
      now rewrite <- omits.
    + exact (h x inside (included x inside hx)).
  - intros universal. apply (principal_distributes E q A).
    intros X. rewrite universal. apply G.every_spec.
Qed.
End SourceAndRestriction.

Lemma kleene_defined p q : kleene_and (Some p) (Some q) = Some (p && q).
Proof. destruct p, q; reflexivity. Qed.

Theorem lift_over_partial_quantifier : partial_lifting_statement.
Proof.
  intros U [q|]; unfold shared_reading, separate_reading, apply_np; cbn [option_map].
  - split.
    + intros h r same. inversion same; subst. intros X Y.
      specialize (h X Y). rewrite kleene_defined in h. now inversion h.
    + intros h X Y. rewrite kleene_defined, (h q eq_refl X Y). reflexivity.
  - split; [intros _ q h; discriminate | reflexivity].
Qed.

Theorem both_preserves_outcome : both_outcome_statement.
Proof.
  intros U E A X Y. cbn zeta.
  assert (every_law : distributes (G.every E A)).
  { apply (principal_distributes E _ A). intro scope. apply G.every_spec. }
  unfold both_np. destruct (Nat.eqb (G.card E A) 2) eqn:h.
  - apply Nat.eqb_eq in h.
    unfold shared_reading, separate_reading, apply_np; cbn [option_map].
    rewrite kleene_defined, every_law. split; [reflexivity|]. split.
    + split; [discriminate|congruence].
    + split.
      * intro ok. injection ok as ok. apply andb_true_iff in ok as [x y].
        split; [exact h |]. split; now apply G.every_spec.
      * intros [_ [x y]]. apply G.every_spec in x. apply G.every_spec in y.
        now rewrite x, y.
  - apply Nat.eqb_neq in h. cbn. split; [reflexivity|]. split.
    + tauto.
    + split; [discriminate|tauto].
Qed.

From Coq Require Import Sorting.Permutation.

Theorem two_distinct_individuals : both_cardinality_statement.
Proof.
  intros U E A nodup.
  unfold G.card, G.cardl. remember (filter A E) as members eqn:def.
  assert (denotes : forall x, In x members <-> In x E /\ A x = true)
    by (intro x; rewrite def; apply filter_In).
  assert (nd : NoDup members) by (rewrite def; now apply NoDup_filter).
  split.
  - destruct members as [|a [|b [|z rest]]]; cbn; try discriminate.
    intros _. exists a, b. split.
    + inversion nd as [|? ? outside _]; subst. intro same. subst. apply outside. now left.
    + intro x. rewrite <- denotes. cbn. intuition congruence.
  - intros [a [b [apart h]]].
    assert (p : Permutation members [a;b]).
    { apply NoDup_Permutation; [exact nd| |].
      - constructor; [cbn; intuition congruence |]. repeat constructor; cbn; tauto.
      - intro x. rewrite denotes, h. cbn. intuition congruence. }
    exact (Permutation_length p).
Qed.

Theorem both_denotation : both_lexical_statement.
Proof.
  intros U E A q defined. unfold both_np in defined.
  destruct (Nat.eqb (G.card E A) 2) eqn:size; [|discriminate].
  injection defined as <-. apply Nat.eqb_eq in size.
  assert (rep : generates E A (G.every E A)) by (intro X; apply G.every_spec).
  split.
  - unfold G.card, G.cardl in size. destruct (filter A E) as [|x xs] eqn:entry;
      [discriminate|]. exists x. apply filter_In. rewrite entry. now left.
  - split; [exact rep|]. split.
    + apply (proj2 (principal_lives_on E _ A A rep)), G.sub_refl.
    + apply G.every_spec, G.sub_refl.
Qed.

Lemma swap_twice {U} (dec : forall x y : U, {x = y} + {x <> y}) a b x :
  swap dec a b (swap dec a b x) = x.
Proof.
  unfold swap. destruct (dec x a) as [->|xa].
  - destruct (dec b a), (dec b b); congruence.
  - destruct (dec x b) as [->|xb].
    + destruct (dec a a); congruence.
    + destruct (dec x a), (dec x b); congruence.
Qed.

Theorem every_realizes_hypotheses : every_hypotheses_statement.
Proof.
  intros U dec E A [a [ain aa]]. cbn zeta.
  assert (rep : generates E A (G.every E A)) by (intro X; apply G.every_spec).
  split.
  - intros X Y same. apply G.every_ext; [intros x _; reflexivity|exact same].
  - split.
    + split.
      * apply G.every_spec. intros x _ _. reflexivity.
      * destruct (G.every E A G.empty) eqn:value; [|reflexivity].
        apply G.every_spec in value. specialize (value a ain aa). discriminate.
    + split; [apply (proj2 (principal_lives_on E _ A A rep)), G.sub_refl|]. split.
      * intros i j ie je ai aj X.
        assert (stays : forall z, In z E -> A z = true ->
                 In (swap dec i j z) E /\ A (swap dec i j z) = true).
        { intros z inside in_A. unfold swap. destruct (dec z i), (dec z j); auto. }
        apply bool_observe. rewrite !G.every_spec.
        split; intros h z inside in_A; destruct (stays z inside in_A) as [se sa].
        -- specialize (h _ se sa). change (X (swap dec i j (swap dec i j z)) = true) in h.
           now rewrite swap_twice in h.
        -- exact (h _ se sa).
      * exact (principal_distributes E _ A rep).
Qed.
