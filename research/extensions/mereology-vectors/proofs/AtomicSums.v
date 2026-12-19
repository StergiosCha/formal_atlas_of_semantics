(* The nonzero atomic fragment of Link. See Link_CONNECTION_SPEC.md. *)
From Coq Require Import Setoid.
Require Import Mereology Hovda Link_spec.
Section Atomic.
Context {A:Type} (R:A->A->Prop).
Lemma support_test : Order R -> HasAtoms R ->
 (Strong R <-> forall x y, R x y <-> Below R x y).
Proof.
 intros [rf [tr anti]] has. split.
 - intros strong x y. split.
   + intros h a [at' ax]. split;[auto|exact (tr _ _ _ ax h)].
   + intro incl. apply strong. intros u ux. destruct (has u) as [a [aa au]].
     exists a. split;[auto|exact (proj2 (incl a (conj aa (tr _ _ _ au ux))))].
 - intros test x y h. apply test. intros a [aa ax]. destruct (h a ax) as [u [ua uy]].
   rewrite (aa u ua) in uy. split;auto.
Qed.
Lemma atom_overlap a x : Atomic R a -> Over R a x -> R a x.
Proof. intros aa [w [wa wx]]. now rewrite (aa w wa) in wx. Qed.
Lemma union_support : Trans R -> forall P z, Fu2 R P z ->
 forall a, atoms R z a <-> exists x,P x /\ atoms R x a.
Proof.
 intros tr P z [up fill] a. split.
 - intros [aa az]. destruct (fill a az) as [x [px o]]. exists x.
   split;[auto|split;[auto|now apply atom_overlap]].
 - intros [x [px [aa ax]]]. split;[auto|exact (tr _ _ _ ax (up _ px))].
Qed.
Lemma rebuild : Order R -> HasAtoms R -> forall x,Fu2 R (atoms R x) x.
Proof.
 intros [rf [tr _]] has x. split;[now intros a [_ h]|].
 intros y yx. destruct (has y) as [a [aa ay]]. exists a. split.
 - split;[auto|exact (tr _ _ _ ay yx)].
 - exists a;auto.
Qed.
Lemma atoms_of_atoms : Order R -> forall P, AllAtoms R P ->
 forall z, Fu2 R P z -> forall a, atoms R z a <-> P a.
Proof.
 intros [rf [tr _]] all is z h a. rewrite (union_support tr _ _ h a). split.
 - intros [x [px [_ ax]]]. now rewrite (is x px a ax).
 - intro pa. exists a. split;auto. split;auto.
Qed.
Lemma same_parts : Order R -> HasAtoms R -> Strong R ->
 forall x y, x=y <-> (forall a,atoms R x a <-> atoms R y a).
Proof.
 intros ord ha ss x y. split;[intros ->;tauto|]. intro h.
 apply (proj2 (proj2 ord));apply (proj1 (support_test ord ha) ss);intro a;apply h.
Qed.
End Atomic.

Theorem atomic_representation : representation_statement.
Proof.
 intros A R has t. pose proof (tarski_order R t) as ord.
 pose proof (tarski_strong R t) as ss.
 split;[exact (proj1 (support_test _ ord has) ss)|].
 intros P all ne. destruct (proj2 t P ne) as [x [fx _]].
 pose proof (atoms_of_atoms _ ord _ all _ fx) as h.
 exists x. split;[auto|]. intros y k. apply (same_parts _ ord has ss).
 intro a. now rewrite h,k.
Qed.
Theorem binary_criterion : prime_statement.
Proof.
 intros A R j [rf [tr _]] has joins. split.
 - intros prime x y. split;[apply joins|].
   intros u below. destruct (has u) as [a [aa au]].
   destruct (prime a x y aa (tr _ _ _ au below)) as [ax|ay].
   + exists x. split;[now left|exists a;auto].
   + exists y. split;[now right|exists a;auto].
 - intros binary a x y aa h.
   destruct (proj2 (binary x y) a h) as [w [[->| ->] ov]];
   [left|right];now apply atom_overlap.
Qed.
Theorem arbitrary_star : complete_star_statement.
Proof.
 intros A R ord has P all z. split.
 - intros [Q [ne [qp h]]] a ha. apply qp.
   apply (proj1 (atoms_of_atoms _ ord Q (fun x hx=>all x (qp x hx)) z h a));auto.
 - intro h. exists (atoms R z). split;[apply has|]. split;[exact h|now apply rebuild].
Qed.
Theorem finite_star : star_statement.
Proof.
 intros A R j [rf [tr anti]] has binary P all z gen. split.
 - clear gen. intro h. induction h as [x px|x y sx ix sy iy].
   + intros a [_ ax]. now rewrite (all x px a ax).
   + intros a ha. apply (union_support R tr _ _ (binary x y)) in ha.
     destruct ha as [w [[->| ->] h]];[apply ix|apply iy];assumption.
 - induction gen as [x ax|x y sx ix sy iy];intro d.
   + constructor. apply d. split;auto.
   + apply step;[apply ix|apply iy];intros a h;apply d;
     apply (union_support R tr _ _ (binary x y)).
     * exists x. split;[now left|auto].
     * exists y. split;[now right|auto].
Qed.
