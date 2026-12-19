(* Cooper 2023, From Perception to Communication, Appendix A1 (labelled sets
   and paths, pp. 398-399) and A4 (functions as labelled sets, pp. 402-403).

   The source gives three example structures and no general definition of
   the encoding or of application on it. The definitions below are our
   reconstruction. They are checked against all three examples.

   Reading adopted: a bound occurrence holds the path from the root of its
   binding lambda structure to the occurrence itself. Applying a structure
   replaces exactly the occurrences whose stored path equals their position,
   and returns the body. *)
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Inductive label := Lambda | Body | Pred | Arg (i : nat).
Definition path := list label.

Definition label_eqb (a b : label) : bool :=
  match a, b with
  | Lambda, Lambda | Body, Body | Pred, Pred => true
  | Arg i, Arg j => Nat.eqb i j
  | _, _ => false
  end.
Lemma label_eqb_spec a b : label_eqb a b = true <-> a = b.
Proof.
  destruct a, b; simpl; split; intro H; try reflexivity; try discriminate.
  - apply Nat.eqb_eq in H. now subst.
  - injection H as ->. apply Nat.eqb_refl.
Qed.
Fixpoint path_eqb (p q : path) : bool :=
  match p, q with
  | [], [] => true
  | a :: p', b :: q' => label_eqb a b && path_eqb p' q'
  | _, _ => false
  end.
Lemma path_eqb_spec p : forall q, path_eqb p q = true <-> p = q.
Proof.
  induction p as [|a p IH]; intros [|b q]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [H1 H2].
    apply label_eqb_spec in H1. apply IH in H2. now subst.
  - injection H as -> ->. apply andb_true_iff. split.
    + now apply label_eqb_spec.
    + now apply IH.
Qed.

Section Structures.
  Variable C : Type.   (* individuals, predicates, basic types *)

  (* A labelled set is a list of fields. Lookup takes the first field with a
     given label, so field order plays no role in any statement. *)
  Inductive st :=
  | Atom (c : C)
  | Quote (s : path)                 (* a quoted path such as 'body.arg1' *)
  | Empty
  | Field (l : label) (v rest : st).

  Fixpoint get (t : st) (l : label) : option st :=
    match t with
    | Field k v rest => if label_eqb k l then Some v else get rest l
    | _ => None
    end.
  Fixpoint sub (t : st) (p : path) : option st :=   (* Cooper's X.pi *)
    match p with
    | [] => Some t
    | l :: p' => match get t l with Some v => sub v p' | None => None end
    end.

  (* [fill a p t]: t sits at position p below the structure being applied. *)
  Fixpoint fill (a : st) (p : path) (t : st) : st :=
    match t with
    | Atom c => Atom c
    | Quote s => if path_eqb s p then a else Quote s
    | Empty => Empty
    | Field l v rest => Field l (fill a (p ++ [l]) v) (fill a p rest)
    end.
  Definition apply (f a : st) : option st :=
    match get f Lambda, get f Body with
    | Some _, Some b => Some (fill a [Body] b)
    | _, _ => None
    end.

  (* Every quoted path is bound at or below the root: its position ends
     with the path it stores. *)
  Fixpoint wf (p : path) (t : st) : Prop :=
    match t with
    | Atom _ | Empty => True
    | Quote s => exists q, p = q ++ s
    | Field l v rest => wf (p ++ [l]) v /\ wf p rest
    end.
  Definition closed (t : st) : Prop := wf [] t.

  Definition lam (T : C) (b : st) : st := Field Lambda (Atom T) (Field Body b Empty).
  Definition pt2 (r : C) (x y : st) : st :=
    Field Pred (Atom r) (Field (Arg 1) x (Field (Arg 2) y Empty)).

  Lemma wf_weaken : forall t p h, wf p t -> wf (h ++ p) t.
  Proof.
    induction t as [c|s| |l v IHv rest IHr]; intros p h H; simpl in *; auto.
    - destruct H as [q ->]. exists (h ++ q). now rewrite app_assoc.
    - destruct H as [Hv Hr]. split; [|now apply IHr].
      rewrite <- app_assoc. now apply IHv.
  Qed.

  (* A closed structure placed anywhere below the root is never altered. *)
  Lemma closed_inert : forall b t p h, wf p t -> h <> [] -> fill b (h ++ p) t = t.
  Proof.
    intros b. induction t as [c|s| |l v IHv rest IHr]; intros p h H Hh; simpl in *; auto.
    - destruct (path_eqb s (h ++ p)) eqn:E; [|reflexivity]. exfalso.
      apply path_eqb_spec in E. destruct H as [q ->].
      apply (f_equal (@length label)) in E. rewrite !length_app in E.
      destruct h; [congruence|simpl in E; lia].
    - destruct H as [Hv Hr]. f_equal; [|now apply IHr].
      rewrite <- app_assoc. now apply IHv.
  Qed.

  (* ---- Statement 1. Cooper's two-binder example, p. 402. ---- *)
  Definition two_binder (T r : C) : st :=
    lam T (lam T (pt2 r (Quote [Body; Body; Arg 1]) (Quote [Body; Arg 2]))).

  Theorem two_binder_applied : forall T r a b, closed a ->
    apply (two_binder T r) a = Some (lam T (pt2 r a (Quote [Body; Arg 2]))) /\
    apply (lam T (pt2 r a (Quote [Body; Arg 2]))) b = Some (pt2 r a b).
  Proof.
    intros T r a b Ha. split; [reflexivity|].
    unfold apply, lam, pt2. cbn.
    assert (E : fill b [Body; Arg 1] a = a)
      by (apply (closed_inert b a [] [Body; Arg 1] Ha); discriminate).
    now rewrite E.
  Qed.

  (* ---- Statement 2. Without closedness the argument can be captured. ---- *)
  Example capture_of_a_dangling_path : forall T r b,
    apply (two_binder T r) (Quote [Body; Arg 1])
      = Some (lam T (pt2 r (Quote [Body; Arg 1]) (Quote [Body; Arg 2]))) /\
    apply (lam T (pt2 r (Quote [Body; Arg 1]) (Quote [Body; Arg 2]))) b
      = Some (pt2 r b b).
  Proof. intros. split; reflexivity. Qed.

  (* ---- Statement 3. The nested example, pp. 402-403. ---- *)
  Definition nested (T r1 r2 : C) : st :=
    lam T (pt2 r1 (Quote [Body; Arg 1])
             (lam T (pt2 r2 (Quote [Body; Arg 1])
                            (Quote [Body; Arg 2; Body; Arg 2])))).

  Theorem nested_applied : forall T r1 r2 a b, closed a ->
    apply (nested T r1 r2) a
      = Some (pt2 r1 a (lam T (pt2 r2 (Quote [Body; Arg 1]) a))) /\
    apply (lam T (pt2 r2 (Quote [Body; Arg 1]) a)) b = Some (pt2 r2 b a).
  Proof.
    intros T r1 r2 a b Ha. split; [reflexivity|].
    unfold apply, lam, pt2. cbn.
    assert (E : fill b [Body; Arg 2] a = a)
      by (apply (closed_inert b a [] [Body; Arg 2] Ha); discriminate).
    now rewrite E.
  Qed.

  (* ---- Statement 4. The argument arrives where the binding path says. ---- *)
  Lemma get_fill : forall a t p l v, get t l = Some v ->
    get (fill a p t) l = Some (fill a (p ++ [l]) v).
  Proof.
    intros a. induction t as [c|s| |k v0 IHv rest IHr]; intros p l v H; simpl in *;
      try discriminate.
    destruct (label_eqb k l) eqn:E; [|now apply IHr].
    apply label_eqb_spec in E. subst k. now injection H as ->.
  Qed.

  Lemma fill_reaches : forall a pi t p,
    sub t pi = Some (Quote (p ++ pi)) -> sub (fill a p t) pi = Some a.
  Proof.
    intros a. induction pi as [|l pi IH]; intros t p H; simpl in *.
    - injection H as ->. simpl. rewrite app_nil_r.
      now rewrite (proj2 (path_eqb_spec p p) eq_refl).
    - destruct (get t l) as [v|] eqn:G; [|discriminate].
      rewrite (get_fill a t p l v G). apply IH.
      now rewrite <- app_assoc.
  Qed.

  Theorem argument_reaches_its_path : forall f T b a pi,
    get f Lambda = Some T -> get f Body = Some b ->
    sub b pi = Some (Quote (Body :: pi)) ->
    exists r, apply f a = Some r /\ sub r pi = Some a.
  Proof.
    intros f T b a pi HT Hb H. unfold apply. rewrite HT, Hb.
    eexists. split; [reflexivity|]. now apply (fill_reaches a pi b [Body]).
  Qed.

  (* ---- Statement 5. Application needs no renumbering of inner paths. ---- *)
  Lemma get_wf : forall t p l v, wf p t -> get t l = Some v -> wf (p ++ [l]) v.
  Proof.
    induction t as [c|s| |k v0 IHv rest IHr]; intros p l v H G; simpl in *;
      try discriminate.
    destruct H as [Hv Hr]. destruct (label_eqb k l) eqn:E; [|now apply (IHr p l v)].
    apply label_eqb_spec in E. subst k. now injection G as <-.
  Qed.

  Lemma fill_closed : forall a, closed a -> forall t rel,
    wf (Body :: rel) t -> wf rel (fill a (Body :: rel) t).
  Proof.
    intros a Ha. induction t as [c|s| |l v IHv rest IHr]; intros rel H; simpl in *; auto.
    - destruct (path_eqb s (Body :: rel)) eqn:E.
      + rewrite <- (app_nil_r rel). now apply wf_weaken.
      + destruct H as [q H]. destruct q as [|x q]; simpl in H.
        * subst s. rewrite (proj2 (path_eqb_spec _ _) eq_refl) in E. discriminate.
        * injection H as _ ->. now exists q.
    - destruct H as [Hv Hr]. split; [now apply IHv|now apply IHr].
  Qed.

  Theorem application_preserves_closedness : forall f a r,
    closed f -> closed a -> apply f a = Some r -> closed r.
  Proof.
    intros f a r Hf Ha H. unfold apply in H.
    destruct (get f Lambda) as [T|]; [|discriminate].
    destruct (get f Body) as [b|] eqn:G; [|discriminate]. injection H as <-.
    apply (fill_closed a Ha). exact (get_wf f [] Body b Hf G).
  Qed.

  (* Not vacuous: the examples themselves are closed. *)
  Example examples_are_closed : forall T r r1 r2,
    closed (two_binder T r) /\ closed (nested T r1 r2).
  Proof.
    intros. unfold closed, two_binder, nested, lam, pt2. cbn.
    repeat (split; try exact I).
    - now exists [].
    - now exists [Body].
    - now exists [].
    - now exists [Body; Arg 2].
    - now exists [].
  Qed.

  (* ---- Statement 6. Which functions from atoms to atoms are presented. ---- *)
  Theorem atom_to_atom_presented : forall b (g : C -> C),
    (forall c, fill (Atom c) [Body] b = Atom (g c)) ->
    (forall c, g c = c) \/ (exists d, forall c, g c = d).
  Proof.
    intros b g H. destruct b as [d|s| |l v rest].
    - right. exists d. intro c. specialize (H c). simpl in H. now injection H.
    - left. intro c. specialize (H c). simpl in H.
      destruct (path_eqb s [Body]); [now injection H|discriminate].
    - left. intro c. specialize (H c). discriminate.
    - left. intro c. specialize (H c). discriminate.
  Qed.

  (* ---- Statement 8. Two structures, one graph, on a one-element domain. ---- *)
  Example two_presentations_one_graph : forall T c0,
    lam T (Quote [Body]) <> lam T (Atom c0) /\
    apply (lam T (Quote [Body])) (Atom c0) = apply (lam T (Atom c0)) (Atom c0).
  Proof. intros. split; [discriminate|reflexivity]. Qed.
End Structures.

(* ---- Statement 7. The successor on the natural numbers is not presented. ---- *)
Theorem successor_not_presented :
  ~ exists b : st nat, forall n, fill nat (Atom nat n) [Body] b = Atom nat (S n).
Proof.
  intros [b H]. destruct (atom_to_atom_presented nat b S H) as [I|[d K]].
  - specialize (I 0). discriminate.
  - pose proof (K 0) as K0. pose proof (K 1) as K1. congruence.
Qed.

Print Assumptions two_binder_applied.
Print Assumptions capture_of_a_dangling_path.
Print Assumptions nested_applied.
Print Assumptions argument_reaches_its_path.
Print Assumptions application_preserves_closedness.
Print Assumptions examples_are_closed.
Print Assumptions atom_to_atom_presented.
Print Assumptions successor_not_presented.
Print Assumptions two_presentations_one_graph.
