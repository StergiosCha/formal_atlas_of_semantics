(* PluralityProofs.v -- proofs of the statements in PluralitySpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import List PArith Bool Arith Setoid.
Import ListNotations.
Require Mereology Link_spec Krifka_spec Krifka.
Require pilots.Davidson1967.
From KP Require Import PluralitySpec.

Local Open Scope positive_scope.

(* ---------------- The star: general lemmas ---------------- *)

Lemma fs_mono {A : Type} (j : A -> A -> A) (P Q : A -> Prop) :
  (forall x, P x -> Q x) -> forall x, L.FinStar j P x -> L.FinStar j Q x.
Proof.
  intros H x F. induction F; [apply L.base; auto | apply L.step; auto].
Qed.

Lemma fs_least {A : Type} (j : A -> A -> A) (P Q : A -> Prop) :
  (forall x, P x -> Q x) -> K.ClosedSum j Q ->
  forall x, L.FinStar j P x -> Q x.
Proof. intros H C x F. induction F; auto. Qed.

Section S2.
Context {D E : Type} (j : D -> D -> D) (k : E -> E -> E).

Lemma s2_base (R : D -> E -> Prop) x e : R x e -> star2 j k R x e.
Proof.
  intro H. exact (L.base (psum j k) (fun p => R (fst p) (snd p)) (x, e) H).
Qed.

Lemma s2_sum (R : D -> E -> Prop) x e x' e' :
  star2 j k R x e -> star2 j k R x' e' -> star2 j k R (j x x') (k e e').
Proof.
  intros H H'.
  exact (L.step (psum j k) (fun p => R (fst p) (snd p)) (x, e) (x', e') H H').
Qed.

Lemma s2_cum (R : D -> E -> Prop) : K.CUM j k (star2 j k R).
Proof. intros x y e f. apply s2_sum. Qed.

Lemma s2_least (R T : D -> E -> Prop) :
  (forall x e, R x e -> T x e) -> K.CUM j k T ->
  forall x e, star2 j k R x e -> T x e.
Proof.
  intros H C x e F.
  assert (G : forall p, L.FinStar (psum j k) (fun p => R (fst p) (snd p)) p ->
                        T (fst p) (snd p)).
  { intros p Fp. induction Fp as [p Hp | p q _ IHp _ IHq].
    - apply H; exact Hp.
    - simpl. apply C; assumption. }
  exact (G (x, e) F).
Qed.

Lemma s2_mono (R T : D -> E -> Prop) :
  (forall x e, R x e -> T x e) ->
  forall x e, star2 j k R x e -> star2 j k T x e.
Proof.
  intros H. apply s2_least; [intros x e Hx; apply s2_base; auto | apply s2_cum].
Qed.
End S2.

(* ---------------- Finite sets and relations ---------------- *)

Section Fin.
Context {A : Type} (eqb : A -> A -> bool)
        (eqb_ok : forall a b, eqb a b = true <-> a = b) (f : A -> A -> A).

Definition memb (a : A) (l : list A) : bool := existsb (eqb a) l.

Lemma memb_in a l : memb a l = true <-> In a l.
Proof.
  unfold memb. rewrite existsb_exists. split.
  - intros [b [Hb Eb]]. apply eqb_ok in Eb. subst; exact Hb.
  - intro H. exists a. split; [exact H | apply eqb_ok; reflexivity].
Qed.

Definition inclb (l1 l2 : list A) : bool := forallb (fun a => memb a l2) l1.

Lemma inclb_ok l1 l2 : inclb l1 l2 = true -> forall a, In a l1 -> In a l2.
Proof.
  unfold inclb. rewrite forallb_forall. intros H a Ha.
  apply memb_in. exact (H a Ha).
Qed.

Definition sums (l : list A) : list A := flat_map (fun a => map (f a) l) l.
Definition step (l : list A) : list A := l ++ sums l.
Definition closedb (l : list A) : bool := inclb (sums l) l.

Lemma in_sums l a b : In a l -> In b l -> In (f a b) (sums l).
Proof.
  intros Ha Hb. unfold sums. apply in_flat_map. exists a.
  split; [exact Ha | apply in_map; exact Hb].
Qed.

Lemma step_star (P : A -> Prop) l :
  (forall a, In a l -> L.FinStar f P a) ->
  forall a, In a (step l) -> L.FinStar f P a.
Proof.
  intros H a Ha. unfold step in Ha. apply in_app_or in Ha.
  destruct Ha as [Ha | Ha]; [exact (H a Ha) |].
  unfold sums in Ha. apply in_flat_map in Ha. destruct Ha as [b [Hb Ha]].
  apply in_map_iff in Ha. destruct Ha as [c [<- Hc]].
  apply L.step; auto.
Qed.

(* The star of a finite set is a list l, once three computations pass. *)
Lemma fin_star base l :
  inclb base l = true -> closedb l = true ->
  inclb l (step (step base)) = true ->
  forall a, L.FinStar f (fun a => In a base) a <-> In a l.
Proof.
  intros H1 H2 H3 a. split.
  - apply (fs_least f (fun a => In a base) (fun a => In a l));
      [exact (inclb_ok _ _ H1) |].
    intros x y Hx Hy. apply (inclb_ok _ _ H2). apply in_sums; assumption.
  - intro Ha. apply (step_star _ (step base)).
    + apply step_star. intros b Hb. apply L.base. exact Hb.
    + exact (inclb_ok _ _ H3 a Ha).
Qed.
End Fin.

Definition peqb (p q : positive * positive) : bool :=
  Pos.eqb (fst p) (fst q) && Pos.eqb (snd p) (snd q).

Lemma peqb_ok p q : peqb p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold peqb. simpl.
  rewrite andb_true_iff, !Pos.eqb_eq. split.
  - intros [-> ->]; reflexivity.
  - intro H; inversion H; auto.
Qed.

Definition pp := psum Pos.lor Pos.lor.

Lemma pstar_list base l :
  inclb peqb base l = true -> closedb peqb pp l = true ->
  inclb peqb l (step pp (step pp base)) = true ->
  forall x e, pstar (rel base) x e <-> In (x, e) l.
Proof.
  intros H1 H2 H3 x e.
  rewrite <- (fin_star peqb peqb_ok pp base l H1 H2 H3 (x, e)).
  unfold star2, rel.
  split; apply fs_mono; intros [a b]; simpl; auto.
Qed.

Lemma fstar_list base l :
  inclb Pos.eqb base l = true -> closedb Pos.eqb Pos.lor l = true ->
  inclb Pos.eqb l (step Pos.lor (step Pos.lor base)) = true ->
  forall x, L.FinStar Pos.lor (set base) x <-> In x l.
Proof.
  intros H1 H2 H3 x.
  exact (fin_star Pos.eqb Pos.eqb_eq Pos.lor base l H1 H2 H3 x).
Qed.

Lemma inP a l : memb Pos.eqb a l = true -> In a l.
Proof. apply (memb_in Pos.eqb Pos.eqb_eq). Qed.
Lemma inPP a l : memb peqb a l = true -> In a l.
Proof. apply (memb_in peqb peqb_ok). Qed.
Lemma niP a l : In a l -> memb Pos.eqb a l = true.
Proof. apply (memb_in Pos.eqb Pos.eqb_eq). Qed.
Lemma niPP a l : In a l -> memb peqb a l = true.
Proof. apply (memb_in peqb peqb_ok). Qed.

(* A closed membership goal; a closed false membership hypothesis; all
   the cases of an open membership hypothesis. *)
Ltac yes := first [apply inP | apply inPP]; vm_compute; reflexivity.
Ltac no H :=
  first [apply niP in H | apply niPP in H]; vm_compute in H; discriminate H.
Ltac cases H :=
  vm_compute in H;
  repeat (destruct H as [H | H]; [try (inversion H; clear H); subst |]);
  try contradiction.

(* ---------------- The model domain ---------------- *)

Lemma lor_idem p : p +' p = p.
Proof. induction p; simpl; congruence. Qed.

Lemma lor_comm p : forall q, p +' q = q +' p.
Proof. induction p; destruct q; simpl; try rewrite IHp; reflexivity. Qed.

Lemma lor_assoc p : forall q r, p +' (q +' r) = p +' q +' r.
Proof. induction p; destruct q, r; simpl; try rewrite IHp; reflexivity. Qed.

Lemma part_order : M.Order part.
Proof.
  split; [exact lor_idem |]. split.
  - intros x y z H1 H2. unfold part in *.
    rewrite <- H2, lor_assoc, H1. reflexivity.
  - intros x y H1 H2. unfold part in *.
    rewrite <- H2, lor_comm. exact H1.
Qed.

Lemma part_joins : M.Joins part Pos.lor.
Proof.
  intros x y. split.
  - intros u [-> | ->]; unfold part.
    + rewrite lor_assoc, lor_idem. reflexivity.
    + rewrite (lor_comm x y), lor_assoc, lor_idem. reflexivity.
  - intros w Hw. unfold part.
    pose proof (Hw x (or_introl eq_refl)) as Hx.
    pose proof (Hw y (or_intror eq_refl)) as Hy. unfold part in Hx, Hy.
    rewrite <- lor_assoc, Hy, Hx. reflexivity.
Qed.

(* Atoms are the numbers with one bit. *)
Fixpoint bits (x : positive) : list positive :=
  match x with
  | xH => [xH]
  | xO p => map xO (bits p)
  | xI p => xH :: map xO (bits p)
  end.

Lemma atomic_1 : M.Atomic part 1.
Proof. intros u H. unfold part in H. destruct u; simpl in H; congruence. Qed.

Lemma atomic_xO a : M.Atomic part (xO a) <-> M.Atomic part a.
Proof.
  split; intros H u Hu; unfold part in Hu.
  - assert (K1 : xO u = xO a) by (apply H; unfold part; simpl; congruence).
    congruence.
  - destruct u; simpl in Hu; try discriminate.
    injection Hu as Hu. f_equal. apply H. exact Hu.
Qed.

Lemma atomic_xI a : ~ M.Atomic part (xI a).
Proof. intro H. discriminate (H 1 eq_refl). Qed.

Lemma atoms_bits x : forall a, L.atoms part x a <-> In a (bits x).
Proof.
  induction x as [x IH | x IH |]; intro a; simpl.
  - split.
    + intros [Ha Hp]. destruct a as [a | a |].
      * destruct (atomic_xI a Ha).
      * right. apply in_map. apply IH. split; [apply atomic_xO; exact Ha |].
        unfold part in *. simpl in Hp. congruence.
      * left; reflexivity.
    + intros [<- | H].
      * split; [exact atomic_1 | reflexivity].
      * apply in_map_iff in H. destruct H as [b [<- Hb]].
        apply IH in Hb. destruct Hb as [Hb Hp]. split.
        -- apply atomic_xO; exact Hb.
        -- unfold part in *. simpl. congruence.
  - split.
    + intros [Ha Hp]. destruct a as [a | a |].
      * destruct (atomic_xI a Ha).
      * apply in_map. apply IH. split; [apply atomic_xO; exact Ha |].
        unfold part in *. simpl in Hp. congruence.
      * discriminate Hp.
    + intro H. apply in_map_iff in H. destruct H as [b [<- Hb]].
      apply IH in Hb. destruct Hb as [Hb Hp]. split.
      * apply atomic_xO; exact Hb.
      * unfold part in *. simpl. congruence.
  - split.
    + intros [_ Hp]. left. unfold part in Hp.
      destruct a; simpl in Hp; congruence.
    + intros [<- | []]. split; [exact atomic_1 | reflexivity].
Qed.

Lemma atomic_bits a : In a (bits a) <-> M.Atomic part a.
Proof.
  split.
  - intro H. exact (proj1 (proj2 (atoms_bits a a) H)).
  - intro H. apply atoms_bits. split; [exact H | apply lor_idem].
Qed.

Lemma bits_nodup x : NoDup (bits x).
Proof.
  assert (inj : forall l, NoDup l -> NoDup (map xO l)).
  { induction 1 as [| a l Ha _ IH]; simpl; constructor; [| exact IH].
    intro H. apply in_map_iff in H. destruct H as [b [Hb H]].
    injection Hb as ->. exact (Ha H). }
  induction x; simpl.
  - constructor; [| apply inj; assumption].
    intro H. apply in_map_iff in H. destruct H as [b [Hb _]]. discriminate.
  - apply inj; assumption.
  - constructor; [intros [] | constructor].
Qed.

Lemma card_bits x : Card part x (length (bits x)).
Proof.
  exists (bits x). split; [apply bits_nodup |]. split; [reflexivity |].
  intro a. symmetry. apply atoms_bits.
Qed.

Lemma count_fun {A : Type} (P : A -> Prop) n m :
  Count P n -> Count P m -> n = m.
Proof.
  intros [l [N1 [<- H1]]] [l' [N2 [<- H2]]].
  apply Nat.le_antisymm; apply NoDup_incl_length; try assumption;
    intros a Ha; [apply H2, H1 | apply H1, H2]; exact Ha.
Qed.

Lemma card_is x n : Card part x n -> n = length (bits x).
Proof. intro H. exact (count_fun _ _ _ H (card_bits x)). Qed.

(* A list given with a membership test counts a set. *)
Lemma nodup_ok (l : list positive) :
  (fix nd (l : list positive) : bool :=
     match l with
     | [] => true
     | a :: t => negb (memb Pos.eqb a t) && nd t
     end) l = true -> NoDup l.
Proof.
  induction l as [| a l IH]; intro H; constructor.
  - apply andb_true_iff in H. destruct H as [H _]. intro Ha.
    apply niP in Ha. rewrite Ha in H. discriminate.
  - apply andb_true_iff in H. destruct H as [_ H]. exact (IH H).
Qed.
Ltac nodup := apply nodup_ok; vm_compute; reflexivity.

(* ---------------- The stars of the model relations ---------------- *)

Ltac star_list := apply pstar_list; vm_compute; reflexivity.
Ltac set_list := apply fstar_list; vm_compute; reflexivity.

Lemma fall_star x e :
  pstar fall x e <-> In (x, e) [(1, 1); (2, 2); (3, 3)].
Proof. unfold fall. revert x e. star_list. Qed.

Lemma lift_star y e : pstar lift9 y e <-> In (y, e) lift11.
Proof. unfold lift9. revert y e. star_list. Qed.

Lemma agent_star x e : pstar agent10 x e <-> In (x, e) agent11.
Proof. unfold agent10. revert x e. star_list. Qed.

Lemma child_star x : L.FinStar Pos.lor child x <-> In x [1; 2; 3].
Proof. unfold child. revert x. set_list. Qed.

Lemma box_star x : L.FinStar Pos.lor box x <-> In x [4; 8; 12].
Proof. unfold box. revert x. set_list. Qed.

(* ---------------- Statement 1 ---------------- *)
Theorem star_laws : star_laws_statement.
Proof.
  repeat apply conj.
  - intros A j P.
    assert (C : K.ClosedSum j (L.FinStar j P)) by (intros x y; apply L.step).
    split; [| split; [| split; [| split]]].
    + apply L.base.
    + exact C.
    + apply fs_least.
    + intro x. split; [apply fs_least; auto | apply L.base].
    + split.
      * intros H. apply fs_least; auto.
      * intros H x y Hx Hy. apply H. apply L.step; apply L.base; assumption.
  - intros D E j k R. repeat apply conj.
    + apply s2_base.
    + apply s2_cum.
    + apply s2_least.
  - intros A j a Ha.
    assert (S : forall x, L.FinStar j (fun x => x = a) x -> x = a).
    { apply fs_least; [auto |]. intros x y -> ->. exact Ha. }
    split.
    + intros x y; apply L.step.
    + intros [[x [y [Hx [Hy N]]]] _]. apply N.
      rewrite (S x Hx), (S y Hy). reflexivity.
  - intros x e. rewrite fall_star. reflexivity.
Qed.

(* ---------------- Statement 2 ---------------- *)
Theorem lexical_cumulativity : lexical_cumulativity_statement.
Proof.
  split; [| split; [| split]].
  - intros D E j k ag V Ca Cv x y. split.
    + revert x y.
      apply (s2_least j j (fun x y => exists e, ag x e /\ V y e)
                          (fun x y => exists e, ag x e /\ V y e)); [auto |].
      intros x x' y y' [e [H1 H2]] [e' [H1' H2']]. exists (k e e').
      split; [apply Ca | apply Cv]; assumption.
    + intro H.
      exact (s2_base j j (fun x y => exists e, ag x e /\ V y e) x y H).
  - intros D E j k N1 N2 ag V x y e x' y' e' [A [B [C F]]] [A' [B' [C' F']]].
    split; [apply L.step; assumption |].
    split; [apply s2_sum; assumption |].
    split; [apply L.step; assumption | apply s2_sum; assumption].
  - split; [| split].
    + refine (s2_sum Pos.lor Pos.lor _ 1 4 3 8 _ _); apply s2_base.
      * exists 1. split; unfold agent10, lift9, rel; yes.
      * exists 8. split; unfold agent10, lift9, rel; yes.
    + intros [e [H1 H2]]. unfold agent10, rel in H1. cases H1.
      unfold lift9, rel in H2. no H2.
    + intro C.
      assert (H : agent10 3 3).
      { apply (C 1 2 1 2); unfold agent10, rel; yes. }
      unfold agent10, rel in H. no H.
  - split.
    + exists 3. split.
      * refine (s2_sum Pos.lor Pos.lor _ 1 1 2 2 _ _); apply s2_base;
          unfold rel; yes.
      * apply s2_base. unfold rel. yes.
    + intro H.
      assert (G : forall p,
                 L.FinStar pp
                   (fun p => exists e, rel [(1, 1); (2, 2)] (fst p) e /\
                                       rel [(4, 3)] (snd p) e) p -> False).
      { intros p F. induction F as [[a b] [e [H1 H2]] |]; [| assumption].
        unfold rel in *. simpl in *. cases H2. cases H1. }
      exact (G _ H).
Qed.

(* ---------------- Statement 3 ---------------- *)
Ltac ag := apply (proj2 (agent_star _ _)); yes.
Ltac li := apply (proj2 (lift_star _ _)); yes.
Ltac bad H := vm_compute in H; discriminate H.

Theorem table1 : table1_statement.
Proof.
  split; [exact lift_star |]. split; [exact agent_star |].
  split; [| split; [| split; [| split; [| split]]]].
  - split; [apply (proj2 (child_star _)); yes |].
    split; [exact (card_bits 3) |]. split; [ag |].
    split; [apply (proj2 (box_star _)); yes |].
    split; [exact (card_bits 12) | li].
  - split; intro e; rewrite agent_star, lift_star; split.
    + intros [H1 H2]. cases H1; try (no H2); yes.
    + intro H. cases H; split; yes.
    + intros [H1 H2]. cases H1; try (no H2); reflexivity.
    + intros ->. split; yes.
  - split; [ag |].
    split; [split; [reflexivity | discriminate] |].
    split; [split; [reflexivity | discriminate] |].
    split; [discriminate |].
    split; [ag |]. split; [li |]. split; [ag |]. split; [li |].
    intro e. rewrite agent_star, lift_star. split.
    + intros [H1 H2]. cases H1; try (no H2); reflexivity.
    + intros ->. split; yes.
  - split.
    + intro e. rewrite lift_star. split;
        [intro H; cases H; reflexivity | intros ->; yes].
    + intros e _ H. rewrite lift_star in H. cases H.
      split; intro H; rewrite agent_star in H; no H.
  - split; [| split].
    + exists [1; 2; 4; 3; 5; 9; 6; 10; 12; 7; 11; 13; 14; 15].
      split; [nodup |]. split; [reflexivity |]. intro e. split.
      * intro H. cases H;
          first [ exists 4; split; [li | reflexivity]
                | exists 12; split; [li | reflexivity] ].
      * intros [y [H Hp]]. rewrite lift_star in H.
        cases H; first [yes | bad Hp].
    + exists [8; 3; 5; 9; 10; 12; 7; 11; 13; 14; 15].
      split; [nodup |]. split; [reflexivity |]. intro e.
      rewrite agent_star. split; intro H; cases H; yes.
    + intros e [y [H Hp]]. rewrite lift_star in H.
      cases H; try (bad Hp); vm_compute; auto.
  - split; [| split].
    + exists [1; 2; 4]. split; [nodup |]. split; [reflexivity |].
      intro e. split.
      * intro H. cases H; (split; [li |]);
          intros x' e' H' Px Pe; rewrite lift_star in H'; cases H';
          first [split; reflexivity | bad Px | bad Pe].
      * intros [H Hmin]. rewrite lift_star in H.
        cases H; try yes; exfalso;
          first [ destruct (Hmin 4 1) as [_ K0];
                  [li | reflexivity | reflexivity | discriminate K0]
                | destruct (Hmin 4 2) as [_ K0];
                  [li | reflexivity | reflexivity | discriminate K0] ].
    + exists [8]. split; [nodup |]. split; [reflexivity |].
      intro e. split.
      * intros [<- | []]. split; [ag |].
        intros x' e' H' Px Pe. rewrite agent_star in H'. cases H';
          first [split; reflexivity | bad Px | bad Pe].
      * intros [H Hmin]. rewrite agent_star in H.
        cases H; try yes; exfalso;
          first [ destruct (Hmin 1 1) as [K0 _];
                  [ag | reflexivity | reflexivity | discriminate K0]
                | destruct (Hmin 2 2) as [K0 _];
                  [ag | reflexivity | reflexivity | discriminate K0]
                | destruct (Hmin 2 4) as [K0 _];
                  [ag | reflexivity | reflexivity | discriminate K0] ].
    + intros e H.
      discriminate (H (1, e) (conj eq_refl (lor_idem e))).
Qed.

(* ---------------- Statement 4 ---------------- *)
Lemma fold_star {A : Type} (f : A -> A -> A) (P : A -> Prop) l :
  forall p, L.FinStar f P p -> Forall P l -> L.FinStar f P (fold_left f l p).
Proof.
  induction l as [| q l IH]; simpl; intros p Hp Hl; [exact Hp |].
  inversion Hl; subst. apply IH; [| assumption].
  apply L.step; [exact Hp | apply L.base; assumption].
Qed.

Lemma liftA_star y e : pstar liftA y e <-> In (y, e) [(12, 1); (48, 2); (60, 3)].
Proof. unfold liftA. revert y e. star_list. Qed.

Lemma agentA_star x e : pstar agentA x e <-> In (x, e) [(1, 1); (2, 2); (3, 3)].
Proof. unfold agentA. revert x e. star_list. Qed.

Lemma atom_of a : In a (bits a) -> M.Atomic part a.
Proof. apply atomic_bits. Qed.
Ltac atom := apply atom_of; yes.
Ltac notatom H := apply (proj2 (atomic_bits _)) in H; no H.
Ltac badcard H := apply card_is in H; vm_compute in H; discriminate H.

Theorem distributive : distributive_statement.
Proof.
  split; [| split; [| split]].
  - intros D E R j k P x e [H | [p [l [F Hs]]]]; [apply s2_base; exact H |].
    unfold star2. rewrite <- Hs. inversion F as [| q l' [_ Hp] Hl]; subst.
    apply fold_star; [apply L.base; exact Hp |].
    apply (Forall_impl _ (fun q H => proj2 H) Hl).
  - intros D E R j k N1 N2 V ag [e [x [H1 [H2 H3]]]]. exists e, x.
    split; [exact H1 |]. split; [exact H2 | apply s2_base; exact H3].
  - assert (V1 : vp19 part Pos.lor Pos.lor boxesA liftA agentA 1 1).
    { exists (4 +' 8).
      split; [apply L.step; apply L.base; unfold boxesA, set; yes |].
      split; [exact (card_bits 12) |].
      split; apply s2_base; unfold liftA, agentA, rel; yes. }
    assert (V2 : vp19 part Pos.lor Pos.lor boxesA liftA agentA 2 2).
    { exists (16 +' 32).
      split; [apply L.step; apply L.base; unfold boxesA, set; yes |].
      split; [exact (card_bits 48) |].
      split; apply s2_base; unfold liftA, agentA, rel; yes. }
    split; [| split].
    + exists (1, 1), [(2, 2)]. split; [| reflexivity].
      constructor; [split; [atom | exact V1] |].
      constructor; [split; [atom | exact V2] | constructor].
    + exists 3, 3. split; [apply (proj2 (child_star _)); yes |].
      split; [exact (card_bits 3) |].
      refine (s2_sum Pos.lor Pos.lor _ 1 1 2 2 _ _); apply s2_base; assumption.
    + intros [e [x [_ [Hc [y [_ [Hy [Hl Ha]]]]]]]].
      rewrite agentA_star in Ha. cases Ha;
        first [ badcard Hc
              | rewrite liftA_star in Hl; cases Hl; badcard Hy ].
  - split.
    + exists (Red +' Green). split; [apply (proj2 (box_star _)); yes |].
      split; [exact (card_bits 12) |]. split; [li | ag].
    + intros e [[a b] [l [F _]]].
      inversion F as [| q l' [Hat [y [_ [Hy [Hl Ha]]]]] _]; subst.
      simpl in *. rewrite agent_star in Ha. cases Ha;
        first [ notatom Hat
              | rewrite lift_star in Hl; cases Hl; badcard Hy ].
Qed.

(* ---------------- Statement 5 ---------------- *)
Lemma bounce_star x e :
  pstar bounce x e <->
  In (x, e) [(1, 1); (1, 2); (2, 4); (1, 3); (3, 5); (3, 6); (3, 7)].
Proof. unfold bounce. revert x e. star_list. Qed.

Lemma bounceX_star x e :
  pstar bounceX x e <-> In (x, e) [(1, 1); (2, 2); (1, 3); (3, 3)].
Proof. unfold bounceX. revert x e. star_list. Qed.

Lemma ball_atomic x : ball x -> M.Atomic part x.
Proof. intro H. unfold ball, set in H. cases H; atom. Qed.

Theorem single_ball : single_ball_statement.
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - intros D E j k N bnc x e e' Hx Hn H1 H2. split; [exact Hn |].
    pose proof (s2_sum j k bnc x e x e' H1 H2) as H. rewrite Hx in H. exact H.
  - intros D E R S j k N V Jr Os Js Cv Up At e e' x x' Hs Nx Vx Nx' Vx'.
    pose proof (Cv x' x e' e Vx' Vx) as H.
    assert (Hk : k e' e = e).
    { destruct Os as [rf [_ anti]]. apply anti.
      - apply (proj2 (Js e' e)). intros u [-> | ->]; [exact Hs | apply rf].
      - exact (proj2 (Krifka.bounds S k Js e' e)). }
    rewrite Hk in H. pose proof (Up _ _ _ H Vx) as Hj.
    apply (At x Nx).
    pose proof (proj1 (Krifka.bounds R j Jr x' x)) as Hb.
    rewrite Hj in Hb. exact Hb.
  - split; [apply s2_cum |]. split; [exact ball_atomic |].
    split; [reflexivity |]. split; [unfold ball, set; yes |].
    split; [apply (proj2 (bounceX_star _ _)); yes |].
    split; [unfold ball, set; yes |].
    split; [apply (proj2 (bounceX_star _ _)); yes |].
    intro U.
    assert (H : 1 = 3) by (apply (U 1 3 3); apply (proj2 (bounceX_star _ _)); yes).
    discriminate H.
  - split; [exact part_order |]. split; [exact part_joins |].
    split; [exact ball_atomic |].
    intros x y e Hx Hy. rewrite bounce_star in Hx, Hy.
    cases Hx; cases Hy; reflexivity.
  - split; [| split].
    + exists 1. split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes].
    + intros [x [Hb H]]. rewrite bounce_star in H. cases H.
      unfold ball, set in Hb. no Hb.
    + refine (L.step Pos.lor _ 1 4 _ _); apply L.base;
        [exists 1 | exists 2];
        (split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes]).
  - assert (P1 : vp24a ball (pstar bounce) 1).
    { exists 1. split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes]. }
    assert (P2 : vp24a ball (pstar bounce) 2).
    { exists 1. split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes]. }
    assert (P3 : vp24a ball (pstar bounce) 3).
    { exists 1. split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes]. }
    assert (P4 : vp24a ball (pstar bounce) 4).
    { exists 2. split; [unfold ball, set; yes | apply (proj2 (bounce_star _ _)); yes]. }
    assert (N5 : ~ vp24a ball (pstar bounce) 5).
    { intros [x [Hb H]]. rewrite bounce_star in H. cases H.
      unfold ball, set in Hb. no Hb. }
    assert (J12 : jeweils37 part (vp24a ball (pstar bounce)) (1 +' 2)).
    { split.
      - exists 1. split; [exact P1 | split; [reflexivity | discriminate]].
      - split; [intros u [_ [Hu _]]; exact Hu |].
        intros w Hw. apply (proj2 (part_joins 1 2)).
        intros u [-> | ->]; apply Hw;
          (split; [assumption | split; [reflexivity | discriminate]]). }
    assert (J14 : jeweils37 part (vp24a ball (pstar bounce)) (1 +' 4)).
    { split.
      - exists 1. split; [exact P1 | split; [reflexivity | discriminate]].
      - split; [intros u [_ [Hu _]]; exact Hu |].
        intros w Hw. apply (proj2 (part_joins 1 4)).
        intros u [-> | ->]; apply Hw;
          (split; [assumption | split; [reflexivity | discriminate]]). }
    split; [split; [exact P3 | exact J12] |].
    split; [| split; [| exact J14]].
    + intros [_ [[e' [_ [Hp Hn]]] _]]. apply Hn. exact (atomic_1 e' Hp).
    + intros [H _]. exact (N5 H).
Qed.

(* ---------------- Statement 6 ---------------- *)
Lemma gaveT_star z e :
  pstar gaveT z e <->
  In (z, e) [(32, 1); (64, 2); (128, 4); (96, 3); (160, 5); (192, 6); (224, 7)].
Proof. unfold gaveT. revert z e. star_list. Qed.

Lemma goalT_star y e :
  pstar goalT y e <->
  In (y, e) [(4, 1); (8, 2); (16, 4); (12, 3); (20, 5); (24, 6); (28, 7)].
Proof. unfold goalT. revert y e. star_list. Qed.

Theorem teachers : teachers_statement.
Proof.
  split; [| split].
  - intros D E j k bm agent gave goal.
    apply (s2_least j j (bs bm agent gave goal)
             (fun x y => exists e, lf32 j k bm agent gave goal x y e)).
    + intros x y [z [e [Hz [Ha [Hg Ho]]]]]. exists e.
      split; [apply s2_base; exact Ha |]. apply s2_base. exists z.
      split; [exact Hz |]. split; apply s2_base; assumption.
    + intros x x' y y' [e [A B]] [e' [A' B']]. exists (k e e').
      split; apply s2_sum; assumption.
  - assert (I1 : inner30 Pos.lor Pos.lor bmT gaveT goalT 4 1).
    { exists 32. split; [unfold bmT, set; yes |].
      split; apply s2_base; unfold gaveT, goalT, rel; yes. }
    assert (I2 : inner30 Pos.lor Pos.lor bmT gaveT goalT 8 2).
    { exists 64. split; [unfold bmT, set; yes |].
      split; apply s2_base; unfold gaveT, goalT, rel; yes. }
    assert (I3 : inner30 Pos.lor Pos.lor bmT gaveT goalT 16 4).
    { exists 128. split; [unfold bmT, set; yes |].
      split; apply s2_base; unfold gaveT, goalT, rel; yes. }
    split; [| split].
    + refine (s2_sum Pos.lor Pos.lor _ (1 +' 1) (4 +' 8) 2 16
                (s2_sum Pos.lor Pos.lor _ 1 4 1 8 _ _) _); apply s2_base;
        [exists 32, 1 | exists 64, 2 | exists 128, 4];
        unfold bmT, agentT, gaveT, goalT, set, rel;
        (split; [yes | split; [yes | split; yes]]).
    + refine (s2_sum Pos.lor Pos.lor _ (1 +' 1) (1 +' 2) 2 4
                (s2_sum Pos.lor Pos.lor _ 1 1 1 2 _ _) _); apply s2_base;
        unfold agentT, rel; yes.
    + refine (s2_sum Pos.lor Pos.lor _ (4 +' 8) (1 +' 2) 16 4
                (s2_sum Pos.lor Pos.lor _ 4 1 8 2 _ _) _); apply s2_base;
        assumption.
  - split.
    + intros [z [Hz [Hg _]]]. rewrite gaveT_star in Hg. cases Hg.
      unfold bmT, set in Hz. no Hz.
    + intros [e [z [Hz [_ [Hg Ho]]]]]. rewrite goalT_star in Ho. cases Ho.
      rewrite gaveT_star in Hg. cases Hg. unfold bmT, set in Hz. no Hz.
Qed.

(* ---------------- Statement 7 ---------------- *)
Lemma star_empty {D E : Type} (j : D -> D -> D) (k : E -> E -> E)
    (R : D -> E -> Prop) :
  (forall x e, ~ R x e) -> forall x e, ~ star2 j k R x e.
Proof.
  intros H x e F.
  exact (s2_least j k R (fun (_ : D) (_ : E) => False) H
           (fun _ _ _ _ (a : False) _ => a) x e F).
Qed.

Lemma hold5_star y e : pstar hold5 y e <-> In (y, e) [(24, 1)].
Proof. unfold hold5. revert y e. star_list. Qed.

Definition cl7a : list (positive * positive) :=
  [(3, 1); (15, 3); (12, 2); (63, 7); (51, 5); (60, 6); (48, 4); (255, 15);
   (207, 11); (243, 13); (252, 14); (195, 9); (204, 10); (240, 12); (192, 8)].
Definition cl7h : list (positive * positive) :=
  [(256, 1); (768, 3); (512, 2); (1792, 7); (1280, 5); (1536, 6); (1024, 4);
   (3840, 15); (2816, 11); (3328, 13); (3584, 14); (2304, 9); (2560, 10);
   (3072, 12); (2048, 8)].

Lemma agent7_star x e : pstar agent7 x e <-> In (x, e) cl7a.
Proof. unfold agent7. revert x e. star_list. Qed.

Lemma hold7_star y e : pstar hold7 y e <-> In (y, e) cl7h.
Proof. unfold hold7. revert y e. star_list. Qed.

Lemma vp7_is x f :
  vp34a Pos.lor Pos.lor wheel7 agent7 hold7 x f ->
  In (x, f) [(3, 1); (12, 2); (48, 4); (192, 8)].
Proof.
  intros [Ha [y [Hw Hh]]]. rewrite hold7_star in Hh. unfold wheel7, set in Hw.
  cases Hh; try (no Hw); rewrite agent7_star in Ha; cases Ha; yes.
Qed.

Theorem winter : winter_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros D E S j k P e Os Js At x. split.
    + intro H.
      assert (G : forall p,
                 L.FinStar (psum j k) (fun p => P (fst p) (snd p)) p ->
                 M.Atomic S (snd p) ->
                 L.FinStar j (fun x => P x (snd p)) (fst p)).
      { intros p F. induction F as [p Hp | p q _ IHp _ IHq]; intro Ha.
        - apply L.base. exact Hp.
        - unfold psum in *. simpl in *.
          destruct (Krifka.bounds S k Js (snd p) (snd q)) as [B1 B2].
          pose proof (Ha _ B1) as E1. pose proof (Ha _ B2) as E2.
          remember (k (snd p) (snd q)) as ee.
          rewrite E1 in IHp. rewrite E2 in IHq.
          apply L.step; [apply IHp | apply IHq]; exact Ha. }
      exact (G (x, e) H At).
    + intro F. induction F as [x Hx | x y _ IHx _ IHy].
      * apply s2_base. exact Hx.
      * pose proof (s2_sum j k P x e y e IHx IHy) as H.
        rewrite (Krifka.idempotent S k Os Js e) in H. exact H.
  - intros D E j k P x1 x2 [f1 H1] [f2 H2]. exists (k f1 f2).
    apply s2_sum; apply s2_base; assumption.
  - assert (N : forall x e, ~ vp34a Pos.lor Pos.lor wheel5 agent5 hold5 x e).
    { intros x e [_ [y [Hw Hh]]]. rewrite hold5_star in Hh. cases Hh.
      unfold wheel5, set in Hw. no Hw. }
    split; [refine (L.step Pos.lor hw5 3 6 _ _); apply L.base;
            unfold hw5, set; yes |].
    split; [exact atomic_1 |]. split; [exact N |].
    split; [apply star_empty; exact N |].
    intros [e H]. exact (N _ _ H).
  - assert (V1 : vp34a Pos.lor Pos.lor wheel5 agent6 hold6 (1 +' 2) 1).
    { split; [apply s2_base; unfold agent6, rel; yes |]. exists 8.
      split; [unfold wheel5, set; yes | apply s2_base; unfold hold6, rel; yes]. }
    assert (V2 : vp34a Pos.lor Pos.lor wheel5 agent6 hold6 (2 +' 4) 2).
    { split; [apply s2_base; unfold agent6, rel; yes |]. exists 16.
      split; [unfold wheel5, set; yes | apply s2_base; unfold hold6, rel; yes]. }
    split; [exact V1 |]. split; [exact V2 |].
    refine (s2_sum Pos.lor Pos.lor _ 3 1 6 2 _ _); apply s2_base; assumption.
  - split.
    + refine (s2_sum Pos.lor Pos.lor _ 15 3 240 12
                (s2_sum Pos.lor Pos.lor _ 3 1 12 2 _ _)
                (s2_sum Pos.lor Pos.lor _ 48 4 192 8 _ _)); apply s2_base;
        (split; [apply s2_base; unfold agent7, rel; yes |]);
        [exists 256 | exists 512 | exists 1024 | exists 2048];
        (split; [unfold wheel7, set; yes
                | apply s2_base; unfold hold7, rel; yes]).
    + intros [x1 [x2 [f1 [f2 [H1 [H2 [Hx _]]]]]]].
      apply vp7_is in H1. apply vp7_is in H2.
      cases H1; cases H2; discriminate Hx.
Qed.

(* ---------------- Statement 8 ---------------- *)
Theorem davidson_bridge : davidson_bridge_statement.
Proof.
  split; [| split; [split |]; [| | split]].
  - intros D E ag V x y. unfold Dv.reading, nd_action. split.
    + intros [e H]. exists e. split; [exact H | constructor].
    + intros [e [H _]]. exists e. exact H.
  - intros D E j k action mods Hact Hm x y x' y' [e [Ha Hf]] [e' [Ha' Hf']].
    exists (k e e'). split; [apply Hact; assumption |].
    rewrite Forall_forall in *. intros m Hin.
    apply (Hm m Hin); [apply Hf | apply Hf']; exact Hin.
  - intros D E j k ag V Ca Cv x y e x' y' e' [A B] [A' B'].
    split; [apply Ca | apply Cv]; assumption.
  - cbv zeta. unfold Dv.reading.
    assert (A2 : single 2) by (unfold single; atom).
    split; [| split; [| split]].
    + exists 1. split; [split; [ag | li] |].
      constructor; [exact atomic_1 | constructor].
    + exists 2. split; [split; [ag | li] |].
      constructor; [exact A2 | constructor].
    + intros [e [[Ha Hl] Hf]]. inversion Hf as [| ? ? Hs _]; subst.
      rewrite agent_star in Ha. rewrite lift_star in Hl. unfold single in Hs.
      cases Ha; try (no Hl); notatom Hs.
    + intro C. pose proof (C 1 2 atomic_1 A2) as H. unfold single in H.
      notatom H.
  - cbv zeta. unfold Dv.reading, hall.
    split; [intros x y; apply L.step |]. split; [| split].
    + exists 1. split; [split; [ag | li] |].
      constructor; [apply L.base; unfold set; yes | constructor].
    + exists 2. split; [split; [ag | li] |].
      constructor; [apply L.base; unfold set; yes | constructor].
    + exists 3. split; [split; [ag | li] |].
      constructor; [| constructor].
      refine (L.step Pos.lor _ 1 2 _ _); apply L.base; unfold set; yes.
Qed.

Print Assumptions star_laws.
Print Assumptions lexical_cumulativity.
Print Assumptions table1.
Print Assumptions distributive.
Print Assumptions single_ball.
Print Assumptions teachers.
Print Assumptions winter.
Print Assumptions davidson_bridge.
