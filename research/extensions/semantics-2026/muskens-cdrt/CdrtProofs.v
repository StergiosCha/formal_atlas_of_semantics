(* CdrtProofs.v -- proofs of the statements in CdrtSpec.v. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
Require montague.PTQ.
From CDRT Require Import CdrtSpec.

(* ------------------------------------------------------------------ *)
(* Induction over the nested syntax.                                   *)
(* ------------------------------------------------------------------ *)
Section Ind.
Variables name rel : Type.
Variables (P : cond name rel -> Prop) (Q : box name rel -> Prop).
Hypotheses
  (HRel  : forall r ds, P (CRel r ds))
  (HIs   : forall d1 d2, P (CIs d1 d2))
  (HNot  : forall K, Q K -> P (CNot K))
  (HDisj : forall K1 K2, Q K1 -> Q K2 -> P (CDisj K1 K2))
  (HImpl : forall K1 K2, Q K1 -> Q K2 -> P (CImpl K1 K2))
  (HBox  : forall us cs, Forall P cs -> Q (BBox us cs))
  (HSeq  : forall K1 K2, Q K1 -> Q K2 -> Q (BSeq K1 K2)).

Fixpoint cond_ind' (c : cond name rel) : P c :=
  match c with
  | CRel r ds => HRel r ds
  | CIs d1 d2 => HIs d1 d2
  | CNot K => HNot K (box_ind' K)
  | CDisj K1 K2 => HDisj K1 K2 (box_ind' K1) (box_ind' K2)
  | CImpl K1 K2 => HImpl K1 K2 (box_ind' K1) (box_ind' K2)
  end
with box_ind' (K : box name rel) : Q K :=
  match K with
  | BBox us cs => HBox us cs
      ((fix go (cs : list (cond name rel)) : Forall P cs :=
          match cs with
          | [] => @Forall_nil _ P
          | c :: t => @Forall_cons _ P c t (cond_ind' c) (go t)
          end) cs)
  | BSeq K1 K2 => HSeq K1 K2 (box_ind' K1) (box_ind' K2)
  end.

Lemma cond_box_ind : (forall c, P c) /\ (forall K, Q K).
Proof. exact (conj cond_ind' box_ind'). Qed.
End Ind.

(* ------------------------------------------------------------------ *)
(* Lists and assignments.                                              *)
(* ------------------------------------------------------------------ *)
Lemma allc_Forall : forall A (p : A -> Prop) l, allc p l <-> Forall p l.
Proof.
  induction l as [|y t IH]; simpl; split; intros H.
  - constructor.
  - exact I.
  - destruct H; constructor; [assumption | apply IH; assumption].
  - inversion H; subst; split; [assumption | apply IH; assumption].
Qed.

Lemma allc_In : forall A (p : A -> Prop) l, allc p l <-> forall y, In y l -> p y.
Proof. intros; rewrite allc_Forall; apply Forall_forall. Qed.

Lemma allc_app : forall A (p : A -> Prop) l l', allc p (l ++ l') <-> allc p l /\ allc p l'.
Proof. induction l as [|y t IH]; simpl; intros; [tauto | rewrite IH; tauto]. Qed.

Lemma anyc_In : forall A (p : A -> Prop) l, anyc p l <-> exists y, In y l /\ p y.
Proof.
  induction l as [|y t IH]; simpl.
  - split; [tauto | intros [? [[] _]]].
  - rewrite IH; split.
    + intros [H | [z [Hz Hp]]]; [exists y; auto | exists z; auto].
    + intros [z [[<- | Hz] Hp]]; [left; assumption | right; exists z; auto].
Qed.

Lemma upd_same : forall A (a : nat -> A) n y, upd a n y n = y.
Proof. intros; unfold upd; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma upd_other : forall A (a : nat -> A) n y m, m <> n -> upd a n y m = a m.
Proof. intros; unfold upd; destruct (Nat.eqb_spec m n); [contradiction | reflexivity]. Qed.

Fixpoint updl {A : Type} (a : nat -> A) (us : list nat) (ys : list A) : nat -> A :=
  match us, ys with
  | n :: ut, y :: yt => updl (upd a n y) ut yt
  | _, _ => a
  end.

Lemma updl_ext : forall A us ys (a a' : nat -> A),
  (forall n, a n = a' n) -> forall n, updl a us ys n = updl a' us ys n.
Proof.
  induction us as [|m ut IH]; intros ys a a' H n; [apply H|].
  destruct ys as [|y yt]; [apply H|]. simpl. apply IH.
  intros k; unfold upd; destruct (Nat.eqb k m); [reflexivity | apply H].
Qed.

Lemma updl_notin : forall A us ys (a : nat -> A) n, ~ In n us -> updl a us ys n = a n.
Proof.
  induction us as [|m ut IH]; intros ys a n H; [reflexivity|].
  destruct ys as [|y yt]; [reflexivity|]. simpl.
  rewrite IH by (intro; apply H; right; assumption).
  apply upd_other. intro; apply H; left; congruence.
Qed.

Lemma updl_self : forall A us (a b : nat -> A),
  (forall n, ~ In n us -> a n = b n) -> forall n, updl a us (map b us) n = b n.
Proof.
  induction us as [|m ut IH]; intros a b H n; [apply H; intros []|].
  simpl. apply IH. intros k Hk. unfold upd. destruct (Nat.eqb_spec k m) as [->|Hne].
  - reflexivity.
  - apply H. intros [E | E]; [congruence | contradiction].
Qed.

Lemma updl_get : forall A us ys (a : nat -> A),
  NoDup us -> length ys = length us -> map (updl a us ys) us = ys.
Proof.
  induction us as [|m ut IH]; intros ys a Hnd Hlen.
  - destruct ys; [reflexivity | discriminate].
  - destruct ys as [|y yt]; [discriminate|]. inversion Hnd; subst. simpl.
    rewrite updl_notin by assumption. rewrite upd_same. f_equal.
    apply IH; [assumption | simpl in Hlen; congruence].
Qed.

(* ------------------------------------------------------------------ *)
(* Predicate logic.                                                    *)
(* ------------------------------------------------------------------ *)
Section Fol.
Context {name rel : Type}.

Lemma fsem_ext : forall (M : fom name rel) (f : fol name rel) (a a' : nat -> dom M),
  (forall n, a n = a' n) -> (fsem M a f <-> fsem M a' f).
Proof.
  intros M; induction f as [|r ts|t1 t2|f IH|f IHf g IHg|f IHf g IHg|n f IH];
    intros a a' H; simpl.
  - tauto.
  - replace (map (tsem M a') ts) with (map (tsem M a) ts); [tauto|].
    apply map_ext; intros [k|c]; simpl; [apply H | reflexivity].
  - assert (E : forall t, tsem M a t = tsem M a' t)
      by (intros [k|c]; simpl; [apply H | reflexivity]).
    rewrite !E; tauto.
  - rewrite (IH a a' H); tauto.
  - rewrite (IHf a a' H), (IHg a a' H); tauto.
  - rewrite (IHf a a' H), (IHg a a' H); tauto.
  - split; intros [y Hy]; exists y; revert Hy; apply IH; intros k; unfold upd;
      destruct (Nat.eqb k n); auto.
Qed.

(* A formula depends only on its free variables. *)
Lemma fsem_fv : forall (M : fom name rel) (f : fol name rel) (a a' : nat -> dom M),
  (forall k, fv f k -> a k = a' k) -> (fsem M a f <-> fsem M a' f).
Proof.
  intros M; induction f as [|r ts|t1 t2|f IH|f IHf g IHg|f IHf g IHg|n f IH];
    intros a a' H; simpl in *.
  - tauto.
  - replace (map (tsem M a') ts) with (map (tsem M a) ts); [tauto|].
    apply map_ext_in; intros [k|c] Hin; simpl; [apply H; exact Hin | reflexivity].
  - assert (E1 : tsem M a t1 = tsem M a' t1)
      by (destruct t1 as [k|c]; simpl; [apply H; left; reflexivity | reflexivity]).
    assert (E2 : tsem M a t2 = tsem M a' t2)
      by (destruct t2 as [k|c]; simpl; [apply H; right; reflexivity | reflexivity]).
    rewrite E1, E2; tauto.
  - rewrite (IH a a' H); tauto.
  - rewrite (IHf a a'), (IHg a a'); [tauto | |]; intros k Hk; apply H; auto.
  - rewrite (IHf a a'), (IHg a a'); [tauto | |]; intros k Hk; apply H; auto.
  - split; intros [y Hy]; exists y; revert Hy; apply IH; intros k Hk; unfold upd;
      destruct (Nat.eqb_spec k n) as [->|Hne]; try reflexivity;
      first [apply H | symmetry; apply H]; split; auto.
Qed.

Lemma exs_sem : forall (M : fom name rel) us (f : fol name rel) (a : nat -> dom M),
  fsem M a (exs us f) <-> exists ys, length ys = length us /\ fsem M (updl a us ys) f.
Proof.
  intros M; induction us as [|n ut IH]; intros f a; simpl.
  - split; [intros H; exists []; auto | intros [ys [_ H]]; destruct ys; exact H].
  - split.
    + intros [y Hy]. apply IH in Hy as [ys [Hl Hy]]. exists (y :: ys); simpl; auto.
    + intros [ys [Hl Hy]]. destruct ys as [|y yt]; [discriminate|].
      exists y. apply IH. exists yt; simpl in *; split; [congruence | exact Hy].
Qed.

Lemma fv_exs : forall us (f : fol name rel) k, fv (exs us f) k <-> ~ In k us /\ fv f k.
Proof.
  induction us as [|n ut IH]; intros f k; simpl; [tauto|].
  rewrite IH. split.
  - intros [Hn [Hk Hf]]; split; [intros [E|E]; [congruence | contradiction] | exact Hf].
  - intros [Hk Hf]; split; [intro; apply Hk; left; assumption|].
    split; [intro; apply Hk; right; assumption | exact Hf].
Qed.

End Fol.

(* ------------------------------------------------------------------ *)
(* Frames.                                                             *)
(* ------------------------------------------------------------------ *)
Section FrameLemmas.
Context {name rel : Type} (F : frame name rel).

Lemma differ_refl : forall ds i, differ F ds i i.
Proof. intros ds i v _; reflexivity. Qed.

Lemma differ_sym : forall ds i j, differ F ds i j -> differ F ds j i.
Proof. intros ds i j H v Hv; symmetry; apply H; exact Hv. Qed.

Lemma differ_app : forall ds ds' i k j,
  differ F ds i k -> differ F ds' k j -> differ F (ds ++ ds') i j.
Proof.
  intros ds ds' i k j H1 H2 v Hv.
  rewrite (H1 v) by (intros d Hd; apply Hv; apply in_or_app; left; exact Hd).
  apply H2. intros d Hd; apply Hv; apply in_or_app; right; exact Hd.
Qed.

Lemma differ_nil : forall i j, differ F [] i j -> forall v, V F v i = V F v j.
Proof. intros i j H v; apply H; intros d []. Qed.

Lemma differ_weaken : forall ds ds' i j,
  (forall d, In d ds -> In d ds') -> differ F ds i j -> differ F ds' i j.
Proof. intros ds ds' i j Hs H v Hv; apply H; intros d Hd; apply Hv, Hs, Hd. Qed.

(* Pointwise equal states can replace each other as inputs of "differ". *)
Lemma differ_ptw : forall ds i i' j,
  (forall v, V F v i = V F v i') -> differ F ds i j -> differ F ds i' j.
Proof. intros ds i i' j E H v Hv; rewrite <- (E v); apply H; exact Hv. Qed.

Lemma asg_differ : AX3 F -> forall us i j,
  differ F (map (ureg F) us) i j -> forall n, ~ In n us -> asg F i n = asg F j n.
Proof.
  intros A3 us i j H n Hn. unfold asg. apply H.
  intros d Hd. apply in_map_iff in Hd as [m [<- Hm]].
  apply A3. intros ->; contradiction.
Qed.

Lemma differ_updl_out : AX3 F -> forall us i j,
  differ F (map (ureg F) us) i j ->
  forall n, updl (asg F i) us (map (asg F j) us) n = asg F j n.
Proof. intros A3 us i j H; apply updl_self; apply asg_differ; assumption. Qed.

Lemma differ_updl_in : AX1 F -> AX2 F -> AX3 F -> forall us i ys,
  length ys = length us ->
  exists j, differ F (map (ureg F) us) i j /\
            forall n, asg F j n = updl (asg F i) us ys n.
Proof.
  intros A1 A2 A3; induction us as [|m ut IH]; intros i ys Hl.
  - exists i; split; [apply differ_refl | intros n; reflexivity].
  - destruct ys as [|y yt]; [discriminate|].
    destruct (A1 i (ureg F m) y (A2 m)) as [i' [Hd Hv]].
    destruct (IH i' yt) as [j [Hj Hn]]; [simpl in Hl; congruence|].
    exists j; split.
    + exact (differ_app [ureg F m] _ i i' j Hd Hj).
    + intros n; rewrite Hn; simpl. apply updl_ext. intros k.
      unfold upd. destruct (Nat.eqb_spec k m) as [->|Hne]; [exact Hv|].
      symmetry. apply (asg_differ A3 [m] i i'); [exact Hd|].
      intros [E|[]]; congruence.
Qed.

(* The Unselective Binding Lemma for properties of assignments. *)
Lemma ubl_gen : AX1 F -> AX2 F -> AX3 F ->
  forall us (i : St F) (P : (nat -> dom F) -> Prop),
    (forall a a', (forall n, a n = a' n) -> P a -> P a') ->
    ((exists j, differ F (map (ureg F) us) i j /\ P (asg F j)) <->
     (exists ys, length ys = length us /\ P (updl (asg F i) us ys))).
Proof.
  intros A1 A2 A3 us i P Hinv; split.
  - intros [j [Hd Hp]]. exists (map (asg F j) us); split; [apply length_map|].
    revert Hp; apply Hinv; intros n; symmetry; apply differ_updl_out; assumption.
  - intros [ys [Hl Hp]]. destruct (differ_updl_in A1 A2 A3 us i ys Hl) as [j [Hd Hn]].
    exists j; split; [exact Hd|]. revert Hp; apply Hinv; intros n; symmetry; apply Hn.
Qed.

End FrameLemmas.

(* ------------------------------------------------------------------ *)
(* The calculus is correct (appendix, p. 36).                          *)
(* ------------------------------------------------------------------ *)
Section WP.
Context {name rel : Type} (F : frame name rel).
Hypothesis HAX : AX F.

Lemma tsem_dag : forall (d : dref name) i, tsem F (asg F i) (dag d) = val F d i.
Proof.
  destruct HAX as [_ [_ [_ A4]]].
  intros [n|c] i; simpl; [reflexivity | symmetry; apply A4].
Qed.

Lemma body_sem : forall (cs : list (cond name rel)) (chi : fol name rel) j,
  (forall c, In c cs -> (fsem F (asg F j) (tr c) <-> csem F c j)) ->
  (fsem F (asg F j) (fold_right (fun c acc => FAnd (tr c) acc) chi cs) <->
   allc (fun c => csem F c j) cs /\ fsem F (asg F j) chi).
Proof.
  induction cs as [|c t IH]; intros chi j H; simpl; [tauto|].
  rewrite (H c (or_introl eq_refl)), (IH chi j); [tauto|].
  intros c' Hc'; apply H; right; exact Hc'.
Qed.

Lemma wp_ok :
  (forall c : cond name rel, nimpC c \/ stable F ->
     forall i, fsem F (asg F i) (tr c) <-> csem F c i) /\
  (forall K : box name rel, nimpB K \/ stable F ->
     forall chi i, fsem F (asg F i) (wp K chi) <->
                   exists j, bsem F K i j /\ fsem F (asg F j) chi).
Proof.
  destruct HAX as [A1 [A2 [A3 A4]]].
  apply cond_box_ind.
  - intros r ds _ i. simpl. rewrite map_map.
    replace (map (fun d => tsem F (asg F i) (dag d)) ds)
      with (map (fun d => val F d i) ds); [tauto|].
    apply map_ext; intros d; symmetry; apply tsem_dag.
  - intros d1 d2 _ i. simpl. rewrite !tsem_dag. tauto.
  - intros K IH H i. simpl. rewrite (IH H FTop i). simpl.
    split; intros Hn [j Hj]; apply Hn; exists j; tauto.
  - intros K1 K2 IH1 IH2 H i. simpl in H.
    assert (H1 : nimpB K1 \/ stable F) by tauto.
    assert (H2 : nimpB K2 \/ stable F) by tauto.
    simpl. rewrite (IH1 H1 FTop i), (IH2 H2 FTop i). simpl. split.
    + intros [[j [Hj _]] | [j [Hj _]]]; exists j; tauto.
    + intros [j [Hj | Hj]]; [left | right]; exists j; tauto.
  - intros K1 K2 IH1 IH2 H i. simpl in H.
    assert (Hs : stable F) by tauto.
    simpl. rewrite (IH1 (or_intror Hs) _ i). split.
    + intros Hn j Hj. apply Hs. intros Hnt. apply Hn. exists j; split; [exact Hj|].
      simpl. rewrite (IH2 (or_intror Hs) FTop j).
      intros [k [Hk _]]; apply Hnt; exists k; exact Hk.
    + intros Hall [j [Hj Hneg]]. simpl in Hneg. apply Hneg.
      apply (IH2 (or_intror Hs) FTop j).
      destruct (Hall j Hj) as [k Hk]; exists k; simpl; auto.
  - intros us cs IH H chi i.
    assert (Hc : forall c, In c cs -> forall j, fsem F (asg F j) (tr c) <-> csem F c j).
    { intros c Hin. apply (proj1 (Forall_forall _ _) IH c Hin).
      destruct H as [H|H]; [left | right; exact H].
      simpl in H. apply (proj1 (allc_In _ _ _) H c Hin). }
    simpl. rewrite exs_sem.
    rewrite <- (ubl_gen F A1 A2 A3 us i
      (fun a => fsem F a (fold_right (fun c acc => FAnd (tr c) acc) chi cs))).
    2: { intros a a' E Hf; apply (fsem_ext F _ a a' E); exact Hf. }
    split; intros [j [Hd Hb]]; exists j.
    + apply body_sem in Hb; [tauto | intros c Hin; apply Hc; exact Hin].
    + split; [tauto|]. apply body_sem; [intros c Hin; apply Hc; exact Hin | tauto].
  - intros K1 K2 IH1 IH2 H chi i. simpl in H.
    assert (H1 : nimpB K1 \/ stable F) by tauto.
    assert (H2 : nimpB K2 \/ stable F) by tauto.
    simpl. rewrite (IH1 H1 _ i). split.
    + intros [k [Hk Hw]]. apply (IH2 H2 chi k) in Hw as [j [Hj Hx]].
      exists j; split; [exists k; auto | exact Hx].
    + intros [j [[k [Hk Hj]] Hx]]. exists k; split; [exact Hk|].
      apply (IH2 H2 chi k). exists j; auto.
Qed.

(* Truth of a box through the calculus. *)
Lemma wp_true : forall K : box name rel, nimpB K \/ stable F ->
  forall i, fsem F (asg F i) (wp K FTop) <-> btrue F K i.
Proof.
  intros K H i. rewrite (proj2 wp_ok K H FTop i). unfold btrue.
  split; [intros [j [Hj _]]; exists j; exact Hj | intros [j Hj]; exists j; simpl; auto].
Qed.

(* Proposition 2. *)
Lemma prop2 : stable F -> forall K : box name rel, closed (wp K FTop) ->
  forall (a : nat -> dom F) i, fsem F a (wp K FTop) <-> btrue F K i.
Proof.
  intros Hs K Hcl a i. rewrite <- (wp_true K (or_intror Hs) i).
  apply fsem_fv. intros k Hk; destruct (Hcl k Hk).
Qed.

(* If the calculus is correct for every condition and box, the frame is
   stable. *)
Lemma stable_of_wp :
  (forall (c : cond name rel) i, fsem F (asg F i) (tr c) <-> csem F c i) ->
  (forall (K : box name rel) chi i,
     fsem F (asg F i) (wp K chi) <-> exists j, bsem F K i j /\ fsem F (asg F j) chi) ->
  stable F.
Proof.
  intros Ha Hb K i Hnn.
  pose proof (proj1 (Ha (CImpl (BBox [] []) K) i)) as H. simpl in H.
  assert (Hw : ~ ~ fsem F (asg F i) (wp K FTop)).
  { intros Hn. apply Hnn. intros [j Hj]. apply Hn. apply (Hb K FTop i).
    exists j; simpl; auto. }
  destruct (H Hw i (conj (differ_refl F _ i) I)) as [k Hk]. exists k; exact Hk.
Qed.

End WP.

(* ------------------------------------------------------------------ *)
(* Frames used as models and countermodels.                            *)
(* ------------------------------------------------------------------ *)
Section Models.
Context {name rel : Type}.

Lemma std_AX : forall M : fom name rel, AX (std_frame M).
Proof.
  intros M. split; [|split; [|split]].
  - intros i v y [n ->]. exists (upd i n y). split.
    + intros w Hw. destruct w as [m|c]; simpl; [|reflexivity].
      symmetry; apply upd_other. intros ->. apply (Hw (U n)); [left|]; reflexivity.
    + simpl. apply upd_same.
  - intros n; exists n; reflexivity.
  - intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
  - intros c i; reflexivity.
Qed.

Lemma std_differ : forall (M : fom name rel) us (i j : nat -> dom M),
  differ (std_frame M) (map (ureg (std_frame M)) us) i j <->
  forall n, ~ In n us -> i n = j n.
Proof.
  intros M us i j; split.
  - intros H n Hn.
    exact (asg_differ (std_frame M) (proj1 (proj2 (proj2 (std_AX M)))) us i j H n Hn).
  - intros H v Hv. destruct v as [n|c]; simpl; [|reflexivity].
    apply H. intros Hin. apply (Hv (U n)); [|reflexivity].
    exact (in_map (ureg (std_frame M)) us n Hin).
Qed.

(* Two entities, every relation true. *)
Definition two_fom : fom name rel :=
  {| dom := bool; cst := fun _ => true; itp := fun _ _ => True |}.

(* One state only: AX1 fails if the registers of the u_n count as
   variable, AX2 fails if they do not. *)
Definition frozen (var : Prop) : frame name rel :=
  {| fpart := two_fom; St := unit; Rg := dref name;
     V := fun _ _ => true;
     VAR := fun d => var /\ exists n, d = U n;
     reg := fun d => d |}.

(* All u_n name one register: AX3 fails. *)
Definition collapsed : frame name rel :=
  {| fpart := two_fom; St := bool; Rg := option name;
     V := fun r s => match r with None => s | Some _ => true end;
     VAR := fun r => r = None;
     reg := fun d => match d with U _ => None | Nm c => Some c end |}.

(* The register of a name does not hold the name's bearer: AX4 fails. *)
Definition tf_fom : fom name rel :=
  {| dom := bool; cst := fun _ => true; itp := fun _ l => l = [true] |}.
Definition liar : frame name rel :=
  {| fpart := tf_fom; St := nat -> bool; Rg := dref name;
     V := fun d i => match d with U n => i n | Nm _ => false end;
     VAR := fun d => exists n, d = U n;
     reg := fun d => d |}.

Lemma collapsed_AX1 : AX1 collapsed.
Proof.
  intros i v y Hv. simpl in Hv; subst v. exists y; split; [|reflexivity].
  intros w Hw. destruct w as [c|]; [reflexivity|].
  exfalso; apply (Hw None); [left|]; reflexivity.
Qed.

Lemma liar_AX1 : AX1 liar.
Proof.
  intros i v y [n ->]. exists (upd i n y). split.
  - intros w Hw. destruct w as [m|c]; simpl; [|reflexivity].
    symmetry; apply upd_other. intros ->. apply (Hw (U n)); [left|]; reflexivity.
  - simpl. apply upd_same.
Qed.

(* One entity, one state: a stable frame with AX1-AX4. *)
Definition one_fom : fom name rel :=
  {| dom := unit; cst := fun _ => tt; itp := fun _ _ => True |}.
Definition one_frame : frame name rel :=
  {| fpart := one_fom; St := unit; Rg := dref name;
     V := fun _ _ => tt; VAR := fun _ => True; reg := fun d => d |}.

Lemma one_AX : AX one_frame.
Proof.
  split; [|split; [|split]].
  - intros i v y _. exists tt. split; [intros w _; reflexivity | destruct y; reflexivity].
  - intros n; exact I.
  - intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
  - intros c i; reflexivity.
Qed.

Lemma one_dec :
  (forall (c : cond name rel) i, csem one_frame c i \/ ~ csem one_frame c i) /\
  (forall (K : box name rel) i j, bsem one_frame K i j \/ ~ bsem one_frame K i j).
Proof.
  apply cond_box_ind.
  - intros r ds i; left; exact I.
  - intros d1 d2 i; left; reflexivity.
  - intros K IH i. destruct (IH i tt) as [H|H].
    + right; intros Hn; apply Hn; exists tt; exact H.
    + left; intros [[] Hj]; contradiction.
  - intros K1 K2 IH1 IH2 i. destruct (IH1 i tt) as [H1|H1].
    + left; exists tt; left; exact H1.
    + destruct (IH2 i tt) as [H2|H2].
      * left; exists tt; right; exact H2.
      * right; intros [[] [H|H]]; contradiction.
  - intros K1 K2 IH1 IH2 i. destruct (IH1 i tt) as [H1|H1].
    + destruct (IH2 tt tt) as [H2|H2].
      * left; intros [] _; exists tt; exact H2.
      * right; intros H. destruct (H tt H1) as [[] Hk]; contradiction.
    + left; intros [] Hj; contradiction.
  - intros us cs IH i j.
    assert (D : allc (fun c => csem one_frame c j) cs \/
                ~ allc (fun c => csem one_frame c j) cs).
    { induction IH as [|c t Hc _ IHt]; simpl; [left; exact I|].
      destruct (Hc j) as [H|H]; [|right; tauto].
      destruct IHt as [Ht|Ht]; [left; tauto | right; tauto]. }
    destruct D as [D|D]; [left | right].
    + split; [intros v _; reflexivity | exact D].
    + intros [_ H]; contradiction.
  - intros K1 K2 IH1 IH2 i j. destruct (IH1 i tt) as [H1|H1].
    + destruct (IH2 tt j) as [H2|H2].
      * left; exists tt; auto.
      * right; intros [[] [_ H]]; contradiction.
    + right; intros [[] [H _]]; contradiction.
Qed.

Lemma one_stable : stable one_frame.
Proof.
  intros K i Hnn. destruct (proj2 one_dec K i tt) as [H|H]; [exists tt; exact H|].
  exfalso; apply Hnn; intros [[] Hj]; contradiction.
Qed.

End Models.

(* ---------------- Statement 1 ---------------- *)
Theorem ax_model : ax_model_statement.
Proof.
  intros name rel K2.
  assert (Hw : forall a : nat -> bool, a 1 <> a 2 ->
            fsem (@two_fom name rel) a (wp K2 FTop)).
  { intros a Hne. simpl. exists (a 1), (a 2).
    unfold upd; simpl. split; [intros [E _]; exact (Hne E) | exact I]. }
  pose (a0 := fun n : nat => Nat.eqb n 1).
  assert (Ha0 : a0 1 <> a0 2) by (simpl; discriminate).
  split; [exact std_AX|].
  split.
  { intros k H; simpl in H. decompose [and or] H; try contradiction; congruence. }
  split.
  { exists (frozen True), a0, tt. split; [|split; [|split; [|split]]].
    - intros n; split; [exact I | exists n; reflexivity].
    - intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
    - intros c i; reflexivity.
    - exact (Hw a0 Ha0).
    - intros [j [_ [Hn _]]]. apply Hn. exists j.
      split; [apply differ_refl | split; [reflexivity | exact I]]. }
  split.
  { exists (frozen False), a0, tt. split; [|split; [|split; [|split]]].
    - intros i v y [[] _].
    - intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
    - intros c i; reflexivity.
    - exact (Hw a0 Ha0).
    - intros [j [_ [Hn _]]]. apply Hn. exists j.
      split; [apply differ_refl | split; [reflexivity | exact I]]. }
  split.
  { exists collapsed, a0, true. split; [|split; [|split; [|split]]].
    - exact collapsed_AX1.
    - intros n; reflexivity.
    - intros c i; reflexivity.
    - exact (Hw a0 Ha0).
    - intros [j [_ [Hn _]]]. apply Hn. exists j.
      split; [apply differ_refl | split; [reflexivity | exact I]]. }
  intros c r K4. split.
  { intros k H; simpl in H. decompose [and or] H; try contradiction; congruence. }
  exists liar, a0, a0. split; [|split; [|split; [|split]]].
  - exact liar_AX1.
  - intros n; exists n; reflexivity.
  - intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
  - simpl. split; [reflexivity | exact I].
  - intros [j [_ [Hc _]]]. simpl in Hc. discriminate Hc.
Qed.

(* ---------------- Statement 2 ---------------- *)
Theorem unselective_binding : unselective_binding_statement.
Proof.
  intros name rel. split; [|split; [|split; [|split; [|split]]]].
  - intros F A1 A2 A3 us Hnd i phi. split.
    + intros [j [_ Hp]]. exists (vals F us j); split; [apply length_map | exact Hp].
    + intros [ys [Hl Hp]].
      destruct (differ_updl_in F A1 A2 A3 us i ys Hl) as [j [Hd Hn]].
      exists j; split; [exact Hd|].
      replace (vals F us j) with ys; [exact Hp|].
      rewrite <- (updl_get _ us ys (asg F i) Hnd Hl).
      apply map_ext; intros n; symmetry; apply Hn.
  - intros F A1 A2 n i phi. split.
    + intros [j [_ Hp]]; exists (V F (ureg F n) j); exact Hp.
    + intros [y Hp]. destruct (A1 i (ureg F n) y (A2 n)) as [j [Hd Hv]].
      exists j; split; [exact Hd | rewrite Hv; exact Hp].
  - exists collapsed, true, (fun ys => ys = [true; false]).
    split; [exact collapsed_AX1|]. split; [intros n; reflexivity|].
    split; [intros c i; reflexivity|].
    split; [exists [true; false]; auto|].
    intros [j [_ E]]. simpl in E. destruct j; discriminate E.
  - intros c. exists (std_frame two_fom), (fun _ => true), (fun y => y = false).
    split; [apply std_AX|]. split; [exists false; reflexivity|].
    intros [j [_ E]]. simpl in E. discriminate E.
  - exists (std_frame two_fom), (fun _ => true), (fun ys => ys = [true; false]).
    split; [apply std_AX|]. split; [exists [true; false]; auto|].
    intros [j [_ E]]. simpl in E. destruct (j 1); discriminate E.
  - exists (std_frame two_fom), (fun _ => true),
      (fun (j : nat -> bool) (y : bool) => y <> j 1).
    split; [apply std_AX|]. split.
    + intros j; exists (negb (j 1)); destruct (j 1); discriminate.
    + intros [j [_ H]]. apply H; reflexivity.
Qed.

(* ---------------- Statement 4 ---------------- *)
Theorem wp_calculus : wp_calculus_statement.
Proof.
  intros name rel. split; [|split; [|split; [|split; [|split]]]].
  - intros F HAX; split.
    + intros Hs; split.
      * intros c i; apply (proj1 (wp_ok F HAX)); right; exact Hs.
      * intros K chi i; apply (proj2 (wp_ok F HAX)); right; exact Hs.
    + intros [Ha Hb]; apply stable_of_wp; assumption.
  - intros F HAX; split.
    + intros c i Hc; apply (proj1 (wp_ok F HAX)); left; exact Hc.
    + intros K chi i HK; apply (proj2 (wp_ok F HAX)); left; exact HK.
  - intros F HAX Hs K Hcl a i; apply prop2; assumption.
  - exists (std_frame two_fom), (fun _ => true), (fun n => Nat.eqb n 1).
    split; [apply std_AX|]. split; [simpl; tauto|].
    split; [simpl; split; [reflexivity | exact I]|].
    intros [j [Hd [Hc _]]]. simpl in Hc.
    pose proof (proj1 (std_differ two_fom [] _ j) Hd) as E.
    rewrite <- (E 1), <- (E 2) in Hc by (intros []). discriminate Hc.
  - split; [exists one_frame; split; [apply one_AX | apply one_stable]|].
    intros dne F K i H; apply dne; exact H.
  - intros dne Ks K. split.
    + intros Hent M a Hprem.
      assert (Hs : stable (std_frame M)) by (intros K0 i0 H0; apply dne; exact H0).
      apply (proj2 (wp_true (std_frame M) (std_AX M) K (or_intror Hs) a)).
      apply (Hent (std_frame M) (std_AX M) a).
      intros K' HK'.
      apply (proj1 (wp_true (std_frame M) (std_AX M) K' (or_intror Hs) a)).
      apply Hprem. apply in_map_iff. exists K'; auto.
    + intros Hent F HAX i Hprem.
      assert (Hs : stable F) by (intros K0 i0 H0; apply dne; exact H0).
      apply (proj1 (wp_true F HAX K (or_intror Hs) i)).
      apply (Hent F (asg F i)).
      intros g Hg. apply in_map_iff in Hg as [K' [<- HK']].
      apply (proj2 (wp_true F HAX K' (or_intror Hs) i)). apply Hprem; exact HK'.
Qed.

(* ------------------------------------------------------------------ *)
(* Accessibility and free variables (Proposition 1).                   *)
(* ------------------------------------------------------------------ *)
Arguments acc_rel {name rel}.
Arguments acc_is {name rel}.
Arguments acc_not {name rel}.
Arguments acc_or1 {name rel}.
Arguments acc_or2 {name rel}.
Arguments acc_imp1 {name rel}.
Arguments acc_imp2 {name rel}.
Arguments acc_box {name rel}.
Arguments acc_seq1 {name rel}.
Arguments acc_seq2 {name rel}.

Section Acc.
Context {name rel : Type}.

Lemma dag_var : forall (d : dref name) k, dag d = TVar k <-> d = U k.
Proof. intros [n|c] k; simpl; split; intros E; try discriminate; congruence. Qed.

Lemma in_dag : forall (ds : list (dref name)) k, In (TVar k) (map dag ds) <-> In (U k) ds.
Proof.
  intros ds k; rewrite in_map_iff; split.
  - intros [d [E Hd]]; apply dag_var in E; subst; exact Hd.
  - intros H; exists (U k); auto.
Qed.

Lemma freeC_rel : forall n r ds, freeC n (CRel r ds : cond name rel) <-> In (U n) ds.
Proof.
  intros n r ds; split.
  - intros [A [H _]]; inversion H; subst; assumption.
  - intros H; exists []; split; [constructor; exact H | intros []].
Qed.

Lemma freeC_is : forall n d1 d2,
  freeC n (CIs d1 d2 : cond name rel) <-> d1 = U n \/ d2 = U n.
Proof.
  intros n d1 d2; split.
  - intros [A [H _]]; inversion H; subst; assumption.
  - intros H; exists []; split; [constructor; exact H | intros []].
Qed.

Lemma freeC_not : forall n (K : box name rel), freeC n (CNot K) <-> freeB n K.
Proof.
  intros n K; split.
  - intros [A [H Hn]]; inversion H; subst; exists A; auto.
  - intros [A [H Hn]]; exists A; split; [constructor; exact H | exact Hn].
Qed.

Lemma freeC_disj : forall n (K1 K2 : box name rel),
  freeC n (CDisj K1 K2) <-> freeB n K1 \/ freeB n K2.
Proof.
  intros n K1 K2; split.
  - intros [A [H Hn]]; inversion H; subst; [left | right]; exists A; auto.
  - intros [[A [H Hn]] | [A [H Hn]]]; exists A; split; auto;
      [apply acc_or1 | apply acc_or2]; exact H.
Qed.

Lemma freeC_impl : forall n (K1 K2 : box name rel),
  freeC n (CImpl K1 K2) <-> freeB n K1 \/ (freeB n K2 /\ ~ In n (adr K1)).
Proof.
  intros n K1 K2; split.
  - intros [A [H Hn]]; inversion H; subst.
    + left; exists A; auto.
    + right; split; [exists A0; split; [assumption|] |];
        intro Hin; apply Hn; apply in_or_app; auto.
  - intros [[A [H Hn]] | [[A [H Hn]] Ha]].
    + exists A; split; [apply acc_imp1; exact H | exact Hn].
    + exists (A ++ adr K1); split; [apply acc_imp2; exact H|].
      intro Hin; apply in_app_or in Hin; tauto.
Qed.

Lemma freeB_box : forall n us (cs : list (cond name rel)),
  freeB n (BBox us cs) <-> (exists c, In c cs /\ freeC n c) /\ ~ In n us.
Proof.
  intros n us cs; split.
  - intros [A [H Hn]]; inversion H; subst. split.
    + exists c; split; [assumption|]. exists A0; split; [assumption|].
      intro Hin; apply Hn; apply in_or_app; auto.
    + intro Hin; apply Hn; apply in_or_app; auto.
  - intros [[c [Hin [A [H Hn]]]] Hu]. exists (A ++ us); split.
    + exact (acc_box n us cs c A Hin H).
    + intro Hi; apply in_app_or in Hi; tauto.
Qed.

Lemma freeB_seq : forall n (K1 K2 : box name rel),
  freeB n (BSeq K1 K2) <-> freeB n K1 \/ (freeB n K2 /\ ~ In n (adr K1)).
Proof.
  intros n K1 K2; split.
  - intros [A [H Hn]]; inversion H; subst.
    + left; exists A; auto.
    + right; split; [exists A0; split; [assumption|] |];
        intro Hin; apply Hn; apply in_or_app; auto.
  - intros [[A [H Hn]] | [[A [H Hn]] Ha]].
    + exists A; split; [apply acc_seq1; exact H | exact Hn].
    + exists (A ++ adr K1); split; [apply acc_seq2; exact H|].
      intro Hin; apply in_app_or in Hin; tauto.
Qed.

Lemma fv_fold : forall (cs : list (cond name rel)) (chi : fol name rel) k,
  fv (fold_right (fun c acc => FAnd (tr c) acc) chi cs) k <->
  (exists c, In c cs /\ fv (tr c) k) \/ fv chi k.
Proof.
  induction cs as [|c t IH]; intros chi k; simpl.
  - split; [auto | intros [[c [[] _]] | H]; exact H].
  - rewrite IH. split.
    + intros [H | [[c' [Hin H]] | H]]; [left; exists c; auto | left; exists c'; auto | auto].
    + intros [[c' [[<- | Hin] H]] | H]; [auto | right; left; exists c'; auto | auto].
Qed.

Lemma free_fv :
  (forall (c : cond name rel) k, freeC k c <-> fv (tr c) k) /\
  (forall (K : box name rel) chi k,
     fv (wp K chi) k <-> freeB k K \/ (fv chi k /\ ~ In k (adr K))).
Proof.
  apply cond_box_ind.
  - intros r ds k. rewrite freeC_rel. simpl. rewrite in_dag. tauto.
  - intros d1 d2 k. rewrite freeC_is. simpl. rewrite !dag_var. tauto.
  - intros K IH k. rewrite freeC_not. simpl. rewrite (IH FTop k). simpl. tauto.
  - intros K1 K2 IH1 IH2 k. rewrite freeC_disj. simpl.
    rewrite (IH1 FTop k), (IH2 FTop k). simpl. tauto.
  - intros K1 K2 IH1 IH2 k. rewrite freeC_impl. simpl.
    rewrite (IH1 _ k). simpl. rewrite (IH2 FTop k). simpl. tauto.
  - intros us cs IH chi k. simpl. rewrite fv_exs, fv_fold, freeB_box.
    assert (E : (exists c, In c cs /\ fv (tr c) k) <-> (exists c, In c cs /\ freeC k c)).
    { split; intros [c [Hin H]]; exists c; split; try assumption;
        apply (proj1 (Forall_forall _ _) IH c Hin k); exact H. }
    rewrite E. tauto.
  - intros K1 K2 IH1 IH2 chi k. simpl. rewrite (IH1 _ k), (IH2 chi k), freeB_seq.
    rewrite in_app_iff. tauto.
Qed.

Lemma prop1 : forall K : box name rel, proper K <-> closed (wp K FTop).
Proof.
  intros K; split; intros H k Hk; apply (H k).
  - apply (proj2 free_fv) in Hk; simpl in Hk; tauto.
  - apply (proj2 free_fv); left; exact Hk.
Qed.

End Acc.

(* ---------------- Statement 5 ---------------- *)
Theorem proper_boxes : proper_boxes_statement.
Proof.
  split; [|split].
  - intros name rel. split; [|split; [|split; [|split]]].
    + exact (proj1 free_fv).
    + exact (proj2 free_fv).
    + exact prop1.
    + intros F HAX Hs K Hp i i'.
      pose proof (proj1 (prop1 K) Hp) as Hcl.
      rewrite <- (prop2 F HAX Hs K Hcl (asg F i) i).
      rewrite <- (prop2 F HAX Hs K Hcl (asg F i) i'). tauto.
    + exists (std_frame two_fom), (fun _ => true), (fun n => Nat.eqb n 1).
      split; [apply std_AX|]. split; [simpl; tauto|]. split.
      * exists (fun _ => true). split; [apply differ_refl | split; [reflexivity | exact I]].
      * intros [j [Hd [Hc _]]]. simpl in Hc.
        pose proof (proj1 (std_differ two_fom [] _ j) Hd) as E.
        rewrite <- (E 1), <- (E 2) in Hc by (intros []). discriminate Hc.
  - split; [|split].
    + intros F i j. unfold K45, K47. simpl. split.
      * intros [Hd [Hn _]]. split; [exact Hd|]. split; [exact Hn|]. split; [|exact I].
        intros k [_ [Ht _]]. exists k. split; [apply differ_refl | split; [exact Ht | exact I]].
      * intros [Hd [Hn _]]. tauto.
    + intros n Hf. unfold K45, c1, u in Hf.
      apply freeB_box in Hf as [[c [Hin Hc]] _]. destruct Hin as [<-|[]].
      apply freeC_not in Hc. apply freeB_box in Hc as [[c [Hin Hc]] Hn].
      destruct Hin as [<-|[<-|[]]]; apply freeC_rel in Hc; destruct Hc as [E|[]];
        injection E as <-; apply Hn; left; reflexivity.
    + intros H. apply (H 1). unfold K47, c1, u.
      apply freeB_box. split; [|intros []].
      eexists; split; [right; left; reflexivity|].
      apply freeC_impl. left. apply freeB_box. split; [|intros []].
      eexists; split; [left; reflexivity|]. apply freeC_rel. left; reflexivity.
  - split; [|split].
    + unfold K64, c1, c2, u. apply freeB_box. split.
      * eexists; split; [right; right; left; reflexivity|].
        apply freeC_rel. right; left; reflexivity.
      * intros [E|[]]; discriminate E.
    + reflexivity.
    + unfold F65, f1, f2, x. simpl. split; [discriminate|].
      right; right; left; right; left; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Merging.                                                            *)
(* ------------------------------------------------------------------ *)
Lemma updl_in : forall A us (a b : nat -> A) n, In n us -> updl a us (map b us) n = b n.
Proof.
  induction us as [|m t IH]; intros a b n Hin; [destruct Hin|]. simpl.
  destruct (in_dec Nat.eq_dec n t) as [Ht|Ht]; [apply IH; exact Ht|].
  rewrite updl_notin by exact Ht.
  destruct Hin as [->|Hin]; [apply upd_same | contradiction].
Qed.

Section Merge.
Context {name rel : Type} (F : frame name rel).

Definition ptw (i j : St F) : Prop := forall v, V F v i = V F v j.

Lemma bsem_ptw : forall (K : box name rel) i i' j, ptw i i' -> bsem F K i j -> bsem F K i' j.
Proof.
  induction K as [us cs | K1 IH1 K2 IH2]; intros i i' j E; simpl.
  - intros [Hd Hc]; split; [exact (differ_ptw F _ i i' j E Hd) | exact Hc].
  - intros [k [H1 H2]]; exists k; split; [exact (IH1 i i' k E H1) | exact H2].
Qed.

Lemma csem_ptw : forall (c : cond name rel) i i', ptw i i' -> (csem F c i <-> csem F c i').
Proof.
  intros c i i' E. assert (E' : ptw i' i) by (intros v; symmetry; apply E).
  destruct c as [r ds | d1 d2 | K | K1 K2 | K1 K2]; simpl.
  - replace (map (fun d => val F d i') ds) with (map (fun d => val F d i) ds); [tauto|].
    apply map_ext; intros d; apply E.
  - unfold val; rewrite !(E _); tauto.
  - split; intros Hn [j Hj]; apply Hn; exists j; eapply bsem_ptw; eauto.
  - split; intros [j [Hj|Hj]]; exists j; [left|right|left|right]; eapply bsem_ptw; eauto.
  - split; intros H j Hj; apply H; eapply bsem_ptw; eauto.
Qed.

Lemma val_nil : forall i j, differ F [] i j -> forall d : dref name, val F d i = val F d j.
Proof. intros i j H d; unfold val; apply (differ_nil F i j H). Qed.

Lemma req_refl : forall K : box name rel, req F K K.
Proof. intros K i j; tauto. Qed.

Lemma req_sym : forall K K' : box name rel, req F K K' -> req F K' K.
Proof. intros K K' H i j; symmetry; apply H. Qed.

Lemma req_trans : forall K K' K'' : box name rel, req F K K' -> req F K' K'' -> req F K K''.
Proof. intros K K' K'' H1 H2 i j; rewrite (H1 i j); apply H2. Qed.

Lemma seq_congr : forall K1 K1' K2 K2' : box name rel,
  req F K1 K1' -> req F K2 K2' -> req F (BSeq K1 K2) (BSeq K1' K2').
Proof.
  intros K1 K1' K2 K2' H1 H2 i j; simpl; split; intros [k [Ha Hb]]; exists k;
    split; first [apply H1 | apply H2]; assumption.
Qed.

Lemma if_congr : forall K1 K1' K2 K2' : box name rel,
  req F K1 K1' -> req F K2 K2' ->
  req F (BBox [] [CImpl K1 K2]) (BBox [] [CImpl K1' K2']).
Proof.
  intros K1 K1' K2 K2' H1 H2 i j; simpl; split; intros [Hd [H _]];
    (split; [exact Hd | split; [|exact I]]); intros m Hm.
  - destruct (H m (proj2 (H1 _ _) Hm)) as [p Hp]; exists p; apply H2; exact Hp.
  - destruct (H m (proj1 (H1 _ _) Hm)) as [p Hp]; exists p; apply H2; exact Hp.
Qed.

(* Statement 3'(b). *)
Lemma merge_nil : forall us (cs cs' : list (cond name rel)),
  req F (BSeq (BBox us cs) (BBox [] cs')) (BBox us (cs ++ cs')).
Proof.
  intros us cs cs' i j; simpl; split.
  - intros [k [[Hd Hc] [Hd' Hc']]]. pose proof (differ_nil F k j Hd') as E. split.
    + intros v Hv; rewrite (Hd v Hv); apply E.
    + apply allc_app; split; [|exact Hc']. apply allc_In; intros c Hin.
      apply (csem_ptw c k j E). exact (proj1 (allc_In _ _ _) Hc c Hin).
  - intros [Hd Hc]. apply allc_app in Hc as [Hc Hc'].
    exists j; split; [split; assumption | split; [apply differ_refl | exact Hc']].
Qed.

Hypothesis HAX : AX F.

Definition agree (us' : list nat) (k j : St F) : Prop :=
  forall d : dref name, (forall n, In n us' -> d <> U n) -> val F d k = val F d j.

Lemma agree_sym : forall us' k j, agree us' k j -> agree us' j k.
Proof. intros us' k j H d Hd; symmetry; apply H; exact Hd. Qed.

Lemma differ_agree : forall us' k j, differ F (map (ureg F) us') k j -> agree us' k j.
Proof.
  destruct HAX as [_ [_ [A3 A4]]]. intros us' k j H d Hd. destruct d as [n|c].
  - apply (asg_differ F A3 us' k j H n). intros Hin. exact (Hd n Hin eq_refl).
  - unfold val. rewrite !A4. reflexivity.
Qed.

Lemma coincide : forall us',
  (forall c : cond name rel, (forall n, In n us' -> ~ occC n c) ->
     forall k j, agree us' k j -> (csem F c k <-> csem F c j)) /\
  (forall K : box name rel, (forall n, In n us' -> ~ occB n K) ->
     forall k j m, agree us' k j -> bsem F K k m ->
     exists m', bsem F K j m' /\ agree us' m m').
Proof.
  destruct HAX as [A1 [A2 [A3 A4]]].
  intros us'. apply cond_box_ind.
  - intros r ds H k j Ha. simpl.
    replace (map (fun d => val F d j) ds) with (map (fun d => val F d k) ds); [tauto|].
    apply map_ext_in. intros d Hd. apply Ha. intros n Hn ->. exact (H n Hn Hd).
  - intros d1 d2 H k j Ha. simpl.
    rewrite (Ha d1), (Ha d2); [tauto | |]; intros n Hn ->; apply (H n Hn); simpl; auto.
  - intros K IH H k j Ha. simpl. split; intros Hn [m Hm]; apply Hn.
    + destruct (IH H j k m (agree_sym _ _ _ Ha) Hm) as [m' [Hm' _]]; exists m'; exact Hm'.
    + destruct (IH H k j m Ha Hm) as [m' [Hm' _]]; exists m'; exact Hm'.
  - intros K1 K2 IH1 IH2 H k j Ha.
    assert (H1 : forall n, In n us' -> ~ occB n K1) by (intros n Hn Ho; apply (H n Hn); left; exact Ho).
    assert (H2 : forall n, In n us' -> ~ occB n K2) by (intros n Hn Ho; apply (H n Hn); right; exact Ho).
    simpl. split; intros [m [Hm|Hm]].
    + destruct (IH1 H1 k j m Ha Hm) as [m' [Hm' _]]; exists m'; left; exact Hm'.
    + destruct (IH2 H2 k j m Ha Hm) as [m' [Hm' _]]; exists m'; right; exact Hm'.
    + destruct (IH1 H1 j k m (agree_sym _ _ _ Ha) Hm) as [m' [Hm' _]]; exists m'; left; exact Hm'.
    + destruct (IH2 H2 j k m (agree_sym _ _ _ Ha) Hm) as [m' [Hm' _]]; exists m'; right; exact Hm'.
  - intros K1 K2 IH1 IH2 H k j Ha.
    assert (H1 : forall n, In n us' -> ~ occB n K1) by (intros n Hn Ho; apply (H n Hn); left; exact Ho).
    assert (H2 : forall n, In n us' -> ~ occB n K2) by (intros n Hn Ho; apply (H n Hn); right; exact Ho).
    simpl. split; intros Hall m Hm.
    + destruct (IH1 H1 j k m (agree_sym _ _ _ Ha) Hm) as [m' [Hm' Ha']].
      destruct (Hall m' Hm') as [p Hp].
      destruct (IH2 H2 m' m p (agree_sym _ _ _ Ha') Hp) as [p' [Hp' _]]. exists p'; exact Hp'.
    + destruct (IH1 H1 k j m Ha Hm) as [m' [Hm' Ha']].
      destruct (Hall m' Hm') as [p Hp].
      destruct (IH2 H2 m' m p (agree_sym _ _ _ Ha') Hp) as [p' [Hp' _]]. exists p'; exact Hp'.
  - intros vs cs IH H k j m Ha [Hd Hc].
    destruct (differ_updl_in F A1 A2 A3 vs j (map (asg F m) vs)) as [m' [Hd' Hn']];
      [apply length_map|].
    assert (Ham : agree us' m m').
    { intros d Hd0. destruct d as [n|c]; [|unfold val; rewrite !A4; reflexivity].
      change (asg F m n = asg F m' n). rewrite Hn'.
      destruct (in_dec Nat.eq_dec n vs) as [Hin|Hin].
      - rewrite updl_in by exact Hin. reflexivity.
      - rewrite updl_notin by exact Hin.
        rewrite <- (asg_differ F A3 vs k m Hd n Hin). exact (Ha (U n) Hd0). }
    exists m'; split; [split; [exact Hd'|] | exact Ham].
    apply allc_In; intros c Hin.
    apply (proj1 (Forall_forall _ _) IH c Hin) with (k := m) (j := m').
    + intros n Hn Ho. apply (H n Hn). right. apply anyc_In. exists c; auto.
    + exact Ham.
    + exact (proj1 (allc_In _ _ _) Hc c Hin).
  - intros K1 K2 IH1 IH2 H k j m Ha [p [Hp1 Hp2]].
    assert (H1 : forall n, In n us' -> ~ occB n K1) by (intros n Hn Ho; apply (H n Hn); left; exact Ho).
    assert (H2 : forall n, In n us' -> ~ occB n K2) by (intros n Hn Ho; apply (H n Hn); right; exact Ho).
    destruct (IH1 H1 k j p Ha Hp1) as [p' [Hp1' Ha']].
    destruct (IH2 H2 p p' m Ha' Hp2) as [m' [Hm' Ham]].
    exists m'; split; [exists p'; auto | exact Ham].
Qed.

Section Lemma3.
Variables (us us' : list nat) (cs cs' : list (cond name rel)).
Hypothesis Hprov : forall n c, In n us' -> In c cs -> ~ occC n c.

Lemma merge_fwd : forall i j,
  bsem F (BSeq (BBox us cs) (BBox us' cs')) i j -> bsem F (BBox (us ++ us') (cs ++ cs')) i j.
Proof.
  intros i j [k [[Hd Hc] [Hd' Hc']]]. simpl. split.
  - rewrite map_app. exact (differ_app F _ _ i k j Hd Hd').
  - apply allc_app; split; [|exact Hc']. apply allc_In; intros c Hin.
    apply (proj1 (coincide us') c (fun n Hn => Hprov n c Hn Hin) k j
             (differ_agree us' k j Hd')).
    exact (proj1 (allc_In _ _ _) Hc c Hin).
Qed.

Lemma regs_dec : regdec F -> forall vs (v : Rg F),
  In v (map (ureg F) vs) \/ (forall d, In d (map (ureg F) vs) -> d <> v).
Proof.
  intros Hr; induction vs as [|n t IH]; intros v; simpl; [right; intros d []|].
  destruct (Hr n v) as [E|E]; [left; left; exact E|].
  destruct (IH v) as [H|H]; [left; right; exact H|].
  right; intros d [<-|Hd]; [exact E | apply H; exact Hd].
Qed.

Lemma merge_bwd : regdec F -> forall i j,
  bsem F (BBox (us ++ us') (cs ++ cs')) i j -> bsem F (BSeq (BBox us cs) (BBox us' cs')) i j.
Proof.
  destruct HAX as [A1 [A2 [A3 A4]]].
  intros Hr i j [Hd Hc]. apply allc_app in Hc as [Hc Hc']. rewrite map_app in Hd.
  destruct (differ_updl_in F A1 A2 A3 us i (map (asg F j) us)) as [k [Hk Hn]];
    [apply length_map|].
  assert (Hkj : differ F (map (ureg F) us') k j).
  { intros v Hv. destruct (regs_dec Hr us v) as [Hin|Hout].
    - apply in_map_iff in Hin as [n [<- Hin]].
      change (asg F k n = asg F j n). rewrite Hn. apply updl_in; exact Hin.
    - rewrite <- (Hk v Hout). apply Hd.
      intros d Hin; apply in_app_or in Hin as [Hin|Hin]; [apply Hout | apply Hv]; exact Hin. }
  exists k; split; [split; [exact Hk|] | split; [exact Hkj | exact Hc']].
  apply allc_In; intros c Hin.
  apply (proj1 (coincide us') c (fun n Hn => Hprov n c Hn Hin) k j (differ_agree us' k j Hkj)).
  exact (proj1 (allc_In _ _ _) Hc c Hin).
Qed.

Lemma merge_req : regdec F ->
  req F (BSeq (BBox us cs) (BBox us' cs')) (BBox (us ++ us') (cs ++ cs')).
Proof. intros Hr i j; split; [apply merge_fwd | apply merge_bwd; exact Hr]. Qed.

Lemma merge_true : forall i,
  btrue F (BSeq (BBox us cs) (BBox us' cs')) i <-> btrue F (BBox (us ++ us') (cs ++ cs')) i.
Proof.
  destruct HAX as [A1 [A2 [A3 A4]]].
  intros i; split; [intros [j Hj]; exists j; apply merge_fwd; exact Hj|].
  intros [j [Hd Hc]]. apply allc_app in Hc as [Hc Hc'].
  destruct (differ_updl_in F A1 A2 A3 us i (map (asg F j) us)) as [k [Hk Hn]];
    [apply length_map|].
  assert (Hkj : agree us' k j).
  { intros d Hd0. destruct d as [n|c]; [|unfold val; rewrite !A4; reflexivity].
    change (asg F k n = asg F j n). rewrite Hn.
    destruct (in_dec Nat.eq_dec n us) as [Hin|Hin]; [apply updl_in; exact Hin|].
    rewrite updl_notin by exact Hin.
    apply (asg_differ F A3 (us ++ us') i j Hd n).
    intros Hi; apply in_app_or in Hi as [Hi|Hi]; [contradiction | exact (Hd0 n Hi eq_refl)]. }
  destruct (differ_updl_in F A1 A2 A3 us' k (map (asg F j) us')) as [j' [Hj' Hn']];
    [apply length_map|].
  assert (Hjj : agree [] j j').
  { intros d _. destruct d as [n|c]; [|unfold val; rewrite !A4; reflexivity].
    change (asg F j n = asg F j' n). rewrite Hn'.
    destruct (in_dec Nat.eq_dec n us') as [Hin|Hin]; [symmetry; apply updl_in; exact Hin|].
    rewrite updl_notin by exact Hin. symmetry.
    apply (Hkj (U n)). intros n' Hn0 E; injection E as ->; contradiction. }
  exists j', k; split; split.
  - exact Hk.
  - apply allc_In; intros c Hin.
    apply (proj1 (coincide us') c (fun n Hn0 => Hprov n c Hn0 Hin) k j Hkj).
    exact (proj1 (allc_In _ _ _) Hc c Hin).
  - exact Hj'.
  - apply allc_In; intros c Hin.
    apply (proj1 (coincide []) c (fun n (Hn0 : In n []) => match Hn0 with end) j j' Hjj).
    exact (proj1 (allc_In _ _ _) Hc' c Hin).
Qed.

End Lemma3.
End Merge.

(* ------------------------------------------------------------------ *)
(* Models for the examples.                                            *)
(* ------------------------------------------------------------------ *)

(* Bill and Sue own different donkeys: everything is a donkey, and each
   thing owns itself only. *)
Definition M67 : fom xn xr :=
  {| dom := bool;
     cst := fun c => match c with Nsue => false | _ => true end;
     itp := fun r l => match r, l with
                       | Rowns, [a; b] => a = b
                       | Rowns, _ => False
                       | _, _ => True
                       end |}.

(* Three states, so that AX1 fails: u1 can be changed in s_b but not in
   s_a, and s_a, s_b differ in u3 only. *)
Inductive st3 : Type := s_a | s_b | s_c.
Definition three {name rel : Type} : frame name rel :=
  {| fpart := two_fom; St := st3; Rg := dref name;
     V := fun d s => match d with
                     | U 1 => match s with s_c => true | _ => false end
                     | U 3 => match s with s_a => false | _ => true end
                     | _ => true
                     end;
     VAR := fun d => exists n, d = U n;
     reg := fun d => d |}.

Lemma K67_true : forall F : frame xn xr, AX F -> forall i : St F,
  btrue F K67 i <->
  (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nbill; y]) /\
  (exists y, itp F Rdonkey [y] /\ itp F Rowns [cst F Nsue; y]).
Proof.
  intros F HAX i.
  rewrite <- (wp_true F HAX K67 (or_introl (conj (conj I (conj I I)) (conj I (conj I I)))) i).
  unfold K67, c1, c2, u. simpl. unfold upd; simpl. split.
  - intros [y [H1 [H2 [y' [H3 [H4 _]]]]]]. split; [exists y | exists y']; auto.
  - intros [[y [H1 H2]] [y' [H3 H4]]].
    exists y; split; [exact H1|]; split; [exact H2|]. exists y'; auto.
Qed.

(* ---------------- Statement 3' ---------------- *)
Lemma merging_dec : merging_dec_part.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - intros name rel F HAX us us' cs cs' Hprov. split; [|split].
    + apply merge_req; assumption.
    + apply merge_fwd; assumption.
    + apply merge_true; assumption.
  - intros name rel F us cs cs'. apply merge_nil.
  - split.
    + intros name rel M n v. destruct v as [m|c].
      * destruct (Nat.eq_dec n m) as [->|Hne]; [left; reflexivity|].
        right; intros E; unfold ureg in E; simpl in E; congruence.
      * right; intros E; unfold ureg in E; simpl in E; discriminate E.
    + intros em name rel F n v. apply em.
  - intros F HAX. split; [|apply K67_true; exact HAX].
    unfold K66c, K67, t_and_np, t_name, t_tv, t_a, t_cn, c1, c2, u.
    apply seq_congr.
    + eapply req_trans; [apply seq_congr; [exact (merge_nil F _ _ _) | apply req_refl]|].
      exact (merge_nil F _ _ _).
    + eapply req_trans; [apply seq_congr; [exact (merge_nil F _ _ _) | apply req_refl]|].
      exact (merge_nil F _ _ _).
  - exists (std_frame M67), (fun _ => true).
    split; [apply std_AX|]. split.
    + apply (K67_true (std_frame M67) (std_AX M67)). simpl.
      split; [exists true | exists false]; auto.
    + intros H.
      apply (wp_true (std_frame M67) (std_AX M67) K67m
               (or_introl (conj I (conj I (conj I (conj I I)))))) in H.
      unfold K67m, c1, c2, u in H. simpl in H. unfold upd in H; simpl in H.
      destruct H as [y [y' [_ [H1 [_ [H2 _]]]]]]. congruence.
  - intros name rel.
    exists three, [], [3], [CNot (BBox [1] [CIs (U 1) (U 2)])], [].
    split; [|split; [|split; [|split; [|split]]]].
    + intros n; exists n; reflexivity.
    + intros n m Hnm E. unfold ureg in E; simpl in E. congruence.
    + intros c i; reflexivity.
    + intros n v. destruct v as [m|c].
      * destruct (Nat.eq_dec n m) as [->|Hne]; [left; reflexivity|].
        right; intros E; unfold ureg in E; simpl in E; congruence.
      * right; intros E; unfold ureg in E; simpl in E; discriminate E.
    + intros n c [<-|[]] [<-|[]]. simpl. intros H.
      decompose [or] H; try discriminate; try contradiction; congruence.
    + intros H.
      assert (Hseq : bsem (@three name rel)
                (BSeq (BBox [] [CNot (BBox [1] [CIs (U 1) (U 2)])]) (BBox [3] [])) s_a s_b).
      { exists s_a. split.
        - split; [apply differ_refl|]. split; [|exact I].
          intros [k [Hd [Hc _]]]. destruct k; simpl in Hc; try discriminate Hc.
          assert (E : V (@three name rel) (U 3) s_a = V (@three name rel) (U 3) s_c).
          { apply Hd. intros d [<-|[]]. unfold ureg; simpl. discriminate. }
          simpl in E. discriminate E.
        - split; [|exact I]. intros v Hv. destruct v as [n|c]; [|reflexivity].
          destruct n as [|[|[|[|n]]]]; simpl; try reflexivity.
          exfalso; apply (Hv (U 3)); [left|]; reflexivity. }
      apply (H s_a s_b) in Hseq. destruct Hseq as [_ [Hn _]]. apply Hn.
      exists s_c. split; [|split; [reflexivity | exact I]].
      intros v Hv. destruct v as [n|c]; [|reflexivity].
      destruct n as [|[|[|[|n]]]]; simpl; try reflexivity.
      exfalso; apply (Hv (U 1)); [left|]; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Tools for the examples.                                             *)
(* ------------------------------------------------------------------ *)
Section Tools.
Context {name rel : Type} (F : frame name rel).
Hypothesis HAX : AX F.

Lemma upd1 : forall i n y, exists j, differ F [ureg F n] i j /\ val F (U n) j = y.
Proof. destruct HAX as [A1 [A2 _]]. intros i n y. exact (A1 i (ureg F n) y (A2 n)). Qed.

Lemma val_other : forall i j n m,
  differ F [ureg F n] i j -> m <> n -> val F (U m) i = val F (U m) j.
Proof.
  destruct HAX as [_ [_ [A3 _]]]. intros i j n m H Hne.
  apply (asg_differ F A3 [n] i j H m). intros [E|[]]; congruence.
Qed.

End Tools.

Section Examples.
Variable F : frame xn xr.
Hypothesis HAX : AX F.

(* "a1 man R a2 woman" composed along the tree, and the merged box. *)
Definition comp (r : xr) : xbox := t_a 1 (t_cn Rman) (t_tv r (t_a 2 (t_cn Rwoman))).
Definition mrg (r : xr) : xbox :=
  BBox [1; 2] [c1 Rman (u 1); c1 Rwoman (u 2); c2 r (u 1) (u 2)].

Lemma prov12 : forall (n : nat) (c : xcond),
  In n [2] -> In c ([] ++ [c1 Rman (u 1)]) -> ~ occC n c.
Proof. intros n c [<-|[]] [<-|[]]; simpl; intros [E|[]]; discriminate E. Qed.

Lemma comp_fwd : forall r i j, bsem F (comp r) i j -> bsem F (mrg r) i j.
Proof.
  intros r i j [k [H1 [k2 [H3 H4]]]].
  apply (proj1 (merge_nil F [1] [] [c1 Rman (u 1)] i k)) in H1.
  apply (proj1 (merge_nil F [2] [] [c1 Rwoman (u 2)] k k2)) in H3.
  assert (H5 : bsem F (BBox [2] ([] ++ [c1 Rwoman (u 2)] ++ [c2 r (u 1) (u 2)])) k j).
  { apply (proj1 (merge_nil F [2] ([] ++ [c1 Rwoman (u 2)]) [c2 r (u 1) (u 2)] k j)).
    exists k2; split; assumption. }
  apply (merge_fwd F HAX [1] [2] ([] ++ [c1 Rman (u 1)])
           ([] ++ [c1 Rwoman (u 2)] ++ [c2 r (u 1) (u 2)]) prov12).
  exists k; split; assumption.
Qed.

Lemma comp_req : regdec F -> forall r, req F (comp r) (mrg r).
Proof.
  intros Hr r. unfold comp, mrg, t_a, t_cn, t_tv.
  eapply req_trans.
  - apply seq_congr; [exact (merge_nil F _ _ _)|].
    eapply req_trans; [apply seq_congr; [exact (merge_nil F _ _ _) | apply req_refl]|].
    exact (merge_nil F _ _ _).
  - exact (merge_req F HAX [1] [2] _ _ prov12 Hr).
Qed.

Lemma mrg_P1 : forall r i j, bsem F (mrg r) i j ->
  itp F Rman [val F (U 1) j] /\ itp F Rwoman [val F (U 2) j] /\
  itp F r [val F (U 1) j; val F (U 2) j].
Proof. intros r i j [_ [Hm [Hw [Hb _]]]]; auto. Qed.

Lemma comp_P2 : forall r i y1 y2,
  itp F Rman [y1] -> itp F Rwoman [y2] -> itp F r [y1; y2] ->
  exists j, bsem F (comp r) i j /\ val F (U 1) j = y1 /\ val F (U 2) j = y2.
Proof.
  intros r i y1 y2 Hm Hw Hb.
  destruct (upd1 F HAX i 1 y1) as [k [Hd1 E1]].
  destruct (upd1 F HAX k 2 y2) as [j [Hd2 E2]].
  assert (E1' : val F (U 1) j = y1).
  { rewrite <- (val_other F HAX k j 2 1 Hd2); [exact E1 | discriminate]. }
  exists j. split; [|split; assumption]. exists k. split.
  - exists k. split; [split; [exact Hd1 | exact I]|].
    split; [apply differ_refl|]. split; [simpl; rewrite E1; exact Hm | exact I].
  - exists j. split.
    + exists j. split; [split; [exact Hd2 | exact I]|].
      split; [apply differ_refl|]. split; [simpl; rewrite E2; exact Hw | exact I].
    + split; [apply differ_refl|]. split; [simpl; rewrite E1', E2; exact Hb | exact I].
Qed.

Lemma mrg_P2 : forall r i y1 y2,
  itp F Rman [y1] -> itp F Rwoman [y2] -> itp F r [y1; y2] ->
  exists j, bsem F (mrg r) i j /\ val F (U 1) j = y1 /\ val F (U 2) j = y2.
Proof.
  intros r i y1 y2 Hm Hw Hb.
  destruct (comp_P2 r i y1 y2 Hm Hw Hb) as [j [Hj E]].
  exists j; split; [apply comp_fwd; exact Hj | exact E].
Qed.

Lemma donkey_truth : forall A : xbox,
  (forall i j, bsem F A i j ->
     itp F Rman [val F (U 1) j] /\ itp F Rwoman [val F (U 2) j] /\
     itp F Rbores [val F (U 1) j; val F (U 2) j]) ->
  (forall i y1 y2, itp F Rman [y1] -> itp F Rwoman [y2] -> itp F Rbores [y1; y2] ->
     exists j, bsem F A i j /\ val F (U 1) j = y1 /\ val F (U 2) j = y2) ->
  forall i,
    btrue F (BBox [] [CImpl A (BBox [] [c2 Rignores (u 2) (u 1)])]) i <->
    forall y1 y2, itp F Rman [y1] /\ itp F Rwoman [y2] /\ itp F Rbores [y1; y2] ->
                  itp F Rignores [y2; y1].
Proof.
  intros A P1 P2 i. split.
  - intros [j [_ [H _]]] y1 y2 [Hm [Hw Hb]].
    destruct (P2 j y1 y2 Hm Hw Hb) as [j' [HA [E1 E2]]].
    destruct (H j' HA) as [k [Hk [Hig _]]]. simpl in Hig. unfold u in Hig.
    rewrite <- (val_nil F j' k Hk (U 2)), <- (val_nil F j' k Hk (U 1)), E1, E2 in Hig.
    exact Hig.
  - intros H. exists i. split; [apply differ_refl|]. split; [|exact I].
    intros j HA. exists j. split; [apply differ_refl|]. split; [|exact I].
    simpl. apply H. exact (P1 i j HA).
Qed.

End Examples.

(* ---------------- Statement 6' ---------------- *)
Lemma examples_dec : examples_dec_part.
Proof.
  split; [|split].
  - intros F HAX.
    assert (T24 : forall (K : xbox), nimpB K ->
              forall i, btrue F K i <-> fsem F (asg F i) (wp K FTop)).
    { intros K Hn i; symmetry; apply (wp_true F HAX K (or_introl Hn) i). }
    split; [|split; [|split; [|split; [|split]]]].
    + intros i. rewrite (T24 K20) by (simpl; tauto).
      unfold K20, c1, c2, u. simpl. unfold upd; simpl.
      split; intros [y1 [y2 H]]; exists y1, y2; tauto.
    + unfold K10, K11, K20. exact (merge_nil F _ _ _).
    + split.
      * intros Hr.
        eapply req_trans;
          [apply seq_congr; [exact (comp_req F HAX Hr Radores) | apply req_refl]|].
        exact (merge_nil F _ _ _).
      * intros i. rewrite (T24 K28c) by (simpl; tauto).
        unfold K28c, t_a, t_cn, t_tv, t_pro, u. simpl. unfold upd; simpl. split.
        -- intros [y1 [Hm [y2 [Hw [Ha [Hb _]]]]]]. exists y1, y2; auto.
        -- intros [y1 [y2 [Hm [Hw [Ha Hb]]]]]. exists y1; split; [exact Hm|].
           exists y2; auto.
    + split.
      * intros Hr. apply if_congr; [exact (comp_req F HAX Hr Rbores) | apply req_refl].
      * exact (donkey_truth F (comp Rbores)
                 (fun i j H => mrg_P1 F Rbores i j (comp_fwd F HAX Rbores i j H))
                 (comp_P2 F HAX Rbores)).
    + exact (donkey_truth F (mrg Rbores) (mrg_P1 F Rbores) (mrg_P2 F HAX Rbores)).
    + unfold K43c, K43, t_if, t_a, t_cn, t_iv, t_pro, c1, u.
      apply if_congr; [|apply req_refl].
      eapply req_trans; [apply seq_congr; [exact (merge_nil F _ _ _) | apply req_refl]|].
      exact (merge_nil F _ _ _).
  - split; [reflexivity|]. intros E. cbv in E. congruence.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Bridge to PTQ.v.                                                    *)
(* ------------------------------------------------------------------ *)

(* Everybody loves exactly the other one. *)
Definition M_love : fom xn xr :=
  {| dom := bool; cst := fun _ => true;
     itp := fun r l => match r, l with
                       | Rloves, [a; b] => a <> b
                       | Rloves, _ => False
                       | _, _ => True
                       end |}.

(* Only "true" talks. *)
Definition M_talk : fom xn xr :=
  {| dom := bool; cst := fun _ => true;
     itp := fun r l => match r, l with
                       | Rtalk, [a] => a = true
                       | Rtalk, _ => False
                       | _, _ => True
                       end |}.

Section PTQBridge.
Context {name rel : Type} (F : frame name rel).
Hypothesis HAX : AX F.
Variables (man woman walk love : rel).

Lemma every_iv : forall n i,
  btrue F (t_every n (t_cn man) (t_iv walk)) i <->
  forall y, itp F man [y] -> itp F walk [y].
Proof.
  intros n i. split.
  - intros [j [_ [H _]]] y Hm.
    destruct (upd1 F HAX j n y) as [k [Hk Ek]].
    destruct (H k) as [p [Hp [Hw _]]].
    { exists k. split; [split; [exact Hk | exact I]|].
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F man [val F (U n) k]). rewrite Ek. exact Hm. }
    change (itp F walk [val F (U n) p]) in Hw.
    rewrite <- (val_nil F k p Hp (U n)), Ek in Hw. exact Hw.
  - intros H. exists i. split; [apply differ_refl|]. split; [|exact I].
    intros k [k1 [_ [_ [Hm _]]]]. exists k. split; [apply differ_refl|].
    split; [|exact I]. apply H. exact Hm.
Qed.

Lemma surface : forall n m i, n <> m ->
  (btrue F (t_every n (t_cn man) (t_tv love (t_a m (t_cn woman)))) i <->
   forall y, itp F man [y] -> exists z, itp F woman [z] /\ itp F love [y; z]).
Proof.
  intros n m i Hnm. split.
  - intros [j [_ [H _]]] y Hm.
    destruct (upd1 F HAX j n y) as [k [Hk Ek]].
    destruct (H k) as [p [q [[q1 [[Hq1 _] [Hq2 [Hw _]]]] [Hq3 [Hl _]]]]].
    { exists k. split; [split; [exact Hk | exact I]|].
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F man [val F (U n) k]). rewrite Ek. exact Hm. }
    change (itp F woman [val F (U m) q]) in Hw.
    change (itp F love [val F (U n) p; val F (U m) p]) in Hl.
    exists (val F (U m) q). split; [exact Hw|].
    rewrite <- (val_nil F q p Hq3 (U n)), <- (val_nil F q p Hq3 (U m)) in Hl.
    rewrite <- (val_nil F q1 q Hq2 (U n)) in Hl.
    rewrite <- (val_other F HAX k q1 m n Hq1 Hnm), Ek in Hl. exact Hl.
  - intros H. exists i. split; [apply differ_refl|]. split; [|exact I].
    intros k [k1 [_ [_ [Hm _]]]]. change (itp F man [val F (U n) k]) in Hm.
    destruct (H _ Hm) as [z [Hw Hl]].
    destruct (upd1 F HAX k m z) as [p [Hp Ep]].
    exists p, p. split.
    + exists p. split; [split; [exact Hp | exact I]|].
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F woman [val F (U m) p]). rewrite Ep. exact Hw.
    + split; [apply differ_refl|]. split; [|exact I].
      change (itp F love [val F (U n) p; val F (U m) p]).
      rewrite <- (val_other F HAX k p m n Hp Hnm), Ep. exact Hl.
Qed.

Lemma inverse : forall n m i, n <> m ->
  (btrue F (t_a m (t_cn woman)
              (fun v => t_every n (t_cn man) (t_tv love (t_trace v)))) i <->
   exists z, itp F woman [z] /\ forall y, itp F man [y] -> itp F love [y; z]).
Proof.
  intros n m i Hnm. assert (Hmn : m <> n) by congruence. split.
  - intros [j [q [[q1 [_ [_ [Hw _]]]] [Hd [H _]]]]].
    change (itp F woman [val F (U m) q]) in Hw.
    exists (val F (U m) q). split; [exact Hw|]. intros y Hm.
    destruct (upd1 F HAX j n y) as [k [Hk Ek]].
    destruct (H k) as [p [Hp [Hl _]]].
    { exists k. split; [split; [exact Hk | exact I]|].
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F man [val F (U n) k]). rewrite Ek. exact Hm. }
    change (itp F love [val F (U n) p; val F (U m) p]) in Hl.
    rewrite <- (val_nil F k p Hp (U n)), <- (val_nil F k p Hp (U m)), Ek in Hl.
    rewrite <- (val_other F HAX j k n m Hk Hmn) in Hl.
    rewrite <- (val_nil F q j Hd (U m)) in Hl. exact Hl.
  - intros [z [Hw H]].
    destruct (upd1 F HAX i m z) as [q [Hq Eq]].
    exists q, q. split.
    + exists q. split; [split; [exact Hq | exact I]|].
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F woman [val F (U m) q]). rewrite Eq. exact Hw.
    + split; [apply differ_refl|]. split; [|exact I].
      intros k [k1 [[Hd1 _] [Hd2 [Hm _]]]]. exists k.
      split; [apply differ_refl|]. split; [|exact I].
      change (itp F love [val F (U n) k; val F (U m) k]).
      rewrite <- (val_nil F k1 k Hd2 (U m)).
      rewrite <- (val_other F HAX q k1 n m Hd1 Hmn), Eq. apply H. exact Hm.
Qed.

End PTQBridge.

(* ---------------- Statement 7 ---------------- *)
Theorem ptq_bridge : ptq_bridge_statement.
Proof.
  split; [|split].
  - intros name rel F HAX man woman walk love john n m i E man' woman' walk' love'.
    assert (T : forall K : box name rel, nimpB K ->
              (btrue F K i <-> fsem F (asg F i) (wp K FTop))).
    { intros K Hn; symmetry; apply (wp_true F HAX K (or_introl Hn) i). }
    split; [|split; [|split; [|split; [|split]]]].
    + rewrite T by (simpl; tauto). unfold PTQ.john_walks, PTQ.star, walk'. simpl. tauto.
    + exact (every_iv F HAX man walk n i).
    + rewrite T by (simpl; tauto).
      unfold PTQ.a_man_walks, PTQ.d_a, man', walk'. simpl.
      split; intros [y H]; exists y; rewrite upd_same in *; tauto.
    + rewrite T by (simpl; tauto).
      unfold PTQ.d_no, man', walk'. simpl.
      split; [intros [H _] [y Hy]; apply H | intros H; split; [|exact I]; intros [y Hy]; apply H];
        exists y; rewrite upd_same in *; tauto.
    + intros Hnm. exact (surface F HAX man woman love n m i Hnm).
    + intros Hnm. exact (inverse F HAX man woman love n m i Hnm).
  - exists (std_frame M_love), (fun _ => true). split; [apply std_AX|]. split.
    + intros y _. exists (negb y). split; [exact I|]. destruct y; discriminate.
    + intros [j [_ [H _]]].
      destruct (H j) as [p [q [_ [_ [Hl _]]]]].
      { exists j. split; [split; [apply differ_refl | exact I]|].
        split; [apply differ_refl | split; exact I]. }
      simpl in Hl. apply Hl. reflexivity.
  - intros K K' he_talks. split.
    + intros F i. split.
      * intros [j Hj]. exists i. split; [apply differ_refl|]. split; [|exact I].
        exists j. left. exact Hj.
      * intros [j [Hd [[k Hk] _]]]. exists k.
        apply (bsem_ptw F K j i k); [|destruct Hk; assumption].
        intros v. symmetry. apply (differ_nil F i j Hd).
    + exists (std_frame M_talk), (fun _ => false). split; [apply std_AX|]. split.
      * apply (wp_true (std_frame M_talk) (std_AX M_talk) (BSeq K he_talks)
                 (or_introl (conj (conj (conj I (conj I I)) (conj I I)) (conj I I)))).
        subst K he_talks. simpl. exists true. unfold upd; simpl. tauto.
      * intros H.
        apply (wp_true (std_frame M_talk) (std_AX M_talk) (BSeq K' he_talks)
                 (or_introl (conj (conj (conj (conj (conj I (conj I I)) (conj I I))
                                              (conj (conj I (conj I I)) (conj I I))) I)
                                  (conj I I)))) in H.
        subst K K' he_talks. simpl in H. destruct H as [_ [H _]]. discriminate H.
Qed.

(* ---------------- Corrected statement (3' and 6') ---------------- *)
Theorem corrected : corrected_statement.
Proof. exact (conj merging_dec examples_dec). Qed.

(* Statement 6 as first written is not proved.  It follows from the
   corrected clauses under excluded middle (a hypothesis, not an axiom). *)
Lemma examples_under_em : (forall P : Prop, P \/ ~ P) -> examples_statement.
Proof.
  intros em. destruct examples_dec as [H1 H2]. split; [|exact H2].
  intros F HAX. destruct (H1 F HAX) as [Ha [Hb [[Hc _] [[Hf _] Hrest]]]].
  assert (Hr : regdec F) by (intros n v; apply em).
  split; [exact Ha|]. split; [exact Hb|]. split; [exact (Hc Hr)|].
  split; [exact (Hf Hr)|]. exact Hrest.
Qed.

(* Statement 3 as first written is not proved.  It follows from the
   corrected statement under excluded middle, which is a hypothesis here
   and not an axiom. *)
Lemma merging_under_em : (forall P : Prop, P \/ ~ P) -> merging_statement.
Proof.
  intros em. destruct merging_dec as [Ha [_ [[_ Hc] [Hd [He Hf]]]]].
  split; [|split; [|split]].
  - intros name rel F HAX us us' cs cs' Hp.
    exact (proj1 (Ha name rel F HAX us us' cs cs' Hp) (Hc em name rel F)).
  - exact Hd.
  - exact He.
  - intros name rel. destruct (Hf name rel) as [F [us [us' [cs [cs' H]]]]].
    exists F, us, us', cs, cs'. tauto.
Qed.

Print Assumptions ax_model.
Print Assumptions unselective_binding.
Print Assumptions corrected.
Print Assumptions wp_calculus.
Print Assumptions proper_boxes.
Print Assumptions ptq_bridge.
Print Assumptions merging_under_em.
Print Assumptions examples_under_em.
