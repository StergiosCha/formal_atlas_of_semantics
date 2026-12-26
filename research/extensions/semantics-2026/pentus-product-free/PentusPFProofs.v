(* PentusPFProofs.v -- proofs of the statements in PentusPFSpec.v.

   Plan of the file:
     Part 1  the Atlas relation [derivable]: rules, induction over cut-free
             derivations with atomic axioms, the product-free rules of the
             paper, renaming;
     Part 2  counters, lengths, the free group interpretation (Lemmas 3, 4,
             6 and the Remark);
     Part 3  Lemma 7 (interpolation by sequences);
     Part 4  Lemmas 9.1 and 9;
     Part 5  Lemma 8 and Lemma 10;
     Part 6  Lemma 5, Theorem 1, Lemma 2.1;
     Part 7  Lemma 2.2, Theorem 2, the computed rule list;
     Part 8  the eight statements. *)

From Coq Require Import List Arith ZArith Lia Bool Setoid Morphisms.
Import ListNotations.
Require Import Lambek.
Require Import Lambek_Count.
Require Import Lambek_Decision.
From Pentus Require Import PentusSpec PentusProofs.
From PentusPF Require Import PentusPFSpec.

(* ================================================================== *)
(* Part 1.  The Atlas relation [derivable].                            *)
(* ================================================================== *)

Section Deriv.
Context {Atom : Type}.
Notation formula := (formula Atom).

Lemma dv_eq : forall (G G' : list formula) C, derivable G C -> G = G' -> derivable G' C.
Proof. intros; subst; assumption. Qed.

Lemma dv_ax : forall A : formula, derivable [A] A.
Proof. intros A. exact (inhabits (d_ax A)). Qed.

Lemma dv_nonempty : forall (G : list formula) C, derivable G C -> G <> [].
Proof. intros G C [d]. exact (deriv_nonempty _ _ _ d). Qed.

Lemma dv_bsR : forall (G : list formula) A B,
  derivable (A :: G) B -> G <> [] -> derivable G (bs A B).
Proof. intros G A B [d] H. exact (inhabits (d_bsR d H)). Qed.

Lemma dv_slR : forall (G : list formula) A B,
  derivable (G ++ [A]) B -> G <> [] -> derivable G (sl B A).
Proof. intros G A B [d] H. exact (inhabits (d_slR d H)). Qed.

Lemma dv_bsL : forall (G1 G2 D : list formula) A B C,
  derivable D A -> derivable (G1 ++ B :: G2) C -> derivable (G1 ++ D ++ bs A B :: G2) C.
Proof. intros G1 G2 D A B C [d1] [d2]. exact (inhabits (d_bsL G1 G2 B d1 d2)). Qed.

Lemma dv_slL : forall (G1 G2 D : list formula) A B C,
  derivable D A -> derivable (G1 ++ B :: G2) C -> derivable (G1 ++ sl B A :: D ++ G2) C.
Proof. intros G1 G2 D A B C [d1] [d2]. exact (inhabits (d_slL G1 G2 B d1 d2)). Qed.

Lemma dv_cut : forall (G D1 D2 : list formula) A C,
  derivable G A -> derivable (D1 ++ A :: D2) C -> derivable (D1 ++ G ++ D2) C.
Proof. intros G D1 D2 A C [d1] [d2]. exact (inhabits (d_cut D1 D2 d1 d2)). Qed.

(* Induction over cut-free derivations (Atlas cut elimination,
   [derivable_iff_cf]) in which the axioms are on primitive types (the
   Atlas axiom on a compound type is expanded as in [ax_expand]). *)
Lemma derivable_ind_at : forall P : list formula -> formula -> Prop,
  (forall p, P [at_ p] (at_ p)) ->
  (forall G A B, derivable (A :: G) B -> P (A :: G) B -> G <> [] -> P G (bs A B)) ->
  (forall G A B, derivable (G ++ [A]) B -> P (G ++ [A]) B -> G <> [] -> P G (sl B A)) ->
  (forall G1 G2 D A B C, derivable D A -> P D A ->
      derivable (G1 ++ B :: G2) C -> P (G1 ++ B :: G2) C ->
      P (G1 ++ D ++ bs A B :: G2) C) ->
  (forall G1 G2 D A B C, derivable D A -> P D A ->
      derivable (G1 ++ B :: G2) C -> P (G1 ++ B :: G2) C ->
      P (G1 ++ sl B A :: D ++ G2) C) ->
  forall G A, derivable G A -> P G A.
Proof.
  intros P Hax HbsR HslR HbsL HslL.
  assert (Hid : forall A, P [A] A).
  { induction A as [p | A IHA B IHB | B IHB A IHA].
    - apply Hax.
    - apply HbsR; [| | discriminate].
      + exact (dv_bsL [] [] [A] A B B (dv_ax A) (dv_ax B)).
      + exact (HbsL [] [] [A] A B B (dv_ax A) IHA (dv_ax B) IHB).
    - apply HslR; [| | discriminate].
      + exact (dv_slL [] [] [A] A B B (dv_ax A) (dv_ax B)).
      + exact (HslL [] [] [A] A B B (dv_ax A) IHA (dv_ax B) IHB). }
  assert (K : forall b G A (d : Deriv b G A), b = false -> P G A).
  { intros b G A d. induction d; intros Hb.
    - apply Hid.
    - subst b. apply HbsR; [exact (inhabits (weaken_flag d)) | auto | assumption].
    - subst b. apply HslR; [exact (inhabits (weaken_flag d)) | auto | assumption].
    - subst b. apply HbsL; [exact (inhabits (weaken_flag d1)) | auto
                           | exact (inhabits (weaken_flag d2)) | auto].
    - subst b. apply HslL; [exact (inhabits (weaken_flag d1)) | auto
                           | exact (inhabits (weaken_flag d2)) | auto].
    - discriminate. }
  intros G A H. apply derivable_iff_cf in H. destruct H as [d].
  exact (K false G A d eq_refl).
Qed.

(* The product-free rules of p. 2 and the Atlas relation. *)
Lemma pf_id : forall A : formula, PF [A] A.
Proof.
  induction A as [p | A IHA B IHB | B IHB A IHA].
  - apply pf_ax.
  - apply pf_bsR; [| discriminate]. exact (pf_bsL [] [A] [] A B B IHA IHB).
  - apply pf_slR; [| discriminate]. exact (pf_slL [] [A] [] A B B IHA IHB).
Qed.

Lemma derivable_pf : forall (G : list formula) A, derivable G A <-> PF G A.
Proof.
  intros G A; split.
  - revert G A. apply derivable_ind_at.
    + apply pf_ax.
    + intros; apply pf_bsR; assumption.
    + intros; apply pf_slR; assumption.
    + intros; apply pf_bsL; assumption.
    + intros; apply pf_slL; assumption.
  - induction 1.
    + apply dv_ax.
    + apply dv_bsR; assumption.
    + apply dv_slR; assumption.
    + apply dv_bsL; assumption.
    + apply dv_slL; assumption.
    + eapply dv_cut; eassumption.
Qed.

Lemma len_pos : forall A : formula, 1 <= len A.
Proof. induction A; simpl; lia. Qed.

Lemma lenc_app : forall G D : list formula, lenc (G ++ D) = lenc G + lenc D.
Proof. induction G; intros; simpl; [reflexivity | rewrite IHG; lia]. Qed.

Lemma lenc_cons : forall (A : formula) G, lenc (A :: G) = len A + lenc G.
Proof. reflexivity. Qed.

Lemma lenc_nil : lenc (@nil formula) = 0.
Proof. reflexivity. Qed.

Lemma lenc_length : forall G : list formula, length G <= lenc G.
Proof.
  induction G as [|A G IH]; [apply le_n |].
  rewrite lenc_cons. pose proof (len_pos A). simpl. lia.
Qed.

Lemma lenc_pos : forall G : list formula, G <> [] -> 1 <= lenc G.
Proof.
  intros [|A G] H; [contradiction |]. rewrite lenc_cons. pose proof (len_pos A). lia.
Qed.

End Deriv.

Ltac ln :=
  repeat (rewrite lenc_app in * || rewrite lenc_cons in * || rewrite lenc_nil in *); lia.

(* ---------------- Renaming of primitive types ----------------------- *)

Lemma fmap_fmap : forall (X Y Z : Type) (f : X -> Y) (g : Y -> Z) (A : formula X),
  fmap g (fmap f A) = fmap (fun x => g (f x)) A.
Proof. induction A; simpl; congruence. Qed.

Lemma fmap_ext : forall (X Y : Type) (f g : X -> Y), (forall x, f x = g x) ->
  forall A : formula X, fmap f A = fmap g A.
Proof. intros X Y f g H; induction A; simpl; congruence. Qed.

Lemma len_fmap : forall (X Y : Type) (f : X -> Y) (A : formula X), len (fmap f A) = len A.
Proof. induction A; simpl; congruence. Qed.

Lemma lenc_fmap : forall (X Y : Type) (f : X -> Y) (G : list (formula X)),
  lenc (map (fmap f) G) = lenc G.
Proof.
  induction G as [|A G IH]; [reflexivity |].
  simpl map. rewrite !lenc_cons, IH, len_fmap. reflexivity.
Qed.

Lemma var_fmap : forall (X Y : Type) (f : X -> Y) (A : formula X),
  var (fmap f A) = map f (var A).
Proof. induction A; simpl; rewrite ?map_app; congruence. Qed.

Lemma map_nonnil : forall (X Y : Type) (f : X -> Y) (l : list X), l <> [] -> map f l <> [].
Proof. intros X Y f [|a l] H; [contradiction | discriminate]. Qed.

Lemma dv_fmap : forall (X Y : Type) (f : X -> Y) (G : list (formula X)) C,
  derivable G C -> derivable (map (fmap f) G) (fmap f C).
Proof.
  intros X Y f. apply derivable_ind_at.
  - intros p. apply dv_ax.
  - intros G A B _ IH HG. simpl. apply dv_bsR; [exact IH | apply map_nonnil; exact HG].
  - intros G A B _ IH HG. simpl. apply dv_slR; [| apply map_nonnil; exact HG].
    rewrite map_app in IH. exact IH.
  - intros G1 G2 D A B C _ IH1 _ IH2. rewrite !map_app. simpl.
    rewrite map_app in IH2. apply dv_bsL; assumption.
  - intros G1 G2 D A B C _ IH1 _ IH2. rewrite map_app. simpl. rewrite map_app.
    rewrite map_app in IH2. apply dv_slL; assumption.
Qed.

Lemma tp_fmap : forall (X Y : Type) (h : X -> Y) m (Q : Y -> Prop) (A : formula X),
  TpP m Q (fmap h A) <-> TpP m (fun x => Q (h x)) A.
Proof.
  intros X Y h m Q A. unfold TpP. rewrite len_fmap, var_fmap. split; intros [H1 H2].
  - split; [exact H1 |]. intros p Hp. apply H2. apply in_map. exact Hp.
  - split; [exact H1 |]. intros p Hp. apply in_map_iff in Hp.
    destruct Hp as (x & E & Hx). subst. apply H2. exact Hx.
Qed.

(* ================================================================== *)
(* Part 2.  Counters, lengths, the free group interpretation.          *)
(* ================================================================== *)

Section Count.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation formula := (formula Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).

Lemma sigc_app : forall p (G D : list formula), sigc p (G ++ D) = sigc p G + sigc p D.
Proof. induction G; intros; simpl; [reflexivity | rewrite IHG; lia]. Qed.

Lemma sigc_cons : forall p (A : formula) G, sigc p (A :: G) = sig p A + sigc p G.
Proof. reflexivity. Qed.

Lemma sigc_nil : forall p, sigc p [] = 0.
Proof. reflexivity. Qed.

End Count.

Ltac sg :=
  repeat (rewrite sigc_app in * || rewrite sigc_cons in * || rewrite sigc_nil in *);
  simpl PentusPFSpec.sig in *; lia.

Section Count2.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation formula := (formula Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).

(* Lemma 3, p. 5. *)
Lemma parity : forall (G : list formula) A p,
  derivable G A -> Nat.Even (sigc p G + sig p A).
Proof.
  intros G A p. revert G A. apply derivable_ind_at.
  - intros q. simpl. destruct (dec p q); [exists 1 | exists 0]; reflexivity.
  - intros G A B _ [k E] _. exists k. sg.
  - intros G A B _ [k E] _. exists k. sg.
  - intros G1 G2 D A B C _ [k1 E1] _ [k2 E2]. exists (k1 + k2). sg.
  - intros G1 G2 D A B C _ [k1 E1] _ [k2 E2]. exists (k1 + k2). sg.
Qed.

(* Lemma 4, p. 5. *)
Lemma len_sum : forall (A : formula) (atoms : list Atom),
  NoDup atoms -> incl (var A) atoms ->
  len A = list_sum (map (fun p => sig p A) atoms).
Proof.
  intros A atoms Hn. induction A as [p | A IHA B IHB | B IHB A IHA]; intros H; simpl.
  - symmetry. apply (sum_ind1 dec); [exact Hn |]. apply H. left; reflexivity.
  - rewrite sum_add, <- IHA, <- IHB; [reflexivity | |];
      intros q Hq; apply H; simpl; apply in_or_app; auto.
  - rewrite sum_add, <- IHB, <- IHA; [reflexivity | |];
      intros q Hq; apply H; simpl; apply in_or_app; auto.
Qed.

Lemma var_sig : forall p (A : formula), In p (var A) <-> 1 <= sig p A.
Proof.
  intros p A; induction A as [q | A IHA B IHB | B IHB A IHA]; simpl.
  - destruct (dec p q) as [E | N]; split; intros H.
    + lia.
    + left; congruence.
    + destruct H as [H | []]. congruence.
    + lia.
  - rewrite in_app_iff, IHA, IHB. lia.
  - rewrite in_app_iff, IHA, IHB. lia.
Qed.

Lemma sigc_pos : forall p (G : list formula), 1 <= sigc p G ->
  exists A, In A G /\ 1 <= sig p A.
Proof.
  induction G as [|A G IH]; intros H; [simpl in H; lia |].
  rewrite sigc_cons in H. destruct (le_gt_dec 1 (sig p A)) as [L | L].
  - exists A. split; [left; reflexivity | exact L].
  - destruct IH as (B & HB & LB); [lia |]. exists B. split; [right; exact HB | exact LB].
Qed.

(* The free group interpretation. *)
Lemma fg_length : forall A : formula, length (fg A) = len A.
Proof. induction A; simpl; rewrite ?length_app, ?winv_length; lia. Qed.

Lemma fgc_app : forall G D : list formula, fgc (G ++ D) = fgc G ++ fgc D.
Proof. intros; unfold fgc; rewrite map_app, concat_app; reflexivity. Qed.

Lemma fgc_cons : forall (A : formula) G, fgc (A :: G) = fg A ++ fgc G.
Proof. reflexivity. Qed.

Lemma fgc_length : forall G : list formula, length (fgc G) = lenc G.
Proof.
  induction G as [|A G IH]; [reflexivity |].
  rewrite fgc_cons, length_app, fg_length, IH. reflexivity.
Qed.

Lemma fgc_concat : forall Ps : list (list formula), fgc (concat Ps) = concat (map fgc Ps).
Proof.
  induction Ps as [|P Ps IH]; [reflexivity |]. simpl. rewrite fgc_app, IH. reflexivity.
Qed.

(* Remark, p. 7. *)
Lemma glen_fg_le : forall A : formula, glen dec (fg A) <= len A.
Proof. intros A. rewrite <- fg_length. apply glen_le. Qed.

Lemma glen_fgc_le : forall G : list formula, glen dec (fgc G) <= lenc G.
Proof. intros G. rewrite <- fgc_length. apply glen_le. Qed.

Lemma sig_occ : forall p (A : formula), sig p A = occ dec p (fg A).
Proof. induction A; simpl; rewrite ?occ_app, ?occ_winv; try lia. Qed.

Lemma sigc_occ : forall p (G : list formula), sigc p G = occ dec p (fgc G).
Proof.
  induction G; [reflexivity |]. rewrite sigc_cons, fgc_cons, occ_app, sig_occ, IHG. reflexivity.
Qed.

(* Lemma 6, p. 7. *)
Lemma lemma6 : forall (G : list formula) C, derivable G C -> geq dec (fgc G) (fg C).
Proof.
  apply derivable_ind_at.
  - intros p. unfold fgc; simpl. reflexivity.
  - intros G A B _ IH _. rewrite fgc_cons in IH. simpl fg.
    rewrite <- IH. rewrite geq_cancel_l. reflexivity.
  - intros G A B _ IH _. rewrite fgc_app in IH. unfold fgc in IH at 2. simpl in IH.
    rewrite app_nil_r in IH. simpl fg.
    rewrite <- IH, <- app_assoc, geq_winv_r, app_nil_r. reflexivity.
  - intros G1 G2 D A B C _ IH1 _ IH2.
    repeat (rewrite fgc_app in * || rewrite fgc_cons in * ). simpl fg.
    rewrite <- IH2, IH1, <- !app_assoc. rewrite geq_cancel_r. reflexivity.
  - intros G1 G2 D A B C _ IH1 _ IH2.
    repeat (rewrite fgc_app in * || rewrite fgc_cons in * ). simpl fg.
    rewrite <- IH2, IH1, <- !app_assoc. rewrite geq_cancel_l. reflexivity.
Qed.

(* The Atlas count and connective count. *)
Lemma len_conn : forall A : formula, len A = S (conn A).
Proof. induction A; simpl; lia. Qed.

Lemma count_expsum : forall p (A : formula), count dec p A = expsum dec p (fg A).
Proof.
  induction A as [q | A IHA B IHB | B IHB A IHA]; simpl.
  - destruct (dec p q); reflexivity.
  - rewrite expsum_app, expsum_winv, IHA, IHB. lia.
  - rewrite expsum_app, expsum_winv, IHA, IHB. lia.
Qed.

Lemma count_ctx_expsum : forall p (G : list formula),
  count_ctx dec p G = expsum dec p (fgc G).
Proof.
  induction G as [|A G IH]; [reflexivity |].
  rewrite count_ctx_cons, fgc_cons, expsum_app, IH, count_expsum. reflexivity.
Qed.

Lemma sig_count : forall p (A : formula),
  exists k : Z, Z.of_nat (sig p A) = (count dec p A + 2 * k)%Z.
Proof.
  induction A as [q | A [ka Ea] B [kb Eb] | B [kb Eb] A [ka Ea]];
    simpl PentusPFSpec.sig; simpl count.
  - exists 0%Z. destruct (dec p q); reflexivity.
  - exists (count dec p A + ka + kb)%Z. lia.
  - exists (count dec p A + ka + kb)%Z. lia.
Qed.

End Count2.

(* ================================================================== *)
(* Part 3.  Lemma 7 (pp. 8-11): interpolation by sequences of types.   *)
(* ================================================================== *)

Section Lists.
Context {X Y : Type}.

(* Where an element of the concatenation of the parts lies. *)
Lemma concat_split : forall (ps : list (list X * Y)) l1 x l2,
  concat (map fst ps) = l1 ++ x :: l2 ->
  exists ps1 xi up e ps2, ps = ps1 ++ (xi ++ x :: up, e) :: ps2 /\
    l1 = concat (map fst ps1) ++ xi /\ l2 = up ++ concat (map fst ps2).
Proof.
  induction ps as [|[P e] ps IH]; intros l1 x l2 E.
  - destruct l1; discriminate.
  - simpl in E. apply in_app_split in E. destruct E as [[k [E1 E2]] | [k [E1 E2]]].
    + exists [], l1, k, e, ps. subst. auto.
    + destruct (IH _ _ _ E1) as (ps1 & xi & up & e' & ps2 & F1 & F2 & F3).
      exists ((P, e) :: ps1), xi, up, e', ps2. subst. simpl. rewrite <- app_assoc. auto.
Qed.

Lemma concat_nil_parts : forall ps : list (list X * Y),
  Forall (fun pe => fst pe <> []) ps -> concat (map fst ps) = [] -> ps = [].
Proof.
  intros [|[P e] ps] H E; [reflexivity |]. simpl in E. apply app_eq_nil in E.
  apply Forall_inv in H. simpl in H. destruct E; contradiction.
Qed.

End Lists.

Section Interp.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation formula := (formula Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).
Notation dparts :=
  (Forall (fun pe : list formula * formula => derivable (fst pe) (snd pe))).

Lemma parts_nonempty : forall ps : list (list formula * formula),
  dparts ps -> Forall (fun pe => fst pe <> []) ps.
Proof. intros ps H. eapply Forall_impl; [| exact H]. intros pe. apply dv_nonempty. Qed.

(* Case 4f of the proof (p. 10): the type Fm\(...\(F1\E)), and its mirror
   image ((E/Fm)/...)/F1. *)
Definition iter_bs (Fs : list formula) (E : formula) : formula :=
  fold_left (fun acc F => bs F acc) Fs E.
Definition iter_sl (Fs : list formula) (E : formula) : formula :=
  fold_right (fun F acc => sl acc F) E Fs.

Lemma iter_bs_R : forall (Fs G : list formula) E,
  derivable (Fs ++ G) E -> G <> [] -> derivable G (iter_bs Fs E).
Proof.
  induction Fs as [|F Fs IH]; intros G E H HG; [exact H |].
  change (iter_bs (F :: Fs) E) with (iter_bs Fs (bs F E)).
  apply IH; [| exact HG]. apply dv_bsR; [exact H |].
  intros K. apply app_eq_nil in K. destruct K; contradiction.
Qed.

Lemma iter_bs_L : forall (ps : list (list formula * formula)) (X Y : list formula) E C,
  dparts ps -> derivable (X ++ E :: Y) C ->
  derivable (X ++ concat (map fst ps) ++ iter_bs (map snd ps) E :: Y) C.
Proof.
  induction ps as [|[P F] ps IH]; intros X Y E C H HC; [exact HC |].
  pose proof (Forall_inv H) as H1. pose proof (Forall_inv_tail H) as H2. simpl in H1.
  change (iter_bs (map snd ((P, F) :: ps)) E) with (iter_bs (map snd ps) (bs F E)).
  eapply dv_eq; [apply (IH (X ++ P) Y (bs F E) C H2) | la].
  eapply dv_eq; [apply (dv_bsL X Y P F E C H1 HC) | la].
Qed.

Lemma iter_sl_R : forall (Fs G : list formula) E,
  derivable (G ++ Fs) E -> G <> [] -> derivable G (iter_sl Fs E).
Proof.
  induction Fs as [|F Fs IH]; intros G E H HG.
  - rewrite app_nil_r in H. exact H.
  - change (iter_sl (F :: Fs) E) with (sl (iter_sl Fs E) F).
    apply dv_slR; [| exact HG]. apply IH; [| apply app_mid_nonnil].
    eapply dv_eq; [exact H | la].
Qed.

Lemma iter_sl_L : forall (ps : list (list formula * formula)) (X Y : list formula) E C,
  dparts ps -> derivable (X ++ E :: Y) C ->
  derivable (X ++ iter_sl (map snd ps) E :: concat (map fst ps) ++ Y) C.
Proof.
  induction ps as [|[P F] ps IH]; intros X Y E C H HC; [exact HC |].
  pose proof (Forall_inv H) as H1. pose proof (Forall_inv_tail H) as H2. simpl in H1.
  change (iter_sl (map snd ((P, F) :: ps)) E) with (sl (iter_sl (map snd ps) E) F).
  eapply dv_eq;
    [apply (dv_slL X (concat (map fst ps) ++ Y) P F _ C H1 (IH X Y E C H2 HC)) | la].
Qed.

Lemma sig_iter_bs : forall p Fs E, sig p (iter_bs Fs E) = sigc p Fs + sig p E.
Proof.
  induction Fs as [|F Fs IH]; intros E; [reflexivity |].
  change (iter_bs (F :: Fs) E) with (iter_bs Fs (bs F E)). rewrite IH. sg.
Qed.

Lemma sig_iter_sl : forall p Fs E, sig p (iter_sl Fs E) = sigc p Fs + sig p E.
Proof.
  induction Fs as [|F Fs IH]; intros E; [reflexivity |].
  change (iter_sl (F :: Fs) E) with (sl (iter_sl Fs E) F).
  simpl PentusPFSpec.sig. rewrite IH. sg.
Qed.

Ltac fin4 :=
  rewrite ?map_app in *; cbn [map snd fst] in *;
  repeat (rewrite sigc_app in * || rewrite sigc_cons in * || rewrite sigc_nil in *
          || rewrite sig_iter_bs in * || rewrite sig_iter_sl in * );
  simpl PentusPFSpec.sig in *; lia.

Definition P7 (G : list formula) (C : formula) : Prop :=
  forall Phi Theta Psi, G = Phi ++ Theta ++ Psi ->
    exists parts, is_interp dec Phi Theta Psi C parts.

Lemma interp_nil : forall Phi Psi C,
  derivable (Phi ++ Psi) C -> is_interp dec Phi [] Psi C [].
Proof.
  intros Phi Psi C H. split; [reflexivity | split; [constructor | split; [exact H |]]].
  intros p. simpl. lia.
Qed.

Lemma lemma7 : forall G C, derivable G C -> P7 G C.
Proof.
  apply derivable_ind_at.
  - (* Case 1: axiom *)
    intros p Phi Theta Psi E. destruct Theta as [|A Theta].
    + exists []. apply interp_nil. simpl in E. rewrite <- E. apply dv_ax.
    + destruct Phi as [|B Phi]; simpl in E; injection E as E1 E2.
      * destruct Theta as [|A' Theta]; simpl in E2; [| discriminate]. subst.
        exists [([at_ p], at_ p)].
        split; [reflexivity | split; [| split]].
        -- constructor; [apply dv_ax | constructor].
        -- apply dv_ax.
        -- intros q. simpl. destruct (dec q p); simpl; lia.
      * exfalso. exact (app_mid_nonnil _ _ _ _ (eq_sym E2)).
  - (* Case 2: (-> \) *)
    intros G A B _ IH HG Phi Theta Psi E. subst G.
    destruct (IH (A :: Phi) Theta Psi eq_refl) as (ps & H1 & H2 & H3 & H4).
    exists ps. split; [exact H1 | split; [exact H2 | split]].
    + apply dv_bsR; [exact H3 |].
      intros K. apply app_eq_nil in K. destruct K as [K1 K2].
      apply app_eq_nil in K2. destruct K2 as [K2 K3]. apply map_eq_nil in K2.
      subst. apply HG. reflexivity.
    + intros p. specialize (H4 p). fin4.
  - (* Case 3: (-> /) *)
    intros G A B _ IH HG Phi Theta Psi E. subst G.
    destruct (IH Phi Theta (Psi ++ [A]) ltac:(la)) as (ps & H1 & H2 & H3 & H4).
    exists ps. split; [exact H1 | split; [exact H2 | split]].
    + apply dv_slR; [eapply dv_eq; [exact H3 | la] |].
      intros K. apply app_eq_nil in K. destruct K as [K1 K2].
      apply app_eq_nil in K2. destruct K2 as [K2 K3]. apply map_eq_nil in K2.
      subst. apply HG. reflexivity.
    + intros p. specialize (H4 p). fin4.
  - (* Case 4: (\ ->) *)
    intros G1 G2 D A B C HD IH1 HC IH2 Phi Theta Psi E.
    rewrite app_assoc in E. symmetry in E.
    apply in_app_split in E. destruct E as [[k [E1 E2]] | [k [E1 E2]]].
    + (* 4c: Theta lies in G2 *)
      subst.
      destruct (IH2 (G1 ++ B :: k) Theta Psi ltac:(la)) as (ps & H1 & H2 & H3 & H4).
      exists ps. split; [exact H1 | split; [exact H2 | split]].
      * eapply dv_eq; [apply (dv_bsL G1 (k ++ map snd ps ++ Psi) D A B C HD) | la].
        eapply dv_eq; [exact H3 | la].
      * intros p. specialize (H4 p). fin4.
    + apply in_app_split in E1. destruct E1 as [[k' [E1 E3]] | [k' [E1 E3]]].
      * (* A\B lies in Theta *)
        apply app_eq_app in E2. destruct E2 as [l [[E2 E4] | [E2 E4]]].
        -- (* 4e: Theta contains the whole of D *)
           subst.
           destruct (IH2 Phi (l ++ B :: k') Psi ltac:(la)) as (ps & H1 & H2 & H3 & H4).
           apply concat_split in H1.
           destruct H1 as (ps1 & xi & up & e & ps2 & F1 & F2 & F3). subst ps.
           apply Forall_app in H2. destruct H2 as [Ha Hb].
           pose proof (Forall_inv Hb) as Hc. pose proof (Forall_inv_tail Hb) as Hd.
           simpl in Hc.
           exists (ps1 ++ (xi ++ D ++ bs A B :: up, e) :: ps2).
           assert (Em : map snd (ps1 ++ (xi ++ D ++ bs A B :: up, e) :: ps2)
                        = map snd (ps1 ++ (xi ++ B :: up, e) :: ps2))
             by (rewrite !map_app; reflexivity).
           split; [| split; [| split]].
           ++ rewrite map_app, concat_app, F2, F3. la.
           ++ apply Forall_app. split; [exact Ha |]. constructor; [| exact Hd].
              exact (dv_bsL xi up D A B e HD Hc).
           ++ rewrite Em. exact H3.
           ++ intros p. specialize (H4 p). rewrite Em. fin4.
        -- (* 4f: Theta begins inside D; interpolate the rest of D *)
           subst.
           destruct (IH1 [] l k eq_refl) as (psF & F1 & F2 & F3 & F4).
           destruct (IH2 G1 (B :: k') Psi ltac:(la)) as (ps & H1 & H2 & H3 & H4).
           apply (concat_split ps [] B k') in H1.
           destruct H1 as (ps1 & xi & up & e & ps2 & G5 & G6 & G7). subst ps.
           symmetry in G6. apply app_eq_nil in G6. destruct G6 as [G6 G8]. subst xi.
           apply Forall_app in H2. destruct H2 as [Ha Hb].
           assert (ps1 = []) by (apply concat_nil_parts; [apply parts_nonempty |]; assumption).
           subst ps1.
           pose proof (Forall_inv Hb) as Hc. pose proof (Forall_inv_tail Hb) as Hd.
           simpl in Hc, H3, H4.
           exists ((k ++ bs A B :: up, iter_bs (map snd psF) e) :: ps2).
           split; [| split; [| split]].
           ++ simpl. rewrite G7. la.
           ++ constructor; [| exact Hd]. simpl.
              apply iter_bs_R; [| apply app_mid_nonnil].
              eapply dv_eq; [apply (dv_bsL [] up (map snd psF ++ k) A B e F3 Hc) | la].
           ++ pose proof (iter_bs_L psF G1 (map snd ps2 ++ Psi) e C F2 H3) as K.
              rewrite F1 in K. eapply dv_eq; [exact K | la].
           ++ intros p. specialize (H4 p). specialize (F4 p). fin4.
      * (* Theta lies to the left of A\B *)
        subst.
        apply app_eq_app in E2. destruct E2 as [l [[E2 E4] | [E2 E4]]].
        -- apply app_eq_app in E4. destruct E4 as [l' [[E4 E5] | [E4 E5]]].
           ++ (* 4d: Theta spans the end of G1 and the beginning of D *)
              subst.
              destruct (IH2 Phi l (B :: G2) ltac:(la)) as (psF & F1 & F2 & F3 & F4).
              destruct (IH1 [] l' k' eq_refl) as (psE & H1 & H2 & H3 & H4).
              exists (psF ++ psE). split; [| split; [| split]].
              ** rewrite map_app, concat_app, F1, H1. reflexivity.
              ** apply Forall_app. split; assumption.
              ** rewrite map_app.
                 eapply dv_eq;
                   [apply (dv_bsL (Phi ++ map snd psF) G2 (map snd psE ++ k') A B C H3) | la].
                 eapply dv_eq; [exact F3 | la].
              ** intros p. specialize (H4 p). specialize (F4 p). fin4.
           ++ (* 4b: Theta lies in G1 *)
              subst.
              destruct (IH2 Phi Theta (l' ++ B :: G2) ltac:(la)) as (ps & H1 & H2 & H3 & H4).
              exists ps. split; [exact H1 | split; [exact H2 | split]].
              ** eapply dv_eq;
                   [apply (dv_bsL (Phi ++ map snd ps ++ l') G2 D A B C HD) | la].
                 eapply dv_eq; [exact H3 | la].
              ** intros p. specialize (H4 p). fin4.
        -- (* 4a: Theta lies in D *)
           subst.
           destruct (IH1 l Theta k' eq_refl) as (ps & H1 & H2 & H3 & H4).
           exists ps. split; [exact H1 | split; [exact H2 | split]].
           ++ eapply dv_eq; [apply (dv_bsL G1 G2 (l ++ map snd ps ++ k') A B C H3 HC) | la].
           ++ intros p. specialize (H4 p). fin4.
  - (* Case 5: (/ ->), the mirror image of Case 4 *)
    intros G1 G2 D A B C HD IH1 HC IH2 Phi Theta Psi E.
    symmetry in E.
    apply in_app_split in E. destruct E as [[k [E1 E2]] | [k [E1 E2]]].
    + (* B/A lies in Phi *)
      apply app_eq_app in E2. destruct E2 as [l [[E2 E3] | [E2 E3]]].
      * apply app_eq_app in E3. destruct E3 as [l' [[E3 E4] | [E3 E4]]].
        -- (* Theta spans the end of D and the beginning of G2 *)
           subst.
           destruct (IH1 k l [] ltac:(la)) as (psE & H1 & H2 & H3 & H4).
           destruct (IH2 (G1 ++ [B]) l' Psi ltac:(la)) as (psF & F1 & F2 & F3 & F4).
           exists (psE ++ psF). split; [| split; [| split]].
           ++ rewrite map_app, concat_app, F1, H1. reflexivity.
           ++ apply Forall_app. split; assumption.
           ++ rewrite map_app.
              eapply dv_eq;
                [apply (dv_slL G1 (map snd psF ++ Psi) (k ++ map snd psE) A B C) | la].
              ** eapply dv_eq; [exact H3 | la].
              ** eapply dv_eq; [exact F3 | la].
           ++ intros p. specialize (H4 p). specialize (F4 p). fin4.
        -- (* Theta lies in D *)
           subst.
           destruct (IH1 k Theta l' eq_refl) as (ps & H1 & H2 & H3 & H4).
           exists ps. split; [exact H1 | split; [exact H2 | split]].
           ++ eapply dv_eq; [apply (dv_slL G1 G2 (k ++ map snd ps ++ l') A B C H3 HC) | la].
           ++ intros p. specialize (H4 p). fin4.
      * (* Theta lies in G2 *)
        subst.
        destruct (IH2 (G1 ++ B :: l) Theta Psi ltac:(la)) as (ps & H1 & H2 & H3 & H4).
        exists ps. split; [exact H1 | split; [exact H2 | split]].
        -- eapply dv_eq; [apply (dv_slL G1 (l ++ map snd ps ++ Psi) D A B C HD) | la].
           eapply dv_eq; [exact H3 | la].
        -- intros p. specialize (H4 p). fin4.
    + apply in_app_split in E1. destruct E1 as [[k' [E1 E3]] | [k' [E1 E3]]].
      * (* B/A lies in Theta *)
        apply app_eq_app in E3. destruct E3 as [l [[E3 E4] | [E3 E4]]].
        -- (* Theta ends inside D; interpolate the rest of D *)
           subst.
           destruct (IH1 k' l [] ltac:(la)) as (psF & F1 & F2 & F3 & F4).
           destruct (IH2 Phi (k ++ [B]) G2 ltac:(la)) as (ps & H1 & H2 & H3 & H4).
           apply (concat_split ps k B []) in H1.
           destruct H1 as (ps1 & xi & up & e & ps2 & G5 & G6 & G7). subst ps.
           symmetry in G7. apply app_eq_nil in G7. destruct G7 as [G7 G8]. subst up.
           apply Forall_app in H2. destruct H2 as [Ha Hb].
           pose proof (Forall_inv Hb) as Hc. pose proof (Forall_inv_tail Hb) as Hd.
           assert (ps2 = []) by (apply concat_nil_parts; [apply parts_nonempty |]; assumption).
           subst ps2. simpl in Hc.
           exists (ps1 ++ [(xi ++ sl B A :: k', iter_sl (map snd psF) e)]).
           split; [| split; [| split]].
           ++ rewrite map_app, concat_app, G6. la.
           ++ apply Forall_app. split; [exact Ha |]. constructor; [| constructor]. simpl.
              apply iter_sl_R; [| apply app_mid_nonnil].
              eapply dv_eq;
                [apply (dv_slL xi [] (k' ++ map snd psF) A B e) | la].
              ** eapply dv_eq; [exact F3 | la].
              ** exact Hc.
           ++ assert (K0 : derivable ((Phi ++ map snd ps1) ++ e :: G2) C).
              { eapply dv_eq; [exact H3 |]. rewrite map_app. la. }
              pose proof (iter_sl_L psF (Phi ++ map snd ps1) G2 e C F2 K0) as K.
              rewrite F1 in K. eapply dv_eq; [exact K |]. rewrite map_app. la.
           ++ intros p. specialize (H4 p). specialize (F4 p). fin4.
        -- (* Theta contains the whole of D *)
           subst.
           destruct (IH2 Phi (k ++ B :: l) Psi ltac:(la)) as (ps & H1 & H2 & H3 & H4).
           apply concat_split in H1.
           destruct H1 as (ps1 & xi & up & e & ps2 & F1 & F2 & F3). subst ps.
           apply Forall_app in H2. destruct H2 as [Ha Hb].
           pose proof (Forall_inv Hb) as Hc. pose proof (Forall_inv_tail Hb) as Hd.
           simpl in Hc.
           exists (ps1 ++ (xi ++ sl B A :: D ++ up, e) :: ps2).
           assert (Em : map snd (ps1 ++ (xi ++ sl B A :: D ++ up, e) :: ps2)
                        = map snd (ps1 ++ (xi ++ B :: up, e) :: ps2))
             by (rewrite !map_app; reflexivity).
           split; [| split; [| split]].
           ++ rewrite map_app, concat_app, F2, F3. la.
           ++ apply Forall_app. split; [exact Ha |]. constructor; [| exact Hd].
              exact (dv_slL xi up D A B e HD Hc).
           ++ rewrite Em. exact H3.
           ++ intros p. specialize (H4 p). rewrite Em. fin4.
      * (* Theta lies in G1 *)
        subst.
        destruct (IH2 Phi Theta (k' ++ B :: G2) ltac:(la)) as (ps & H1 & H2 & H3 & H4).
        exists ps. split; [exact H1 | split; [exact H2 | split]].
        -- eapply dv_eq; [apply (dv_slL (Phi ++ map snd ps ++ k') G2 D A B C HD) | la].
           eapply dv_eq; [exact H3 | la].
        -- intros p. specialize (H4 p). fin4.
Qed.

Lemma interp_parts : forall Phi Theta Psi C ps,
  is_interp dec Phi Theta Psi C ps ->
  Forall (fun pe => fst pe <> []) ps /\ (Theta = [] -> ps = []).
Proof.
  intros Phi Theta Psi C ps (H1 & H2 & _ & _).
  split; [apply parts_nonempty; exact H2 |].
  intros E. subst Theta. apply concat_nil_parts; [apply parts_nonempty |]; assumption.
Qed.

End Interp.

(* ================================================================== *)
(* Part 4.  Lemmas 9.1 and 9 (p. 12).                                  *)
(* ================================================================== *)

Section Lemma91.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation word := (word Atom).
Notation glen := (glen dec).
Notation norm := (norm dec).

(* For reduced words: u = a b^-1, v = b c = d e^-1, w = e f.  If |uv| > |u|
   and |vw| > max(|v|,|w|) then b is a proper prefix of d, uvw = a g f is
   reduced with d = b g, and |uvw| > |uv|. *)
Lemma lemma91_red : forall u v w : word, red u -> red v -> red w ->
  glen u < glen (u ++ v) -> glen (u ++ v) >= glen (u ++ v ++ w) ->
  glen (v ++ w) <= Nat.max (glen v) (glen w).
Proof.
  intros u v w Hu Hv Hw H1 H2.
  destruct (le_gt_dec (glen (v ++ w)) (Nat.max (glen v) (glen w))) as [L | G];
    [exact L | exfalso].
  destruct (decomp dec u v Hu Hv) as (a & b & c & E1 & E2 & E3).
  destruct (decomp dec v w Hv Hw) as (d & e & f & E4 & E5 & E6).
  assert (L1 : glen (u ++ v) = length a + length c)
    by (unfold PentusSpec.glen; rewrite E3, length_app; reflexivity).
  assert (L2 : glen (v ++ w) = length d + length f)
    by (unfold PentusSpec.glen; rewrite E6, length_app; reflexivity).
  rewrite L1 in *. rewrite L2 in *.
  rewrite (glen_red dec u Hu) in H1.
  rewrite (glen_red dec v Hv), (glen_red dec w Hw) in G.
  assert (Lu : length u = length a + length b)
    by (rewrite E1, length_app, winv_length; reflexivity).
  assert (Lw : length w = length e + length f) by (rewrite E5, length_app; reflexivity).
  assert (Lv1 : length v = length b + length c) by (rewrite E2, length_app; reflexivity).
  assert (Lv2 : length v = length d + length e)
    by (rewrite E4, length_app, winv_length; reflexivity).
  assert (Ev : b ++ c = d ++ winv e) by congruence.
  apply app_eq_app in Ev. destruct Ev as [g [[Eb Ee] | [Ed Ec]]].
  - assert (length b = length d + length g) by (rewrite Eb, length_app; reflexivity).
    lia.
  - assert (Lg : length d = length b + length g) by (rewrite Ed, length_app; reflexivity).
    assert (Hg : g <> []) by (intros K; subst g; simpl in Lg; lia).
    assert (Hr : red (a ++ g ++ f)).
    { apply red_glue; [| | exact Hg].
      - apply (red_app_l (a ++ g) (winv e)).
        rewrite <- app_assoc, <- Ec, <- E3. apply red_norm.
      - apply (red_app_r b (g ++ f)).
        rewrite app_assoc, <- Ed, <- E6. apply red_norm. }
    assert (L3 : glen (u ++ v ++ w) = length a + length g + length f).
    { assert (K : geq dec (u ++ v ++ w) (a ++ g ++ f)).
      { rewrite <- (geq_norm dec (v ++ w)), E6, E1, Ed.
        rewrite <- !app_assoc. rewrite geq_cancel_l. reflexivity. }
      rewrite K, (glen_red dec _ Hr), !length_app. lia. }
    assert (Lc : length c = length g + length e)
      by (rewrite Ec, length_app, winv_length; reflexivity).
    lia.
Qed.

Lemma lemma91 : forall u v w : word,
  glen u < glen (u ++ v) -> glen (u ++ v) >= glen (u ++ v ++ w) ->
  glen (v ++ w) <= Nat.max (glen v) (glen w).
Proof.
  intros u v w H1 H2.
  assert (Gu : geq dec u (norm u)) by (symmetry; apply geq_norm).
  assert (Gv : geq dec v (norm v)) by (symmetry; apply geq_norm).
  assert (Gw : geq dec w (norm w)) by (symmetry; apply geq_norm).
  rewrite Gu, Gv in H1. rewrite Gu, Gv, Gw in H2. rewrite Gv, Gw.
  apply (lemma91_red (norm u)); auto using red_norm.
Qed.

(* Lemma 9, as in the paper: take the least k with |u1...uk+1| <= |u1...uk|
   and apply Lemma 9.1 to u = u1...uk-1, v = uk, w = uk+1.  [pre] is
   u1...uk-1. *)
Lemma lemma9_aux : forall (rest : list word) (pre u v : word),
  glen pre < glen (pre ++ u) ->
  norm (pre ++ u ++ v ++ concat rest) = [] ->
  exists l1 x y l2, u :: v :: rest = l1 ++ x :: y :: l2 /\
    glen (x ++ y) <= Nat.max (glen x) (glen y).
Proof.
  induction rest as [|w rest IH]; intros pre u v Hp H.
  - exists [], u, v, []. split; [reflexivity |].
    simpl in H. rewrite app_nil_r in H.
    assert (Z0 : glen (pre ++ u ++ v) = 0)
      by (unfold PentusSpec.glen; rewrite H; reflexivity).
    apply (lemma91 pre); [exact Hp | lia].
  - destruct (le_gt_dec (glen (pre ++ u ++ v)) (glen (pre ++ u))) as [L | G].
    + exists [], u, v, (w :: rest). split; [reflexivity |].
      apply (lemma91 pre); [exact Hp | lia].
    + destruct (IH (pre ++ u) v w) as (l1 & x & y & l2 & E & L).
      * rewrite <- app_assoc. exact G.
      * rewrite <- H. cbn [concat]. rewrite <- !app_assoc. reflexivity.
      * exists (u :: l1), x, y, l2. split; [simpl; rewrite E; reflexivity | exact L].
Qed.

Lemma lemma9 : forall us : list word,
  length us > 1 -> norm (concat us) = [] ->
  exists l1 u v l2, us = l1 ++ u :: v :: l2 /\
    glen (u ++ v) <= Nat.max (glen u) (glen v).
Proof.
  intros [|u [|v rest]] Hl H; simpl in Hl; try lia.
  destruct (Nat.eq_dec (glen u) 0) as [Z | NZ].
  - exists [], u, v, rest. split; [reflexivity |].
    assert (K : geq dec u []).
    { unfold PentusProofs.geq. unfold PentusSpec.glen in Z.
      apply length_zero_iff_nil in Z. rewrite Z. reflexivity. }
    rewrite K. simpl. lia.
  - apply (lemma9_aux rest [] u v); [change (0 < glen u); lia | exact H].
Qed.

End Lemma91.

(* ================================================================== *)
(* Part 5.  Lemma 8 (p. 11) and Lemma 10 (pp. 12-13).                  *)
(* ================================================================== *)

Section Thin.
Context {Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).
Notation formula := (formula Atom).
Notation sig := (sig dec).
Notation sigc := (sigc dec).

Lemma parts_geq : forall ps : list (list formula * formula),
  Forall (fun pe => derivable (fst pe) (snd pe)) ps ->
  geq dec (fgc (concat (map fst ps))) (fgc (map snd ps)).
Proof.
  induction ps as [|[P E] ps IH]; intros H; [reflexivity |].
  pose proof (Forall_inv H) as H1. pose proof (Forall_inv_tail H) as H2. simpl in H1.
  cbn [map fst snd concat]. rewrite fgc_app, fgc_cons.
  rewrite (lemma6 dec P E H1), (IH H2). reflexivity.
Qed.

Lemma part_bounds : forall p (ps : list (list formula * formula)) pe, In pe ps ->
  sig p (snd pe) <= sigc p (map snd ps) /\
  sigc p (fst pe) <= sigc p (concat (map fst ps)).
Proof.
  induction ps as [|[P E] ps IH]; intros pe H; [contradiction |].
  cbn [map fst snd concat]. destruct H as [H | H].
  - subst. simpl. sg.
  - destruct (IH pe H). sg.
Qed.

(* Lemma 8.  Clause (iii) is proved without the parity argument of the
   paper: by (iv) and thinness no primitive type occurs twice in
   E_1 ... E_r, so its interpretation is a reduced word, and by Lemma 6 it
   is the interpretation of Theta. *)
Lemma lemma8_thin : forall Phi Theta Psi C ps,
  thin dec (Phi ++ Theta ++ Psi) C -> is_interp dec Phi Theta Psi C ps ->
  Forall (fun pe => thin dec (fst pe) (snd pe)) ps /\
  thin dec (Phi ++ map snd ps ++ Psi) C /\
  lenc (map snd ps) = glen dec (fgc Theta).
Proof.
  intros Phi Theta Psi C ps Ht (H1 & H2 & H3 & H4).
  assert (B1 : forall p, sigc p (map snd ps) <= 1).
  { intros p. specialize (Ht p). specialize (H4 p). sg. }
  split; [| split].
  - apply Forall_forall. intros pe Hin p.
    destruct (part_bounds p ps pe Hin) as [K1 K2]. rewrite H1 in K2.
    specialize (Ht p). specialize (H4 p). sg.
  - intros p. specialize (Ht p). specialize (H4 p). sg.
  - assert (R : red (fgc (map snd ps))).
    { apply (occ_le1_red dec). intros p. rewrite <- sigc_occ. apply B1. }
    rewrite <- H1, (parts_geq ps H2), (glen_red dec _ R), fgc_length. reflexivity.
Qed.

Lemma len_le_lenc : forall (A : formula) G, In A G -> len A <= lenc G.
Proof.
  induction G as [|B G IH]; intros H; [contradiction |].
  rewrite lenc_cons. destruct H as [H | H]; [subst; lia | specialize (IH H); lia].
Qed.

Lemma lenc_in_concat : forall (P : list formula) Ps, In P Ps -> lenc P <= lenc (concat Ps).
Proof.
  induction Ps as [|P' Ps IH]; intros H; [contradiction |].
  cbn [concat]. rewrite lenc_app. destruct H as [H | H]; [subst; lia | specialize (IH H); lia].
Qed.

(* The types of an interpolant are in Tp(m,q) when it is short, and the
   parts of Theta are no longer than Theta. *)
Lemma interp_tp : forall m (Q : Atom -> Prop) Phi Theta Psi C ps,
  is_interp dec Phi Theta Psi C ps -> Forall (TpP m Q) Theta -> lenc (map snd ps) <= m ->
  forall pe, In pe ps ->
    TpP m Q (snd pe) /\ Forall (TpP m Q) (fst pe) /\ lenc (fst pe) <= lenc Theta.
Proof.
  intros m Q Phi Theta Psi C ps (H1 & H2 & H3 & H4) HT Hm pe Hin.
  split; [split | split].
  - pose proof (len_le_lenc (snd pe) (map snd ps) (in_map snd _ _ Hin)). lia.
  - intros p Hp. apply (var_sig dec) in Hp.
    destruct (part_bounds p ps pe Hin) as [K1 _]. specialize (H4 p).
    destruct (sigc_pos dec p Theta) as (A & HA & LA); [lia |].
    rewrite Forall_forall in HT. apply (HT A HA). apply (var_sig dec). exact LA.
  - subst Theta. rewrite Forall_forall in *. intros A HA. apply HT.
    apply in_concat. exists (fst pe). split; [apply in_map; exact Hin | exact HA].
  - subst Theta. apply lenc_in_concat. apply in_map. exact Hin.
Qed.

(* The partition of p. 12: blocks of length at most m, two neighbours
   together longer than m. *)
Fixpoint adj (m : nat) (Ps : list (list formula)) : Prop :=
  match Ps with
  | P1 :: ((P2 :: _) as rest) => lenc P1 + lenc P2 > m /\ adj m rest
  | _ => True
  end.

Lemma blocks : forall m (G : list formula), Forall (fun A => len A <= m) G ->
  exists Ps, concat Ps = G /\ Forall (fun P => P <> [] /\ lenc P <= m) Ps /\ adj m Ps.
Proof.
  induction G as [|A G IH]; intros H.
  - exists []. repeat split. constructor.
  - pose proof (Forall_inv H) as HA. simpl in HA.
    destruct (IH (Forall_inv_tail H)) as (Ps & E & F & J).
    destruct Ps as [|P1 Ps].
    + exists [[A]]. simpl in E. subst G. split; [reflexivity |]. split; [| exact I].
      constructor; [| constructor]. split; [discriminate | ln].
    + destruct (le_gt_dec (len A + lenc P1) m) as [L | L].
      * exists ((A :: P1) :: Ps). split; [simpl; simpl in E; congruence |]. split.
        -- constructor; [| exact (Forall_inv_tail F)]. split; [discriminate | ln].
        -- destruct Ps as [|P2 Ps]; [exact I |]. simpl in J. destruct J as [J1 J2].
           split; [ln | exact J2].
      * exists ([A] :: P1 :: Ps). split; [simpl; simpl in E; congruence |]. split.
        -- constructor; [| exact F]. split; [discriminate | ln].
        -- split; [ln | exact J].
Qed.

Lemma adj_mid : forall m (Ps1 : list (list formula)) P P' Ps2,
  adj m (Ps1 ++ P :: P' :: Ps2) -> lenc P + lenc P' > m.
Proof.
  induction Ps1 as [|P0 Ps1 IH]; intros P P' Ps2 H.
  - simpl in H. destruct H as [H _]. exact H.
  - apply (IH P P' Ps2). destruct Ps1; simpl in H; destruct H as [_ H]; exact H.
Qed.

Lemma lc_eq : forall m (Q : Atom -> Prop) (G G' : list formula) C,
  Lcut m Q G C -> G = G' -> Lcut m Q G' C.
Proof. intros; subst; assumption. Qed.

Lemma cut_parts : forall m (Q : Atom -> Prop) (ps : list (list formula * formula)) Phi Psi C,
  Forall (fun pe => Lcut m Q (fst pe) (snd pe)) ps ->
  Lcut m Q (Phi ++ map snd ps ++ Psi) C ->
  Lcut m Q (Phi ++ concat (map fst ps) ++ Psi) C.
Proof.
  induction ps as [|[P E] ps IH]; intros Phi Psi C H HC; [exact HC |].
  pose proof (Forall_inv H) as H1. pose proof (Forall_inv_tail H) as H2. simpl in H1.
  eapply lc_eq; [apply (IH (Phi ++ P) Psi C H2) | la].
  eapply lc_eq; [apply (lc_cut m Q Phi P (map snd ps ++ Psi) C E H1 HC) | la].
Qed.

(* Lemma 10, by induction on a bound n for ||A1 ... An||. *)
Lemma lemma10_n : forall m (Q : Atom -> Prop) n (G : list formula) C, lenc G <= n ->
  Forall (TpP m Q) G -> TpP m Q C -> derivable G C -> thin dec G C -> Lcut m Q G C.
Proof.
  intros m Q. induction n as [|n IH]; intros G C Hn HG HC Hd Ht.
  - exfalso. pose proof (lenc_pos G (dv_nonempty _ _ Hd)). lia.
  - destruct (blocks m G) as (Ps & EP & FP & JP).
    { eapply Forall_impl; [| exact HG]. intros A HA. exact (proj1 HA). }
    assert (Hw : norm dec (concat (map fgc Ps ++ [winv (fg C)])) = []).
    { rewrite concat_app, <- fgc_concat, EP. cbn [concat]. rewrite app_nil_r.
      change (geq dec (fgc G ++ winv (fg C)) []).
      rewrite (lemma6 dec G C Hd). apply geq_winv_r. }
    assert (Hl : length (map fgc Ps ++ [winv (fg C)]) > 1).
    { rewrite length_app, length_map. destruct Ps as [|P Ps]; [| simpl; lia].
      simpl in EP. subst G. exfalso. exact (dv_nonempty _ _ Hd eq_refl). }
    destruct (lemma9 dec _ Hl Hw) as (l1 & u & v & l2 & E & L).
    assert (HmC : glen dec (fg C) <= m)
      by (pose proof (glen_fg_le dec C); destruct HC; lia).
    induction l2 as [|z l2 _] using rev_ind.
    + (* k = l: the last block and [[C]]^-1 *)
      assert (E' : map fgc Ps ++ [winv (fg C)] = (l1 ++ [u]) ++ [v]) by (rewrite E; la).
      apply app_inj_tail in E'. destruct E' as [E' Ev]. subst v.
      apply map_eq_app in E'. destruct E' as (Ps1 & Pr & EPs & E1 & E2).
      destruct Pr as [|Pl [|? ?]]; simpl in E2; try discriminate.
      injection E2 as E2. subst u Ps. clear E.
      apply Forall_app in FP. destruct FP as [_ FP]. apply Forall_inv in FP.
      destruct FP as [Pne Plm].
      assert (EG : exists Theta, G = Theta ++ Pl).
      { exists (concat Ps1). rewrite <- EP, concat_app. simpl. rewrite app_nil_r.
        reflexivity. }
      destruct EG as [Theta EG]. clear EP. subst G.
      apply Forall_app in HG. destruct HG as [HT HP].
      assert (Hg : glen dec (fgc Theta) <= m).
      { assert (K : geq dec (fgc Theta) (winv (fgc Pl ++ winv (fg C)))).
        { rewrite winv_app, winv_invol, <- (lemma6 dec _ C Hd).
          rewrite fgc_app, <- app_assoc, geq_winv_r, app_nil_r. reflexivity. }
        rewrite K, glen_winv. rewrite glen_winv in L.
        pose proof (glen_fgc_le dec Pl). lia. }
      destruct (lemma7 dec _ C Hd [] Theta Pl eq_refl) as (ps & Hps).
      destruct (lemma8_thin [] Theta Pl C ps Ht Hps) as (T1 & T2 & T3).
      assert (Hparts := interp_tp m Q [] Theta Pl C ps Hps HT ltac:(lia)).
      destruct Hps as (H1 & H2 & H3 & H4).
      rewrite <- H1. apply (cut_parts m Q ps [] Pl C).
      * apply Forall_forall. intros pe Hin. destruct (Hparts pe Hin) as (Q1 & Q2 & Q3).
        rewrite Forall_forall in H2, T1.
        apply (IH (fst pe) (snd pe)); [| exact Q2 | exact Q1 | exact (H2 pe Hin)
                                       | exact (T1 pe Hin)].
        pose proof (lenc_pos Pl Pne). rewrite lenc_app in Hn. lia.
      * apply lc_ax. split; [exact HC | split; [| exact H3]].
        split; [exact (dv_nonempty _ _ H3) | split].
        -- simpl. apply Forall_app. split; [| exact HP].
           apply Forall_forall. intros A HA. apply in_map_iff in HA.
           destruct HA as (pe & EA & Hin). subst A. exact (proj1 (Hparts pe Hin)).
        -- simpl. rewrite lenc_app. lia.
    + (* k < l: two neighbouring blocks *)
      assert (E' : map fgc Ps ++ [winv (fg C)] = (l1 ++ u :: v :: l2) ++ [z])
        by (rewrite E; la).
      apply app_inj_tail in E'. destruct E' as [E' _].
      apply map_eq_app in E'. destruct E' as (Ps1 & Pr & EPs & E1 & E2).
      destruct Pr as [|Pk [|Pk1 Ps2]]; simpl in E2; try discriminate.
      injection E2 as Eu Ev E2. subst u v Ps. clear E.
      pose proof (adj_mid m Ps1 Pk Pk1 Ps2 JP) as Jk.
      apply Forall_app in FP. destruct FP as [_ FP].
      pose proof (Forall_inv FP) as [_ Lk].
      pose proof (Forall_inv (Forall_inv_tail FP)) as [_ Lk1].
      assert (EG : exists Phi Psi, G = Phi ++ (Pk ++ Pk1) ++ Psi).
      { exists (concat Ps1), (concat Ps2). rewrite <- EP, concat_app. simpl.
        rewrite <- app_assoc. reflexivity. }
      destruct EG as (Phi & Psi & EG). clear EP. subst G.
      apply Forall_app in HG. destruct HG as [HPhi HG].
      apply Forall_app in HG. destruct HG as [HT HPsi].
      assert (Hg : glen dec (fgc (Pk ++ Pk1)) <= m).
      { rewrite fgc_app. pose proof (glen_fgc_le dec Pk).
        pose proof (glen_fgc_le dec Pk1). lia. }
      destruct (lemma7 dec _ C Hd Phi (Pk ++ Pk1) Psi eq_refl) as (ps & Hps).
      destruct (lemma8_thin Phi (Pk ++ Pk1) Psi C ps Ht Hps) as (T1 & T2 & T3).
      assert (Hparts := interp_tp m Q Phi (Pk ++ Pk1) Psi C ps Hps HT ltac:(lia)).
      destruct Hps as (H1 & H2 & H3 & H4).
      rewrite <- H1. apply cut_parts.
      * apply Forall_forall. intros pe Hin. destruct (Hparts pe Hin) as (Q1 & Q2 & Q3).
        rewrite Forall_forall in H2.
        apply lc_ax. split; [exact Q1 | split; [| exact (H2 pe Hin)]].
        split; [exact (dv_nonempty _ _ (H2 pe Hin)) | split; [exact Q2 |]].
        rewrite lenc_app in Q3. lia.
      * apply IH; [| | exact HC | exact H3 | exact T2].
        -- rewrite !lenc_app in *. lia.
        -- apply Forall_app; split; [exact HPhi |]. apply Forall_app; split; [| exact HPsi].
           apply Forall_forall. intros A HA. apply in_map_iff in HA.
           destruct HA as (pe & EA & Hin). subst A. exact (proj1 (Hparts pe Hin)).
Qed.

Lemma lemma10 : forall m (Q : Atom -> Prop) (G : list formula) C,
  Forall (TpP m Q) G -> TpP m Q C -> derivable G C -> thin dec G C -> Lcut m Q G C.
Proof. intros m Q G C. apply (lemma10_n m Q (lenc G)). apply le_n. Qed.

End Thin.

(* ================================================================== *)
(* Part 6.  Lemma 5 (pp. 5-6), Theorem 1 (p. 3, proof p. 13),          *)
(*          Lemma 2.1 (p. 4).                                          *)
(* ================================================================== *)

(* New primitive types: paths in the derivation (proof of Lemma 5, p. 6:
   every axiom instance gets its own primitive type). *)
Lemma sig_cons_fmap : forall (b : bool) (q : list bool) (A : formula (list bool)),
  sig lb_dec q (fmap (cons b) A) =
  match q with [] => 0 | c :: l => if eqb b c then sig lb_dec l A else 0 end.
Proof.
  intros b q A. induction A as [l0 | A IHA B IHB | B IHB A IHA]; simpl.
  - destruct q as [|c l].
    + destruct (lb_dec [] (b :: l0)); [discriminate | reflexivity].
    + destruct (lb_dec (c :: l) (b :: l0)) as [E | N].
      * injection E as E1 E2; subst. rewrite eqb_reflx.
        destruct (lb_dec l0 l0); [reflexivity | contradiction].
      * destruct (eqb b c) eqn:Ebc; [| reflexivity].
        apply eqb_prop in Ebc. subst.
        destruct (lb_dec l l0); [subst; contradiction | reflexivity].
  - rewrite IHA, IHB. destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
  - rewrite IHA, IHB. destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
Qed.

Lemma sigc_cons_fmap : forall (b : bool) (q : list bool) (G : list (formula (list bool))),
  sigc lb_dec q (map (fmap (cons b)) G) =
  match q with [] => 0 | c :: l => if eqb b c then sigc lb_dec l G else 0 end.
Proof.
  intros b q G. induction G as [|A G IH].
  - destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
  - simpl map. rewrite !sigc_cons, IH, sig_cons_fmap.
    destruct q as [|c l]; [reflexivity | destruct (eqb b c); reflexivity].
Qed.

Section Relabel.
Context {Atom : Type}.

Definition hmerge (h1 h2 : list bool -> Atom) (q : list bool) : Atom :=
  match q with
  | false :: l => h1 l
  | true :: l => h2 l
  | [] => h1 []
  end.

Lemma fmap_cons : forall (h h' : list bool -> Atom) (b : bool),
  (forall l, h (b :: l) = h' l) ->
  forall A, fmap h (fmap (cons b) A) = fmap h' A.
Proof. intros h h' b H A. rewrite fmap_fmap. apply fmap_ext. exact H. Qed.

Lemma map_fmap_cons : forall (h h' : list bool -> Atom) (b : bool),
  (forall l, h (b :: l) = h' l) ->
  forall G, map (fmap h) (map (fmap (cons b)) G) = map (fmap h') G.
Proof.
  intros h h' b H G. rewrite map_map. apply map_ext. intros A. apply fmap_cons. exact H.
Qed.

Ltac relab q T1 T2 :=
  intros q; repeat (rewrite sigc_app || rewrite sigc_cons); simpl PentusPFSpec.sig;
  rewrite ?sigc_cons_fmap, ?sig_cons_fmap;
  destruct q as [|[|] q]; simpl eqb; cbv iota;
  first [ specialize (T1 q) | idtac ]; first [ specialize (T2 q) | idtac ]; sg.

(* Lemma 5, first half. *)
Lemma relabel : forall (G : list (formula Atom)) C, derivable G C ->
  exists (G' : list (formula (list bool))) (C' : formula (list bool))
         (h : list bool -> Atom),
    map (fmap h) G' = G /\ fmap h C' = C /\ derivable G' C' /\ thin lb_dec G' C'.
Proof.
  apply derivable_ind_at.
  - intros p. exists [at_ []], (at_ []), (fun _ => p).
    split; [reflexivity |]. split; [reflexivity |]. split; [apply dv_ax |].
    intros q. simpl. destruct (lb_dec q []); lia.
  - intros G A B _ IH HG. destruct IH as (Sg' & C' & h & E1 & E2 & K & T).
    destruct Sg' as [|A' P']; [discriminate |]. simpl in E1. injection E1 as E1 E3.
    subst. exists P', (bs A' C'), h.
    split; [reflexivity |]. split; [reflexivity |]. split.
    + apply dv_bsR; [exact K |]. intros E; subst; apply HG; reflexivity.
    + intros q. specialize (T q). sg.
  - intros G A B _ IH HG. destruct IH as (Sg' & C' & h & E1 & E2 & K & T).
    apply map_eq_app in E1. destruct E1 as (P' & R' & E3 & E4 & E5).
    destruct R' as [|A' R']; [discriminate |]. simpl in E5. injection E5 as E5 E6.
    apply map_eq_nil in E6. subst. exists P', (sl C' A'), h.
    split; [reflexivity |]. split; [reflexivity |]. split.
    + apply dv_slR; [exact K |]. intros E; subst; apply HG; reflexivity.
    + intros q. specialize (T q). sg.
  - intros G1 G2 D A B C _ IH1 _ IH2.
    destruct IH1 as (F' & A' & h1 & E1 & E2 & K1 & T1).
    destruct IH2 as (Sg' & C' & h2 & E3 & E4 & K2 & T2).
    apply map_eq_app in E3. destruct E3 as (G' & R' & E5 & E6 & E7).
    destruct R' as [|B' D']; [discriminate |]. simpl in E7. injection E7 as E7 E8.
    subst.
    exists (map (fmap (cons true)) G' ++ map (fmap (cons false)) F' ++
              bs (fmap (cons false) A') (fmap (cons true) B') :: map (fmap (cons true)) D'),
           (fmap (cons true) C'), (hmerge h1 h2).
    split; [| split; [| split]].
    + rewrite !map_app. simpl.
      rewrite !(map_fmap_cons _ h2 true) by reflexivity.
      rewrite (map_fmap_cons _ h1 false) by reflexivity.
      rewrite (fmap_cons _ h1 false) by reflexivity.
      rewrite (fmap_cons _ h2 true) by reflexivity. reflexivity.
    + apply (fmap_cons _ h2 true). reflexivity.
    + apply dv_bsL; [apply dv_fmap; exact K1 |].
      apply (dv_fmap _ _ (cons true)) in K2. rewrite map_app in K2. exact K2.
    + relab q T1 T2.
  - intros G1 G2 D A B C _ IH1 _ IH2.
    destruct IH1 as (F' & A' & h1 & E1 & E2 & K1 & T1).
    destruct IH2 as (Sg' & C' & h2 & E3 & E4 & K2 & T2).
    apply map_eq_app in E3. destruct E3 as (G' & R' & E5 & E6 & E7).
    destruct R' as [|B' D']; [discriminate |]. simpl in E7. injection E7 as E7 E8.
    subst.
    exists (map (fmap (cons true)) G' ++
              sl (fmap (cons true) B') (fmap (cons false) A') ::
              map (fmap (cons false)) F' ++ map (fmap (cons true)) D'),
           (fmap (cons true) C'), (hmerge h1 h2).
    split; [| split; [| split]].
    + rewrite !map_app. simpl. rewrite !map_app.
      rewrite !(map_fmap_cons _ h2 true) by reflexivity.
      rewrite (map_fmap_cons _ h1 false) by reflexivity.
      rewrite (fmap_cons _ h1 false) by reflexivity.
      rewrite (fmap_cons _ h2 true) by reflexivity. reflexivity.
    + apply (fmap_cons _ h2 true). reflexivity.
    + apply dv_slL; [apply dv_fmap; exact K1 |].
      apply (dv_fmap _ _ (cons true)) in K2. rewrite map_app in K2. exact K2.
    + relab q T1 T2.
Qed.

End Relabel.

(* Lemma 5, second half. *)
Lemma lcut_fmap : forall (X Y : Type) (h : X -> Y) m (Q : Y -> Prop)
    (G : list (formula X)) C,
  Lcut m (fun x => Q (h x)) G C -> Lcut m Q (map (fmap h) G) (fmap h C).
Proof.
  intros X Y h m Q G C H.
  induction H as [G A (H1 & (H2 & H3 & H4) & H5) | G P D A B H1 IH1 H2 IH2].
  - apply lc_ax. split; [apply tp_fmap; exact H1 | split; [| apply dv_fmap; exact H5]].
    split; [apply map_nonnil; exact H2 | split; [| rewrite lenc_fmap; exact H4]].
    apply Forall_map. revert H3. apply Forall_impl. intros A0 HA. apply tp_fmap. exact HA.
  - rewrite !map_app. rewrite map_app in IH2. simpl in IH2.
    eapply lc_cut; eassumption.
Qed.

(* Theorem 1, with its converse. *)
Lemma thm1 : forall (Atom : Type) m (Q : Atom -> Prop) (G : list (formula Atom)) B,
  Lcut m Q G B <-> (Forall (TpP m Q) G /\ TpP m Q B /\ derivable G B).
Proof.
  intros Atom m Q G B; split.
  - induction 1 as [G B (H1 & (H2 & H3 & H4) & H5) | G P D A B H1 IH1 H2 IH2].
    + auto.
    + destruct IH1 as (F1 & L1 & P1). destruct IH2 as (F2 & L2 & P2).
      apply Forall_app in F2. destruct F2 as [FG FD].
      split; [| split; [exact L2 | eapply dv_cut; eassumption]].
      apply Forall_app; split; [assumption |].
      apply Forall_app; split; [assumption | exact (Forall_inv_tail FD)].
  - intros (HF & HD & HP).
    destruct (relabel _ _ HP) as (G' & C' & h & E1 & E2 & K & T). subst.
    apply lcut_fmap. apply (lemma10 lb_dec); [| apply tp_fmap; exact HD | exact K | exact T].
    apply Forall_forall. intros A HA. apply tp_fmap.
    rewrite Forall_forall in HF. apply HF. apply in_map. exact HA.
Qed.

(* Lemma 2.1. *)
Lemma lcutM_cut : forall (Atom : Type) m (Q : Atom -> Prop) (F : list (formula Atom)) B,
  LcutM m Q F B ->
  forall G D A, LcutM m Q (G ++ B :: D) A -> LcutM m Q (G ++ F ++ D) A.
Proof.
  intros Atom m Q F B H.
  induction H as [F B Hax | G0 F0 D0 A0 B0 Hax H IH]; intros G D A K.
  - eapply lm_cut; eassumption.
  - replace (G ++ (G0 ++ F0 ++ D0) ++ D) with ((G ++ G0) ++ F0 ++ (D0 ++ D)) by la.
    apply (lm_cut m Q _ _ _ _ B0); [exact Hax |].
    replace ((G ++ G0) ++ B0 :: D0 ++ D) with (G ++ (G0 ++ B0 :: D0) ++ D) by la.
    apply IH. exact K.
Qed.

Lemma lemma21 : forall (Atom : Type) m (Q : Atom -> Prop) (G : list (formula Atom)) A,
  LcutM m Q G A <-> Lcut m Q G A.
Proof.
  intros Atom m Q G A; split.
  - induction 1 as [G B Hax | G F D A B Hax H IH].
    + apply lc_ax; exact Hax.
    + eapply lc_cut; [apply lc_ax; exact Hax | exact IH].
  - induction 1 as [G B Hax | G F D A B H1 IH1 H2 IH2].
    + apply lm_ax; exact Hax.
    + eapply lcutM_cut; eassumption.
Qed.

(* ================================================================== *)
(* Part 7.  Grammars: Lemma 2.2 (p. 5), Theorem 2 (p. 4), the rule     *)
(*          list.                                                      *)
(* ================================================================== *)

Section Rewriting.
Context {T W : Type}.
Variable R : W -> list (T + W) -> Prop.

Lemma rw_trans : forall a b c, rewrites R a b -> rewrites R b c -> rewrites R a c.
Proof.
  induction 1 as [e | e1 X e2 e e' Hr H IH]; intros K; [exact K |].
  eapply rw_step; [exact Hr | exact (IH K)].
Qed.

Lemma rw_one : forall e1 X e2 e, R X e -> rewrites R (e1 ++ inr X :: e2) (e1 ++ e ++ e2).
Proof. intros e1 X e2 e H. eapply rw_step; [exact H | apply rw_refl]. Qed.

Lemma rw_cons : forall x a b, rewrites R a b -> rewrites R (x :: a) (x :: b).
Proof.
  intros x a b H. induction H as [e | e1 X e2 e e' Hr H IH]; [apply rw_refl |].
  exact (rw_step R (x :: e1) X e2 e (x :: e') Hr IH).
Qed.

Lemma rw_app_r : forall a b b', rewrites R b b' -> rewrites R (a ++ b) (a ++ b').
Proof.
  induction a as [|x a IH]; intros b b' H; [exact H |].
  simpl. apply rw_cons. apply IH. exact H.
Qed.

Lemma rw_app_l : forall a a' b, rewrites R a a' -> rewrites R (a ++ b) (a' ++ b).
Proof.
  intros a a' b H. induction H as [e | e1 X e2 e e' Hr H IH]; [apply rw_refl |].
  replace ((e1 ++ inr X :: e2) ++ b) with (e1 ++ inr X :: (e2 ++ b)) by la.
  apply (rw_step R e1 X (e2 ++ b) e (e' ++ b) Hr).
  replace (e1 ++ e ++ e2 ++ b) with ((e1 ++ e ++ e2) ++ b) by la. exact IH.
Qed.

(* A terminal is never rewritten: a derivation from e1 t e2 splits. *)
Lemma rw_split : forall e e0, rewrites R e e0 -> forall e1 t e2, e = e1 ++ inl t :: e2 ->
  exists a b, e0 = a ++ inl t :: b /\ rewrites R e1 a /\ rewrites R e2 b.
Proof.
  induction 1 as [e | l1 X l2 e e' Hr H IH]; intros e1 t e2 E.
  - exists e1, e2. split; [exact E | split; apply rw_refl].
  - apply mid_eq in E. destruct E as [[k [E1 E2]] | [[E1 _] | [k [E1 E2]]]].
    + subst. destruct (IH (l1 ++ e ++ k) t e2 ltac:(la)) as (a & b & F1 & F2 & F3).
      exists a, b. split; [exact F1 | split; [| exact F3]].
      eapply rw_step; [exact Hr | exact F2].
    + discriminate.
    + subst. destruct (IH e1 t (k ++ e ++ l2) ltac:(la)) as (a & b & F1 & F2 & F3).
      exists a, b. split; [exact F1 | split; [exact F2 |]].
      eapply rw_step; [exact Hr | exact F3].
Qed.

Lemma map_inr_app : forall (l : list W) (e1 e2 : list (T + W)) X,
  map (@inr T W) l = e1 ++ inr X :: e2 ->
  exists W1 W2, l = W1 ++ X :: W2 /\ e1 = map (@inr T W) W1 /\ e2 = map (@inr T W) W2.
Proof.
  intros l e1 e2 X E. apply map_eq_app in E. destruct E as (W1 & r & E1 & E2 & E3).
  destruct r as [|X' W2]; [discriminate |]. simpl in E3. injection E3 as E3 E4. subst.
  exists W1, W2. auto.
Qed.

Lemma map_inr_inj : forall l l' : list W, map (@inr T W) l = map (@inr T W) l' -> l = l'.
Proof.
  induction l as [|a l IH]; intros [|b l'] E; simpl in E; try discriminate; [reflexivity |].
  injection E as E1 E2. f_equal; auto.
Qed.

(* Rules whose right-hand sides are words of non-terminals keep such words. *)
Lemma rw_pure : (forall A e, R A e -> exists G, e = map (@inr T W) G) ->
  forall e e0, rewrites R e e0 -> forall Ws, e = map (@inr T W) Ws ->
  exists Bs, e0 = map (@inr T W) Bs.
Proof.
  intros HR. induction 1 as [e | e1 X e2 e e' Hr H IH]; intros Ws E.
  - exists Ws. exact E.
  - symmetry in E. apply map_inr_app in E. destruct E as (W1 & W2 & E1 & E2 & E3).
    destruct (HR X e Hr) as [G EG]. subst.
    apply (IH (W1 ++ G ++ W2)). rewrite !map_app. reflexivity.
Qed.

End Rewriting.

Lemma rw_mono : forall (T W : Type) (R R' : W -> list (T + W) -> Prop),
  (forall X e, R X e -> R' X e) -> forall a b, rewrites R a b -> rewrites R' a b.
Proof.
  intros T W R R' H a b K. induction K as [e | e1 X e2 e e' Hr K IH]; [apply rw_refl |].
  eapply rw_step; [apply H; exact Hr | exact IH].
Qed.

Section Lemma22.
Context {T W : Type}.
Variables R1 R2 : W -> list (T + W) -> Prop.
Hypothesis H1 : forall B e, R1 B e -> exists t, e = [inl t].
Hypothesis H2 : forall A e, R2 A e -> exists G, e = map inr G.

(* A symbol that is the terminal t or a non-terminal B with B => t in R1. *)
Definition lexrel (x : T + W) (t : T) : Prop :=
  x = inl t \/ exists B, x = inr B /\ R1 B [inl t].

(* The rules B => t can be postponed. *)
Lemma lemma22_aux : forall e e', rewrites (fun X e => R1 X e \/ R2 X e) e e' ->
  forall ts, e' = map inl ts -> exists e0, rewrites R2 e e0 /\ Forall2 lexrel e0 ts.
Proof.
  induction 1 as [e | e1 X e2 e e' Hr H IH]; intros ts E.
  - exists e. split; [apply rw_refl |]. subst. clear.
    induction ts as [|t ts IHts]; simpl;
      [constructor | constructor; [left; reflexivity | exact IHts]].
  - destruct (IH ts E) as (e0 & K1 & K2). destruct Hr as [Hr | Hr].
    + destruct (H1 X e Hr) as [t Et]. subst e.
      destruct (rw_split R2 _ _ K1 e1 t e2 eq_refl) as (a & b & F1 & F2 & F3). subst e0.
      apply Forall2_app_inv_l in K2. destruct K2 as (ts1 & ts2 & K3 & K4 & K5).
      inversion K4 as [|x t' l l' Hx K6]; subst.
      exists (a ++ inr X :: b). split.
      * eapply rw_trans; [apply rw_app_l; exact F2 |].
        apply rw_app_r. apply rw_cons. exact F3.
      * apply Forall2_app; [exact K3 |]. constructor; [| exact K6].
        right. exists X. split; [reflexivity |].
        destruct Hx as [Hx | (B & Hx & _)]; [| discriminate].
        injection Hx as Hx. subst. exact Hr.
    + exists e0. split; [eapply rw_step; [exact Hr | exact K1] | exact K2].
Qed.

Lemma lexrel_pure : forall Bs ts, Forall2 lexrel (map inr Bs) ts ->
  Forall2 (fun t B => R1 B [inl t]) ts Bs.
Proof.
  induction Bs as [|B Bs IH]; intros ts H; simpl in H;
    inversion H as [|x t l l' Hx K]; subst; constructor.
  - destruct Hx as [Hx | (B' & Hx & Hr)]; [discriminate |].
    injection Hx as Hx. subst. exact Hr.
  - apply IH. exact K.
Qed.

(* Lemma 2.2. *)
Lemma lemma22 : forall (St : W) ts,
  rewrites (fun X e => R1 X e \/ R2 X e) [inr St] (map inl ts) ->
  exists Bs, rewrites R2 [inr St] (map inr Bs) /\
             Forall2 (fun t B => R1 B [inl t]) ts Bs.
Proof.
  intros St ts H. destruct (lemma22_aux _ _ H ts eq_refl) as (e0 & K1 & K2).
  destruct (rw_pure R2 H2 _ _ K1 [St] eq_refl) as [Bs E]. subst e0.
  exists Bs. split; [exact K1 | apply lexrel_pure; exact K2].
Qed.

End Lemma22.

Section Thm2.
Context {T Atom : Type}.
Variable g : T -> list (formula Atom).
Variable m : nat.
Variable Q : Atom -> Prop.

Lemma lcutM_rw : forall G A, LcutM m Q G A ->
  rewrites (seq_rule (T:=T) m Q) [inr A] (map inr G).
Proof.
  induction 1 as [G A Hax | G P D A B Hax H IH].
  - replace (map inr G) with ([] ++ map (@inr T (formula Atom)) G ++ [])
      by (simpl; apply app_nil_r).
    apply (rw_one _ [] A []). exists G. split; [exact Hax | reflexivity].
  - eapply rw_trans; [exact IH |]. rewrite !map_app. simpl.
    apply rw_one. exists P. split; [exact Hax | reflexivity].
Qed.

Lemma lex_rw : forall ts Bs, Forall2 (fun t B => In B (g t)) ts Bs ->
  rewrites (pf_rule g m Q) (map inr Bs) (map inl ts).
Proof.
  induction 1 as [|t B ts Bs HB H IH]; [apply rw_refl |]. simpl.
  eapply (rw_step _ [] B (map inr Bs) [inl t]); [left; exists t; auto |].
  simpl. apply rw_cons. exact IH.
Qed.

(* The rules A => G are sound for the Atlas relation, by cut. *)
Lemma seq_rw_sound : forall e e', rewrites (seq_rule (T:=T) m Q) e e' ->
  forall Ws Bs C, e = map inr Ws -> e' = map inr Bs -> derivable Ws C -> derivable Bs C.
Proof.
  induction 1 as [e | e1 X e2 e e' Hr H IH]; intros Ws Bs C E1 E2 HC.
  - subst. apply map_inr_inj in E2. subst. exact HC.
  - symmetry in E1. apply map_inr_app in E1. destruct E1 as (W1 & W2 & F1 & F2 & F3).
    destruct Hr as (G & (_ & _ & HG) & EG). subst.
    apply (IH (W1 ++ G ++ W2) Bs C); [rewrite !map_app; reflexivity | reflexivity |].
    eapply dv_cut; eassumption.
Qed.

(* Theorem 2, with the construction of p. 4. *)
Lemma thm2 : forall s, TpP m Q s -> (forall t B, In B (g t) -> TpP m Q B) ->
  forall ts, atlas_lang g s ts <-> cfl (pf_rule g m Q) s ts.
Proof.
  intros s Hs Hg ts; split.
  - intros (Bs & HB & Hd). split.
    + intros E. subst ts. inversion HB; subst. exact (dv_nonempty _ _ Hd eq_refl).
    + eapply rw_trans; [| apply lex_rw; exact HB].
      apply (rw_mono _ _ (seq_rule m Q)); [intros X e H; right; exact H |].
      apply lcutM_rw. apply lemma21. apply thm1. split; [| split; [exact Hs | exact Hd]].
      clear Hd. induction HB; constructor; eauto.
  - intros (Hne & H).
    assert (A1 : forall B e, lex_rule g B e -> exists t, e = [inl t])
      by (intros B e (t & _ & E); exists t; exact E).
    assert (A2 : forall A e, seq_rule (T:=T) m Q A e -> exists G, e = map inr G)
      by (intros A e (G & _ & E); exists G; exact E).
    destruct (lemma22 (lex_rule g) (seq_rule m Q) A1 A2 s ts H) as (Bs & K1 & K2).
    exists Bs. split.
    + revert K2. apply Forall2_impl. intros t B (t' & HB & E).
      injection E as E. subst. exact HB.
    + apply (seq_rw_sound _ _ K1 [s] Bs s eq_refl eq_refl). apply dv_ax.
Qed.

(* The bounds on the rules A => G. *)
Lemma seq_rule_bounds : forall A (e : list (T + formula Atom)), seq_rule m Q A e ->
  exists G, e = map inr G /\ G <> [] /\ length G <= 2 * m /\ lenc G <= 2 * m /\
            len A <= m /\ Forall (fun B => len B <= m) G.
Proof.
  intros A e (G & ((HA & _) & (Hne & HF & HL) & _) & E). exists G.
  split; [exact E | split; [exact Hne | split; [| split; [exact HL | split; [exact HA |]]]]].
  - pose proof (lenc_length G). lia.
  - revert HF. apply Forall_impl. intros B HB. exact (proj1 HB).
Qed.

End Thm2.

Section RuleList.
Context {T Atom : Type} (dec : forall a b : Atom, {a = b} + {a <> b}).

Lemma types_upto_sound : forall (qs : list Atom) n A,
  In A (types_upto qs n) -> forall p, In p (var A) -> In p qs.
Proof.
  induction n as [|n IH]; intros A H; [contradiction |].
  simpl in H. apply in_app_iff in H. destruct H as [H | H].
  - apply in_map_iff in H. destruct H as (q & <- & Hq).
    intros p Hp. simpl in Hp. destruct Hp as [<- | []]. exact Hq.
  - apply in_flat_map in H. destruct H as (A1 & HA1 & H).
    apply in_flat_map in H. destruct H as (A2 & HA2 & H).
    destruct H as [<- | [<- | []]]; intros p Hp; simpl in Hp; apply in_app_iff in Hp;
      destruct Hp as [Hp | Hp]; eauto.
Qed.

Lemma types_upto_complete : forall (qs : list Atom) n A,
  (forall p, In p (var A) -> In p qs) -> len A <= n -> In A (types_upto qs n).
Proof.
  induction n as [|n IH]; intros A Hv Hl.
  - pose proof (len_pos A). lia.
  - simpl. apply in_app_iff. destruct A as [p | A1 A2 | A1 A2].
    + left. apply in_map. apply Hv. left. reflexivity.
    + right. simpl in Hl. pose proof (len_pos A1). pose proof (len_pos A2).
      apply in_flat_map. exists A1.
      split; [apply IH; [intros p Hp; apply Hv; simpl; apply in_or_app; auto | lia] |].
      apply in_flat_map. exists A2.
      split; [apply IH; [intros p Hp; apply Hv; simpl; apply in_or_app; auto | lia] |].
      left. reflexivity.
    + right. simpl in Hl. pose proof (len_pos A1). pose proof (len_pos A2).
      apply in_flat_map. exists A1.
      split; [apply IH; [intros p Hp; apply Hv; simpl; apply in_or_app; auto | lia] |].
      apply in_flat_map. exists A2.
      split; [apply IH; [intros p Hp; apply Hv; simpl; apply in_or_app; auto | lia] |].
      right. left. reflexivity.
Qed.

Lemma tp_list_spec : forall m (qs : list Atom) A,
  In A (tp_list m qs) <-> TpP m (fun p => In p qs) A.
Proof.
  intros m qs A. unfold tp_list. rewrite filter_In. cbv beta. rewrite Nat.leb_le. split.
  - intros [H L]. split; [exact L | exact (types_upto_sound qs m A H)].
  - intros [L H]. split; [apply types_upto_complete; assumption | exact L].
Qed.

Lemma seqs_upto_sound : forall (X : Type) (W : list X) n G,
  In G (seqs_upto W n) -> Forall (fun x => In x W) G.
Proof.
  induction n as [|n IH]; intros G H; simpl in H.
  - destruct H as [<- | []]. constructor.
  - destruct H as [<- | H]; [constructor |].
    apply in_flat_map in H. destruct H as (x & Hx & H). apply in_map_iff in H.
    destruct H as (G' & <- & HG'). constructor; [exact Hx | apply IH; exact HG'].
Qed.

Lemma seqs_upto_complete : forall (X : Type) (W : list X) n G,
  Forall (fun x => In x W) G -> length G <= n -> In G (seqs_upto W n).
Proof.
  induction n as [|n IH]; intros G H L.
  - destruct G; [left; reflexivity | simpl in L; lia].
  - destruct G as [|x G]; [left; reflexivity |]. simpl. right.
    apply in_flat_map. exists x. split; [exact (Forall_inv H) |].
    apply in_map. apply IH; [exact (Forall_inv_tail H) | simpl in L; lia].
Qed.

Lemma ls_list_spec : forall m (qs : list Atom) G,
  In G (ls_list m qs) <-> (Forall (TpP m (fun p => In p qs)) G /\ lenc G <= 2 * m).
Proof.
  intros m qs G. unfold ls_list. rewrite filter_In. cbv beta. rewrite Nat.leb_le. split.
  - intros [H L]. split; [| exact L]. apply seqs_upto_sound in H. revert H.
    apply Forall_impl. intros A. apply tp_list_spec.
  - intros [H L]. split; [| exact L]. apply seqs_upto_complete.
    + revert H. apply Forall_impl. intros A. apply tp_list_spec.
    + pose proof (lenc_length G). lia.
Qed.

(* The computed list is the rule set of p. 4. *)
Lemma rule_list_spec : forall (g : T -> list (formula Atom)) m (alphabet : list T)
    (qs : list Atom),
  (forall t, In t alphabet) ->
  forall X e, In (X, e) (rule_list dec g m alphabet qs) <->
              pf_rule g m (fun p => In p qs) X e.
Proof.
  intros g m alphabet qs Hall X e. unfold rule_list, pf_rule. rewrite in_app_iff. split.
  - intros [H | H]; [left | right].
    + apply in_flat_map in H. destruct H as (t & _ & H). apply in_map_iff in H.
      destruct H as (B & E & HB). injection E as <- <-.
      exists t. split; [exact HB | reflexivity].
    + apply in_flat_map in H. destruct H as (A & HA & H). apply in_map_iff in H.
      destruct H as (G & E & HG). injection E as <- <-. apply filter_In in HG.
      destruct HG as [HG Hd]. cbv beta in Hd. apply (derivable_b_spec dec) in Hd.
      apply ls_list_spec in HG.
      exists G. split; [| reflexivity]. split; [apply tp_list_spec; exact HA |].
      split; [| exact Hd]. split; [exact (dv_nonempty _ _ Hd) | exact HG].
  - intros [(t & HB & ->) | (G & (HA & (Hne & HF & HL) & Hd) & ->)]; [left | right].
    + apply in_flat_map. exists t. split; [apply Hall |]. apply in_map_iff.
      exists X. split; [reflexivity | exact HB].
    + apply in_flat_map. exists X. split; [apply tp_list_spec; exact HA |].
      apply in_map_iff. exists G. split; [reflexivity |]. apply filter_In.
      split; [apply ls_list_spec; auto |]. cbv beta. apply (derivable_b_spec dec). exact Hd.
Qed.

Lemma len_le_sum : forall (A : formula Atom) L, In A L -> len A <= list_sum (map len L).
Proof.
  induction L as [|B L IH]; intros H; [contradiction |]. simpl.
  destruct H as [<- | H]; [lia | specialize (IH H); lia].
Qed.

(* Theorem 2 as stated: "Evidently there are positive integers m and q
   such that D and all types in f(t) are in Tp(m,q)" (p. 4). *)
Lemma grammar_exists : forall (g : T -> list (formula Atom)) (s : formula Atom)
    (alphabet : list T),
  (forall t, In t alphabet) ->
  exists rules : list (formula Atom * list (T + formula Atom)),
    forall ts, atlas_lang g s ts <-> cfl (fun X e => In (X, e) rules) s ts.
Proof.
  intros g s alphabet Hall.
  set (L := flat_map g alphabet).
  set (m := len s + list_sum (map len L)).
  set (qs := var s ++ flat_map var L).
  exists (rule_list dec g m alphabet qs). intros ts.
  assert (Hs : TpP m (fun p => In p qs) s).
  { split; [unfold m; lia | intros p Hp; unfold qs; apply in_or_app; left; exact Hp]. }
  assert (Hg : forall t B, In B (g t) -> TpP m (fun p => In p qs) B).
  { intros t B HB.
    assert (HL : In B L)
      by (unfold L; apply in_flat_map; exists t; split; [apply Hall | exact HB]).
    split.
    - pose proof (len_le_sum B L HL). unfold m. lia.
    - intros p Hp. unfold qs. apply in_or_app. right. apply in_flat_map.
      exists B. split; assumption. }
  rewrite (thm2 g m (fun p => In p qs) s Hs Hg ts).
  unfold cfl. split; intros [Hne H]; (split; [exact Hne |]); revert H; apply rw_mono;
    intros X e K; apply (rule_list_spec g m alphabet qs Hall X e); exact K.
Qed.

End RuleList.

(* ================================================================== *)
(* Part 8.  The eight statements.                                      *)
(* ================================================================== *)

Ltac natcase :=
  repeat match goal with |- context [Nat.eq_dec ?a ?b] => destruct (Nat.eq_dec a b) end.

(* A type of length at most 2. *)
Lemma len_le2 : forall (Atom : Type) (E : formula Atom), len E <= 2 ->
  (exists p, E = at_ p) \/ (exists a b, E = bs (at_ a) (at_ b)) \/
  (exists a b, E = sl (at_ a) (at_ b)).
Proof.
  intros Atom E H. destruct E as [p | A B | B A]; [left; eauto | right; left | right; right];
    simpl in H; pose proof (len_pos A); pose proof (len_pos B);
    (destruct A as [a | A1 A2 | A1 A2];
       [| simpl in H; pose proof (len_pos A1); pose proof (len_pos A2); lia
        | simpl in H; pose proof (len_pos A1); pose proof (len_pos A2); lia]);
    (destruct B as [b | B1 B2 | B1 B2];
       [| simpl in H; pose proof (len_pos B1); pose proof (len_pos B2); lia
        | simpl in H; pose proof (len_pos B1); pose proof (len_pos B2); lia]);
    eauto.
Qed.

Theorem calculus_invariants : calculus_invariants_statement.
Proof.
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - intros Atom G A. apply derivable_pf.
  - intros Atom dec G A p. apply parity.
  - intros Atom dec A atoms. apply len_sum.
  - intros Atom dec A. split; [apply fg_length | apply glen_fg_le].
  - intros Atom dec G C H. exact (lemma6 dec G C H).
  - intros Atom dec p G A. split; [apply len_conn | split; [| split; [| apply sig_count]]].
    + rewrite expsum_norm. apply count_expsum.
    + rewrite expsum_norm. apply count_ctx_expsum.
  - split; [| split; [| split]].
    + intros p; destruct p; [exists 1 | exists 0 | exists 1]; reflexivity.
    + intros p; destruct p; reflexivity.
    + intros H. vm_compute in H. discriminate.
    + exact DecisionExamples.walks_john_rejected.
  - split; [vm_compute; reflexivity | exact DecisionExamples.raised_not_lowered].
Qed.

Theorem interpolation : interpolation_statement.
Proof.
  split; [| split; [| split]].
  - intros Atom dec Phi Theta Psi C H. exact (lemma7 dec _ C H Phi Theta Psi eq_refl).
  - intros Atom dec Phi Theta Psi C parts. apply interp_parts.
  - split; [| split].
    + apply (derivable_b_spec Nat.eq_dec). vm_compute. reflexivity.
    + split; [reflexivity | split; [| split]].
      * constructor; [| constructor; [apply dv_ax | constructor]].
        apply (derivable_b_spec Nat.eq_dec). vm_compute. reflexivity.
      * apply (derivable_b_spec Nat.eq_dec). vm_compute. reflexivity.
      * intros p. unfold ex1_theta, ex1_psi, ex1_c. simpl. natcase; simpl; lia.
    + intros [E (H1 & H2 & H3 & H4)].
      apply Forall_inv in H2. simpl in H2.
      assert (Hv : incl (var E) [2; 3]).
      { intros p Hp. apply (var_sig Nat.eq_dec) in Hp. specialize (H4 p).
        unfold ex1_theta, ex1_psi, ex1_c in H4. simpl in H4. revert H4.
        natcase; simpl; intros H4; try lia; subst; simpl; auto. }
      assert (HL : len E <= 2).
      { rewrite (len_sum Nat.eq_dec E [2; 3]); [| | exact Hv].
        - pose proof (H4 2) as B2. pose proof (H4 3) as B3.
          change (sig Nat.eq_dec 2 E + 0 <= 1) in B2.
          change (sig Nat.eq_dec 3 E + 0 <= 1) in B3.
          simpl. lia.
        - constructor; [simpl; intros [H | []]; discriminate |].
          constructor; [intros [] | constructor]. }
      destruct (len_le2 _ E HL) as [[p ->] | [(a & b & ->) | (a & b & ->)]].
      * assert (Hp : In p [2; 3]) by (apply Hv; simpl; auto).
        simpl in Hp. destruct Hp as [<- | [<- | []]];
          apply (derivable_b_spec Nat.eq_dec) in H2; vm_compute in H2; discriminate.
      * assert (Ha : In a [2; 3]) by (apply Hv; simpl; auto).
        assert (Hb : In b [2; 3]) by (apply Hv; simpl; auto).
        simpl in Ha, Hb.
        destruct Ha as [<- | [<- | []]]; destruct Hb as [<- | [<- | []]];
          apply (derivable_b_spec Nat.eq_dec) in H2; vm_compute in H2; discriminate.
      * assert (Ha : In a [2; 3]) by (apply Hv; simpl; auto).
        assert (Hb : In b [2; 3]) by (apply Hv; simpl; auto).
        simpl in Ha, Hb.
        destruct Ha as [<- | [<- | []]]; destruct Hb as [<- | [<- | []]];
          apply (derivable_b_spec Nat.eq_dec) in H2; vm_compute in H2; discriminate.
  - cbv zeta. split; apply (derivable_b_spec Nat.eq_dec); vm_compute; reflexivity.
Qed.

Theorem thin_interpolation : thin_interpolation_statement.
Proof.
  split; [| split].
  - intros Atom dec Phi Theta Psi C parts. apply lemma8_thin.
  - split; [| vm_compute; reflexivity].
    intros p. unfold ex1_theta, ex1_psi, ex1_c. simpl. natcase; simpl; lia.
  - intros Atom dec p. cbv zeta.
    assert (Hd : derivable ([] ++ [sl (at_ p) (at_ p)] ++ [at_ p]) (at_ p)).
    { exact (dv_slL [] [] [at_ p] (at_ p) (at_ p) (at_ p) (dv_ax _) (dv_ax _)). }
    split; [exact Hd | split; [| split]].
    + intros H. specialize (H p). revert H. simpl.
      destruct (dec p p) as [e | n]; [simpl; lia | contradiction].
    + split; [reflexivity | split; [| split; [exact Hd |]]].
      * constructor; [apply dv_ax | constructor].
      * intros q. simpl. destruct (dec q p); simpl; lia.
    + intros parts (H1 & H2 & H3 & H4).
      assert (G0 : glen dec (fgc [sl (at_ p) (at_ p)]) = 0).
      { change (fgc [sl (at_ p) (at_ p)]) with (([(p, true)] ++ winv [(p, true)]) ++ []).
        rewrite app_nil_r, (geq_winv_r dec [(p, true)]). reflexivity. }
      rewrite G0. destruct parts as [|pe parts]; [simpl in H1; discriminate |].
      cbn [map]. rewrite lenc_cons. pose proof (len_pos (snd pe)). lia.
Qed.

Theorem free_group : free_group_statement.
Proof.
  split; [| split; [| split]].
  - intros Atom dec. split; [| split].
    + intros u v. apply fgeq_iff.
    + intros w. apply red_reduced. apply red_norm.
    + intros w H. apply norm_red. apply red_reduced. exact H.
  - intros Atom dec u v w. apply lemma91.
  - intros Atom dec us. apply lemma9.
  - cbv zeta. split; vm_compute; lia.
Qed.

Theorem thin_complete : thin_complete_statement.
Proof.
  split.
  - intros Atom dec m Q G C. apply (lemma10 dec).
  - cbv zeta.
    assert (HF : Forall (TpP 2 (fun _ : nat => True)) chain5).
    { unfold chain5.
      repeat (apply Forall_cons; [split; [simpl; lia | intros; exact I] |]).
      apply Forall_nil. }
    assert (HC : TpP 2 (fun _ : nat => True) (at_ 5))
      by (split; [simpl; lia | intros; exact I]).
    assert (Hd : derivable chain5 (at_ 5))
      by (apply (derivable_b_spec Nat.eq_dec); vm_compute; reflexivity).
    assert (Ht : thin Nat.eq_dec chain5 (at_ 5)).
    { intros p. unfold chain5. simpl. natcase; simpl; lia. }
    split; [exact HF | split; [exact HC | split; [exact Hd | split; [exact Ht | split]]]].
    + intros (_ & (_ & _ & H) & _). vm_compute in H. lia.
    + apply (lemma10 Nat.eq_dec); assumption.
Qed.

Theorem cut_reduction : cut_reduction_statement.
Proof.
  split; [| split; [| split]].
  - intros Atom G C. apply relabel.
  - intros X Y h m Q G C. apply lcut_fmap.
  - intros Atom m Q G B. apply thm1.
  - intros Atom m Q G A. apply lemma21.
Qed.

Theorem grammar : grammar_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros T W R1 R2 H1 H2 St ts. apply lemma22; assumption.
  - intros T Atom g s m Q Hs Hg ts. apply thm2; assumption.
  - intros T Atom m Q A e. apply seq_rule_bounds.
  - intros T Atom dec g m alphabet qs. apply rule_list_spec.
  - intros T Atom dec g s alphabet. apply (grammar_exists dec).
Qed.

Theorem atlas_instances : atlas_instances_statement.
Proof.
  assert (Q4 : forall A : formula Fragment.prim, len A <= 4 ->
                 TpP 4 (fun _ : Fragment.prim => True) A)
    by (intros A H; split; [exact H | intros; exact I]).
  split; [| split].
  - cbv zeta.
    assert (Hs : TpP 4 (fun _ : Fragment.prim => True) Sf) by (apply Q4; simpl; lia).
    assert (Hlex : forall t B, In B (lex t) -> TpP 4 (fun _ : Fragment.prim => True) B).
    { intros t B HB. apply Q4. destruct t; simpl in HB; destruct HB as [<- | []]; simpl; lia. }
    split.
    + apply (thm2 lex 4 _ Sf Hs Hlex).
      exists [sl (sl Sf (bs NPf Sf)) Nf; Nf; bs NPf Sf]. split.
      * constructor; [left; reflexivity |]. constructor; [left; reflexivity |].
        constructor; [left; reflexivity | constructor].
      * exact DecisionExamples.every_man_walks.
    + intros H. apply (thm2 lex 4 _ Sf Hs Hlex) in H. destruct H as (Bs & HB & Hd).
      inversion HB as [|? B1 ? Bs1 HB1 HB']; subst.
      inversion HB' as [|? B2 ? Bs2 HB2 HB'']; subst. inversion HB''; subst.
      simpl in HB1, HB2. destruct HB1 as [<- | []]. destruct HB2 as [<- | []].
      exact (DecisionExamples.walks_john_rejected Hd).
  - cbv zeta. split; [| split].
    + split; [reflexivity | split; [| split]].
      * constructor; [apply dv_ax | constructor; [apply dv_ax | constructor]].
      * apply (derivable_b_spec pdec). vm_compute. reflexivity.
      * intros p. destruct p; vm_compute; lia.
    + intros [E (H1 & H2 & H3 & H4)]. apply Forall_inv in H2. simpl in H2.
      pose proof (H4 Fragment.NP) as B1. pose proof (H4 Fragment.N) as B2.
      pose proof (H4 Fragment.S) as B3.
      change (sig pdec Fragment.NP E + 0 <= 1) in B1.
      change (sig pdec Fragment.N E + 0 <= 1) in B2.
      change (sig pdec Fragment.S E + 0 <= 0) in B3.
      assert (HL : len E <= 2).
      { rewrite (len_sum pdec E [Fragment.NP; Fragment.N; Fragment.S]).
        - simpl. lia.
        - constructor; [simpl; intros [H | [H | []]]; discriminate |].
          constructor; [simpl; intros [H | []]; discriminate |].
          constructor; [intros [] | constructor].
        - intros p _. destruct p; simpl; auto. }
      destruct (len_le2 _ E HL) as [[p ->] | [(a & b & ->) | (a & b & ->)]].
      * destruct p; apply (derivable_b_spec pdec) in H2; vm_compute in H2; discriminate.
      * destruct a, b; apply (derivable_b_spec pdec) in H2; vm_compute in H2; discriminate.
      * destruct a, b; apply (derivable_b_spec pdec) in H2; vm_compute in H2; discriminate.
    + exists [NPf; Nf; bs Nf (bs NPf Sf)]. split; [| reflexivity].
      split; [apply Q4; simpl; lia |].
      split; [| apply (derivable_b_spec pdec); vm_compute; reflexivity].
      split; [discriminate | split; [| simpl; lia]].
      repeat (apply Forall_cons; [apply Q4; simpl; lia |]). apply Forall_nil.
  - split; [vm_compute; reflexivity |].
    assert (Hall : forall t : wd, In t [John; walks; every; man])
      by (intros []; simpl; auto).
    assert (Hspec := rule_list_spec pdec lex0 2 [John; walks; every; man]
                       [Fragment.NP; Fragment.S] Hall).
    assert (Hs : TpP 2 (fun p => In p [Fragment.NP; Fragment.S]) Sf)
      by (split; [simpl; lia | intros p Hp; simpl in Hp; simpl; intuition]).
    assert (Hlex : forall t B, In B (lex0 t) ->
                     TpP 2 (fun p => In p [Fragment.NP; Fragment.S]) B).
    { intros t B HB. destruct t; simpl in HB; try contradiction;
        destruct HB as [<- | []];
        (split; [simpl; lia | intros p Hp; simpl in Hp; simpl; intuition]). }
    split.
    + unfold rules0. apply Hspec. right. exists [NPf; bs NPf Sf]. split; [| reflexivity].
      split; [exact Hs | split; [| exact DecisionExamples.john_walks]].
      split; [discriminate | split; [| simpl; lia]].
      apply Forall_cons; [apply (Hlex John); left; reflexivity |].
      apply Forall_cons; [apply (Hlex walks); left; reflexivity | apply Forall_nil].
    + cbv zeta.
      assert (Heq : forall ts, cfl (fun X e => In (X, e) rules0) Sf ts <->
                               atlas_lang lex0 Sf ts).
      { intros ts. rewrite (thm2 lex0 2 _ Sf Hs Hlex ts). unfold cfl, rules0.
        split; intros [Hne H]; (split; [exact Hne |]); revert H; apply rw_mono;
          intros X e K; apply (Hspec X e); exact K. }
      split.
      * apply Heq. exists [NPf; bs NPf Sf]. split; [| exact DecisionExamples.john_walks].
        constructor; [left; reflexivity |]. constructor; [left; reflexivity | constructor].
      * intros H. apply Heq in H. destruct H as (Bs & HB & Hd).
        inversion HB as [|? B1 ? Bs1 HB1 HB']; subst.
        inversion HB' as [|? B2 ? Bs2 HB2 HB'']; subst. inversion HB''; subst.
        simpl in HB1, HB2. destruct HB1 as [<- | []]. destruct HB2 as [<- | []].
        exact (DecisionExamples.walks_john_rejected Hd).
Qed.

Print Assumptions calculus_invariants.
Print Assumptions interpolation.
Print Assumptions thin_interpolation.
Print Assumptions free_group.
Print Assumptions thin_complete.
Print Assumptions cut_reduction.
Print Assumptions grammar.
Print Assumptions atlas_instances.
