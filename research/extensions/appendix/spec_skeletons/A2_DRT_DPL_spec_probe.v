(* ========================================================================== *)
(*  A2_DRT_DPL_spec_probe.v  --  BOUNDED FEASIBILITY PROBE (scratch)           *)
(*  Companion of A2_DRT_DPL_spec.v.  14 November 2026.                         *)
(* ========================================================================== *)
(*
   STATUS.  Scratch evidence for a selection decision.  NOT a delivered
   formalization, not reviewed, not part of the Atlas.  Outcomes are to be
   reported as "proved in scratch probe", "counterexample found" or "attempt
   abandoned - not evidence against".

   CONTENT
     (iii) one attempt at the central generic lemma ([GS91] Fact 25) with the
           list lemmas it needs; corollaries by instantiation.
     (i)   the candidates evaluated on concrete examples (DPL.v's models).
     (ii)  refutation attempts and the negative tests.
   No Axiom, Parameter, Admitted or admit.
*)

Require Import List Arith Bool Setoid.
Import ListNotations.
Require Import dynamic.DPL.
Require Import a2spec.A2_DRT_DPL_spec.

(* ========================================================================== *)
(*  (iii) The central generic lemma: one attempt                              *)
(* ========================================================================== *)

(* Induction principle for the nested mutual type cond/drs (the automatically
   generated one gives no hypothesis for the members of the condition list). *)
Section CondDrsInd.
  Variable Σ : signature.
  Variables (P : cond Σ -> Prop) (Q : drs Σ -> Prop).
  Hypothesis Hatom : forall R ts, P (CAtom R ts).
  Hypothesis Heq   : forall t1 t2, P (CEq t1 t2).
  Hypothesis Hneg  : forall K, Q K -> P (CNeg K).
  Hypothesis Hor   : forall K1 K2, Q K1 -> Q K2 -> P (COr K1 K2).
  Hypothesis Himp  : forall K1 K2, Q K1 -> Q K2 -> P (CImp K1 K2).
  Hypothesis Hbox  : forall xs cs, Forall P cs -> Q (Box xs cs).

  Fixpoint cond_ind' (c : cond Σ) : P c :=
    match c with
    | CAtom R ts => Hatom R ts
    | CEq t1 t2  => Heq t1 t2
    | CNeg K     => Hneg K (drs_ind' K)
    | COr K1 K2  => Hor K1 K2 (drs_ind' K1) (drs_ind' K2)
    | CImp K1 K2 => Himp K1 K2 (drs_ind' K1) (drs_ind' K2)
    end
  with drs_ind' (K : drs Σ) : Q K :=
    match K with
    | Box xs cs =>
        Hbox xs cs
          ((fix go (l : list (cond Σ)) : Forall P l :=
              match l with
              | []      => Forall_nil P
              | c :: l' => Forall_cons c (cond_ind' c) (go l')
              end) cs)
    end.
End CondDrsInd.

(* An existential prefix is a block update followed by the body. *)
Lemma sem_exs : forall Σ (M : model Σ) xs (φ : form Σ) (g h : G M),
  sem M (exs xs φ) g h <-> exists k, difs xs k g /\ sem M φ k h.
Proof.
  intros Σ M xs φ; induction xs as [| x xs IH]; intros g h.
  - simpl; split.
    + intro H; exists g; split; [reflexivity | exact H].
    + intros [k [E H]]; subst k; exact H.
  - split.
    + intros [k1 [Hd H]].
      destruct (proj1 (IH k1 h) H) as [k [Hk Hs]].
      exists k; split; [exists k1; split; assumption | exact Hs].
    + intros [k [[k1 [Hd Hk]] Hs]].
      exists k1; split; [exact Hd |].
      apply (proj2 (IH k1 h)); exists k; split; assumption.
Qed.

(* The added top formula denotes the identity relation. *)
Lemma sem_top : forall Σ (M : model Σ) (g h : G M),
  sem M dpl_top g h <-> h = g.
Proof.
  intros Σ M g h; split.
  - intros [E _]; exact E.
  - intro E; subst h; split; [reflexivity |].
    intros k _; exists k; split; reflexivity.
Qed.

(* A conjunction of translated conditions is a test at a single point. *)
Lemma sem_conjs : forall Σ (M : model Σ) (cs : list (cond Σ)),
  Forall (fun c => forall g h : G M,
            sem M (tr_c c) g h <-> (h = g /\ csem M c g)) cs ->
  forall k h : G M,
    sem M (conjs (map tr_c cs)) k h <->
    (h = k /\ all_at (fun c => csem M c h) cs).
Proof.
  intros Σ M cs HF; induction HF as [| c cs Hc HF IH]; intros k h.
  - split.
    + intro H; split; [apply (proj1 (sem_top Σ M k h)); exact H | exact I].
    + intros [E _]; apply (proj2 (sem_top Σ M k h)); exact E.
  - destruct cs as [| c' cs'].
    + split.
      * intro H; destruct (proj1 (Hc k h) H) as [E Hck]; subst h.
        split; [reflexivity | split; [exact Hck | exact I]].
      * intros [E [Hck _]]; subst h.
        apply (proj2 (Hc k k)); split; [reflexivity | exact Hck].
    + split.
      * intros [m [H1 H2]].
        destruct (proj1 (Hc k m) H1) as [E Hck]; subst m.
        destruct (proj1 (IH k h) H2) as [E Hall]; subst h.
        split; [reflexivity | split; [exact Hck | exact Hall]].
      * intros [E [Hck Hall]]; subst h.
        exists k; split.
        -- apply (proj2 (Hc k k)); split; [reflexivity | exact Hck].
        -- apply (proj2 (IH k k)); split; [reflexivity | exact Hall].
Qed.

(* [GS91] Fact 25, both clauses, clause 1 in its relational form (A3). *)
Theorem probe_fact25 : forall Σ (M : model Σ),
  (forall (c : cond Σ) (g h : G M),
     sem M (tr_c c) g h <-> (h = g /\ csem M c g)) /\
  (forall K : drs Σ, rel_eq (dsem M K) (sem M (tr_d K))).
Proof.
  intros Σ M.
  set (P := fun c : cond Σ =>
              forall g h : G M, sem M (tr_c c) g h <-> (h = g /\ csem M c g)).
  set (Q := fun K : drs Σ => rel_eq (dsem M K) (sem M (tr_d K))).
  assert (Hatom : forall R ts, P (CAtom R ts)).
  { intros R ts g h; split; intros [E H]; subst h; split;
      solve [reflexivity | exact H]. }
  assert (Heq : forall t1 t2, P (CEq t1 t2)).
  { intros t1 t2 g h; split; intros [E H]; subst h; split;
      solve [reflexivity | exact H]. }
  assert (Hneg : forall K, Q K -> P (CNeg K)).
  { intros K HK g h; split; intros [E Hn]; subst h;
      (split; [reflexivity |]); intros [k Hk]; apply Hn; exists k.
    - apply (proj1 (HK g k)); exact Hk.
    - apply (proj2 (HK g k)); exact Hk. }
  assert (Hor : forall K1 K2, Q K1 -> Q K2 -> P (COr K1 K2)).
  { intros K1 K2 H1 H2 g h; split; intros [E [k [Hk | Hk]]]; subst h;
      (split; [reflexivity |]); exists k.
    - left;  apply (proj2 (H1 g k)); exact Hk.
    - right; apply (proj2 (H2 g k)); exact Hk.
    - left;  apply (proj1 (H1 g k)); exact Hk.
    - right; apply (proj1 (H2 g k)); exact Hk. }
  assert (Himp : forall K1 K2, Q K1 -> Q K2 -> P (CImp K1 K2)).
  { intros K1 K2 H1 H2 g h; split; intros [E HC]; subst h;
      (split; [reflexivity |]); intros m Hm.
    - destruct (HC m (proj1 (H1 g m) Hm)) as [j Hj].
      exists j; apply (proj2 (H2 m j)); exact Hj.
    - destruct (HC m (proj2 (H1 g m) Hm)) as [j Hj].
      exists j; apply (proj1 (H2 m j)); exact Hj. }
  assert (Hbox : forall xs cs, Forall P cs -> Q (Box xs cs)).
  { intros xs cs HF g h; split.
    - intros [Hd Hall].
      apply (proj2 (sem_exs Σ M xs _ g h)).
      exists h; split; [exact Hd |].
      apply (proj2 (sem_conjs Σ M cs HF h h)); split; [reflexivity | exact Hall].
    - intro H.
      destruct (proj1 (sem_exs Σ M xs _ g h) H) as [k [Hd Hs]].
      destruct (proj1 (sem_conjs Σ M cs HF k h) Hs) as [E Hall]; subst h.
      split; assumption. }
  split.
  - exact (cond_ind' Σ P Q Hatom Heq Hneg Hor Himp Hbox).
  - exact (drs_ind' Σ P Q Hatom Heq Hneg Hor Himp Hbox).
Qed.

(* Corollaries by instantiation: the Part A candidates of the skeleton. *)
Theorem probe_A2 : drt_dpl_drs_statement.
Proof. intros Σ M K; exact (proj2 (probe_fact25 Σ M) K). Qed.

Theorem probe_A3 : drt_dpl_cond_test_statement.
Proof. intros Σ M c g h; exact (proj1 (probe_fact25 Σ M) c g h). Qed.

Theorem probe_A1 : drt_dpl_cond_statement.
Proof.
  intros Σ M c g; split.
  - intro H; exists g; apply (proj2 (probe_A3 Σ M c g g)); split;
      [reflexivity | exact H].
  - intros [h H]; exact (proj2 (proj1 (probe_A3 Σ M c g h) H)).
Qed.

Theorem probe_A4 : drt_dpl_truth_statement.
Proof.
  intros Σ M K g; split; intros [h H]; exists h.
  - apply (proj1 (probe_A2 Σ M K g h)); exact H.
  - apply (proj2 (probe_A2 Σ M K g h)); exact H.
Qed.

Theorem probe_A0 : drt_dpl_positive_statement.
Proof. intros Σ M K _ g h; exact (probe_A2 Σ M K g h). Qed.

(* ========================================================================== *)
(*  (i) Concrete examples                                                     *)
(* ========================================================================== *)

(* The standard dynamic pair <g0,h1> of DPL.v, on both sides. *)
Example probe_K_px_qx_g0_h1 : dsem M_bool K_px_qx g0 h1.
Proof.
  split.
  - exists h1; split; [apply dif_upd | reflexivity].
  - split; [exact h1_0 | split; [exact h1_0 | exact I]].
Qed.

Example probe_tr_K_px_qx_g0_h1 : sem M_bool (tr_d K_px_qx) g0 h1.
Proof.
  exists h1; split; [apply dif_upd |].
  exists h1; split; (split; [reflexivity | exact h1_0]).
Qed.

(* B4a. *)
Theorem probe_referent_under_negation : referent_under_negation_statement.
Proof.
  split.
  - exists h1; exact probe_K_px_qx_g0_h1.
  - intros [h [E [_ [HQ _]]]].
    simpl in E; subst h.
    simpl in HQ; discriminate HQ.
Qed.

(* B5a. *)
Theorem probe_referent_in_antecedent : referent_in_antecedent_statement.
Proof.
  split.
  - exists h1; split; [reflexivity |].
    split; [| split; [exact h1_0 | exact I]].
    intros m [[k [Hd E]] [HP _]]; simpl in E; subst k.
    exists m; split; [reflexivity | split; [exact HP | exact I]].
  - intros [h [E [_ [HQ _]]]].
    simpl in E; subst h.
    simpl in HQ; discriminate HQ.
Qed.

(* B6a. *)
Theorem probe_reuse_changes_truth : reuse_changes_truth_statement.
Proof.
  split.
  - intros [h [_ [HP [HC _]]]].
    (* reassign x to false: the antecedent [x][Qx] is verified *)
    destruct (HC (upd h 0 false)) as [k [E [HP' _]]].
    + split; [exists (upd h 0 false); split; [apply dif_upd | reflexivity] |].
      split; [simpl; rewrite upd_eq; reflexivity | exact I].
    + simpl in E; subst k.
      simpl in HP'; rewrite upd_eq in HP'; discriminate HP'.
  - exists (upd g0 0 true); split.
    + exists (upd g0 0 true); split; [apply dif_upd | reflexivity].
    + split; [simpl; rewrite upd_eq; reflexivity |].
      split; [| exact I].
      intros m [[k [Hd E]] _]; simpl in E; subst k.
      exists m; split; [reflexivity |].
      split; [| exact I].
      simpl.
      rewrite (Hd 0); [rewrite upd_eq; reflexivity | discriminate].
Qed.

(* B7: the anaphora example. *)
Theorem probe_anaphora_translation_equiv : anaphora_translation_equiv_statement.
Proof.
  intros M g h; split.
  - intros [k [Hd [m [Hman [m' [Hwalk Htalk]]]]]].
    exists m'; split; [| exact Htalk].
    exists k; split; [exact Hd |].
    exists m; split; assumption.
  - intros [m' [[k [Hd [m [Hman Hwalk]]]] Htalk]].
    exists k; split; [exact Hd |].
    exists m; split; [exact Hman |].
    exists m'; split; assumption.
Qed.

Theorem probe_anaphora_outputs : anaphora_outputs_statement.
Proof.
  intros Dm d0 Mn Wk Tk g h; split.
  - intros [[k [Hd E]] [H1 [H2 [H3 _]]]].
    simpl in E; subst k.
    split; [exact Hd | split; [exact H1 | split; [exact H2 | exact H3]]].
  - intros [Hd [H1 [H2 H3]]].
    split; [exists h; split; [exact Hd | reflexivity] |].
    split; [exact H1 | split; [exact H2 | split; [exact H3 | exact I]]].
Qed.

Theorem probe_anaphora_dpl_agreement : anaphora_dpl_agreement_statement.
Proof.
  intros Dm d0 Mn Wk Tk.
  eapply rel_eq_trans; [apply probe_A2 |].
  apply probe_anaphora_translation_equiv.
Qed.

(* B8: the donkey DRS has the truth conditions DPL.v proves for dk2. *)
Theorem probe_donkey_truth : donkey_truth_statement.
Proof.
  intros Dm d0 Fa Dk Ow Bt g; split.
  - intros [h [E [HC _]]] a b HFa HDb HOw.
    simpl in E; subst h.
    destruct (HC (upd (upd g 0 a) 1 b)) as [k [E [HB _]]].
    + split.
      * exists (upd g 0 a); split; [apply dif_upd |].
        exists (upd (upd g 0 a) 1 b); split; [apply dif_upd | reflexivity].
      * split; [exact HFa | split; [exact HDb | split; [exact HOw | exact I]]].
    + simpl in E; subst k; exact HB.
  - intro Hall.
    exists g; split; [reflexivity |].
    split; [| exact I].
    intros m [_ [HF [HD [HO _]]]].
    exists m; split; [reflexivity |].
    split; [exact (Hall _ _ HF HD HO) | exact I].
Qed.

Corollary probe_donkey_matches_dk2 :
  forall (Dm : Type) (d0 : Dm) (Fa Dk : Dm -> Prop) (Ow Bt : Dm -> Dm -> Prop)
         (g : G (M_dk Dm d0 Fa Dk Ow Bt)),
    drs_true (M_dk Dm d0 Fa Dk Ow Bt) K_dk2 g <->
    true_wrt (M_dk Dm d0 Fa Dk Ow Bt) dk2 g.
Proof.
  intros Dm d0 Fa Dk Ow Bt g.
  rewrite (probe_donkey_truth Dm d0 Fa Dk Ow Bt g).
  symmetry; apply dk2_truth.
Qed.

(* ========================================================================== *)
(*  (ii) Refutation attempts and negative tests                               *)
(* ========================================================================== *)

(* B9 (a): a misplaced quantifier is detected. *)
Theorem probe_misplaced_quantifier : misplaced_quantifier_statement.
Proof.
  intro He.
  destruct (proj1 (He g0 h1) probe_K_px_qx_g0_h1) as [k [[E HP] _]].
  subst k; simpl in HP; discriminate HP.
Qed.

(* B9 (b): same truth conditions, different outputs. *)
Theorem probe_outputs_stronger_than_truth : outputs_stronger_than_truth_statement.
Proof.
  assert (Hsem : forall g : G M_bool,
            sem M_bool (tr_d K_px_qx) g (upd g 0 true)).
  { intro g.
    exists (upd g 0 true); split; [apply dif_upd |].
    exists (upd g 0 true); split;
      (split; [reflexivity | simpl; rewrite upd_eq; reflexivity]). }
  split.
  - intro g; split.
    + intros _.
      exists g; split; [reflexivity |].
      intros [k [E Hn]]; subst k.
      apply Hn; exists (upd g 0 true); apply Hsem.
    + intros _.
      exists (upd g 0 true).
      apply (proj2 (probe_A2 Σ_ex M_bool K_px_qx g (upd g 0 true))); apply Hsem.
  - intro He.
    apply (neg_fails_g0_h1 (¬' (tr_d K_px_qx))%dpl).
    apply (proj1 (He g0 h1)); exact probe_K_px_qx_g0_h1.
Qed.

(* Reverse direction.  Trying to refute C2 means looking for a DRS with the
   meaning of Qx /\ exists x Px in M_boolQ.  The search is closed by C1:
   every DRS meaning is output-reflexive, and that meaning is not. *)
Lemma difs_refl : forall (D : Type) (xs : list Var) (h : Assign D), difs xs h h.
Proof.
  intros D xs; induction xs as [| x xs IH]; intro h.
  - reflexivity.
  - exists h; split; [apply dif_refl | apply IH].
Qed.

Theorem probe_C1 : drs_output_reflexive_statement.
Proof.
  intros Σ M [xs cs] g h [_ Hall]; split; [apply difs_refl | exact Hall].
Qed.

Theorem probe_C2 : dpl_not_drs_expressible_statement.
Proof.
  intros K He.
  assert (H1 : dsem M_boolQ K g0 h1)
    by (apply (proj2 (He g0 h1)); exact qx_ex_g0_h1).
  assert (H2 : dsem M_boolQ K h1 h1)
    by (exact (probe_C1 Σ_ex M_boolQ K g0 h1 H1)).
  destruct (proj1 (He h1 h1) H2) as [m [[E HQ] _]].
  subst m; simpl in HQ; rewrite h1_0 in HQ; discriminate HQ.
Qed.

(* C3 on the formula of C2, one true and one false instance: the candidate
   translation d2k agrees with DPL truth at g0 (true) and at h1 (false). *)
Example probe_C3_instance_true :
  drs_true M_boolQ (d2k (Qx ∧' (∃' 0 , Px))%dpl []) g0 /\
  true_wrt M_boolQ (Qx ∧' (∃' 0 , Px))%dpl g0.
Proof.
  split.
  - exists g0; split; [reflexivity |].
    split; [reflexivity |].
    split; [| exact I].
    intros m [E _]; simpl in E; subst m.
    exists h1; split.
    + exists h1; split; [apply dif_upd | reflexivity].
    + split; [exact h1_0 | exact I].
  - exists h1; exact qx_ex_g0_h1.
Qed.

Example probe_C3_instance_false :
  ~ drs_true M_boolQ (d2k (Qx ∧' (∃' 0 , Px))%dpl []) h1 /\
  ~ true_wrt M_boolQ (Qx ∧' (∃' 0 , Px))%dpl h1.
Proof.
  split.
  - intros [h [E [HQ _]]].
    simpl in E; subst h.
    simpl in HQ; rewrite h1_0 in HQ; discriminate HQ.
  - intros [h [m [[E HQ] _]]].
    subst m; simpl in HQ; rewrite h1_0 in HQ; discriminate HQ.
Qed.

(* C4: the source's second illustration has a meaning-equivalent DRS. *)
Theorem probe_second_example_expressible : second_example_expressible_statement.
Proof.
  intros M g h; split.
  - intros [[k [Hd E]] [HQ [HC _]]].
    simpl in E; subst k.
    destruct (HC h (conj eq_refl I)) as [m [[k [Hdm E]] [HP _]]].
    simpl in E; subst k.
    exists m; split.
    + exists m; split; [| split; [reflexivity | exact HP]].
      eapply dif_trans; [exact Hdm | exact Hd].
    + exists h; split; [apply dif_sym; exact Hdm | split; [reflexivity | exact HQ]].
  - intros [k [[k1 [Hd1 [E1 HP]]] [k2 [Hd2 [E2 HQ]]]]].
    subst k1 k2.
    split.
    + exists h; split; [| reflexivity].
      eapply dif_trans; [exact Hd2 | exact Hd1].
    + split; [exact HQ | split; [| exact I]].
      intros m [E _]; simpl in E; subst m.
      exists k; split.
      * exists k; split; [apply dif_sym; exact Hd2 | reflexivity].
      * split; [exact HP | exact I].
Qed.

(* Part D boundaries. *)
Theorem probe_freshness_needed : freshness_needed_statement.
Proof.
  split.
  - (* the partial embedding x |-> true verifies K_reuse from the empty one *)
    exists (fun v => if Nat.eqb v 0 then Some true else None).
    split.
    + split.
      * intros v d H; discriminate H.
      * intro v; destruct (Nat.eqb_spec v 0) as [E | Hne]; split.
        -- intros _; right; left; symmetry; exact E.
        -- intros _ H; discriminate H.
        -- intro H; exfalso; apply H; reflexivity.
        -- intros [H | [H | []]];
             [exfalso; apply H; reflexivity | exfalso; apply Hne; symmetry; exact H].
    + split; [exists [true]; split; reflexivity |].
      split; [| exact I].
      intros m [[Hext _] [[ds [Hds HQ]] _]].
      exfalso.
      assert (Em : m 0 = Some true) by (apply Hext; reflexivity).
      simpl in Hds; rewrite Em in Hds.
      destruct ds as [| d [| d' ds']]; try discriminate Hds.
      injection Hds as Hd; subst d.
      simpl in HQ; discriminate HQ.
  - exact (proj1 probe_reuse_changes_truth).
Qed.

Theorem probe_reuse_at_input : reuse_at_input_statement.
Proof.
  split.
  - exists (upd h1 0 false); split.
    + exists (upd h1 0 false); split; [apply dif_upd | reflexivity].
    + split; [simpl; rewrite upd_eq; reflexivity | exact I].
  - intros [h [[Hext _] [[ds [Hds HQ]] _]]].
    assert (Eh : h 0 = Some true) by (apply Hext; reflexivity).
    simpl in Hds; rewrite Eh in Hds.
    destruct ds as [| d [| d' ds']]; try discriminate Hds.
    injection Hds as Hd; subst d.
    simpl in HQ; discriminate HQ.
Qed.

Theorem probe_properness_needed : properness_needed_statement.
Proof.
  split.
  - exists h1; split; [reflexivity | split; [exact h1_0 | exact I]].
  - intros [h [[_ Hdom] [[ds [Hds _]] _]]].
    assert (Eh : h 0 = None).
    { destruct (h 0) eqn:E; [| reflexivity].
      exfalso.
      assert (Hne : h 0 <> None) by (rewrite E; discriminate).
      destruct (proj1 (Hdom 0) Hne) as [H | []].
      apply H; reflexivity. }
    simpl in Hds; rewrite Eh in Hds.
    destruct ds as [| d ds']; discriminate Hds.
Qed.

(* One instance of D1, left to right: a partial verifying embedding of
   [x][Px,Qx] from the empty one, and the total output it restricts. *)
Example probe_D1_instance :
  let hp : PAssign (dom M_bool) :=
    fun v => if Nat.eqb v 0 then Some true else None in
  pdsem M_bool K_px_qx pempty hp /\
  pdom_is ([] ++ universe K_px_qx) hp /\
  dsem M_bool K_px_qx g0 h1 /\ textends h1 hp.
Proof.
  intro hp.
  assert (Hdom : forall v, hp v <> None <-> In v [0]).
  { intro v; unfold hp; destruct (Nat.eqb_spec v 0) as [E | Hne]; split.
    - intros _; left; symmetry; exact E.
    - intros _ H; discriminate H.
    - intro H; exfalso; apply H; reflexivity.
    - intros [H | []]; exfalso; apply Hne; symmetry; exact H. }
  split; [| split; [exact Hdom | split; [exact probe_K_px_qx_g0_h1 |]]].
  - split.
    + split.
      * intros v d H; discriminate H.
      * intro v; split.
        -- intro H; right; apply (proj1 (Hdom v)); exact H.
        -- intros [H | H]; [exfalso; apply H; reflexivity |
                            apply (proj2 (Hdom v)); exact H].
    + split; [exists [true]; split; reflexivity |].
      split; [exists [true]; split; reflexivity | exact I].
  - intros v d; unfold hp; destruct (Nat.eqb_spec v 0) as [E | Hne]; intro H.
    + subst v; injection H as H; subst d; exact h1_0.
    + discriminate H.
Qed.

(* ========================================================================== *)
(*  Assumption reports                                                        *)
(* ========================================================================== *)
Print Assumptions probe_fact25.
Print Assumptions probe_A0.
Print Assumptions probe_A1.
Print Assumptions probe_A2.
Print Assumptions probe_A3.
Print Assumptions probe_A4.
Print Assumptions probe_referent_under_negation.
Print Assumptions probe_referent_in_antecedent.
Print Assumptions probe_reuse_changes_truth.
Print Assumptions probe_anaphora_translation_equiv.
Print Assumptions probe_anaphora_outputs.
Print Assumptions probe_anaphora_dpl_agreement.
Print Assumptions probe_donkey_truth.
Print Assumptions probe_donkey_matches_dk2.
Print Assumptions probe_misplaced_quantifier.
Print Assumptions probe_outputs_stronger_than_truth.
Print Assumptions probe_C1.
Print Assumptions probe_C2.
Print Assumptions probe_C3_instance_true.
Print Assumptions probe_C3_instance_false.
Print Assumptions probe_second_example_expressible.
Print Assumptions probe_freshness_needed.
Print Assumptions probe_reuse_at_input.
Print Assumptions probe_properness_needed.
Print Assumptions probe_D1_instance.
