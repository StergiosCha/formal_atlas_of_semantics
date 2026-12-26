(* CdrtBridge.v -- statement 8, the bridge to the Atlas file
   atlas/dynamic/DRT_to_DPL.v, with its proof.  It is kept apart from
   CdrtSpec.v and CdrtProofs.v because DRT_to_DPL.v imports DPL.v, which
   loads classical logic and functional extensionality; coqchk therefore
   lists those two axioms for this file.  The proof below does not use
   them (see Print Assumptions at the end).

   Source: R. Muskens (1996), "Combining Montague Semantics and Discourse
   Representation", III.1-III.3, pp. 11-15: boxes are relations between
   states, and states stand to registers as assignments to variables.

   Atlas definitions used as they are (pinned at bbd0721):
     atlas/dynamic/DPL.v         signature, model, term, tval, M_boolQ,
                                 Sigma_ex, Sigma_dk, M_dk
     atlas/dynamic/DRT_to_DPL.v  drs, cond, verifies, csat, true_drs, same,
                                 merge, K_P, K_Q, K_dk2, drs_dk2_truth,
                                 verifies_same, csat_same, drs_cond_ind *)

From Coq Require Import List Arith.
Import ListNotations.
Require dynamic.DPL dynamic.DRT_to_DPL.
From CDRT Require Import CdrtSpec CdrtProofs.

Module L := dynamic.DPL.
Module A := dynamic.DRT_to_DPL.

Section Embedding.
Context {Sg : L.signature}.

(* Ours.  An Atlas term as a discourse referent: variable n is the
   unspecific referent u_n, a constant is a name. *)
Definition emb_t (t : L.term Sg) : dref (L.Const Sg) :=
  match t with L.TVar n => U n | L.TCon c => Nm c end.

(* Ours.  An Atlas DRS as a box of the paper.  The Atlas syntax has no
   sequencing, so the image contains no BSeq. *)
Fixpoint emb (K : A.drs Sg) : box (L.Const Sg) (L.Pred Sg) :=
  match K with A.Box us cs => BBox us (map emb_c cs) end
with emb_c (c : A.cond Sg) : cond (L.Const Sg) (L.Pred Sg) :=
  match c with
  | A.CAtom R ts => CRel R (map emb_t ts)
  | A.CEq t t' => CIs (emb_t t) (emb_t t')
  | A.CNeg K => CNot (emb K)
  | A.CImp K1 K2 => CImpl (emb K1) (emb K2)
  | A.COr K1 K2 => CDisj (emb K1) (emb K2)
  end.

(* Ours.  The first-order part of an Atlas model, and the Atlas model of
   a frame (an Atlas model records an element of its domain). *)
Definition fom_of (M : L.model Sg) : fom (L.Const Sg) (L.Pred Sg) :=
  {| dom := L.dom M; cst := L.F_con M; itp := L.F_pred M |}.

Definition amodel (F : frame (L.Const Sg) (L.Pred Sg)) (d0 : dom F) : L.model Sg :=
  L.Build_model Sg (dom F) d0 (cst F) (itp F).

End Embedding.

(* Statement 8.  Bridge to atlas/dynamic/DRT_to_DPL.v (ours; the reading
   of a box as a relation between states is III.1-III.3, pp. 11-15).
   (a) Preserved, in every frame with AX1-AX4.  A transition of the
       embedded box is an Atlas verification between the assignments read
       off the two states; an Atlas verification from the assignment of a
       state is matched by a transition, up to the Atlas relation "same";
       truth in a state is Atlas truth with respect to its assignment.
   (b) In the frame of total assignments the two relations are the same.
   (c) The paper's sequencing against the Atlas "merge": under the proviso
       of the Merging Lemma (p. 8) the sequence of two embedded boxes is
       true iff the Atlas merge is.
   (d) Separating example, with the Atlas boxes K_P, K_Q and the Atlas
       model M_boolQ: without the proviso the sequence is true and the
       Atlas merge is not.
   (e) An instance: the Atlas donkey box K_dk2, embedded, has the Atlas
       truth conditions in the frame of total assignments. *)
Definition drt_bridge_statement : Prop :=
  (forall (Sg : L.signature) (F : frame (L.Const Sg) (L.Pred Sg)) (d0 : dom F),
     AX F ->
     forall (K : A.drs Sg) (i : St F),
       (forall j, bsem F (emb K) i j ->
                  A.verifies (amodel F d0) K (asg F i) (asg F j)) /\
       (forall g, A.verifies (amodel F d0) K (asg F i) g ->
                  exists j, bsem F (emb K) i j /\ A.same (amodel F d0) g (asg F j)) /\
       (btrue F (emb K) i <-> A.true_drs (amodel F d0) K (asg F i))) /\
  (forall (Sg : L.signature) (M : L.model Sg) (K : A.drs Sg) (f g : L.G M),
     bsem (std_frame (fom_of M)) (emb K) f g <-> A.verifies M K f g) /\
  (forall (Sg : L.signature) (F : frame (L.Const Sg) (L.Pred Sg)) (d0 : dom F),
     AX F ->
     forall (us us' : list nat) (cs cs' : list (A.cond Sg)),
       (forall n c, In n us' -> In c cs -> ~ occC n (emb_c c)) ->
       forall i : St F,
         btrue F (BSeq (emb (A.Box us cs)) (emb (A.Box us' cs'))) i <->
         A.true_drs (amodel F d0) (A.merge (A.Box us cs) (A.Box us' cs')) (asg F i)) /\
  (btrue (std_frame (fom_of L.M_boolQ)) (BSeq (emb A.K_P) (emb A.K_Q)) (fun _ => true) /\
   ~ A.true_drs L.M_boolQ (A.merge A.K_P A.K_Q) (fun _ => true)) /\
  (forall (Dm : Type) (d0 : Dm) (Fa Dk : Dm -> Prop) (Ow Bt : Dm -> Dm -> Prop)
          (i : nat -> Dm),
     btrue (std_frame (fom_of (L.M_dk Dm d0 Fa Dk Ow Bt))) (emb A.K_dk2) i <->
     (forall a b, Fa a -> Dk b -> Ow a b -> Bt a b)).

(* ------------------------------------------------------------------ *)
(* Proof.                                                              *)
(* ------------------------------------------------------------------ *)
Section BridgeProof.
Context {Sg : L.signature} (F : frame (L.Const Sg) (L.Pred Sg)) (d0 : dom F).
Hypothesis HAX : AX F.
Let M := amodel F d0.

Lemma emb_t_val : forall (t : L.term Sg) (j : St F),
  val F (emb_t t) j = L.tval M (asg F j) t.
Proof.
  destruct HAX as [_ [_ [_ A4]]]. intros [n|c] j; [reflexivity | apply A4].
Qed.

Lemma bridge_ind :
  (forall K : A.drs Sg, forall i : St F,
     (forall j, bsem F (emb K) i j -> A.verifies M K (asg F i) (asg F j)) /\
     (forall g, A.verifies M K (asg F i) g ->
                exists j, bsem F (emb K) i j /\ A.same M g (asg F j))) /\
  (forall c : A.cond Sg, forall j : St F,
     csem F (emb_c c) j <-> A.csat M c (asg F j)).
Proof.
  destruct HAX as [A1 [A2 [A3 A4]]].
  apply A.drs_cond_ind.
  - intros us cs IH i.
    assert (Hcs : forall j, allc (fun c => csem F c j) (map emb_c cs) <->
                            A.all_of (fun c => A.csat M c (asg F j)) cs).
    { intros j. induction IH as [|c t Hc _ IHt]; simpl; [tauto|].
      rewrite (Hc j), IHt. tauto. }
    split.
    + intros j [Hd Hc]. split.
      * intros v Hv. symmetry. exact (asg_differ F A3 us i j Hd v Hv).
      * apply Hcs. exact Hc.
    + intros g [Hg Hc].
      destruct (differ_updl_in F A1 A2 A3 us i (map g us)) as [j [Hd Hn]];
        [apply length_map|].
      assert (Hs : A.same M g (asg F j)).
      { intros n. rewrite Hn. destruct (in_dec Nat.eq_dec n us) as [Hin|Hin].
        - symmetry. apply updl_in. exact Hin.
        - rewrite updl_notin by exact Hin. apply Hg. exact Hin. }
      exists j. split; [split; [exact Hd|] | exact Hs].
      apply Hcs. exact (A.all_of_csat_same M cs g (asg F j) Hc Hs).
  - intros R ts j. simpl. rewrite map_map.
    replace (map (fun t => val F (emb_t t) j) ts) with (map (L.tval M (asg F j)) ts);
      [tauto|].
    apply map_ext. intros t. symmetry. apply emb_t_val.
  - intros t t' j. simpl. rewrite !emb_t_val. tauto.
  - intros K IH j. simpl. split; intros Hn [h Hh]; apply Hn.
    + destruct (proj2 (IH j) h Hh) as [k [Hk _]]. exists k. exact Hk.
    + exists (asg F h). exact (proj1 (IH j) h Hh).
  - intros K1 K2 IH1 IH2 j. simpl. split.
    + intros H h Hh. destruct (proj2 (IH1 j) h Hh) as [k [Hk Hs]].
      destruct (H k Hk) as [p Hp]. exists (asg F p).
      apply (A.verifies_same M K2 (asg F k) h (asg F p) (asg F p)
               (proj1 (IH2 k) p Hp)); [|apply A.same_refl].
      apply A.same_sym. exact Hs.
    + intros H k Hk. destruct (H (asg F k) (proj1 (IH1 j) k Hk)) as [g Hg].
      destruct (proj2 (IH2 k) g Hg) as [p [Hp _]]. exists p. exact Hp.
  - intros K1 K2 IH1 IH2 j. simpl. split.
    + intros [k [Hk|Hk]]; exists (asg F k); [left | right].
      * exact (proj1 (IH1 j) k Hk).
      * exact (proj1 (IH2 j) k Hk).
    + intros [h [Hh|Hh]].
      * destruct (proj2 (IH1 j) h Hh) as [k [Hk _]]. exists k. left. exact Hk.
      * destruct (proj2 (IH2 j) h Hh) as [k [Hk _]]. exists k. right. exact Hk.
Qed.

Lemma bridge_true : forall (K : A.drs Sg) (i : St F),
  btrue F (emb K) i <-> A.true_drs M K (asg F i).
Proof.
  intros K i. split.
  - intros [j Hj]. exists (asg F j). exact (proj1 (proj1 bridge_ind K i) j Hj).
  - intros [g Hg]. destruct (proj2 (proj1 bridge_ind K i) g Hg) as [j [Hj _]].
    exists j. exact Hj.
Qed.

End BridgeProof.

Theorem drt_bridge : drt_bridge_statement.
Proof.
  split; [|split; [|split; [|split]]].
  - intros Sg F d0 HAX K i. split; [|split].
    + exact (proj1 (proj1 (bridge_ind F d0 HAX) K i)).
    + exact (proj2 (proj1 (bridge_ind F d0 HAX) K i)).
    + exact (bridge_true F d0 HAX K i).
  - intros Sg [D d0 Fc Fp] K f g.
    set (M := L.Build_model Sg D d0 Fc Fp).
    pose proof (bridge_ind (std_frame (fom_of M)) d0 (std_AX (fom_of M))) as [HK Hc].
    split; [exact (proj1 (HK K f) g)|].
    intros Hv. destruct (proj2 (HK K f) g Hv) as [j [Hj Hs]].
    destruct K as [us cs]. destruct Hj as [Hd Hcs]. split.
    + apply (std_differ (fom_of M) us f g). intros n Hn.
      rewrite (proj1 (std_differ (fom_of M) us f j) Hd n Hn). symmetry. apply Hs.
    + apply allc_In. intros c Hin.
      apply (csem_ptw (std_frame (fom_of M)) c j g).
      * intros [n|c0]; [symmetry; apply Hs | reflexivity].
      * exact (proj1 (allc_In _ _ _) Hcs c Hin).
  - intros Sg F d0 HAX us us' cs cs' Hp i.
    rewrite <- (bridge_true F d0 HAX (A.merge (A.Box us cs) (A.Box us' cs')) i).
    simpl. rewrite map_app.
    apply (merge_true F HAX us us' (map emb_c cs) (map emb_c cs')).
    intros n c Hn Hc. apply in_map_iff in Hc as [c0 [<- Hc0]]. exact (Hp n c0 Hn Hc0).
  - split.
    + exists (fun n => if Nat.eqb n 0 then false else true), (fun _ => true).
      split; [split; [|split; [reflexivity | exact I]]
             | split; [|split; [reflexivity | exact I]]].
      * apply (std_differ (fom_of L.M_boolQ) []). intros n _. reflexivity.
      * apply (std_differ (fom_of L.M_boolQ) [0]). intros n Hn.
        destruct n; [exfalso; apply Hn; left; reflexivity | reflexivity].
    + intros [h [_ [HP [HQ _]]]]. cbn in HP, HQ. congruence.
  - intros Dm d0 Fa Dk Ow Bt i.
    rewrite <- (A.drs_dk2_truth Dm d0 Fa Dk Ow Bt i).
    exact (bridge_true (std_frame (fom_of (L.M_dk Dm d0 Fa Dk Ow Bt))) d0
             (std_AX _) A.K_dk2 i).
Qed.

Print Assumptions drt_bridge.
