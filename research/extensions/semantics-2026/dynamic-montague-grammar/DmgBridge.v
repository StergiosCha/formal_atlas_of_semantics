(* DmgBridge.v -- the bridge to the Atlas DPL core, alone in this file.

   Source: Groenendijk and Stokhof (1990), "Dynamic Montague Grammar",
   section 5, pp. 18-20: Definition 15 (the translation of DPL into DIL1)
   and Fact 12, which the paper states and does not prove ("which we
   shall not prove here", p. 20).

   Atlas file reused (pinned at bbd0721): atlas/dynamic/DPL.v, as it is:
   signature, term, form, model, G, sem, upd, and the model M_bool.
   That file loads Classical and FunctionalExtensionality, so coqchk
   lists their axioms for this file.  DmgSpec.v and DmgProofs.v do not
   import it.  The proofs below use classic (for the DPL clauses of
   disjunction, implication and the universal quantifier) and the Atlas
   lemma assign_ext, which rests on functional extensionality (to compare
   assignments).  No other axiom is used. *)

Require Import DPL.
From Coq Require Import List Arith Classical.
Import ListNotations.
From DMG Require Import DmgSpec.

(* p. 19: pi(g) = s iff for all n, g(x_n) = F(d_n)(s).  Variables of DPL
   and discourse markers are both the Atlas Var.  Ours: pi is kept as a
   relation, so that no state has to exist for every assignment. *)
Definition pi_rel {Σ : signature} (M : model Σ) (F : frame (dom M) Var)
           (g : G M) (s : St F) : Prop :=
  forall n : Var, g n = sval F n s.

(* Definition 15, clauses 1 and 2 (p. 19). *)
Definition sharp_t {Σ : signature} (M : model Σ) (F : frame (dom M) Var)
           (s : St F) (t : term Σ) : dom M :=
  match t with
  | TVar n => sval F n s
  | TCon c => F_con M c
  end.

(* Definition 15, clauses 3 to 7 (p. 19).  The clause for identity is
   ours: Definition 15 has none, and the Atlas DPL has identity. *)
Fixpoint sharp {Σ : signature} (M : model Σ) (F : frame (dom M) Var)
         (phi : form Σ) : dil1 F :=
  match phi with
  | Atom R ts => A1 (fun s => F_pred M R (map (sharp_t M F s) ts))
  | Eq t u => A1 (fun s => sharp_t M F s t = sharp_t M F s u)
  | Neg phi => N1 (sharp M F phi)
  | Conj phi psi => C1 (sharp M F phi) (sharp M F psi)
  | Disj phi psi => O1 (sharp M F phi) (sharp M F psi)
  | Impl phi psi => I1 (sharp M F phi) (sharp M F psi)
  | Ex x phi => E1 x (sharp M F phi)
  | All x phi => U1 x (sharp M F phi)
  end.

(* p. 19: "Identifying states and assignments".  The frame whose states
   are the DPL assignments of M; Postulate 1 is the Atlas assign_ext. *)
Definition assign_frame {Σ : signature} (M : model Σ) : frame (dom M) Var :=
  {| St := G M;
     sval := fun n g => g n;
     supd := fun g n a => upd g n a;
     dm_dec := Nat.eq_dec;
     distinct := fun s s' H => assign_ext (dom M) s s' H;
     supd_same := fun s d x => upd_eq (dom M) s d x;
     supd_other := fun s d d' x H => upd_neq (dom M) s d x d' H |}.

(* Statement 8.  The embedding of DPL preserves meaning (Fact 12, p. 20).
   (a) Preserved.  For every Atlas DPL formula phi, model M, frame F over
       the domain of M, and g, s with pi(g) = s: a proposition is in
       [[sharp phi]] s exactly when it holds in pi(h) for some output h of
       phi from g (Fact 12 put together with Fact 11); and <g,h> is in
       the DPL meaning of phi exactly when pi(h) is in M[[sharp phi]] at
       pi(g) (Fact 12 as printed).
   (b) Instance.  On the frame of assignments, the Atlas DPL meaning of
       (2) of p. 2, "exists x [man(x) and walk(x)] and talk(x)", is the
       relation given by the DMG translation of "A_0 man walks. He_0
       talks", built by the rules of the fragment (DmgSpec.v, Part D).
   (c) Separating example (p. 29: "Dynamic universal quantification lies
       essentially outside the expressive power of DPL").  In the Atlas
       model M_bool no DPL formula has the meaning of the dynamic
       universal quantifier of Definition 20 applied to sharp (x_0 = x_0). *)
Definition dpl_embedding_statement : Prop :=
  (forall (Σ : signature) (M : model Σ) (F : frame (dom M) Var)
          (phi : form Σ) (g : G M) (s : St F),
     pi_rel M F g s ->
     (forall p : St F -> Prop,
        den1 (sharp M F phi) s p <->
        exists (h : G M) (s' : St F),
          sem M phi g h /\ pi_rel M F h s' /\ p s') /\
     (forall (h : G M) (s' : St F),
        pi_rel M F h s' ->
        (sem M phi g h <-> den1 (sharp M F phi) s (fun t => t = s')))) /\
  (forall (Σ : signature) (M : model Σ) (man walk talk : Pred Σ) (g h : G M),
     let F := assign_frame M in
     let pr (R : Pred Σ) : dom M -> Prop := fun x => F_pred M R [x] in
     sem M (Conj (Ex 0 (Conj (Atom man [TVar 0]) (Atom walk [TVar 0])))
                 (Atom talk [TVar 0])) g h <->
     dseq F (s_a F (pr man) (pr walk) 0) (s_he F (pr talk) 0) g
          (fun t => t = h)) /\
  (forall phi : form Σ_ex,
     ~ (forall (g : G M_bool) (p : G M_bool -> Prop),
          Add (assign_frame M_bool) 0
              (den1 (sharp M_bool (assign_frame M_bool)
                           (Eq (TVar 0) (TVar 0)))) g p <->
          exists h, sem M_bool phi g h /\ p h)).

(* ------------------------------------------------------------------ *)
(* Proof.                                                              *)
(* ------------------------------------------------------------------ *)

Section Bridge.
Context {Σ : signature} (M : model Σ) (F : frame (dom M) Var).

Lemma sharp_t_pi : forall g s (t : term Σ),
  pi_rel M F g s -> sharp_t M F s t = tval M g t.
Proof. intros g s t H; destruct t; simpl; [symmetry; apply H | reflexivity]. Qed.

Lemma sharp_map_pi : forall g s (ts : list (term Σ)),
  pi_rel M F g s -> map (sharp_t M F s) ts = map (tval M g) ts.
Proof. intros g s ts H. apply map_ext. intro t. apply sharp_t_pi. exact H. Qed.

(* Postulate 1: pi is a partial function. *)
Lemma pi_fun : forall g s s', pi_rel M F g s -> pi_rel M F g s' -> s = s'.
Proof.
  intros g s s' H H'. apply (distinct F). intro d. rewrite <- (H d), <- (H' d).
  reflexivity.
Qed.

(* Postulate 2: pi follows updates. *)
Lemma pi_dif : forall g s x (k : G M),
  pi_rel M F g s -> dif x k g -> pi_rel M F k (supd F s x (k x)).
Proof.
  intros g s x k H Hd n. destruct (Nat.eq_dec n x) as [e | ne].
  - subst n. rewrite supd_same. reflexivity.
  - rewrite (supd_other F s x n (k x) ne). rewrite (Hd n ne). apply H.
Qed.

Lemma pi_upd : forall g s x a,
  pi_rel M F g s -> pi_rel M F (upd g x a) (supd F s x a).
Proof.
  intros g s x a H.
  pose proof (pi_dif g s x (upd g x a) H (dif_upd _ g x a)) as K.
  rewrite upd_eq in K. exact K.
Qed.

(* Every output of a formula from an assignment in the domain of pi is
   again in the domain of pi. *)
Lemma sem_reach : forall (phi : form Σ) g h s,
  sem M phi g h -> pi_rel M F g s -> exists s', pi_rel M F h s'.
Proof.
  induction phi as [R ts | t u | phi IHphi | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | v phi IHphi | v phi IHphi];
    simpl; intros g h s Hs Hp.
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
  - destruct Hs as [k [H1 H2]]. destruct (IHphi1 g k s H1 Hp) as [sk Hk].
    exact (IHphi2 k h sk H2 Hk).
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
  - destruct Hs as [k [Hd H2]].
    exact (IHphi k h _ H2 (pi_dif g s v k Hp Hd)).
  - destruct Hs as [e _]. subst h. exists s. exact Hp.
Qed.

Lemma sharp_sound : forall (phi : form Σ) g s,
  pi_rel M F g s ->
  forall p : St F -> Prop,
    den1 (sharp M F phi) s p <->
    exists (h : G M) (s' : St F), sem M phi g h /\ pi_rel M F h s' /\ p s'.
Proof.
  induction phi as [R ts | t u | phi IHphi | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | v phi IHphi | v phi IHphi];
    intros g s Hp p; simpl.
  - (* Atom *)
    unfold upa, ratom, rtest. rewrite (sharp_map_pi g s ts Hp). split.
    + intros [a b]. exists g, s. tauto.
    + intros [h [s' [[e a] [Hh b]]]]. subst h.
      rewrite (pi_fun g s s' Hp Hh). tauto.
  - (* Eq *)
    unfold upa, req, rtest.
    rewrite (sharp_t_pi g s t Hp), (sharp_t_pi g s u Hp). split.
    + intros [a b]. exists g, s. tauto.
    + intros [h [s' [[e a] [Hh b]]]]. subst h.
      rewrite (pi_fun g s s' Hp Hh). tauto.
  - (* Neg *)
    unfold nots, upa, dn, rneg, rtest. split.
    + intros [n b]. exists g, s. split; [| tauto]. split; [reflexivity |].
      intros [k Hk]. apply n. apply (IHphi g s Hp).
      destruct (sem_reach phi g k s Hk Hp) as [sk Hsk]. exists k, sk. tauto.
    + intros [h [s' [[e n] [Hh b]]]]. subst h.
      rewrite (pi_fun g s s' Hp Hh). split; [| exact b].
      intro X. rewrite <- (pi_fun g s s' Hp Hh) in X.
      apply (IHphi g s Hp) in X. destruct X as [k [sk [Hk _]]].
      apply n. exists k. exact Hk.
  - (* Conj *)
    unfold dseq, rcomp. split.
    + intro H. apply (IHphi1 g s Hp) in H. destruct H as [k [sk [H1 [Hk H2]]]].
      apply (IHphi2 k sk Hk) in H2. destruct H2 as [h [s' [H2 [Hh H3]]]].
      exists h, s'. split; [exists k; tauto | tauto].
    + intros [h [s' [[k [H1 H2]] [Hh H3]]]].
      destruct (sem_reach phi1 g k s H1 Hp) as [sk Hk].
      apply (IHphi1 g s Hp). exists k, sk. split; [exact H1 | split; [exact Hk |]].
      apply (IHphi2 k sk Hk). exists h, s'. tauto.
  - (* Disj *)
    unfold ors, nots, dseq, upa, dn, rdisj, rtest. split.
    + intros [n b]. exists g, s. split; [| tauto]. split; [reflexivity |].
      apply NNPP. intro no. apply n.
      split; [| split; [| exact I]].
      * intro X. apply (IHphi1 g s Hp) in X. destruct X as [k [sk [Hk _]]].
        apply no. exists k. left. exact Hk.
      * intro X. apply (IHphi2 g s Hp) in X. destruct X as [k [sk [Hk _]]].
        apply no. exists k. right. exact Hk.
    + intros [h [s' [[e [k Hk]] [Hh b]]]]. subst h.
      rewrite <- (pi_fun g s s' Hp Hh) in b. split; [| exact b].
      intros [nA [nB _]]. destruct Hk as [Hk | Hk].
      * apply nA. apply (IHphi1 g s Hp).
        destruct (sem_reach phi1 g k s Hk Hp) as [sk Hsk]. exists k, sk. tauto.
      * apply nB. apply (IHphi2 g s Hp).
        destruct (sem_reach phi2 g k s Hk Hp) as [sk Hsk]. exists k, sk. tauto.
  - (* Impl *)
    unfold imps, nots, dseq, upa, dn, rimpl, rtest. split.
    + intros [n b]. exists g, s. split; [| tauto]. split; [reflexivity |].
      intros k Hk. apply NNPP. intro nj. apply n.
      destruct (sem_reach phi1 g k s Hk Hp) as [sk Hsk].
      apply (IHphi1 g s Hp). exists k, sk. split; [exact Hk | split; [exact Hsk |]].
      split; [| exact I]. intro X. apply (IHphi2 k sk Hsk) in X.
      destruct X as [j [sj [Hj _]]]. apply nj. exists j. exact Hj.
    + intros [h [s' [[e H] [Hh b]]]]. subst h.
      rewrite <- (pi_fun g s s' Hp Hh) in b. split; [| exact b].
      intro X. apply (IHphi1 g s Hp) in X.
      destruct X as [k [sk [Hk [Hsk [nB _]]]]]. apply nB.
      destruct (H k Hk) as [j Hj].
      destruct (sem_reach phi2 k j sk Hj Hsk) as [sj Hsj].
      apply (IHphi2 k sk Hsk). exists j, sj. tauto.
  - (* Ex *)
    unfold Ed, rex. split.
    + intros [a Ha]. apply (IHphi (upd g v a) _ (pi_upd g s v a Hp)) in Ha.
      destruct Ha as [h [s' [H1 H2]]]. exists h, s'. split; [| exact H2].
      exists (upd g v a). split; [apply dif_upd | exact H1].
    + intros [h [s' [[k [Hd Hk]] H2]]]. exists (k v).
      apply (IHphi k _ (pi_dif g s v k Hp Hd)). exists h, s'. tauto.
  - (* All *)
    unfold Ads, nots, Ed, upa, dn, rall, rtest. split.
    + intros [n b]. exists g, s. split; [| tauto]. split; [reflexivity |].
      intros k Hd. apply NNPP. intro nj. apply n. exists (k v).
      split; [| exact I]. intro X.
      apply (IHphi k _ (pi_dif g s v k Hp Hd)) in X.
      destruct X as [j [sj [Hj _]]]. apply nj. exists j. exact Hj.
    + intros [h [s' [[e H] [Hh b]]]]. subst h.
      rewrite <- (pi_fun g s s' Hp Hh) in b. split; [| exact b].
      intros [a [nA _]]. apply nA.
      destruct (H (upd g v a) (dif_upd _ g v a)) as [j Hj].
      destruct (sem_reach phi (upd g v a) j _ Hj (pi_upd g s v a Hp)) as [sj Hsj].
      apply (IHphi (upd g v a) _ (pi_upd g s v a Hp)). exists j, sj. tauto.
Qed.

Lemma fact12 : forall (phi : form Σ) g s h s',
  pi_rel M F g s -> pi_rel M F h s' ->
  (sem M phi g h <-> den1 (sharp M F phi) s (fun t => t = s')).
Proof.
  intros phi g s h s' Hp Hh. split.
  - intro H. apply (sharp_sound phi g s Hp). exists h, s'. tauto.
  - intro H. apply (sharp_sound phi g s Hp) in H.
    destruct H as [h2 [s2 [H1 [H2 e]]]]. subst s2.
    assert (E : h2 = h).
    { apply assign_ext. intro n. rewrite (H2 n), (Hh n). reflexivity. }
    rewrite <- E. exact H1.
Qed.

End Bridge.

Theorem dpl_embedding : dpl_embedding_statement.
Proof.
  unfold dpl_embedding_statement. split; [| split].
  - intros Σ M F phi g s Hp. split.
    + apply sharp_sound. exact Hp.
    + intros h s' Hh. apply fact12; assumption.
  - intros Σ M man walk talk g h. cbv zeta.
    exact (fact12 M (assign_frame M)
             (Conj (Ex 0 (Conj (Atom man [TVar 0]) (Atom walk [TVar 0])))
                   (Atom talk [TVar 0]))
             g g h h (fun n => eq_refl) (fun n => eq_refl)).
  - intros phi H.
    pose (g := (fun _ => true) : G M_bool).
    destruct (H g (fun _ => True)) as [H1 _].
    destruct H1 as [h0 [Hh0 _]].
    { intro a. simpl. unfold upa. tauto. }
    destruct (H g (fun t => t = h0)) as [_ H2].
    assert (K := H2 (ex_intro _ h0 (conj Hh0 eq_refl))).
    pose proof (proj2 (K true)) as e1. pose proof (proj2 (K false)) as e2.
    simpl in e1, e2.
    pose proof (eq_trans e1 (eq_sym e2)) as E.
    apply (f_equal (fun k => k 0)) in E. rewrite !upd_eq in E. discriminate E.
Qed.

Print Assumptions dpl_embedding.
