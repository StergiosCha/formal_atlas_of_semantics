(* PostsupProofs.v -- proofs of the statements in PostsupSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import List Arith Lia Bool Setoid.
Import ListNotations.
Require mtt_ranta.Numerals_IC.
From Postsup Require Import PostsupSpec.

(* ================================================================== *)
(* Supporting results                                                 *)
(* ================================================================== *)

Lemma ixeq_refl z : ixeq z z.
Proof. intros c; tauto. Qed.

Lemma ixeq_sym z z' : ixeq z z' -> ixeq z' z.
Proof. intros I c; split; apply I. Qed.

Lemma NoDup_app_disj {A : Type} (l1 l2 : list A) :
  NoDup (l1 ++ l2) -> forall c, In c l1 -> In c l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; simpl; intros ND c H1 H2; [exact H1|].
  inversion ND as [|? ? Na ND']; subst.
  destruct H1 as [<-|H1].
  - apply Na. apply in_or_app. right. exact H2.
  - exact (IH ND' c H1 H2).
Qed.

Lemma posts_incl f c : In c (posts f) -> In c (allposts f).
Proof.
  induction f; simpl; intros H; auto; try contradiction.
  apply in_app_or in H. apply in_or_app. tauto.
Qed.

Lemma plain_posts f : plain f -> posts f = [].
Proof.
  unfold plain. intros P. destruct (posts f) as [|c l] eqn:E; [reflexivity|].
  assert (H : In c (allposts f)) by (apply posts_incl; rewrite E; left; reflexivity).
  rewrite P in H. destruct H.
Qed.

Lemma allposts_conds cs r : allposts (conds cs r) = allposts r.
Proof. induction cs; simpl; auto. Qed.

Lemma posts_conds cs r : posts (conds cs r) = posts r.
Proof. induction cs; simpl; auto. rewrite app_nil_r. exact IHcs. Qed.

Section Core.
Variable M : model.

Lemma seteq_refl (G : aset M) : seteq M G G.
Proof. intros g; tauto. Qed.

Lemma seteq_sym (G H : aset M) : seteq M G H -> seteq M H G.
Proof. intros E g; split; apply E. Qed.

Lemma seteq_trans (G H K : aset M) : seteq M G H -> seteq M H K -> seteq M G K.
Proof. intros E1 E2 g. rewrite (E1 g). apply E2. Qed.

Lemma vals_seteq (G H : aset M) x : seteq M G H -> forall d, vals M G x d <-> vals M H x d.
Proof.
  intros E d; split; intros [g [Gg Hg]]; exists g; split; auto; apply E; exact Gg.
Qed.

Lemma vals_sub (G H : aset M) x : (forall g, G g -> H g) -> forall d, vals M G x d -> vals M H x d.
Proof. intros S d [g [Gg Hg]]; exists g; split; auto. Qed.

Lemma card_ge_mono (X Y : ent M -> Prop) n :
  (forall d, X d -> Y d) -> card_ge M X n -> card_ge M Y n.
Proof.
  intros S [l [L [ND F]]]. exists l. repeat split; auto.
  eapply Forall_impl; [|exact F]. exact S.
Qed.

Lemma card_eq_ext (X Y : ent M -> Prop) n :
  (forall d, X d <-> Y d) -> card_eq M X n -> card_eq M Y n.
Proof.
  intros E [C N]. split.
  - eapply card_ge_mono; [|exact C]. intros d; apply E.
  - intros C'. apply N. eapply card_ge_mono; [|exact C']. intros d; apply E.
Qed.

(* Two values of a set with fewer than two elements are not distinct. *)
Lemma card_lt2_same (X : ent M -> Prop) a b :
  ~ card_ge M X 2 -> X a -> X b -> a <> b -> False.
Proof.
  intros N Xa Xb D. apply N. exists [a; b]. repeat split.
  - constructor; [intros [E|[]]; apply D; symmetry; exact E|].
    constructor; [intros []|constructor].
  - repeat constructor; assumption.
Qed.

Lemma card_ge2_inv (X : ent M -> Prop) :
  card_ge M X 2 -> exists a b, a <> b /\ X a /\ X b.
Proof.
  intros [l [L [ND F]]].
  destruct l as [|a [|b [|c l]]]; simpl in L; try discriminate.
  exists a, b. inversion ND as [|? ? Na _]; subst.
  inversion F as [|? ? Xa F']; subst. inversion F' as [|? ? Xb _]; subst.
  repeat split; auto. intros E; apply Na; left; symmetry; exact E.
Qed.

Lemma card_ge2_intro (X : ent M -> Prop) a b :
  a <> b -> X a -> X b -> card_ge M X 2.
Proof.
  intros D Xa Xb. exists [a; b]. repeat split.
  - constructor; [intros [E|[]]; apply D; symmetry; exact E|].
    constructor; [intros []|constructor].
  - repeat constructor; assumption.
Qed.

(* A set whose members all equal a has exactly one element. *)
Lemma card_eq1_intro (X : ent M -> Prop) a :
  X a -> (forall d, X d -> d = a) -> card_eq M X 1.
Proof.
  intros Xa U. split.
  - exists [a]. repeat split; [constructor; [intros []|constructor]|].
    repeat constructor; exact Xa.
  - intros C. apply card_ge2_inv in C as [b [c [D [Xb Xc]]]].
    apply D. rewrite (U b Xb), (U c Xc). reflexivity.
Qed.

Lemma parts_ext (G H : aset M) y :
  (forall d, vals M G y d <-> vals M H y d) ->
  forall d, parts M G y d -> parts M H y d.
Proof.
  intros E d [[C V]|[N [A [v [V P]]]]].
  - left. split; [|apply E; exact V].
    eapply card_ge_mono; [|exact C]. intros d'; apply E.
  - right. split.
    + intros C. apply N. eapply card_ge_mono; [|exact C]. intros d'; apply E.
    + split; [exact A|]. exists v. split; [apply E; exact V|exact P].
Qed.

Lemma holds_seteq c (G H : aset M) : seteq M G H -> holds M c G -> holds M c H.
Proof.
  intros E. destruct c; simpl.
  - intros A h Hh. apply A. apply E. exact Hh.
  - intros A h Hh. apply A. apply E. exact Hh.
  - apply card_eq_ext. apply vals_seteq. exact E.
  - apply card_ge_mono. intros d. apply (vals_seteq G H x E d).
  - intros A h Hh. apply A. apply E. exact Hh.
  - intros A h Hh. apply (parts_ext G H y (vals_seteq G H y E)).
    apply A. apply E. exact Hh.
Qed.

Lemma Forall_holds_seteq P (G H : aset M) :
  seteq M G H -> Forall (fun c => holds M c G) P -> Forall (fun c => holds M c H) P.
Proof.
  intros E F. eapply Forall_impl; [|exact F]. intros c. apply holds_seteq. exact E.
Qed.

Lemma rassign_seteq x (G G' H H' : aset M) :
  seteq M G G' -> seteq M H H' -> rassign M x G H -> rassign M x G' H'.
Proof.
  intros EG EH [R1 R2]. split.
  - intros g Gg. destruct (R1 g (proj2 (EG g) Gg)) as [h [Hh A]].
    exists h. split; [apply EH; exact Hh|exact A].
  - intros h Hh. destruct (R2 h (proj2 (EH h) Hh)) as [g [Gg A]].
    exists g. split; [apply EG; exact Gg|exact A].
Qed.

Lemma rassign_inh x (G H : aset M) : rassign M x G H -> inh M G -> inh M H.
Proof. intros [R1 _] [g Gg]. destruct (R1 g Gg) as [h [Hh _]]. exists h; exact Hh. Qed.

(* Random assignment to x keeps the values of every other variable. *)
Lemma rassign_vals x y (G H : aset M) :
  rassign M x G H -> y <> x -> forall d, vals M G y d <-> vals M H y d.
Proof.
  intros [R1 R2] D d. split.
  - intros [g [Gg E]]. destruct (R1 g Gg) as [h [Hh A]].
    exists h. split; [exact Hh|]. rewrite <- (A y D). exact E.
  - intros [h [Hh E]]. destruct (R2 h Hh) as [g [Gg A]].
    exists g. split; [exact Gg|]. rewrite (A y D). exact E.
Qed.

Lemma psub_ext (X X' Y : ent M -> Prop) :
  (forall d, X d <-> X' d) -> psub M X' Y -> psub M X Y.
Proof.
  intros E [S N]. split.
  - intros d Xd. apply S. apply E. exact Xd.
  - intros S'. apply N. intros d Yd. apply E. apply S'. exact Yd.
Qed.

Lemma ai_seteq f : forall (G G' H H' : aset M),
  seteq M G G' -> seteq M H H' -> ai M f G H -> ai M f G' H'.
Proof.
  induction f as [c|x|f1 IH1 f2 IH2|f1 IH1 f2 IH2|x f1 IH|x y f1 IH|c|f1 IH];
    intros G G' H H' EG EH; simpl.
  - intros [E Hc]. split.
    + eapply seteq_trans; [apply seteq_sym; exact EG|].
      eapply seteq_trans; [exact E|exact EH].
    + exact (holds_seteq c H H' EH Hc).
  - apply rassign_seteq; assumption.
  - intros [K [A1 A2]]. exists K. split.
    + exact (IH1 G G' K K EG (seteq_refl K) A1).
    + exact (IH2 K K H H' (seteq_refl K) EH A2).
  - intros [E [K A]]. split.
    + eapply seteq_trans; [apply seteq_sym; exact EG|].
      eapply seteq_trans; [exact E|exact EH].
    + exists K. destruct A as [A|A].
      * left. exact (IH1 G G' K K EG (seteq_refl K) A).
      * right. exact (IH2 G G' K K EG (seteq_refl K) A).
  - intros [[K [R A]] N]. split.
    + exists K. split.
      * exact (rassign_seteq x G G' K K EG (seteq_refl K) R).
      * exact (IH K K H H' (seteq_refl K) EH A).
    + intros [H0 [PS [K0 [R0 A0]]]]. apply N. exists H0. split.
      * apply (psub_ext _ _ _ (vals_seteq H H' x EH)). exact PS.
      * exists K0. split; [|exact A0].
        exact (rassign_seteq x G' G K0 K0 (seteq_sym _ _ EG) (seteq_refl K0) R0).
  - intros [[K [R [K' [R' A]]]] N]. split.
    + exists K. split.
      * exact (rassign_seteq x G G' K K EG (seteq_refl K) R).
      * exists K'. split; [exact R'|]. exact (IH K' K' H H' (seteq_refl K') EH A).
    + intros [H0 [PS [K0 [R0 A0]]]]. apply N. exists H0. split.
      * destruct PS as [PS|PS]; [left|right].
        -- apply (psub_ext _ _ _ (vals_seteq H H' x EH)). exact PS.
        -- apply (psub_ext _ _ _ (vals_seteq H H' y EH)). exact PS.
      * exists K0. split; [|exact A0].
        exact (rassign_seteq x G' G K0 K0 (seteq_sym _ _ EG) (seteq_refl K0) R0).
  - intros E. eapply seteq_trans; [apply seteq_sym; exact EG|].
    eapply seteq_trans; [exact E|exact EH].
  - intros [F [U [A P]]]. exists F. split; [|split].
    + intros h. rewrite <- (EH h). rewrite (U h).
      split; intros [g [Gg Fg]]; exists g; split; auto; apply EG; exact Gg.
    + intros g Gg. apply A. apply EG. exact Gg.
    + exact (Forall_holds_seteq _ H H' EH P).
Qed.

Lemma ai_inh f : forall (G H : aset M), ai M f G H -> inh M G -> inh M H.
Proof.
  induction f as [c|x|f1 IH1 f2 IH2|f1 IH1 f2 IH2|x f1 IH|x y f1 IH|c|f1 IH];
    intros G H; simpl.
  - intros [E _] [g Gg]. exists g. apply E. exact Gg.
  - apply rassign_inh.
  - intros [K [A1 A2]] I. exact (IH2 K H A2 (IH1 G K A1 I)).
  - intros [E _] [g Gg]. exists g. apply E. exact Gg.
  - intros [[K [R A]] _] I. exact (IH K H A (rassign_inh x G K R I)).
  - intros [[K [R [K' [R' A]]]] _] I.
    exact (IH K' H A (rassign_inh y K K' R' (rassign_inh x G K R I))).
  - intros E [g Gg]. exists g. apply E. exact Gg.
  - intros [F [U [A _]]] [g Gg].
    destruct (IH (sing M g) (F g) (A g Gg)) as [h Fh]; [exists g; reflexivity|].
    exists h. apply U. exists g. split; assumption.
Qed.

(* Statement 1 (a). *)
Lemma elim f : NoDup (allposts f) ->
  forall (G H : aset M) (z z' : list cond),
    inh M G -> (forall c, In c (allposts f) -> ~ In c z) ->
    (sem M f G z H z' <-> ai M f G H /\ ixeq z' (posts f ++ z)).
Proof.
  induction f as [c|x|f1 IH1 f2 IH2|f1 IH1 f2 IH2|x f1 IH|x y f1 IH|c|f1 IH];
    intros ND G H z z' IG DJ; simpl in ND, DJ; simpl.
  - split.
    + intros [E [I Hc]]. split; [split; assumption|apply ixeq_sym; exact I].
    + intros [[E Hc] I]. split; [exact E|]. split; [apply ixeq_sym; exact I|exact Hc].
  - split.
    + intros [R I]. split; [exact R|apply ixeq_sym; exact I].
    + intros [R I]. split; [exact R|apply ixeq_sym; exact I].
  - assert (ND1 : NoDup (allposts f1)) by (eapply NoDup_app_remove_r; exact ND).
    assert (ND2 : NoDup (allposts f2)) by (eapply NoDup_app_remove_l; exact ND).
    assert (DJ1 : forall c, In c (allposts f1) -> ~ In c z).
    { intros c Hc. apply DJ. apply in_or_app. left. exact Hc. }
    assert (DJ2 : forall z1, ixeq z1 (posts f1 ++ z) ->
                  forall c, In c (allposts f2) -> ~ In c z1).
    { intros z1 I1 c Hc Hz. apply I1 in Hz. apply in_app_or in Hz as [Hz|Hz].
      - exact (NoDup_app_disj _ _ ND c (posts_incl f1 c Hz) Hc).
      - apply (DJ c); [apply in_or_app; right; exact Hc|exact Hz]. }
    split.
    + intros [K [z1 [S1 S2]]].
      apply (IH1 ND1 G K z z1 IG DJ1) in S1. destruct S1 as [A1 I1].
      assert (IK := ai_inh f1 G K A1 IG).
      apply (IH2 ND2 K H z1 z' IK (DJ2 z1 I1)) in S2. destruct S2 as [A2 I2].
      split; [exists K; split; assumption|].
      intros c. rewrite (I2 c). rewrite !in_app_iff. rewrite (I1 c).
      rewrite in_app_iff. tauto.
    + intros [[K [A1 A2]] I].
      assert (IK := ai_inh f1 G K A1 IG).
      exists K, (posts f1 ++ z). split.
      * apply (IH1 ND1 G K z _ IG DJ1). split; [exact A1|apply ixeq_refl].
      * apply (IH2 ND2 K H _ z' IK (DJ2 _ (ixeq_refl _))). split; [exact A2|].
        intros c. rewrite (I c). rewrite !in_app_iff. tauto.
  - assert (ND1 : NoDup (allposts f1)) by (eapply NoDup_app_remove_r; exact ND).
    assert (ND2 : NoDup (allposts f2)) by (eapply NoDup_app_remove_l; exact ND).
    assert (DJ1 : forall c, In c (allposts f1) -> ~ In c z).
    { intros c Hc. apply DJ. apply in_or_app. left. exact Hc. }
    assert (DJ2 : forall c, In c (allposts f2) -> ~ In c z).
    { intros c Hc. apply DJ. apply in_or_app. right. exact Hc. }
    split.
    + intros [E [I [K [z1 S]]]]. split; [|apply ixeq_sym; exact I].
      split; [exact E|]. exists K. destruct S as [S|S].
      * left. apply (IH1 ND1 G K z z1 IG DJ1) in S. exact (proj1 S).
      * right. apply (IH2 ND2 G K z z1 IG DJ2) in S. exact (proj1 S).
    + intros [[E [K A]] I]. split; [exact E|]. split; [apply ixeq_sym; exact I|].
      destruct A as [A|A].
      * exists K, (posts f1 ++ z). left.
        apply (IH1 ND1 G K z _ IG DJ1). split; [exact A|apply ixeq_refl].
      * exists K, (posts f2 ++ z). right.
        apply (IH2 ND2 G K z _ IG DJ2). split; [exact A|apply ixeq_refl].
  - assert (ST : forall H0 : aset M,
       (exists K z1, (rassign M x G K /\ ixeq z z1) /\ sem M f1 K z1 H0 z') <->
       (exists K, rassign M x G K /\ ai M f1 K H0) /\ ixeq z' (posts f1 ++ z)).
    { intros H0. split.
      - intros [K [z1 [[R I] S]]].
        apply (IH ND K H0 z1 z' (rassign_inh x G K R IG)) in S.
        + destruct S as [A I']. split; [exists K; split; assumption|].
          intros c. rewrite (I' c). rewrite !in_app_iff. rewrite (I c). tauto.
        + intros c Hc Hz. apply (DJ c Hc). apply I. exact Hz.
      - intros [[K [R A]] I]. exists K, z. split; [split; [exact R|apply ixeq_refl]|].
        apply (IH ND K H0 z z' (rassign_inh x G K R IG) DJ). split; assumption. }
    split.
    + intros [S N]. apply ST in S. destruct S as [A I].
      split; [|exact I]. split; [exact A|].
      intros [H0 [PS A0]]. apply N. exists H0. split; [exact PS|].
      apply ST. split; assumption.
    + intros [[A N] I]. split; [apply ST; split; assumption|].
      intros [H0 [PS S0]]. apply N. exists H0. split; [exact PS|].
      apply ST in S0. exact (proj1 S0).
  - assert (ST : forall H0 : aset M,
       (exists K z1, (rassign M x G K /\ ixeq z z1) /\
          exists K' z2, (rassign M y K K' /\ ixeq z1 z2) /\ sem M f1 K' z2 H0 z') <->
       (exists K, rassign M x G K /\ exists K', rassign M y K K' /\ ai M f1 K' H0) /\
       ixeq z' (posts f1 ++ z)).
    { intros H0. split.
      - intros [K [z1 [[R I] [K' [z2 [[R' I2] S]]]]]].
        assert (IK' := rassign_inh y K K' R' (rassign_inh x G K R IG)).
        apply (IH ND K' H0 z2 z' IK') in S.
        + destruct S as [A I']. split; [exists K; split; [exact R|exists K'; split; assumption]|].
          intros c. rewrite (I' c). rewrite !in_app_iff. rewrite (I c), (I2 c). tauto.
        + intros c Hc Hz. apply (DJ c Hc). apply I. apply I2. exact Hz.
      - intros [[K [R [K' [R' A]]]] I].
        assert (IK' := rassign_inh y K K' R' (rassign_inh x G K R IG)).
        exists K, z. split; [split; [exact R|apply ixeq_refl]|].
        exists K', z. split; [split; [exact R'|apply ixeq_refl]|].
        apply (IH ND K' H0 z z' IK' DJ). split; assumption. }
    split.
    + intros [S N]. apply ST in S. destruct S as [A I].
      split; [|exact I]. split; [exact A|].
      intros [H0 [PS A0]]. apply N. exists H0. split; [exact PS|].
      apply ST. split; assumption.
    + intros [[A N] I]. split; [apply ST; split; assumption|].
      intros [H0 [PS S0]]. apply N. exists H0. split; [exact PS|].
      apply ST in S0. exact (proj1 S0).
  - tauto.
  - split.
    + intros [I [F [P [U [A HP]]]]]. split; [|apply ixeq_sym; exact I].
      exists F. split; [exact U|]. split.
      * intros g Gg. specialize (A g Gg).
        apply (IH ND (sing M g) (F g) z (P ++ z)) in A;
          [exact (proj1 A)|exists g; reflexivity|exact DJ].
      * destruct IG as [g0 Gg0]. specialize (A g0 Gg0).
        apply (IH ND (sing M g0) (F g0) z (P ++ z)) in A;
          [|exists g0; reflexivity|exact DJ].
        destruct A as [_ I2]. apply Forall_forall. intros c Hc.
        assert (Hin : In c (P ++ z)) by (apply I2; apply in_or_app; left; exact Hc).
        apply in_app_or in Hin as [Hin|Hin].
        -- rewrite Forall_forall in HP. exact (HP c Hin).
        -- exfalso. exact (DJ c (posts_incl f1 c Hc) Hin).
    + intros [[F [U [A HP]]] I]. split; [apply ixeq_sym; exact I|].
      exists F, (posts f1). split; [exact U|]. split; [|exact HP].
      intros g Gg. apply (IH ND (sing M g) (F g) z _); [exists g; reflexivity|exact DJ|].
      split; [exact (A g Gg)|apply ixeq_refl].
Qed.

(* Statement 1 (b). *)
Lemma true_ai f (G : aset M) : NoDup (allposts f) -> inh M G ->
  (true_at M f G <->
   exists H, ai M f G H /\ Forall (fun c => holds M c H) (posts f)).
Proof.
  intros ND IG. unfold true_at. split.
  - intros [H [P [S HP]]]. apply (elim f ND G H [] P IG) in S; [|intros c _ []].
    destruct S as [A I]. exists H. split; [exact A|].
    apply Forall_forall. intros c Hc. rewrite Forall_forall in HP.
    apply HP. apply I. rewrite app_nil_r. exact Hc.
  - intros [H [A HP]]. exists H, (posts f). split; [|exact HP].
    apply (elim f ND G H [] _ IG); [intros c _ []|].
    split; [exact A|]. rewrite app_nil_r. apply ixeq_refl.
Qed.


(* Statement 2 (a). *)
Lemma widest_a (B R : form) c (G : aset M) : plain B -> plain R -> inh M G ->
  (true_at M (FAnd B (FAnd (FPost c) R)) G <->
   true_at M (FAnd B (FAnd R (FCond c))) G).
Proof.
  intros PB PR IG.
  assert (pB := plain_posts B PB). assert (pR := plain_posts R PR).
  unfold plain in PB, PR.
  assert (ND1 : NoDup (allposts (FAnd B (FAnd (FPost c) R)))).
  { simpl. rewrite PB, PR. simpl. constructor; [intros []|constructor]. }
  assert (ND2 : NoDup (allposts (FAnd B (FAnd R (FCond c))))).
  { simpl. rewrite PB, PR. simpl. constructor. }
  rewrite (true_ai _ G ND1 IG), (true_ai _ G ND2 IG).
  simpl. rewrite pB, pR. simpl. split.
  - intros [H [[K [AB [K' [E AR]]]] HP]]. exists H. split; [|constructor].
    exists K. split; [exact AB|]. exists H. split.
    + exact (ai_seteq R K' K H H (seteq_sym _ _ E) (seteq_refl H) AR).
    + split; [apply seteq_refl|]. inversion HP; assumption.
  - intros [H [[K [AB [K' [AR [E Hc]]]]] _]]. exists H.
    split; [|constructor; [exact Hc|constructor]].
    exists K. split; [exact AB|]. exists K. split; [apply seteq_refl|].
    exact (ai_seteq R K K K' H (seteq_refl K) E AR).
Qed.

(* Statement 2 (b). *)
Lemma widest_b (A B R : form) c (G : aset M) :
  plain A -> plain B -> plain R -> inh M G ->
  (true_at M (FAnd A (FDelta (FAnd B (FAnd (FPost c) R)))) G <->
   true_at M (FAnd A (FAnd (FDelta (FAnd B R)) (FCond c))) G).
Proof.
  intros PA PB PR IG.
  assert (pA := plain_posts A PA). assert (pB := plain_posts B PB).
  assert (pR := plain_posts R PR). unfold plain in PA, PB, PR.
  assert (ND1 : NoDup (allposts (FAnd A (FDelta (FAnd B (FAnd (FPost c) R)))))).
  { simpl. rewrite PA, PB, PR. simpl. constructor; [intros []|constructor]. }
  assert (ND2 : NoDup (allposts (FAnd A (FAnd (FDelta (FAnd B R)) (FCond c))))).
  { simpl. rewrite PA, PB, PR. simpl. constructor. }
  rewrite (true_ai _ G ND1 IG), (true_ai _ G ND2 IG).
  simpl. rewrite pA, pB, pR. simpl. split.
  - intros [H [[K [AA [F [U [AF HP]]]]] _]]. exists H. split; [|constructor].
    exists K. split; [exact AA|]. exists H. split.
    + exists F. split; [exact U|]. split; [|constructor].
      intros g Kg. destruct (AF g Kg) as [K1 [AB [K2 [E AR]]]].
      exists K1. split; [exact AB|].
      exact (ai_seteq R K2 K1 _ _ (seteq_sym _ _ E) (seteq_refl _) AR).
    + split; [apply seteq_refl|]. inversion HP; assumption.
  - intros [H [[K [AA [K2 [[F [U [AF _]]] [E Hc]]]]] _]]. exists H.
    split; [|constructor].
    exists K. split; [exact AA|]. exists F. split; [|split].
    + intros h. rewrite <- (E h). apply U.
    + intros g Kg. destruct (AF g Kg) as [K1 [AB AR]].
      exists K1. split; [exact AB|]. exists K1. split; [apply seteq_refl|exact AR].
    + constructor; [exact Hc|constructor].
Qed.

Lemma distr_sub c (H H' : aset M) :
  distributive c -> (forall h, H' h -> H h) -> holds M c H -> holds M c H'.
Proof.
  destruct c; simpl; try contradiction; intros _ S A h Hh; apply A; apply S; exact Hh.
Qed.

Lemma distr_union c (H : aset M) :
  distributive c -> (forall h, H h -> exists H', H' h /\ holds M c H') -> holds M c H.
Proof.
  destruct c; simpl; try contradiction; intros _ U h Hh;
    destruct (U h Hh) as [H' [Hh' A]]; apply A; exact Hh'.
Qed.

(* Statement 3. *)
Lemma distr_delay (A B T : form) c (G : aset M) :
  plain A -> plain B -> plain T -> is_test M T -> distributive c -> inh M G ->
  (true_at M (FAnd A (FDelta (FAnd B (FAnd (FPost c) T)))) G <->
   true_at M (FAnd A (FDelta (FAnd B (FAnd (FCond c) T)))) G).
Proof.
  intros PA PB PT TT DC IG.
  assert (pA := plain_posts A PA). assert (pB := plain_posts B PB).
  assert (pT := plain_posts T PT). unfold plain in PA, PB, PT.
  assert (ND1 : NoDup (allposts (FAnd A (FDelta (FAnd B (FAnd (FPost c) T)))))).
  { simpl. rewrite PA, PB, PT. simpl. constructor; [intros []|constructor]. }
  assert (ND2 : NoDup (allposts (FAnd A (FDelta (FAnd B (FAnd (FCond c) T)))))).
  { simpl. rewrite PA, PB, PT. simpl. constructor. }
  rewrite (true_ai _ G ND1 IG), (true_ai _ G ND2 IG).
  simpl. rewrite pA, pB, pT. simpl. split.
  - intros [H [[K [AA [F [U [AF HP]]]]] _]]. inversion HP as [|? ? Hc _]; subst.
    exists H. split; [|constructor].
    exists K. split; [exact AA|]. exists F. split; [exact U|]. split; [|constructor].
    intros g Kg. destruct (AF g Kg) as [K1 [AB [K2 [E AT]]]].
    exists K1. split; [exact AB|]. exists K2. split; [|exact AT]. split; [exact E|].
    apply (holds_seteq c (F g) K2); [apply seteq_sym; exact (TT K2 (F g) AT)|].
    apply (distr_sub c H (F g) DC); [|exact Hc].
    intros h Fh. apply U. exists g; split; assumption.
  - intros [H [[K [AA [F [U [AF _]]]]] _]]. exists H. split; [|constructor].
    exists K. split; [exact AA|]. exists F. split; [exact U|]. split.
    + intros g Kg. destruct (AF g Kg) as [K1 [AB [K2 [[E Hc] AT]]]].
      exists K1. split; [exact AB|]. exists K2. split; assumption.
    + constructor; [|constructor]. apply (distr_union c H DC).
      intros h Hh. apply U in Hh. destruct Hh as [g [Kg Fh]].
      exists (F g). split; [exact Fh|].
      destruct (AF g Kg) as [K1 [AB [K2 [[E Hc] AT]]]].
      exact (holds_seteq c K2 (F g) (TT K2 (F g) AT) Hc).
Qed.


Lemma ai_conds_inv cs rest : forall (G H : aset M),
  ai M (conds cs rest) G H ->
  exists K, seteq M G K /\ Forall (fun c => holds M c K) cs /\ ai M rest K H.
Proof.
  induction cs as [|c cs IH]; intros G H; simpl.
  - intros A. exists G. split; [apply seteq_refl|]. split; [constructor|exact A].
  - intros [K1 [[E Hc] A]]. destruct (IH K1 H A) as [K [E' [F A']]].
    exists K. split; [eapply seteq_trans; eassumption|]. split; [|exact A'].
    constructor; [exact (holds_seteq c K1 K E' Hc)|exact F].
Qed.

Lemma ai_conds_intro cs rest (G H : aset M) :
  Forall (fun c => holds M c G) cs -> ai M rest G H -> ai M (conds cs rest) G H.
Proof.
  induction cs as [|c cs IH]; simpl; intros F A; [exact A|].
  inversion F; subst. exists G. split; [split; [apply seteq_refl|assumption]|].
  apply IH; assumption.
Qed.

Lemma tail_inv e T th x (G H : aset M) :
  ai M (closure_tail e T th x) G H ->
  rassign M e G H /\ holds M (CEvEq e 1) H /\
  Forall (fun c => holds M c H) T /\ holds M (CRel2 th e x) H.
Proof.
  unfold closure_tail. simpl. intros [K1 [R [K2 [[E C] A]]]].
  apply ai_conds_inv in A. destruct A as [K3 [E3 [FT [E4 HR]]]].
  assert (E24 : seteq M K2 H) by (eapply seteq_trans; eassumption).
  assert (E14 : seteq M K1 H) by (eapply seteq_trans; eassumption).
  split; [exact (rassign_seteq e G G K1 H (seteq_refl G) E14 R)|].
  split; [exact (holds_seteq (CEvEq e 1) K2 H E24 C)|].
  split; [exact (Forall_holds_seteq T K3 H E4 FT)|exact HR].
Qed.

(* The mechanism of pp. 31-33: an evaluation singular event and a
   functional theta-role leave no room for two values of the argument. *)
Lemma theta_singular th e x (H : aset M) :
  functional M th -> holds M (CEvEq e 1) H -> holds M (CRel2 th e x) H ->
  ~ card_ge M (vals M H x) 2.
Proof.
  intros FN [_ N] R C. simpl in R.
  apply card_ge2_inv in C. destruct C as [a [b [D [[h1 [H1 E1]] [h2 [H2 E2]]]]]].
  apply (card_lt2_same (vals M H e) (h1 e) (h2 e) N);
    [exists h1; auto|exists h2; auto|].
  intros Ee. apply D. rewrite <- E1, <- E2.
  apply (FN (h1 e)); [apply R; exact H1|rewrite Ee; apply R; exact H2].
Qed.

(* Statement 4 (a). *)
Lemma unlicensed_false (A : form) x C e T th (G : aset M) :
  plain A -> functional M th -> inh M G ->
  ~ true_at M (unlicensed A x C e T th) G.
Proof.
  intros PA FN IG. assert (pA := plain_posts A PA). unfold plain in PA.
  assert (ND : NoDup (allposts (unlicensed A x C e T th))).
  { unfold unlicensed, closure_tail. simpl.
    rewrite PA, allposts_conds. simpl. rewrite allposts_conds. simpl.
    constructor; [intros []|constructor]. }
  assert (PO : posts (unlicensed A x C e T th) = [CEvGt x 1]).
  { unfold unlicensed, closure_tail. simpl.
    rewrite pA, posts_conds. simpl. rewrite posts_conds. reflexivity. }
  rewrite (true_ai _ G ND IG). rewrite PO.
  intros [H [AI HP]]. inversion HP as [|? ? Hc _]; subst.
  unfold unlicensed in AI. simpl in AI. destruct AI as [K1 [_ [K2 [_ AC]]]].
  apply ai_conds_inv in AC. destruct AC as [K3 [_ [_ AT]]].
  apply tail_inv in AT. destruct AT as [_ [C1 [_ HR]]].
  exact (theta_singular th e x H FN C1 HR Hc).
Qed.

(* Statement 4 (b). *)
Lemma local_false (A : form) y C e T th (G : aset M) :
  plain A -> functional M th -> y <> e -> inh M G ->
  ~ true_at M (local_delta A y C e T th) G.
Proof.
  intros PA FN D IG. unfold plain in PA.
  assert (ND : NoDup (allposts (local_delta A y C e T th))).
  { unfold local_delta, closure_tail. simpl.
    rewrite PA, allposts_conds. simpl. rewrite allposts_conds. simpl. constructor. }
  rewrite (true_ai _ G ND IG). intros [H [AI _]].
  unfold local_delta in AI. simpl in AI. destruct AI as [K [AA [F [U [AF _]]]]].
  destruct (ai_inh A G K AA IG) as [k Kk].
  destruct (AF k Kk) as [K1 [R1 [K2 [[E2 C2] AC]]]].
  apply ai_conds_inv in AC. destruct AC as [K3 [E3 [_ AT]]].
  apply tail_inv in AT. destruct AT as [R4 [C1 [_ HR]]].
  apply (theta_singular th e y (F k) FN C1 HR).
  eapply card_ge_mono; [|exact C2]. intros d Vd.
  apply (rassign_vals e y K3 (F k) R4 D). apply (vals_seteq K2 K3 y E3). exact Vd.
Qed.

Lemma upd_same (g : asg M) x d : upd M g x d x = d.
Proof. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_other (g : asg M) x d v : v <> x -> upd M g x d v = g v.
Proof.
  intros D. unfold upd. destruct (Nat.eqb v x) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. contradiction.
Qed.


(* ---- Statement 5: licensing under the distributive universal ---- *)

(* The output of max^x(one(x) /\ STUDENT(x)). *)
Definition Kst (G : aset M) : aset M :=
  fun k => exists g a, G g /\ one_and M STUDENT a /\ forall v, k v = upd M g vx a v.

Lemma Kst_student (G : aset M) k : Kst G k -> one_and M STUDENT (k vx).
Proof. intros [g [a [_ [Sa Ek]]]]. rewrite (Ek vx), upd_same. exact Sa. Qed.

Lemma hug_max_ok (G : aset M) :
  inh M G -> (exists a, one_and M STUDENT a) -> ai M hug_max G (Kst G).
Proof.
  intros [g0 Gg0] [a0 Sa0]. split.
  - exists (Kst G). split.
    + split.
      * intros g Gg. exists (upd M g vx a0). split.
        -- exists g, a0. split; [exact Gg|]. split; [exact Sa0|intros v; reflexivity].
        -- intros v Dv. symmetry. apply upd_other. exact Dv.
      * intros k [g [a [Gg [Sa Ek]]]]. exists g. split; [exact Gg|].
        intros v Dv. rewrite (Ek v). symmetry. apply upd_other. exact Dv.
    + exists (Kst G). split; (split; [apply seteq_refl|]).
      * intros k Kk. exact (proj1 (Kst_student G k Kk)).
      * intros k Kk. exact (proj2 (Kst_student G k Kk)).
  - intros [H' [[S N] [K0 [R [K1 [[E1 C1] [E2 C2]]]]]]]. apply N.
    intros d [h [Hh Eh]]. exists (upd M g0 vx d). split; [|apply upd_same].
    exists g0, d. split; [exact Gg0|]. split; [|intros v; reflexivity].
    rewrite <- Eh. split; [exact (C1 h (proj2 (E2 h) Hh))|exact (C2 h Hh)].
Qed.

Lemma hug_max_inv (G K : aset M) :
  ai M hug_max G K -> inh M G ->
  inh M K /\ forall k, K k -> one_and M STUDENT (k vx).
Proof.
  intros [[K0 [R [K1 [[E1 C1] [E2 C2]]]]] _] IG. split.
  - destruct (rassign_inh vx G K0 R IG) as [k Kk]. exists k. apply E2, E1, Kk.
  - intros k Kk. split; [exact (C1 k (proj2 (E2 k) Kk))|exact (C2 k Kk)].
Qed.

Definition ext1 (k : asg M) (d : ent M) : aset M :=
  fun h => forall v, h v = upd M k vy d v.
Definition Fhug (dogf evf : ent M -> ent M) (k : asg M) : aset M :=
  fun h => forall v, h v = upd M (upd M k vy (dogf (k vx))) ve (evf (k vx)) v.
Definition Hhug (dogf evf : ent M -> ent M) (G : aset M) : aset M :=
  fun h => exists k, Kst G k /\ Fhug dogf evf k h.

Lemma hug_body_ok slot dogf evf (k : asg M) :
  hugs M (k vx) (evf (k vx)) (dogf (k vx)) ->
  ai M slot (ext1 k (dogf (k vx))) (ext1 k (dogf (k vx))) ->
  ai M (FAnd (FRand vy) (FAnd slot hug_rest)) (sing M k) (Fhug dogf evf k).
Proof.
  intros [SA [[DO DG] [HG [AGr THr]]]] SL.
  assert (Y1 : forall h, ext1 k (dogf (k vx)) h -> h vy = dogf (k vx)).
  { intros h Hh. rewrite (Hh vy). apply upd_same. }
  assert (FE : forall h, Fhug dogf evf k h ->
               h ve = evf (k vx) /\ h vy = dogf (k vx) /\ h vx = k vx).
  { intros h Hh. rewrite (Hh ve), (Hh vy), (Hh vx). unfold upd, vx, vy, ve. simpl.
    repeat split; reflexivity. }
  exists (ext1 k (dogf (k vx))). split.
  { split.
    - intros g Gg. unfold sing in Gg. subst g. exists (upd M k vy (dogf (k vx))).
      split; [intros v; reflexivity|]. intros v Dv. symmetry. apply upd_other. exact Dv.
    - intros h Hh. exists k. split; [reflexivity|].
      intros v Dv. rewrite (Hh v). symmetry. apply upd_other. exact Dv. }
  exists (ext1 k (dogf (k vx))). split; [exact SL|].
  exists (ext1 k (dogf (k vx))). split.
  { split; [apply seteq_refl|]. intros h Hh. rewrite (Y1 h Hh). exact DO. }
  exists (ext1 k (dogf (k vx))). split.
  { split; [apply seteq_refl|]. intros h Hh. rewrite (Y1 h Hh). exact DG. }
  exists (Fhug dogf evf k). split.
  { split.
    - intros h Hh. exists (upd M h ve (evf (k vx))). split.
      + intros v. unfold upd. rewrite (Hh v). reflexivity.
      + intros v Dv. symmetry. apply upd_other. exact Dv.
    - intros h Hh. exists (upd M k vy (dogf (k vx))). split; [intros v; reflexivity|].
      intros v Dv. rewrite (Hh v). symmetry. apply upd_other. exact Dv. }
  exists (Fhug dogf evf k). split.
  { split; [apply seteq_refl|]. apply (card_eq1_intro _ (evf (k vx))).
    - exists (upd M (upd M k vy (dogf (k vx))) ve (evf (k vx))).
      split; [intros v; reflexivity|apply upd_same].
    - intros d' [h [Hh Eh]]. rewrite <- Eh. exact (proj1 (FE h Hh)). }
  exists (Fhug dogf evf k). split.
  { split; [apply seteq_refl|]. intros h Hh. destruct (FE h Hh) as [E1 _].
    rewrite E1. exact HG. }
  exists (Fhug dogf evf k). split.
  { split; [apply seteq_refl|]. intros h Hh. destruct (FE h Hh) as [E1 [_ E3]].
    rewrite E1, E3. exact AGr. }
  split; [apply seteq_refl|]. intros h Hh. destruct (FE h Hh) as [E1 [E2 _]].
  rewrite E1, E2. exact THr.
Qed.

Lemma Hhug_vals dogf evf (G : aset M) a :
  inh M G -> one_and M STUDENT a -> vals M (Hhug dogf evf G) vy (dogf a).
Proof.
  intros [g Gg] Sa.
  exists (upd M (upd M (upd M g vx a) vy (dogf (upd M g vx a vx))) ve
              (evf (upd M g vx a vx))). split.
  - exists (upd M g vx a). split; [|intros v; reflexivity].
    exists g, a. split; [exact Gg|]. split; [exact Sa|intros v; reflexivity].
  - unfold upd, vx, vy, ve. simpl. reflexivity.
Qed.

Lemma each_hug_ai slot dogf evf (G : aset M) :
  inh M G ->
  (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
  (exists a, one_and M STUDENT a) ->
  (forall k d, ai M slot (ext1 k d) (ext1 k d)) ->
  Forall (fun c => holds M c (Hhug dogf evf G))
         (posts (FAnd (FRand vy) (FAnd slot hug_rest))) ->
  ai M (each_hug slot) G (Hhug dogf evf G).
Proof.
  intros IG HH EX SL HP. exists (Kst G). split; [apply hug_max_ok; assumption|].
  exists (Fhug dogf evf). split; [intros h; apply iff_refl|]. split; [|exact HP].
  intros k Kk. apply hug_body_ok; [|apply SL].
  apply HH. apply (Kst_student G). exact Kk.
Qed.

Lemma ND_dep : NoDup (allposts (each_hug dependent)).
Proof. simpl. constructor; [intros []|constructor]. Qed.

Lemma ND_plain : NoDup (allposts (each_hug plain_indef)).
Proof. simpl. constructor. Qed.

Lemma plain_slot_ok (k : asg M) d :
  ai M plain_indef (ext1 k d) (ext1 k d).
Proof.
  split; [apply seteq_refl|]. apply (card_eq1_intro _ d).
  - exists (upd M k vy d). split; [intros v; reflexivity|apply upd_same].
  - intros d' [h [Hh Eh]]. rewrite <- Eh, (Hh vy). apply upd_same.
Qed.

(* Statement 5 (a). *)
Lemma hug_dep_true dogf evf (G : aset M) :
  inh M G ->
  (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
  (exists a1 a2, one_and M STUDENT a1 /\ one_and M STUDENT a2 /\ dogf a1 <> dogf a2) ->
  true_at M (each_hug dependent) G.
Proof.
  intros IG HH [a1 [a2 [S1 [S2 D]]]].
  apply (proj2 (true_ai (each_hug dependent) G ND_dep IG)).
  exists (Hhug dogf evf G). split; [|simpl; constructor].
  apply each_hug_ai;
    [exact IG|exact HH|exists a1; exact S1|intros k d; apply seteq_refl|].
  simpl. constructor; [|constructor].
  apply (card_ge2_intro _ (dogf a1) (dogf a2) D); apply Hhug_vals; assumption.
Qed.

(* Statement 5 (c). *)
Lemma hug_plain_ai dogf evf (G : aset M) :
  inh M G ->
  (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
  (exists a, one_and M STUDENT a) ->
  ai M (each_hug plain_indef) G (Hhug dogf evf G).
Proof.
  intros IG HH EX.
  apply each_hug_ai;
    [exact IG|exact HH|exact EX|apply plain_slot_ok|simpl; constructor].
Qed.

Lemma hug_plain_true dogf evf (G : aset M) :
  inh M G ->
  (forall a, one_and M STUDENT a -> hugs M a (evf a) (dogf a)) ->
  (exists a, one_and M STUDENT a) ->
  true_at M (each_hug plain_indef) G.
Proof.
  intros IG HH EX.
  apply (proj2 (true_ai (each_hug plain_indef) G ND_plain IG)).
  exists (Hhug dogf evf G). split; [|simpl; constructor].
  apply hug_plain_ai; assumption.
Qed.

(* What each row of the output of the scope of delta says. *)
Lemma hug_rows slot (k : asg M) (Fk : aset M) :
  (forall K K', ai M slot K K' -> seteq M K K') ->
  ai M (FAnd (FRand vy) (FAnd slot hug_rest)) (sing M k) Fk ->
  forall h, Fk h ->
    h vx = k vx /\ one_and M DOG (h vy) /\ rel1 M HUG (h ve) /\
    rel2 M AG (h ve) (h vx) /\ rel2 M TH (h ve) (h vy).
Proof.
  intros TS [K1 [R1 [K2 [AS A]]]] h Fh. apply TS in AS.
  destruct A as [K3 [[E3 C3] [K4 [[E4 C4] [K5 [R5 [K6 [[E6 C6]
                [K7 [[E7 C7] [K8 [[E8 C8] [E9 C9]]]]]]]]]]]]].
  assert (K8h : K8 h) by (apply E9; exact Fh).
  assert (K7h : K7 h) by (apply E8; exact K8h).
  assert (K5h : K5 h) by (apply E6, E7; exact K7h).
  destruct (proj2 R5 h K5h) as [h4 [K4h A4]].
  assert (K3h : K3 h4) by (apply E4; exact K4h).
  assert (K1h : K1 h4) by (apply AS, E3; exact K3h).
  destruct (proj2 R1 h4 K1h) as [g [Gg A1]]. unfold sing in Gg. subst g.
  assert (Ex : h vx = k vx).
  { rewrite <- (A4 vx); [|discriminate]. rewrite <- (A1 vx); [reflexivity|discriminate]. }
  assert (Ey : h4 vy = h vy) by (apply A4; discriminate).
  split; [exact Ex|]. split.
  - rewrite <- Ey. split; [exact (C3 h4 K3h)|exact (C4 h4 K4h)].
  - split; [exact (C7 h K7h)|]. split; [exact (C8 h K8h)|exact (C9 h Fh)].
Qed.

(* Statement 5 (b). *)
Lemma hug_dep_nec (G : aset M) :
  inh M G -> true_at M (each_hug dependent) G ->
  exists a1 e1 b1 a2 e2 b2, hugs M a1 e1 b1 /\ hugs M a2 e2 b2 /\ b1 <> b2.
Proof.
  intros IG T. apply (proj1 (true_ai (each_hug dependent) G ND_dep IG)) in T.
  destruct T as [H [[K [AM [F [U [AF HP]]]]] _]].
  destruct (hug_max_inv G K AM IG) as [_ ST].
  simpl in HP. inversion HP as [|? ? Hc _]; subst.
  apply card_ge2_inv in Hc.
  destruct Hc as [b1 [b2 [D [[h1 [Hh1 E1]] [h2 [Hh2 E2]]]]]].
  apply U in Hh1. destruct Hh1 as [k1 [Kk1 Fh1]].
  apply U in Hh2. destruct Hh2 as [k2 [Kk2 Fh2]].
  assert (TS : forall K K' : aset M, ai M dependent K K' -> seteq M K K')
    by (intros K0 K' E; exact E).
  destruct (hug_rows dependent k1 (F k1) TS (AF k1 Kk1) h1 Fh1)
    as [X1 [D1 [G1 [A1 T1]]]].
  destruct (hug_rows dependent k2 (F k2) TS (AF k2 Kk2) h2 Fh2)
    as [X2 [D2 [G2 [A2 T2]]]].
  exists (h1 vx), (h1 ve), (h1 vy), (h2 vx), (h2 ve), (h2 vy).
  split; [|split].
  - split; [rewrite X1; exact (ST k1 Kk1)|].
    split; [exact D1|]. split; [exact G1|]. split; [exact A1|exact T1].
  - split; [rewrite X2; exact (ST k2 Kk2)|].
    split; [exact D2|]. split; [exact G2|]. split; [exact A2|exact T2].
  - rewrite E1, E2. exact D.
Qed.

(* Statement 5 (d). *)
Lemma hug_no_students (G : aset M) :
  inh M G -> (forall a, ~ one_and M STUDENT a) ->
  ~ true_at M (each_hug plain_indef) G.
Proof.
  intros IG NS T. apply (proj1 (true_ai (each_hug plain_indef) G ND_plain IG)) in T.
  destruct T as [H [[K [AM _]] _]].
  destruct (hug_max_inv G K AM IG) as [[k Kk] ST].
  exact (NS (k vx) (ST k Kk)).
Qed.

End Core.

(* ================================================================== *)
(* Statement 1                                                        *)
(* ================================================================== *)

Definition Mbool : model :=
  mkModel bool (fun _ => True) (fun a b => a = b) (fun _ _ => False)
          (fun _ _ _ => False).

Theorem index_elimination : index_elimination_statement.
Proof.
  split; [|split; [|split]].
  - intros M f ND G H z z' IG DJ. exact (elim M f ND G H z z' IG DJ).
  - intros M f G ND IG. exact (true_ai M f G ND IG).
  - (* a repeated post-supposition *)
    pose (c := CEvGt 0 1).
    pose (b0 := (fun _ => true) : asg Mbool).
    exists Mbool, (FAnd (FPost c) (FAnd (FDelta (FPost c)) (FRand 0))),
           (sing Mbool b0).
    split; [exists b0; reflexivity|]. split.
    + exists (fun h => h = b0 \/ h = upd Mbool b0 0 false), [c]. split.
      * exists (sing Mbool b0), [c]. split; [split; [apply seteq_refl|apply ixeq_refl]|].
        exists (sing Mbool b0), [c]. split.
        -- split; [apply ixeq_refl|]. exists (fun g => sing Mbool g), []. split; [|split].
           ++ intros h. unfold sing. split.
              ** intros ->. exists b0. split; reflexivity.
              ** intros [g [-> ->]]. reflexivity.
           ++ intros g Gg. split; [apply seteq_refl|]. intros d. simpl. tauto.
           ++ constructor.
        -- split; [|apply ixeq_refl]. split.
           ++ intros g Gg. unfold sing in Gg. subst g. exists b0.
              split; [left; reflexivity|intros; reflexivity].
           ++ intros h [->| ->]; exists b0; (split; [reflexivity|]).
              ** intros; reflexivity.
              ** intros v Dv. symmetry. apply upd_other. exact Dv.
      * constructor; [|constructor].
        apply (card_ge2_intro Mbool _ true false); [discriminate| |].
        -- exists b0. split; [left; reflexivity|reflexivity].
        -- exists (upd Mbool b0 0 false). split; [right; reflexivity|reflexivity].
    + intros [H [[K1 [E1 [K2 [[F [U [A HP]]] R]]]] _]].
      inversion HP as [|? ? Hc _]; subst.
      apply card_ge2_inv in Hc. destruct Hc as [a [b [D [[h1 [Kh1 Ea]] [h2 [Kh2 Eb]]]]]].
      assert (X : forall h, K2 h -> h = b0).
      { intros h Kh. apply U in Kh. destruct Kh as [g [Gg Fg]].
        assert (Gb : g = b0) by (apply E1 in Gg; exact Gg). subst g.
        exact (proj2 (A b0 Gg h) Fg). }
      apply D. rewrite <- Ea, <- Eb, (X h1 Kh1), (X h2 Kh2). reflexivity.
  - (* the empty context *)
    exists Mbool, (FDelta (FPost (CEvGt 0 1))). split; [|split].
    + simpl. constructor; [intros []|constructor].
    + exists (fun _ => False), []. split; [|constructor].
      split; [apply ixeq_refl|]. exists (fun _ _ => False), []. split; [|split].
      * intros h. split; [intros []|intros [g [[] _]]].
      * intros g [].
      * constructor.
    + intros [H [[F [U [_ HP]]] _]]. inversion HP as [|? ? Hc _]; subst.
      apply card_ge2_inv in Hc. destruct Hc as [a [b [_ [[h1 [Hh1 _]] _]]]].
      apply U in Hh1. destruct Hh1 as [g [[] _]].
Qed.

(* ================================================================== *)
(* Statements 2 and 3                                                 *)
(* ================================================================== *)

Theorem widest_scope : widest_scope_statement.
Proof.
  intros M G IG. split.
  - intros A B R c PA PB PR. split.
    + exact (widest_a M B R c G PB PR IG).
    + exact (widest_b M A B R c G PA PB PR IG).
  - exact (widest_b M hug_max (FRand vy) hug_rest (CEvGt vy 1) G
                    eq_refl eq_refl eq_refl IG).
Qed.

Theorem distributive_delay : distributive_delay_statement.
Proof.
  intros M A B T c G PA PB PT TT DC IG.
  exact (distr_delay M A B T c G PA PB PT TT DC IG).
Qed.

(* Supplementary to statement 3 (not one of the eight statements): the
   hypothesis that T is a test cannot simply be dropped.  If T assigns
   the variable of c again, the delayed check sees the new values.
   R is relation 0 (true of [true]), Q is relation 1 (true of [false]). *)
Definition Mrq : model :=
  mkModel bool (fun _ => True) (fun a b => a = b)
    (fun r d => match r with 0 => d = true | _ => d = false end)
    (fun _ _ _ => False).

Lemma distributive_delay_needs_test :
  exists (A B T : form) (c : cond) (G : aset Mrq),
    plain A /\ plain B /\ plain T /\ distributive c /\ inh Mrq G /\
    ~ true_at Mrq (FAnd A (FDelta (FAnd B (FAnd (FPost c) T)))) G /\
    true_at Mrq (FAnd A (FDelta (FAnd B (FAnd (FCond c) T)))) G.
Proof.
  pose (b0 := (fun _ => true) : asg Mrq).
  exists (FRand 5), (FRand 0), (FAnd (FRand 0) (FCond (CRel1 1 0))),
         (CRel1 0 0), (sing Mrq b0).
  assert (IG : inh Mrq (sing Mrq b0)) by (exists b0; reflexivity).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [exact IG|]. split.
  - intros T.
    assert (ND : NoDup (allposts (FAnd (FRand 5)
              (FDelta (FAnd (FRand 0) (FAnd (FPost (CRel1 0 0))
                 (FAnd (FRand 0) (FCond (CRel1 1 0)))))))))
      by (simpl; constructor; [intros []|constructor]).
    apply (proj1 (true_ai Mrq _ _ ND IG)) in T.
    destruct T as [H [AI _]]. assert (AI' := AI).
    destruct AI' as [K [RK [F [U [AF HP]]]]].
    destruct (ai_inh Mrq _ _ _ AI IG) as [h Hh].
    simpl in HP. inversion HP as [|? ? Hc _]; subst.
    assert (E1 := Hc h Hh). simpl in E1.
    apply U in Hh. destruct Hh as [g [Kg Fh]].
    destruct (AF g Kg) as [K1 [_ [K2 [_ [K3 [_ [_ CQ]]]]]]].
    assert (E2 := CQ h Fh). simpl in E2. rewrite E1 in E2. discriminate E2.
  - assert (ND : NoDup (allposts (FAnd (FRand 5)
              (FDelta (FAnd (FRand 0) (FAnd (FCond (CRel1 0 0))
                 (FAnd (FRand 0) (FCond (CRel1 1 0)))))))))
      by (simpl; constructor).
    apply (proj2 (true_ai Mrq _ _ ND IG)).
    exists (sing Mrq (upd Mrq b0 0 false)). split; [|simpl; constructor].
    exists (sing Mrq b0). split.
    { split; intros g Gg; exists g; (split; [exact Gg|intros; reflexivity]). }
    exists (fun g => sing Mrq (upd Mrq g 0 false)). split; [|split].
    + intros h. unfold sing. split.
      * intros ->. exists b0. split; reflexivity.
      * intros [g [-> ->]]. reflexivity.
    + intros g Gg. exists (sing Mrq (upd Mrq g 0 true)). split.
      { split.
        - intros g1 ->. exists (upd Mrq g 0 true). split; [reflexivity|].
          intros v Dv. symmetry. apply upd_other. exact Dv.
        - intros h ->. exists g. split; [reflexivity|].
          intros v Dv. symmetry. apply upd_other. exact Dv. }
      exists (sing Mrq (upd Mrq g 0 true)). split.
      { split; [apply seteq_refl|]. intros h ->. reflexivity. }
      exists (sing Mrq (upd Mrq g 0 false)). split.
      { split.
        - intros g1 ->. exists (upd Mrq g 0 false). split; [reflexivity|].
          intros v Dv. rewrite !upd_other; [reflexivity|exact Dv|exact Dv].
        - intros h ->. exists (upd Mrq g 0 true). split; [reflexivity|].
          intros v Dv. rewrite !upd_other; [reflexivity|exact Dv|exact Dv]. }
      split; [apply seteq_refl|]. intros h ->. reflexivity.
    + simpl. constructor.
Qed.

(* ================================================================== *)
(* Statement 4                                                        *)
(* ================================================================== *)

(* One hugging (0) with two themes (1 and 2): the theta-role is not a
   function. *)
Definition Mnf : model :=
  mkModel nat (fun _ => True) (fun a b => a = b)
    (fun r d => match r with 0 => d = 1 \/ d = 2 | 1 => d = 0 | _ => False end)
    (fun r a b => match r with 0 => a = 0 /\ (b = 1 \/ b = 2) | _ => False end).

Theorem theta_blocks_plurality : theta_blocks_plurality_statement.
Proof.
  split; [|split].
  - intros M A x C e T th G PA FN IG. exact (unlicensed_false M A x C e T th G PA FN IG).
  - intros M A y C e T th G PA FN D IG. exact (local_false M A y C e T th G PA FN D IG).
  - pose (n0 := (fun _ => 0) : asg Mnf).
    exists Mnf, (sing Mnf n0). split; [exists n0; reflexivity|].
    assert (IG : inh Mnf (sing Mnf n0)) by (exists n0; reflexivity).
    assert (ND : NoDup (allposts (unlicensed (FRand 0) 0 [CRel1 0 0] 1 [CRel1 1 1] 0))).
    { simpl. constructor; [intros []|constructor]. }
    apply (proj2 (true_ai Mnf _ _ ND IG)).
    pose (K1 := (fun h => exists d, (d = 1 \/ d = 2) /\
                           forall v, h v = upd Mnf n0 0 d v) : aset Mnf).
    pose (H := (fun h => exists d, (d = 1 \/ d = 2) /\
                          forall v, h v = upd Mnf (upd Mnf n0 0 d) 1 0 v) : aset Mnf).
    exists H. split.
    + exists K1. split.
      { split.
        - intros g Gg. unfold sing in Gg. subst g. exists (upd Mnf n0 0 1).
          split; [exists 1; split; [left; reflexivity|intros; reflexivity]|].
          intros v Dv. symmetry. apply upd_other. exact Dv.
        - intros h [d [_ Eh]]. exists n0. split; [reflexivity|].
          intros v Dv. rewrite (Eh v). symmetry. apply upd_other. exact Dv. }
      exists K1. split; [apply seteq_refl|].
      exists K1. split.
      { split; [apply seteq_refl|]. intros h [d [Hd Eh]]. rewrite (Eh 0). exact Hd. }
      exists H. split.
      { split.
        - intros h [d [Hd Eh]]. exists (upd Mnf h 1 0). split.
          + exists d. split; [exact Hd|]. intros v. unfold upd. rewrite (Eh v). reflexivity.
          + intros v Dv. symmetry. apply upd_other. exact Dv.
        - intros h [d [Hd Eh]]. exists (upd Mnf n0 0 d). split.
          + exists d. split; [exact Hd|intros; reflexivity].
          + intros v Dv. rewrite (Eh v). symmetry. apply upd_other. exact Dv. }
      exists H. split.
      { split; [apply seteq_refl|]. apply (card_eq1_intro Mnf _ 0).
        - exists (upd Mnf (upd Mnf n0 0 1) 1 0). split; [|reflexivity].
          exists 1. split; [left; reflexivity|intros; reflexivity].
        - intros d' [h [[d [Hd Eh]] E]]. rewrite <- E, (Eh 1). reflexivity. }
      exists H. split.
      { split; [apply seteq_refl|]. intros h [d [Hd Eh]]. rewrite (Eh 1). reflexivity. }
      split; [apply seteq_refl|]. intros h [d [Hd Eh]]. rewrite (Eh 1), (Eh 0).
      split; [reflexivity|exact Hd].
    + simpl. constructor; [|constructor].
      apply (card_ge2_intro Mnf _ 1 2); [discriminate| |].
      * exists (upd Mnf (upd Mnf n0 0 1) 1 0). split; [|reflexivity].
        exists 1. split; [left; reflexivity|intros; reflexivity].
      * exists (upd Mnf (upd Mnf n0 0 2) 1 0). split; [|reflexivity].
        exists 2. split; [right; reflexivity|intros; reflexivity].
Qed.

(* ================================================================== *)
(* Statement 5                                                        *)
(* ================================================================== *)

Theorem delta_licensing : delta_licensing_statement.
Proof.
  intros M G IG. split; [|split; [|split]].
  - intros dogf evf HH EX. exact (hug_dep_true M dogf evf G IG HH EX).
  - exact (hug_dep_nec M G IG).
  - intros dogf evf HH EX. exact (hug_plain_true M dogf evf G IG HH EX).
  - exact (hug_no_students M G IG).
Qed.

(* ================================================================== *)
(* Statement 6                                                        *)
(* ================================================================== *)

Definition dog_own (a : hent) : hent :=
  match a with St2 => Dg2 | St3 => Dg3 | _ => Dg1 end.
Definition dog_two (a : hent) : hent :=
  match a with St3 => Dg2 | _ => Dg1 end.
Definition ev_of (a : hent) : hent :=
  match a with St2 => Hg2 | St3 => Hg3 | _ => Hg1 end.

Lemma hm_one th (a : hent) :
  card_eq (hug_model th)
    (fun d => part_of (hug_model th) d a /\ atomic (hug_model th) d) 1.
Proof.
  apply (card_eq1_intro (hug_model th) _ a); simpl; [split; auto|].
  intros d [E _]. exact E.
Qed.

Lemma hm_student th (a : hent) :
  a = St1 \/ a = St2 \/ a = St3 -> one_and (hug_model th) STUDENT a.
Proof. intros S. split; [apply hm_one|exact S]. Qed.

Ltac hug_facts :=
  unfold hugs, one_and;
  repeat match goal with |- _ /\ _ => split end;
  try apply hm_one; simpl; auto 10.

Lemma own_hugs : forall a, one_and M_own STUDENT a -> hugs M_own a (ev_of a) (dog_own a).
Proof. intros a [_ [->|[->| ->]]]; hug_facts. Qed.

Lemma two_hugs : forall a, one_and M_two STUDENT a -> hugs M_two a (ev_of a) (dog_two a).
Proof. intros a [_ [->|[->| ->]]]; hug_facts. Qed.

Lemma same_hugs : forall a, one_and M_same STUDENT a -> hugs M_same a (ev_of a) Dg1.
Proof. intros a [_ [->|[->| ->]]]; hug_facts. Qed.

Lemma same_false (G : aset M_same) :
  inh M_same G -> ~ true_at M_same (each_hug dependent) G.
Proof.
  intros IG T.
  destruct (hug_dep_nec M_same G IG T) as [a1 [e1 [b1 [a2 [e2 [b2 [H1 [H2 D]]]]]]]].
  destruct H1 as [_ [_ [_ [_ T1]]]]. destruct H2 as [_ [_ [_ [_ T2]]]].
  simpl in T1, T2. destruct T1 as [_ E1]. destruct T2 as [_ E2].
  apply D. rewrite E1, E2. reflexivity.
Qed.

Lemma same_plain (G : aset M_same) :
  inh M_same G -> true_at M_same (each_hug plain_indef) G.
Proof.
  intros IG. apply (hug_plain_true M_same (fun _ => Dg1) ev_of G IG same_hugs).
  exists St1. apply hm_student. auto.
Qed.

Lemma own_functional : functional M_own TH.
Proof.
  intros a b b' H1 H2. simpl in H1, H2.
  destruct H1 as [[E1 ->]|[[E1 ->]|[E1 ->]]];
    destruct H2 as [[E2 ->]|[[E2 ->]|[E2 ->]]];
    try reflexivity; rewrite E1 in E2; discriminate.
Qed.

Theorem hug_examples : hug_examples_statement.
Proof.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - (* a *)
    intros G IG. apply (hug_dep_true M_own dog_own ev_of G IG own_hugs).
    exists St1, St3. split; [apply hm_student; auto|].
    split; [apply hm_student; auto|discriminate].
  - (* b *) exact same_false.
  - (* c *)
    intros G IG. apply (hug_dep_true M_two dog_two ev_of G IG two_hugs).
    exists St1, St3. split; [apply hm_student; auto|].
    split; [apply hm_student; auto|discriminate].
  - (* d *) exact same_plain.
  - (* e *)
    intros G IG.
    apply (local_false M_own hug_max vy [CDom vy 1; CRel1 DOG vy] ve
                       [CRel1 HUG ve; CRel2 AG ve vx] TH G);
      [reflexivity|exact own_functional|discriminate|exact IG].
  - (* f *)
    intros G IG.
    assert (ND : NoDup (allposts (FAnd (each_hug plain_indef) (FCond (CEvGt vy 1)))))
      by (simpl; constructor).
    apply (proj2 (true_ai M_own _ G ND IG)).
    exists (Hhug M_own dog_own ev_of G). split; [|simpl; constructor].
    exists (Hhug M_own dog_own ev_of G). split.
    + apply (hug_plain_ai M_own dog_own ev_of G IG own_hugs).
      exists St1. apply hm_student. auto.
    + split; [apply seteq_refl|].
      apply (card_ge2_intro M_own _ Dg1 Dg2); [discriminate| |].
      * apply (Hhug_vals M_own dog_own ev_of G St1 IG). apply hm_student. auto.
      * apply (Hhug_vals M_own dog_own ev_of G St2 IG). apply hm_student. auto.
  - (* g *)
    split; [|split].
    + intros [Hc _]. apply card_ge2_inv in Hc.
      destruct Hc as [a [b [D [[h1 [S1 E1]] [h2 [S2 E2]]]]]].
      unfold sing in S1, S2. subst h1 h2. apply D. rewrite <- E1, <- E2. reflexivity.
    + assert (IG : inh M_same G2) by (exists g0; left; reflexivity).
      split; [|exact (same_plain G2 IG)].
      apply (card_ge2_intro M_same _ St1 Dg2); [discriminate| |].
      * exists g0. split; [left; reflexivity|reflexivity].
      * exists (upd M_same g0 vy Dg2). split; [right; reflexivity|reflexivity].
    + apply same_false. exists g0. left. reflexivity.
Qed.

(* ================================================================== *)
(* Statement 7                                                        *)
(* ================================================================== *)

Lemma flip_la_inv (M : model) (G H : aset M) :
  ai M flip_la G H ->
  exists K6 K7 : aset M,
    holds M (CRel1 FLIP te) K6 /\
    ai M (FMax2 te' tx' (conds [CEvGt te' 1; CRpart te' te]
                               (FCond (CRpart tx' tx)))) K6 K7 /\
    seteq M K7 H /\ holds M (CRel2 TTH te' tx') H.
Proof.
  intros [K1 [R1 [K2 [E2 AC]]]].
  apply ai_conds_inv in AC.
  destruct AC as [K3 [E3 [FC [K4 [R4 [K5 [[E5 C5] AC2]]]]]]].
  apply ai_conds_inv in AC2. destruct AC2 as [K6 [E6 [FF [K7 [AM [E7 CT]]]]]].
  exists K6, K7. split; [inversion FF; assumption|]. split; [exact AM|].
  split; assumption.
Qed.

Lemma la_step_inv (M : model) (K6 H0 : aset M) :
  (exists K, rassign M te' K6 K /\ exists K', rassign M tx' K K' /\
     ai M (conds [CEvGt te' 1; CRpart te' te] (FCond (CRpart tx' tx))) K' H0) ->
  (forall y, y <> te' -> y <> tx' -> forall d, vals M K6 y d <-> vals M H0 y d) /\
  holds M (CEvGt te' 1) H0 /\ holds M (CRpart te' te) H0 /\
  holds M (CRpart tx' tx) H0 /\
  (exists K, rassign M te' K6 K /\ rassign M tx' K H0).
Proof.
  intros [K [R [K' [R' AC]]]]. apply ai_conds_inv in AC.
  destruct AC as [Kc [Ec [FC [Ed Cd]]]].
  assert (E : seteq M K' H0) by (eapply seteq_trans; eassumption).
  inversion FC as [|? ? C1 FC']; subst. inversion FC' as [|? ? C2 _]; subst.
  split; [|split; [|split; [|split]]].
  - intros y D1 D2 d. rewrite (rassign_vals M te' y K6 K R D1 d).
    rewrite (rassign_vals M tx' y K K' R' D2 d). apply vals_seteq. exact E.
  - exact (holds_seteq M _ Kc H0 Ed C1).
  - exact (holds_seteq M _ Kc H0 Ed C2).
  - exact Cd.
  - exists K. split; [exact R|].
    exact (rassign_seteq M tx' K K K' H0 (seteq_refl M K) E R').
Qed.

Lemma tent_dec (a b : tent) : {a = b} + {a <> b}.
Proof. decide equality. Qed.

Definition tort (t : tent) : Prop := t = To1 \/ t = To2 \/ t = To3.
Definition pair_ft (a b : tent) : Prop :=
  (a = Fl1 /\ b = To1) \/ (a = Fl2 /\ b = To2) \/ (a = Fl3 /\ b = To3).

Lemma tm_one flip th (t : tent) : tort t ->
  card_eq (tort_model flip th)
    (fun d => part_of (tort_model flip th) d t /\ atomic (tort_model flip th) d) 1.
Proof.
  intros Tt. apply (card_eq1_intro (tort_model flip th) _ t); simpl.
  - split; [left; reflexivity|]. destruct Tt as [->|[->| ->]]; discriminate.
  - intros d [[E|[E _]] _]; [exact E|].
    destruct Tt as [->|[->| ->]]; discriminate.
Qed.

(* (a): the output (104). *)
Definition frow (g : asg M_flip) (t a b : tent) : asg M_flip :=
  upd M_flip (upd M_flip (upd M_flip (upd M_flip g tx t) te Fl123) te' a) tx' b.

Lemma frow_vals g t a b :
  frow g t a b tx = t /\ frow g t a b te = Fl123 /\
  frow g t a b te' = a /\ frow g t a b tx' = b.
Proof. unfold frow, upd, tx, te, te', tx'. simpl. auto. Qed.

Definition Kf1 (G : aset M_flip) : aset M_flip :=
  fun h => exists g t, G g /\ tort t /\ forall v, h v = upd M_flip g tx t v.
Definition Kf2 (G : aset M_flip) : aset M_flip :=
  fun h => exists g t, G g /\ tort t /\
    forall v, h v = upd M_flip (upd M_flip g tx t) te Fl123 v.
Definition Kfa (G : aset M_flip) : aset M_flip :=
  fun h => exists g t a b, G g /\ tort t /\ pair_ft a b /\
    forall v, h v = upd M_flip (upd M_flip (upd M_flip g tx t) te Fl123) te' a v.
Definition Hf (G : aset M_flip) : aset M_flip :=
  fun h => exists g t a b, G g /\ tort t /\ pair_ft a b /\
    forall v, h v = frow g t a b v.

Lemma Hf_row G h : Hf G h ->
  exists t a b, tort t /\ pair_ft a b /\
    h tx = t /\ h te = Fl123 /\ h te' = a /\ h tx' = b.
Proof.
  intros [g [t [a [b [Gg [Tt [Pab Eh]]]]]]]. exists t, a, b.
  rewrite (Eh tx), (Eh te), (Eh te'), (Eh tx').
  destruct (frow_vals g t a b) as [E1 [E2 [E3 E4]]]. rewrite E1, E2, E3, E4.
  repeat split; auto.
Qed.

Lemma Hf_in G g t a b : G g -> tort t -> pair_ft a b -> Hf G (frow g t a b).
Proof.
  intros Gg Tt Pab. exists g, t, a, b. split; [exact Gg|]. split; [exact Tt|].
  split; [exact Pab|intros; reflexivity].
Qed.

Lemma pair_flip a b : pair_ft a b -> (a = Fl1 \/ a = Fl2 \/ a = Fl3) /\ tort b.
Proof. unfold tort. intros [[-> ->]|[[-> ->]|[-> ->]]]; auto. Qed.

Lemma flip_true (G : aset M_flip) : inh M_flip G -> true_at M_flip flip_la G.
Proof.
  intros IG. assert (IG' := IG). destruct IG' as [g0 Gg0].
  assert (ND : NoDup (allposts flip_la)) by (simpl; constructor; [intros []|constructor]).
  apply (proj2 (true_ai M_flip flip_la G ND IG)).
  (* facts about the output *)
  assert (Vx : forall t, tort t -> vals M_flip (Hf G) tx t).
  { intros t Tt. exists (frow g0 t Fl1 To1).
    split; [apply Hf_in; auto; left; auto|]. apply (frow_vals g0 t Fl1 To1). }
  assert (Ve : forall d, vals M_flip (Hf G) te d -> d = Fl123).
  { intros d [h [Hh E]]. destruct (Hf_row G h Hh) as [t [a [b [_ [_ [_ [E2 _]]]]]]].
    rewrite <- E. exact E2. }
  assert (Vx2 : card_ge M_flip (vals M_flip (Hf G) tx) 2).
  { apply (card_ge2_intro M_flip _ To1 To2); [discriminate| |]; apply Vx; unfold tort; auto. }
  assert (Ne2 : ~ card_ge M_flip (vals M_flip (Hf G) te) 2).
  { intros C. apply card_ge2_inv in C. destruct C as [a [b [D [Va Vb]]]].
    apply D. rewrite (Ve a Va), (Ve b Vb). reflexivity. }
  exists (Hf G). split.
  2:{ simpl. constructor; [exact Vx2|constructor]. }
  exists (Kf1 G). split.
  { split.
    - intros g Gg. exists (upd M_flip g tx To1). split.
      + exists g, To1. split; [exact Gg|]. split; [left; reflexivity|intros; reflexivity].
      + intros v Dv. symmetry. apply upd_other. exact Dv.
    - intros h [g [t [Gg [_ Eh]]]]. exists g. split; [exact Gg|].
      intros v Dv. rewrite (Eh v). symmetry. apply upd_other. exact Dv. }
  exists (Kf1 G). split; [apply seteq_refl|].
  exists (Kf1 G). split.
  { split; [apply seteq_refl|]. intros h [g [t [_ [Tt Eh]]]].
    rewrite (Eh tx), upd_same. apply tm_one. exact Tt. }
  exists (Kf1 G). split.
  { split; [apply seteq_refl|]. intros h [g [t [_ [Tt Eh]]]].
    rewrite (Eh tx), upd_same. exact Tt. }
  exists (Kf2 G). split.
  { split.
    - intros h [g [t [Gg [Tt Eh]]]]. exists (upd M_flip h te Fl123). split.
      + exists g, t. split; [exact Gg|]. split; [exact Tt|].
        intros v. unfold upd. rewrite (Eh v). reflexivity.
      + intros v Dv. symmetry. apply upd_other. exact Dv.
    - intros h [g [t [Gg [Tt Eh]]]]. exists (upd M_flip g tx t). split.
      + exists g, t. split; [exact Gg|]. split; [exact Tt|intros; reflexivity].
      + intros v Dv. rewrite (Eh v). symmetry. apply upd_other. exact Dv. }
  exists (Kf2 G). split.
  { split; [apply seteq_refl|]. apply (card_eq1_intro M_flip _ Fl123).
    - exists (upd M_flip (upd M_flip g0 tx To1) te Fl123). split; [|apply upd_same].
      exists g0, To1. split; [exact Gg0|]. split; [left; reflexivity|intros; reflexivity].
    - intros d [h [[g [t [_ [_ Eh]]]] E]]. rewrite <- E, (Eh te). apply upd_same. }
  exists (Kf2 G). split.
  { split; [apply seteq_refl|]. intros h [g [t [_ [_ Eh]]]].
    rewrite (Eh te), upd_same. simpl. auto. }
  exists (Hf G). split.
  2:{ split; [apply seteq_refl|]. intros h Hh.
      destruct (Hf_row G h Hh) as [t [a [b [_ [Pab [_ [_ [E3 E4]]]]]]]].
      rewrite E3, E4. exact Pab. }
  split.
  - exists (Kfa G). split.
    { split.
      - intros h [g [t [Gg [Tt Eh]]]]. exists (upd M_flip h te' Fl1). split.
        + exists g, t, Fl1, To1. split; [exact Gg|]. split; [exact Tt|].
          split; [left; auto|]. intros v. unfold upd. rewrite (Eh v). reflexivity.
        + intros v Dv. symmetry. apply upd_other. exact Dv.
      - intros h [g [t [a [b [Gg [Tt [_ Eh]]]]]]].
        exists (upd M_flip (upd M_flip g tx t) te Fl123). split.
        + exists g, t. split; [exact Gg|]. split; [exact Tt|intros; reflexivity].
        + intros v Dv. rewrite (Eh v). symmetry. apply upd_other. exact Dv. }
    exists (Hf G). split.
    { split.
      - intros h [g [t [a [b [Gg [Tt [Pab Eh]]]]]]]. exists (upd M_flip h tx' b). split.
        + exists g, t, a, b. split; [exact Gg|]. split; [exact Tt|]. split; [exact Pab|].
          intros v. unfold frow, upd. rewrite (Eh v). reflexivity.
        + intros v Dv. symmetry. apply upd_other. exact Dv.
      - intros h [g [t [a [b [Gg [Tt [Pab Eh]]]]]]].
        exists (upd M_flip (upd M_flip (upd M_flip g tx t) te Fl123) te' a). split.
        + exists g, t, a, b. split; [exact Gg|]. split; [exact Tt|].
          split; [exact Pab|intros; reflexivity].
        + intros v Dv. rewrite (Eh v). unfold frow. symmetry. apply upd_other. exact Dv. }
    exists (Hf G). split.
    { split; [apply seteq_refl|].
      apply (card_ge2_intro M_flip _ Fl1 Fl2); [discriminate| |].
      - exists (frow g0 To1 Fl1 To1).
        split; [apply Hf_in; unfold tort, pair_ft; auto|]. apply (frow_vals g0 To1 Fl1 To1).
      - exists (frow g0 To1 Fl2 To2).
        split; [apply Hf_in; unfold tort, pair_ft; auto|]. apply (frow_vals g0 To1 Fl2 To2). }
    exists (Hf G). split.
    { split; [apply seteq_refl|]. intros h Hh.
      destruct (Hf_row G h Hh) as [t [a [b [_ [Pab [_ [E2 [E3 _]]]]]]]].
      destruct (pair_flip a b Pab) as [Fa _].
      right. split; [exact Ne2|]. rewrite E3. split.
      - simpl. destruct Fa as [->|[->| ->]]; discriminate.
      - exists Fl123. split; [exists h; split; assumption|].
        simpl. right. split; [reflexivity|exact Fa]. }
    split; [apply seteq_refl|]. intros h Hh.
    destruct (Hf_row G h Hh) as [t [a [b [_ [Pab [_ [_ [_ E4]]]]]]]].
    destruct (pair_flip a b Pab) as [_ Tb].
    left. split; [exact Vx2|]. rewrite E4. apply Vx. exact Tb.
  - (* maximality *)
    intros [H' [PS ST]].
    destruct (la_step_inv M_flip (Kf2 G) H' ST) as [VV [_ [P1 [P2 _]]]].
    assert (K2x : forall d, vals M_flip (Kf2 G) tx d <-> tort d).
    { intros d. split.
      - intros [h [[g [t [_ [Tt Eh]]]] E]]. rewrite <- E, (Eh tx).
        unfold upd, tx, te. simpl. exact Tt.
      - intros Td. exists (upd M_flip (upd M_flip g0 tx d) te Fl123).
        split; [|unfold upd, tx, te; simpl; reflexivity].
        exists g0, d. split; [exact Gg0|]. split; [exact Td|intros; reflexivity]. }
    assert (K2e : forall d, vals M_flip (Kf2 G) te d -> d = Fl123).
    { intros d [h [[g [t [_ [_ Eh]]]] E]]. rewrite <- E, (Eh te). apply upd_same. }
    destruct PS as [[_ N]|[_ N]]; apply N; intros d [h [Hh E]].
    + (* values of e' *)
      destruct (P1 h Hh) as [[C _]|[_ [At [v [Vv Pv]]]]].
      * exfalso. apply card_ge2_inv in C. destruct C as [a [b [D [Va Vb]]]].
        apply D.
        rewrite (K2e a (proj2 (VV te ltac:(discriminate) ltac:(discriminate) a) Va)).
        rewrite (K2e b (proj2 (VV te ltac:(discriminate) ltac:(discriminate) b) Vb)).
        reflexivity.
      * rewrite E in At, Pv.
        rewrite (K2e v (proj2 (VV te ltac:(discriminate) ltac:(discriminate) v) Vv)) in Pv.
        simpl in At, Pv. destruct Pv as [Pv|[_ Pv]]; [contradiction|].
        destruct Pv as [->|[->| ->]].
        -- exists (frow g0 To1 Fl1 To1).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl1 To1).
        -- exists (frow g0 To1 Fl2 To2).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl2 To2).
        -- exists (frow g0 To1 Fl3 To3).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl3 To3).
    + (* values of x' *)
      destruct (P2 h Hh) as [[_ Vd]|[NC _]].
      * rewrite E in Vd.
        apply (VV tx ltac:(discriminate) ltac:(discriminate) d) in Vd.
        apply K2x in Vd. destruct Vd as [->|[->| ->]].
        -- exists (frow g0 To1 Fl1 To1).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl1 To1).
        -- exists (frow g0 To1 Fl2 To2).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl2 To2).
        -- exists (frow g0 To1 Fl3 To3).
           split; [apply Hf_in; unfold tort, pair_ft; auto|].
           apply (frow_vals g0 To1 Fl3 To3).
      * exfalso. apply NC. apply (card_ge2_intro M_flip _ To1 To2); [discriminate| |];
          apply (VV tx ltac:(discriminate) ltac:(discriminate)); apply K2x;
          unfold tort; auto.
Qed.

(* (b): one flipping. *)
Lemma oneflip_false (G : aset M_oneflip) :
  inh M_oneflip G -> ~ true_at M_oneflip flip_la G.
Proof.
  intros IG T.
  assert (ND : NoDup (allposts flip_la)) by (simpl; constructor; [intros []|constructor]).
  apply (proj1 (true_ai M_oneflip flip_la G ND IG)) in T. destruct T as [H [AI _]].
  destruct (flip_la_inv M_oneflip G H AI) as [K6 [K7 [CF [[ST _] _]]]].
  destruct (la_step_inv M_oneflip K6 K7 ST) as [VV [C1 [P1 _]]].
  assert (Ke : forall d, vals M_oneflip K7 te d -> d = Fl1).
  { intros d Vd. apply (VV te ltac:(discriminate) ltac:(discriminate) d) in Vd.
    destruct Vd as [h [Kh E]]. rewrite <- E. exact (CF h Kh). }
  assert (Ke' : forall d, vals M_oneflip K7 te' d -> d = Fl1).
  { intros d [h [Hh E]]. destruct (P1 h Hh) as [[C _]|[_ [At [v [Vv Pv]]]]].
    - exfalso. apply card_ge2_inv in C. destruct C as [a [b [D [Va Vb]]]].
      apply D. rewrite (Ke a Va), (Ke b Vb). reflexivity.
    - rewrite E in Pv. rewrite (Ke v Vv) in Pv. simpl in Pv.
      destruct Pv as [Pv|[Pv _]]; [exact Pv|discriminate]. }
  apply card_ge2_inv in C1. destruct C1 as [a [b [D [Va Vb]]]].
  apply D. rewrite (Ke' a Va), (Ke' b Vb). reflexivity.
Qed.

(* (c): the same tortilla flipped repeatedly. *)
Lemma sametort_false (G : aset M_sametort) :
  inh M_sametort G -> ~ true_at M_sametort flip_la G.
Proof.
  intros IG T.
  assert (ND : NoDup (allposts flip_la)) by (simpl; constructor; [intros []|constructor]).
  apply (proj1 (true_ai M_sametort flip_la G ND IG)) in T. destruct T as [H [AI HP]].
  simpl in HP. inversion HP as [|? ? Hc _]; subst.
  destruct (flip_la_inv M_sametort G H AI) as [K6 [K7 [_ [[ST N] [E7 CT]]]]].
  destruct (la_step_inv M_sametort K6 K7 ST) as [VV [C1 [P1 [P2 [Ka [Ra Rb]]]]]].
  assert (Hc7 : card_ge M_sametort (vals M_sametort K7 tx) 2).
  { eapply card_ge_mono; [|exact Hc]. intros d. apply (vals_seteq M_sametort K7 H tx E7 d). }
  destruct (card_ge2_inv M_sametort _ Hc7) as [a [b [D [Va Vb]]]].
  assert (EX : exists t, t <> To1 /\ vals M_sametort K7 tx t).
  { destruct (tent_dec a To1) as [Ea|Na].
    - exists b. split; [|exact Vb]. intros Eb. apply D. rewrite Ea, Eb. reflexivity.
    - exists a. split; assumption. }
  destruct EX as [t [Nt Vt]].
  assert (NV : ~ vals M_sametort K7 tx' t).
  { intros [r [Kr Er]]. assert (TR := CT r (proj1 (E7 r) Kr)). simpl in TR.
    destruct TR as [_ E]. apply Nt. rewrite <- Er. exact E. }
  pose (H' := (fun h' => K7 h' \/
                 exists h, K7 h /\ forall v, h' v = upd M_sametort h tx' t v)
              : aset M_sametort).
  assert (SUB : forall h, K7 h -> H' h) by (intros h Kh; left; exact Kh).
  assert (VE : forall y, y <> tx' ->
                 forall d, vals M_sametort K7 y d <-> vals M_sametort H' y d).
  { intros y Dy d. split.
    - apply vals_sub. exact SUB.
    - intros [h' [[Kh|[h [Kh Eh]]] E]].
      + exists h'. split; assumption.
      + exists h. split; [exact Kh|]. rewrite <- E, (Eh y).
        symmetry. apply upd_other. exact Dy. }
  apply N. exists H'. split.
  - right. split.
    + apply vals_sub. exact SUB.
    + intros S. apply NV. apply S. destruct Vt as [h [Kh _]].
      exists (upd M_sametort h tx' t). split; [|apply upd_same].
      right. exists h. split; [exact Kh|intros; reflexivity].
  - exists Ka. split; [exact Ra|]. exists H'. split.
    + split.
      * intros k Kk. destruct (proj1 Rb k Kk) as [h [Kh A]].
        exists h. split; [left; exact Kh|exact A].
      * intros h' [Kh|[h [Kh Eh]]].
        -- exact (proj2 Rb h' Kh).
        -- destruct (proj2 Rb h Kh) as [k [Kk A]]. exists k. split; [exact Kk|].
           intros v Dv. rewrite (A v Dv), (Eh v). symmetry. apply upd_other. exact Dv.
    + apply ai_conds_intro.
      * constructor; [|constructor; [|constructor]].
        -- eapply card_ge_mono; [|exact C1]. apply vals_sub. exact SUB.
        -- intros h' Hh'.
           apply (parts_ext M_sametort K7 H' te (VE te ltac:(discriminate))).
           destruct Hh' as [Kh|[h [Kh Eh]]]; [exact (P1 h' Kh)|].
           rewrite (Eh te'). rewrite upd_other; [|discriminate]. exact (P1 h Kh).
      * split; [apply seteq_refl|]. intros h' Hh'.
        apply (parts_ext M_sametort K7 H' tx (VE tx ltac:(discriminate))).
        destruct Hh' as [Kh|[h [Kh Eh]]]; [exact (P2 h' Kh)|].
        rewrite (Eh tx'), upd_same. left. split; [exact Hc7|exact Vt].
Qed.

Lemma flip_functional : functional M_flip TTH.
Proof.
  intros a b b' H1 H2. simpl in H1, H2.
  destruct H1 as [[E1 ->]|[[E1 ->]|[E1 ->]]];
    destruct H2 as [[E2 ->]|[[E2 ->]|[E2 ->]]];
    try reflexivity; rewrite E1 in E2; discriminate.
Qed.

Theorem pluractional_example : pluractional_example_statement.
Proof.
  split; [|split; [|split]].
  - exact flip_true.
  - exact oneflip_false.
  - exact sametort_false.
  - intros G IG.
    exact (unlicensed_false M_flip (FRand tx) tx [CDom tx 1; CRel1 TORT tx] te
                            [CRel1 FLIP te] TTH G eq_refl flip_functional IG).
Qed.

(* ================================================================== *)
(* Statement 8                                                        *)
(* ================================================================== *)

(* The paper's count of a set of values is the Atlas numeral on any
   listing of that set by a map c, under identity. *)
Lemma card_ge_at_least (M : model) (A : Type) (c : A -> ent M) (n : nat) :
  card_ge M (fun d => exists a, c a = d) n <->
  NI.at_least n c (@eq (ent M)) (fun _ => True).
Proof.
  unfold card_ge, NI.at_least, NI.distinct. split.
  - intros [l [L [ND F]]].
    assert (EX : exists l' : list A, map c l' = l).
    { clear L ND. induction F as [|d l [a Ea] F IH]; [exists []; reflexivity|].
      destruct IH as [l' E]. exists (a :: l'). simpl. rewrite Ea, E. reflexivity. }
    destruct EX as [l' E]. exists l'.
    split; [rewrite <- L, <- E, length_map; reflexivity|]. split.
    + subst l. clear L F. induction l' as [|a l' IH]; [constructor|].
      simpl in ND. inversion ND as [|? ? Na ND']; subst.
      constructor; [|exact (IH ND')].
      apply Forall_forall. intros b Hb Eb. apply Na. rewrite Eb. apply in_map. exact Hb.
    + apply Forall_forall. intros; exact I.
  - intros [l [L [FOP _]]]. exists (map c l).
    split; [rewrite length_map; exact L|]. split.
    + clear L. induction FOP as [|a l Fa FOP IH]; simpl; [constructor|].
      constructor; [|exact IH]. intros Hin. apply in_map_iff in Hin.
      destruct Hin as [b [Eb Hb]]. rewrite Forall_forall in Fa.
      exact (Fa b Hb (eq_sym Eb)).
    + apply Forall_forall. intros d Hd. apply in_map_iff in Hd.
      destruct Hd as [a [Ea _]]. exists a. exact Ea.
Qed.

Lemma card_ge_vals (M : model) (H : aset M) (x : var) (n : nat) :
  card_ge M (vals M H x) n <->
  NI.at_least n (value_at H x) (@eq (ent M)) (fun _ => True).
Proof.
  rewrite <- card_ge_at_least. split; apply card_ge_mono; intros d.
  - intros [g [Hg E]]. exists (exist _ g Hg). exact E.
  - intros [[g Hg] E]. exists g. split; [exact Hg|exact E].
Qed.

Lemma card_ge_sig (M : model) (X : ent M -> Prop) (n : nat) :
  card_ge M X n <->
  NI.at_least n (fun a : {d | X d} => proj1_sig a) (@eq (ent M)) (fun _ => True).
Proof.
  rewrite <- card_ge_at_least. split; apply card_ge_mono; intros d.
  - intros Xd. exists (exist _ d Xd). reflexivity.
  - intros [[d' Xd] E]. simpl in E. rewrite <- E. exact Xd.
Qed.

Lemma fig_atoms (d : fent) :
  part_of fig_model d En4 /\ atomic fig_model d -> d = At1 \/ d = At2.
Proof. simpl. intros [[E|[_ E]] N]; [contradiction|exact E]. Qed.

Theorem numeral_bridge : numeral_bridge_statement.
Proof.
  split; [|split; [|split]].
  - intros M H x n. split; [|split].
    + apply card_ge_vals.
    + unfold NI.exactly. simpl. unfold card_eq.
      rewrite (card_ge_vals M H x n), (card_ge_vals M H x (S n)). tauto.
    + simpl. unfold NI.exactly, card_eq, atoms_under.
      split; intros A h Hh; specialize (A h Hh).
      * rewrite <- !card_ge_sig. exact A.
      * rewrite <- !card_ge_sig in A. exact A.
  - intros M H H' x n SUB Hc. apply card_ge_vals. apply card_ge_vals in Hc.
    apply NI.S5_downward in Hc.
    apply (NI.S6_monotone (S n) {h | H h} {h | H' h} (ent M)
             (fun a => exist _ (proj1_sig a) (SUB _ (proj2_sig a)))
             (value_at H' x) (@eq (ent M)) (fun _ => True) (fun _ => True));
      [auto|exact Hc].
  - split; [|split; [|split]].
    + apply (card_ge_vals fig_model fig_H 0 3). exists [En1; En2; En3].
      split; [reflexivity|]. split.
      * repeat constructor; simpl; intuition discriminate.
      * repeat constructor.
        -- exists (fig_row En1). split; [left; reflexivity|reflexivity].
        -- exists (fig_row En2). split; [right; left; reflexivity|reflexivity].
        -- exists (fig_row En3). split; [right; right; reflexivity|reflexivity].
    + unfold NI.exactly.
      rewrite <- (card_ge_vals fig_model fig_H 1 1), <- (card_ge_vals fig_model fig_H 1 2).
      apply (card_eq1_intro fig_model _ En4).
      * exists (fig_row En1). split; [left; reflexivity|reflexivity].
      * intros d [h [[->|[->| ->]] E]]; rewrite <- E; reflexivity.
    + intros h [->|[->| ->]]; simpl.
      * apply (card_eq1_intro fig_model _ En1); simpl.
        -- split; [left; reflexivity|discriminate].
        -- intros d [[E|[E _]] _]; [exact E|discriminate E].
      * apply (card_eq1_intro fig_model _ En2); simpl.
        -- split; [left; reflexivity|discriminate].
        -- intros d [[E|[E _]] _]; [exact E|discriminate E].
      * apply (card_eq1_intro fig_model _ En3); simpl.
        -- split; [left; reflexivity|discriminate].
        -- intros d [[E|[E _]] _]; [exact E|discriminate E].
    + intros h Hh.
      assert (E4 : h 1 = En4) by (destruct Hh as [->|[->| ->]]; reflexivity).
      rewrite E4. split.
      * apply (card_ge2_intro fig_model _ At1 At2); [discriminate| |]; simpl.
        -- split; [right; auto|discriminate].
        -- split; [right; auto|discriminate].
      * intros [l [L [ND F]]].
        destruct l as [|a [|b [|c [|? ?]]]]; simpl in L; try discriminate.
        inversion F as [|? ? Fa F1]; subst. inversion F1 as [|? ? Fb F2]; subst.
        inversion F2 as [|? ? Fc _]; subst.
        apply fig_atoms in Fa. apply fig_atoms in Fb. apply fig_atoms in Fc.
        inversion ND as [|? ? N1 ND1]; subst. inversion ND1 as [|? ? N2 _]; subst.
        destruct Fa as [->| ->]; destruct Fb as [->| ->]; destruct Fc as [->| ->];
          solve [apply N1; simpl; auto|apply N2; simpl; auto].
  - pose (hh := (fun v => match v with 5 => En1 | _ => fig_row En1 v end) : var -> fent).
    exists (fun h => h = fig_row En1 \/ h = hh). split.
    + exists [exist _ (fig_row En1) (or_introl eq_refl); exist _ hh (or_intror eq_refl)].
      split; [reflexivity|]. split; [|repeat constructor].
      unfold NI.distinct.
      constructor; [constructor; [|constructor]|constructor; [constructor|constructor]].
      simpl. intros E. assert (X := f_equal (fun f => f 5) E). simpl in X. discriminate X.
    + apply (card_eq1_intro fig_model _ En1).
      * exists (fig_row En1). split; [left; reflexivity|reflexivity].
      * intros d [h [[->| ->] E]]; rewrite <- E; reflexivity.
Qed.

Print Assumptions index_elimination.
Print Assumptions widest_scope.
Print Assumptions distributive_delay.
Print Assumptions theta_blocks_plurality.
Print Assumptions delta_licensing.
Print Assumptions hug_examples.
Print Assumptions pluractional_example.
Print Assumptions numeral_bridge.
Print Assumptions distributive_delay_needs_test.
