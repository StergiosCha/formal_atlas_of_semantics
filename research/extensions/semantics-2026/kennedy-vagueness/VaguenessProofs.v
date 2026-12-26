(* VaguenessProofs.v -- proofs of the statements in VaguenessSpec.v.
   No statement was changed to make a proof go through. *)

From Coq Require Import QArith Qabs Lqa List Bool Arith Lia.
Require Import Scale_Structure.
From VAG Require Import VaguenessSpec.
Import ListNotations.
Open Scope Q_scope.

(* ---------------- Helpers ---------------- *)

Lemma pos_dec {X} (s : Q) (m : X -> Q) x : {pos_rel s m x} + {~ pos_rel s m x}.
Proof.
  unfold pos_rel. destruct (Qlt_le_dec (m x) s) as [H | H]; [right; lra | left; exact H].
Qed.

Lemma not_pos {X} (s : Q) (m : X -> Q) x : ~ pos_rel s m x <-> m x < s.
Proof. unfold pos_rel. split; intros H; [apply Qnot_le_lt; exact H | lra]. Qed.

Lemma between sc a b d : in_scale sc a -> in_scale sc b -> a <= d -> d <= b -> in_scale sc d.
Proof. destruct sc; simpl; intros; lra. Qed.

Lemma scale_dense sc : dense (in_scale sc).
Proof.
  intros d e Hd He L. exists ((d + e) * (1 # 2)).
  split; [apply (between sc d e) |]; try assumption; try split; lra.
Qed.

Lemma least {X} (m : X -> Q) (l : list X) x0 : In x0 l ->
  exists x, In x l /\ forall y, In y l -> m x <= m y.
Proof.
  revert x0. induction l as [| a l IH]; intros x0 H; [destruct H |].
  destruct l as [| b l'].
  - exists a. split; [left; reflexivity |]. intros y [<- | []]. lra.
  - destruct (IH b (or_introl eq_refl)) as (x & Hx & Hm).
    destruct (Qlt_le_dec (m a) (m x)) as [L | L].
    + exists a. split; [left; reflexivity |].
      intros y [<- | Hy]; [lra | specialize (Hm y Hy); lra].
    + exists x. split; [right; exact Hx |]. intros y [<- | Hy]; [exact L | exact (Hm y Hy)].
Qed.

Lemma greatest {X} (m : X -> Q) (l : list X) x0 : In x0 l ->
  exists x, In x l /\ forall y, In y l -> m y <= m x.
Proof.
  intros H. destruct (least (fun x => - m x) l x0 H) as (x & Hx & Hm).
  exists x. split; [exact Hx |]. intros y Hy. specialize (Hm y Hy). simpl in Hm. lra.
Qed.

Lemma just_below {X} (m : X -> Q) (l : list X) t :
  exists s, s < t /\ forall x, In x l -> m x < t -> m x <= s.
Proof.
  induction l as [| a l (s & L & IH)].
  - exists (t - 1). split; [lra | intros x []].
  - destruct (Qlt_le_dec (m a) t) as [A | A]; [destruct (Qlt_le_dec s (m a)) as [B | B] |].
    + exists (m a). split; [exact A |]. intros x [<- | Hx] K; [lra | specialize (IH x Hx K); lra].
    + exists s. split; [exact L |]. intros x [<- | Hx] K; [exact B | exact (IH x Hx K)].
    + exists s. split; [exact L |]. intros x [<- | Hx] K; [lra | exact (IH x Hx K)].
Qed.

Lemma just_above {X} (m : X -> Q) (l : list X) t :
  exists s, t < s /\ forall x, In x l -> t < m x -> s <= m x.
Proof.
  destruct (just_below (fun x => - m x) l (- t)) as (s & L & H).
  exists (- s). split; [lra |]. intros x Hx K. specialize (H x Hx). simpl in H.
  assert (- m x <= s) by (apply H; lra). lra.
Qed.

(* ---------------- Statement 1 ---------------- *)
Theorem positive_form : positive_form_statement.
Proof.
  split; [| split].
  - intros X P Sig m s x up (Ps & Ss & Hl) Px. unfold pos_rel. split; intros H.
    + exact (up s (m x) Ps Px H Ss).
    + exact (Hl _ Px H).
  - intros sc std d0 Hs H0 L. split.
    + intros (s & Ps & Ss & Hl).
      assert (K : s <= (std + s) * (1 # 2)).
      { apply Hl; [apply (between sc std s); try assumption |]; lra. }
      lra.
    + intros (s & Hq). unfold pos_rel, AP_rel in Hq.
      assert (A : std < s).
      { apply Qnot_le_lt. intros K. apply (proj1 (Hq std Hs)) in K. lra. }
      pose proof (proj2 (Hq d0 H0) L) as B.
      assert (K : s <= (std + s) * (1 # 2)).
      { apply Hq; [apply (between sc std d0); try assumption |]; lra. }
      lra.
  - intros X m l t. unfold pos_rel, AP_rel. split.
    + destruct (just_below m l t) as (s & L & H). exists s. intros x Hx. split; intros K; [lra |].
      apply Qnot_lt_le. intros N. specialize (H x Hx N). lra.
    + destruct (just_above m l t) as (s & L & H). exists s. intros x Hx. split; intros K;
        [exact (H x Hx K) | lra].
Qed.

(* ---------------- Statement 2 ---------------- *)
Theorem comparison_class : comparison_class_statement.
Proof.
  split; [| split; [| split]].
  - intros X g s x ((p & Dp & Pp) & (n & Dn & Nn)) Dx. rewrite not_pos in Nn.
    unfold pos_rel in *. split; intros H.
    + specialize (H n Dn). lra.
    + specialize (H p Dp). lra.
  - assert (K : forall (X : Type) (g : adj X) (s : Q) (x y : X), only_two g x y ->
      partitions s g ->
      (pos_rel s (deg g) x /\ deg g y < s) \/ (pos_rel s (deg g) y /\ deg g x < s)).
    { intros X g s x y O ((p & Dp & Pp) & (n & Dn & Nn)). rewrite not_pos in Nn.
      apply O in Dp. apply O in Dn. unfold pos_rel in *.
      destruct Dp as [-> | ->], Dn as [-> | ->]; auto; exfalso; lra. }
    intros X g s x y O. split.
    + intros P. destruct (K X g s x y O P) as [[A B] | [A B]]; unfold pos_rel, more in *;
        split; intros; lra.
    + intros [P [A1 A2]]. destruct (K X g s x y O P) as [[A B] | [A B]];
        [specialize (A1 A) | specialize (A2 A)]; unfold pos_rel in *; lra.
  - intros X g x y O L. unfold more, AP_rel in *. split; [| split; [exact L | lra]].
    intros (_ & (n & Dn & Nn)). apply O in Dn. unfold pos_rel in Nn.
    destruct Dn as [-> | ->]; apply Nn; lra.
  - exists (fun g => if dom g Jumbo then 60 else 2). split; [| split].
    + intros x. split.
      * destruct x; [exists Dumbo | exists Dumbo | exists Minnie | exists Minnie];
          split; try reflexivity; unfold pos_rel; simpl; lra.
      * destruct x; [exists Jumbo | exists Jumbo | exists Mickey | exists Mickey];
          split; try reflexivity; unfold pos_rel; simpl; lra.
    + intros x. unfold pos_rel. destruct x; simpl; split; intros H; auto;
        try (exfalso; lra); try lra; destruct H; discriminate.
    + intros (c & H). unfold pos_rel in H.
      pose proof (proj2 (H Minnie) (or_intror eq_refl)) as A. simpl in A.
      assert (B : c <= size Jumbo) by (simpl; lra).
      apply H in B. destruct B; discriminate.
Qed.

(* ---------------- Statement 3 ---------------- *)
Theorem entailment_tests : entailment_tests_statement.
Proof.
  unfold entailment_tests_statement, gives_pos, gives_neg, more. split; [| split].
  - intros X P m De At Pm. split; [| split].
    + intros lo d Hlo Pd L. split.
      * intros x y H. exists lo. split; [exact Hlo |].
        pose proof (proj2 Hlo _ (Pm y)). lra.
      * intros H. destruct (De lo d (proj1 Hlo) Pd L) as (f & Pf & L1 & L2).
        destruct (At d Pd) as [x Hx]. destruct (At f Pf) as [y Hy].
        apply (H x y); [lra |]. exists lo. split; [exact Hlo | lra].
    + intros hi d Hhi Pd L. split.
      * intros x y H (h & Hh & E). pose proof (proj2 Hh _ (Pm x)). lra.
      * intros H. destruct (De d hi Pd (proj1 Hhi) L) as (f & Pf & L1 & L2).
        destruct (At d Pd) as [y Hy]. destruct (At f Pf) as [x Hx].
        destruct (H x y) as (h & Hh & E); [lra |].
        pose proof (proj2 Hh _ (proj1 Hhi)). lra.
    + intros s Ps. split.
      * intros [y0 N] H. rewrite not_pos in N.
        destruct (De (m y0) s (Pm y0) Ps N) as (f & Pf & L1 & L2).
        destruct (At f Pf) as [x Hx]. specialize (H x y0). unfold pos_rel in H.
        assert (s <= m x) by (apply H; lra). lra.
      * split.
        -- intros H. split; [exact Ps |]. intros e Pe. apply Qnot_lt_le. intros L.
           destruct (At e Pe) as [x Hx]. destruct (At s Ps) as [y Hy].
           apply (H x y); unfold pos_rel; lra.
        -- intros [_ H] x y L K. specialize (H _ (Pm x)). unfold pos_rel in K. lra.
  - split; [intros [|]; simpl; lra |].
    split; intros [|] [|]; unfold pos_rel; simpl; intros; try (intros K; lra); lra.
  - intros sc. split; [apply scale_dense |]. split; [| split].
    + intros d Pd. exists (exist _ d Pd). simpl. lra.
    + destruct sc; simpl; lra.
    + exists (1 # 4). destruct sc; simpl; lra.
Qed.

(* ---------------- Statement 4 ---------------- *)
Lemma econ_abs P k : k <> Rel -> (economical P k <-> option_for P k).
Proof.
  intros N. unfold economical. split; [intros [H _]; exact H |].
  intros H. split; [exact H |]. intros j _. destruct k; [congruence | |]; simpl; lia.
Qed.

Lemma econ_rel P : economical P Rel <-> (~ option_for P MinS /\ ~ option_for P MaxS).
Proof.
  unfold economical. split.
  - intros [_ H]. split; intros K; apply H in K; simpl in K; lia.
  - intros [A B]. split; [exact I |]. intros [| |] H; [simpl; lia | |]; contradiction.
Qed.

Lemma opt_min sc : option_for (in_scale sc) MinS <-> lower_closed sc = true.
Proof. exact (proj1 (endpoints sc)). Qed.
Lemma opt_max sc : option_for (in_scale sc) MaxS <-> upper_closed sc = true.
Proof. exact (proj2 (endpoints sc)). Qed.

Lemma min_atlas sc (X : Type) (m : X -> Q) x : lower_closed sc = true ->
  (pos_min (in_scale sc) m x <-> AP_min X m x).
Proof.
  intros H. assert (Z : is_min (in_scale sc) 0).
  { destruct sc; try discriminate H; (split; [simpl; lra | intros e; simpl; lra]). }
  unfold pos_min, AP_min. split.
  - intros (d & [Hd _] & L). pose proof (proj2 Z d Hd). lra.
  - intros L. exists 0. split; assumption.
Qed.

Lemma max_atlas sc (X : Type) (m : X -> Q) x : upper_closed sc = true ->
  (pos_max (in_scale sc) m x <-> AP_max X m x).
Proof.
  intros H. assert (Z : is_max (in_scale sc) 1).
  { destruct sc; try discriminate H; (split; [simpl; lra | intros e; simpl; lra]). }
  unfold pos_max, AP_max. split.
  - intros (d & [Hd Hm] & E). pose proof (proj2 Z d Hd). pose proof (Hm 1 (proj1 Z)). lra.
  - intros L. exists 1. split; assumption.
Qed.

Theorem interpretive_economy : interpretive_economy_statement.
Proof.
  split; [| split].
  - intros P. split; [apply econ_rel |]. split; apply econ_abs; discriminate.
  - intros sc. split; [| split; [| split]].
    + rewrite econ_rel, opt_min, opt_max, !not_true_iff_false. reflexivity.
    + rewrite econ_abs by discriminate. apply opt_min.
    + rewrite econ_abs by discriminate. apply opt_max.
    + intros X m x. split; [apply min_atlas | apply max_atlas].
  - intros X P m lo hi Hlo Hhi. split; [| split].
    + intros L x (h & Hh & E). exists lo. split; [exact Hlo |].
      pose proof (proj2 Hh _ (proj1 Hhi)). lra.
    + intros x A B. split; [exists lo; split; assumption |].
      intros (h & Hh & E). pose proof (proj2 Hh _ (proj1 Hhi)). lra.
    + intros E x Hx. split; [exists hi; split; assumption |].
      intros (l & Hl & L). pose proof (proj2 Hlo _ (proj1 Hl)).
      pose proof (proj2 Hl _ (proj1 Hlo)). lra.
Qed.

(* ---------------- Statement 5 ---------------- *)
Lemma min_max_comp sc : lower_closed sc = true -> complementary sc MinS MaxS.
Proof.
  intros H X m s t x Hx. simpl.
  rewrite (min_atlas sc X m x H), (max_atlas (flip sc) X (antonym X m) x)
    by (destruct sc; try discriminate H; reflexivity).
  unfold AP_min, AP_max, antonym.
  destruct sc; try discriminate H; simpl in Hx;
    (split; [intros K; apply Qnot_lt_le in K; lra | intros K L; lra]).
Qed.

Lemma max_min_comp sc : upper_closed sc = true -> complementary sc MaxS MinS.
Proof.
  intros H X m s t x Hx. simpl.
  rewrite (max_atlas sc X m x H), (min_atlas (flip sc) X (antonym X m) x)
    by (destruct sc; try discriminate H; reflexivity).
  unfold AP_min, AP_max, antonym.
  destruct sc; try discriminate H; simpl in Hx;
    (split; [intros K; apply Qnot_le_lt; intros L; apply K; lra | intros K L; lra]).
Qed.

Theorem antonym_senses : antonym_senses_statement.
Proof.
  split; [| split; [| split; [| split]]].
  - intros sc X m x. unfold antonym. destruct sc; simpl; split; intros; lra.
  - intros sc k j N Ek Ej.
    assert (R : forall c, lower_closed c <> upper_closed c -> ~ economical (in_scale c) Rel).
    { intros c Nc E. rewrite econ_rel, opt_min, opt_max in E.
      destruct c; simpl in *; try (apply Nc; reflexivity); destruct E as [A B]; auto. }
    destruct k; [destruct (R sc N Ek) | |]; (destruct j;
      [exfalso; revert Ej; apply R; destruct sc; simpl in *; congruence | |]).
    + exfalso. apply econ_abs in Ek, Ej; try discriminate. rewrite opt_min in Ek, Ej.
      destruct sc; simpl in *; congruence.
    + apply min_max_comp. apply econ_abs in Ek; [| discriminate]. rewrite <- opt_min. exact Ek.
    + apply max_min_comp. apply econ_abs in Ek; [| discriminate]. rewrite <- opt_max. exact Ek.
    + exfalso. apply econ_abs in Ek, Ej; try discriminate. rewrite opt_max in Ek, Ej.
      destruct sc; simpl in *; congruence.
  - intros k j Nk Nj. split; [| split].
    + apply econ_abs; [exact Nk |].
      destruct k; [congruence | apply opt_min | apply opt_max]; reflexivity.
    + apply econ_abs; [exact Nj |].
      destruct j; [congruence | apply opt_min | apply opt_max]; reflexivity.
    + split.
      * intros C <-.
        assert (I2 : in_scale TotallyClosed ((fun _ : unit => 1 # 2) tt)) by (simpl; lra).
        pose proof (C unit (fun _ => 1 # 2) 0 0 tt I2) as K.
        destruct k; [congruence | |]; simpl in K.
        -- rewrite (min_atlas TotallyClosed), (min_atlas TotallyClosed) in K by reflexivity.
           unfold AP_min, antonym in K.
           apply (proj2 K); lra.
        -- rewrite (max_atlas TotallyClosed), (max_atlas TotallyClosed) in K by reflexivity.
           unfold AP_max, antonym in K.
           assert (E : 1 - (1 # 2) == 1) by (apply (proj1 K); intros E; lra). lra.
      * intros N. destruct k, j; try congruence;
          [apply min_max_comp | apply max_min_comp]; reflexivity.
  - intros sc X m s t At Hs Ht. unfold pos_rel, antonym.
    destruct (Qlt_le_dec (1 - t) s) as [L | L].
    + right. destruct (At ((1 - t + s) * (1 # 2))) as [x Hx].
      { apply (between sc (1 - t) s); try assumption; try lra.
        destruct sc; simpl in *; lra. }
      exists x. split; intros K; lra.
    + left. destruct (At s Hs) as [x Hx]. exists x. split; lra.
  - intros X m s x E. unfold pos_rel, antonym. split; lra.
Qed.

(* ---------------- Statement 6 ---------------- *)
Theorem scale_as_range : scale_as_range_statement.
Proof.
  split.
  - intros X g l x0 Hl D0.
    assert (In0 : In x0 l) by (apply Hl; exact D0).
    assert (Mn : exists d, is_min (range g) d).
    { destruct (least (deg g) l x0 In0) as (x & Hx & Hm). exists (deg g x). split.
      - exists x. split; [apply Hl; exact Hx | lra].
      - intros e (y & Dy & E). apply Hl in Dy. specialize (Hm y Dy). lra. }
    assert (Mx : exists d, is_max (range g) d).
    { destruct (greatest (deg g) l x0 In0) as (x & Hx & Hm). exists (deg g x). split.
      - exists x. split; [apply Hl; exact Hx | lra].
      - intros e (y & Dy & E). apply Hl in Dy. specialize (Hm y Dy). lra. }
    split; [exact Mn |]. split; [exact Mx |]. split; [| split].
    + rewrite econ_rel. intros [K _]. exact (K Mn).
    + intros x Dx. unfold more. split; split.
      * intros (d & [(y & Dy & E) _] & L). exists y. split; [exact Dy | lra].
      * intros (y & Dy & L). destruct Mn as (d & Hd). exists d. split; [exact Hd |].
        assert (d <= deg g y) by (apply (proj2 Hd); exists y; split; [exact Dy | lra]). lra.
      * intros (d & [_ Hd] & E) y Dy L.
        assert (deg g y <= d) by (apply Hd; exists y; split; [exact Dy | lra]). lra.
      * intros H. exists (deg g x). split; [| lra]. split.
        -- exists x. split; [exact Dx | lra].
        -- intros e (y & Dy & E). specialize (H y Dy). apply Qnot_lt_le in H. lra.
    + intros x y Dx Dy L De. unfold more in L.
      destruct (just_above (deg g) l (deg g y)) as (s & Ls & Hs).
      (* the least degree above that of y *)
      destruct (least (fun z => if Qlt_le_dec (deg g y) (deg g z) then deg g z else deg g x)
                  l x0 In0) as (z & Hz & Hm).
      set (f := fun z => if Qlt_le_dec (deg g y) (deg g z) then deg g z else deg g x) in *.
      assert (F : exists w, dom g w = true /\ deg g w == f z /\ deg g y < f z).
      { unfold f. destruct (Qlt_le_dec (deg g y) (deg g z)) as [A | A].
        - exists z. split; [apply Hl; exact Hz | split; [lra | exact A]].
        - exists x. split; [exact Dx | split; [lra | exact L]]. }
      destruct F as (w & Dw & Ew & Lw).
      destruct (De (deg g y) (deg g w)) as (e & (v & Dv & Ev) & L1 & L2).
      { exists y. split; [exact Dy | lra]. }
      { exists w. split; [exact Dw | lra]. }
      { lra. }
      apply Hl in Dv. specialize (Hm v Dv). simpl in Hm. fold (f z) in Hm.
      destruct (Qlt_le_dec (deg g y) (deg g v)) as [A | A]; lra.
  - split; [unfold AP_min; simpl; lra |]. split; [| split].
    + intros (d & [(y & Dy & E) _] & L). destruct y; simpl in *; try discriminate Dy; lra.
    + intros (d & [_ H] & E). assert (1 <= d).
      { apply H. exists Doors.wide. split; [reflexivity | simpl; lra]. }
      simpl in E. lra.
    + exists (1 # 2). split; [| simpl; lra]. split.
      * exists Doors.ajar. split; [reflexivity | simpl; lra].
      * intros e (y & Dy & E). destruct y; simpl in *; try discriminate Dy; lra.
Qed.

(* ---------------- Statement 7 ---------------- *)
Theorem sorites : sorites_statement.
Proof.
  split; [| split; [| split]].
  - intros X m s c n H0. induction n as [| n IH]; intros Hn; [contradiction |].
    destruct (pos_dec s m (c n)) as [P | P].
    + exists n. split; [lia | split; assumption].
    + destruct (IH P) as (i & L & A). exists i. split; [lia | exact A].
  - intros sc X m s eps At Pm Hs [y0 N] E H. rewrite not_pos in N.
    set (e := if Qlt_le_dec (s - m y0) eps then s - m y0 else eps).
    assert (B : 0 < e /\ e <= eps /\ e <= s - m y0).
    { unfold e. destruct (Qlt_le_dec (s - m y0) eps); lra. }
    destruct (At s Hs) as [x Hx].
    destruct (At (s - e)) as [y Hy].
    { apply (between sc (m y0) s); try assumption; try apply Pm; lra. }
    assert (K : pos_rel s m y).
    { apply (H x y); unfold more, pos_rel; lra. }
    unfold pos_rel in K. lra.
  - unfold premise2, more, pos_rel. split; [| simpl; split; [| intros ?]; lra].
    intros [|] [|]; simpl; intros; lra.
  - intros X P m x y Pm L. unfold more in L. split.
    + intros (h & Hh & E). pose proof (proj2 Hh _ (Pm x)). lra.
    + intros lo Hlo. pose proof (proj2 Hlo _ (Pm y)) as Ly. split.
      * exists lo. split; [exact Hlo | lra].
      * split.
        -- intros K. assert (m y <= lo); [| lra].
           apply Qnot_lt_le. intros J. apply K. exists lo. split; assumption.
        -- intros E (l & Hl & J). pose proof (proj2 Hlo _ (proj1 Hl)). lra.
Qed.

(* ---------------- Statement 8 ---------------- *)
Lemma shift {X} (m : X -> Q) (a b x y : X) : more X m a b -> m y <= m x ->
  ~ (m y <= m b /\ m a <= m x) ->
  exists s, pos_rel s m a /\ ~ pos_rel s m b /\ alike s m x y.
Proof.
  unfold more, alike. intros L Lxy N.
  assert (G : exists s, m b < s /\ s <= m a /\ (s <= m x <-> s <= m y)).
  { destruct (Qlt_le_dec (m b) (m y)) as [A | A].
    - destruct (Qlt_le_dec (m a) (m y)) as [B | B].
      + exists (m a). split; [exact L |]. split; [lra | split; intros; lra].
      + exists (m y). split; [exact A |]. split; [exact B | split; intros; lra].
    - exists (m a). split; [exact L |]. split; [lra |].
      assert (m x < m a) by (apply Qnot_le_lt; intros K; apply N; split; assumption).
      split; intros; lra. }
  destruct G as (s & A & B & C). exists s. rewrite not_pos. unfold pos_rel. auto.
Qed.

Lemma shift_iff {X} (m : X -> Q) (a b x y : X) : more X m a b ->
  ((exists s, pos_rel s m a /\ ~ pos_rel s m b /\ alike s m x y) <->
   ~ ((m y <= m b /\ m a <= m x) \/ (m x <= m b /\ m a <= m y))).
Proof.
  intros L. split.
  - intros (s & A & B & C1 & C2). rewrite not_pos in B. unfold pos_rel in *.
    intros [[H1 H2] | [H1 H2]].
    + assert (s <= m y) by (apply C1; lra). lra.
    + assert (s <= m x) by (apply C2; lra). lra.
  - intros N. destruct (Qlt_le_dec (m x) (m y)) as [K | K].
    + destruct (shift m a b y x L) as (s & A & B & C); [lra | tauto |].
      exists s. unfold alike in *. tauto.
    + apply shift; tauto.
Qed.

Lemma chain {X} (m : X -> Q) (s : Q) (c : nat -> X) n :
  (forall i, (i < n)%nat -> alike s m (c i) (c (S i))) -> alike s m (c 0%nat) (c n).
Proof.
  induction n as [| n IH]; intros H; [unfold alike; tauto |].
  assert (A : alike s m (c 0%nat) (c n)) by (apply IH; intros i Hi; apply H; lia).
  assert (B : alike s m (c n) (c (S n))) by (apply H; lia).
  unfold alike in *. tauto.
Qed.

Theorem similarity : similarity_statement.
Proof.
  split; [| split; [| split]].
  - intros X m s c n. apply chain.
  - intros X m a b x y. apply shift_iff.
  - intros X m c n L Hs clear. split.
    + intros i Hi. specialize (Hs i Hi). apply Qabs_Qlt_condition in Hs.
      destruct (proj2 (shift_iff m (c 0%nat) (c n) (c i) (c (S i)) L)) as (s & A & B & C).
      { intros [[H1 H2] | [H1 H2]]; lra. }
      exists s. split; [split |]; assumption.
    + intros (s & [A B] & H). apply chain in H. apply B. apply H. exact A.
  - intros X m c st n. induction n as [| n IH]; intros H H0 Hn.
    + exfalso. apply Hn. apply (H 0%nat); [lia | exact H0].
    + destruct (pos_dec (st n) m (c (S n))) as [P | P].
      * exists n. split; [lia |]. split; [exact P |]. intros K. apply Hn.
        apply (H (S n)); [lia | exact K].
      * destruct (IH (fun i Hi => H i (Nat.le_le_succ_r _ _ Hi)) H0 P) as (i & Li & A).
        exists i. split; [lia | exact A].
Qed.

(* ---------------- Checked instances ---------------- *)

(* (73) p. 41: theaters with 1000, 999, ..., 10 seats.  The hypotheses of
   Statement 8 (c) and 7 (a) are met. *)
Definition seats (i : nat) : Q := inject_Z (1000 - Z.of_nat i).

Example theaters :
  more nat seats 0%nat 990%nat /\
  (forall i, (i < 990)%nat -> Qabs (seats i - seats (S i)) < seats 0%nat - seats 990%nat) /\
  (forall s, 10 < s -> s <= 1000 ->
     exists i, (i < 990)%nat /\ pos_rel s seats i /\ ~ pos_rel s seats (S i)).
Proof.
  split; [reflexivity |]. split.
  - intros i _. assert (E : seats i - seats (S i) == 1).
    { unfold seats, Qminus. rewrite <- inject_Z_opp, <- inject_Z_plus.
      replace (1000 - Z.of_nat i + - (1000 - Z.of_nat (S i)))%Z with 1%Z by lia. reflexivity. }
    rewrite E. reflexivity.
  - intros s A B. apply (proj1 sorites nat seats s (fun i => i) 990%nat).
    + unfold pos_rel. exact B.
    + rewrite not_pos. exact A.
Qed.

(* The hypotheses of Statement 8 (d) are met: degrees 2, 1, 0; standard 1
   while the first step is considered and 2 while the second is. *)
Definition three (i : nat) : Q := match i with O => 2 | S O => 1 | _ => 0 end.
Definition moving (i : nat) : Q := match i with O => 1 | _ => 2 end.
Example moving_standard :
  (forall i, (i <= 1)%nat -> alike (moving i) three i (S i)) /\
  pos_rel (moving 0) three 0%nat /\ ~ pos_rel (moving 1) three 2%nat.
Proof.
  unfold alike, pos_rel. split; [| simpl; split; [lra | intros K; lra]].
  intros [| [| i]] H; [| | lia]; simpl; split; intros; lra.
Qed.

(* (91a) p. 52, glass at 9/10 of full tint: not opaque with the maximum
   standard, transparent with the minimum standard.  With maximum standards
   for both it is neither, with minimum standards for both it is both. *)
Example tinted_glass : let tint := fun _ : unit => 9 # 10 in
  let P := in_scale TotallyClosed in let clear := antonym unit tint in
  ~ pos_max P tint tt /\ pos_min P clear tt /\ ~ pos_max P clear tt /\ pos_min P tint tt.
Proof.
  intros tint P clear. unfold P.
  rewrite !(max_atlas TotallyClosed), !(min_atlas TotallyClosed) by reflexivity.
  unfold clear, tint, AP_max, AP_min, antonym. cbv beta.
  split; [intros K; lra |]. split; [lra |]. split; [intros K; lra | lra].
Qed.

Print Assumptions positive_form.
Print Assumptions comparison_class.
Print Assumptions entailment_tests.
Print Assumptions interpretive_economy.
Print Assumptions antonym_senses.
Print Assumptions scale_as_range.
Print Assumptions sorites.
Print Assumptions similarity.
Print Assumptions theaters.
Print Assumptions moving_standard.
Print Assumptions tinted_glass.
