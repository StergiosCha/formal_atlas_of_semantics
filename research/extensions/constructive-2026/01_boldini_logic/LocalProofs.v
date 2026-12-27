(* Scratch proofs. See LocalSpec for source and additional hypotheses. *)
Require Import LocalSpec BarnSpec BarnProofs.
Require mtt_ranta.MTT.
Section Local.
Context {X O:Type} (inside:O->X->Prop) (F:@family X O).
Theorem unique_on_cover : unique_statement inside.
Proof.
  intros I v a b s t [_ cov] H K x hx.
  destruct (cov x hx) as [i hi]. rewrite (H i x hi). symmetry. apply K. exact hi.
Qed.

Theorem eps_subsheaf : inheritance_statement inside F.
Proof.
  intro S. split.
  - intros v t [h _]. exact h.
  - split.
    + intros res u v s t inc [hs pass] eq. split.
      * exact (res u v s t inc hs eq).
      * intros x ux sx. rewrite <- (eq x ux). exact (pass x (inc x ux) sx).
    + intros glue I v a b cov pieces agree.
      destruct (glue I v a b cov (fun i => proj1 (pieces i)) agree)
        as [t [ft local]]. exists t. split; [split|]; try assumption.
      intros x vx sx. destruct (proj2 cov x vx) as [i ix].
      rewrite (local i x ix). exact (proj2 (pieces i) x ix sx).
Qed.

Theorem boldini_553 : galois_statement inside F.
Proof.
  intros S G subG. split.
  - intros h v t gt. split.
    + exact (subG v t gt).
    + intros x vx sx. exact (h x sx v vx t gt).
  - intros h x sx v vx t gt. exact (proj2 (h v t gt) x vx sx).
Qed.

Lemma unit_points : forall S, below S (close inside F S).
Proof.
  intros S. apply (proj2 (boldini_553 S _ (proj1 (eps_subsheaf S)))).
  intros v t h. exact h.
Qed.
Lemma unit_traits : forall G, sub G F -> sub G (complete inside F G).
Proof.
  intros G h. apply (proj1 (boldini_553 _ G h)). intros x hx. exact hx.
Qed.

Theorem boldini_554 : closure_statement inside F.
Proof.
  split.
  - intro S. split; [apply unit_points|].
    intro x. split; [|apply unit_points].
    intros h v vx t ht. apply (h v vx t).
    exact (unit_traits _ (proj1 (eps_subsheaf S)) v t ht).
  - intros G g. split; [apply unit_traits; exact g|].
    intros v t. split.
    + intros [f pass]. split; [exact f|].
      intros x vx h. exact (pass x vx (unit_points _ x h)).
    + apply unit_traits. exact (proj1 (eps_subsheaf _)).
Qed.

Theorem monotone : monotone_statement inside F.
Proof.
  split.
  - intros S T inc x h v vx t [ft pass]. apply (h v vx t).
    exact (conj ft (fun y vy sy => pass y vy (inc y sy))).
  - intros G H inc v t [ft pass]. split; [exact ft|].
    intros x vx h. apply (pass x vx).
    intros w wx r gr. exact (h w wx r (inc w r gr)).
Qed.
End Local.

Section Comparison.
Context {X O:Type} (inside:O->X->Prop) (F:@family X O) (R:X->X->Prop).

(* A separating test refutes closure if there is no selected relative.
   In the reverse direction only Boolean trait values are decided. *)
Theorem local_recovery : recover_statement inside F R.
Proof.
  intros inv sep S x. split.
  - intros h none. destruct (sep x) as [v [t [vx [ft [fails passes]]]]].
    assert (eps inside F S v t) as good.
    { split; [exact ft|]. intros y vy sy. apply (passes y vy).
      intro rel. apply none. exists y. split; assumption. }
    rewrite (h v vx t good) in fails. discriminate.
  - intros nn v vx t [ft ok]. destruct (t x) eqn:e; [reflexivity|].
    exfalso. apply nn. intros [y [sy rel]].
    destruct (inv v x y vx rel) as [vy eq].
    pose proof (ok y vy sy) as yes. rewrite (eq t ft), e in yes. discriminate.
Qed.

Theorem positive_recovery : positive_statement inside F R.
Proof.
  intros inv sep S x.
  rewrite (stability_exact (hit R S x)).
  unfold stable. rewrite (local_recovery inv sep S x). split; trivial.
Qed.
End Comparison.

Import Books.

(* Every nonempty open in this example has a point whose only
   neighbourhood inside that open is the open itself. *)
Theorem extra_open : locality_statement.
Proof.
  split.
  - intros u v s t inc const eq x y ux uy.
    rewrite <- (eq x ux), <- (eq y uy). exact (const x y (inc x ux) (inc y uy)).
  - split.
    + intros Index v a b [incl cov] pieces match_on.
      destruct v.
      * exists (fun _ => false). split.
        -- intros x y hx. contradiction.
        -- intros i x hx. destruct (incl i x hx).
      * destruct (cov false eq_refl) as [i hi]. exists (fun _ => b i false).
        split; [intros x y _ _; reflexivity|].
        intros j x hx. assert (x = false) by exact (incl j x hx). subst x.
        exact (match_on i j false hi hx).
      * destruct (cov true I) as [i hi].
        assert (forall x, fine (a i) x) as all.
        { destruct (a i); simpl in *; try contradiction; try discriminate; auto. }
        exists (b i). split.
        -- intros x y _ _. exact (pieces i x y (all x) (all y)).
        -- intros j x jx. exact (match_on i j x (all x) jx).
    + intro t. split.
      * intros h x y _ _. exact (h x y eq_refl).
      * intros h x y _. exact (h x y I I).
Qed.

Theorem copies : books_statement.
Proof.
  split; [exact MTT.two_books_phy|].
  split; [exact MTT.not_two_books_info|].
  split.
  - intros x v vx t [same pass].
    rewrite <- (same x true eq_refl). exact (pass true I eq_refl).
  - split.
    + intro x. split; [|apply unit_points].
      intro h. exact (h tt I (fun b => b) (conj I (fun y _ hy => hy))).
    + intro x. split; [|apply unit_points].
      destruct x; [intro; reflexivity|].
      intro h. assert (false = true) as bad.
      { apply (h other eq_refl (fun _ => false)). split.
        - intros x y _ _. reflexivity.
        - intros y hy sy. unfold one in sy. simpl in hy. congruence. }
      discriminate.
Qed.

Theorem criteria : criteria_statement.
Proof.
  split.
  - split.
    + intros v x y _ rel. split; [exact I|].
      intros t h. exact (h x y rel).
    + intro x. exists tt, (fun _ : MTT.Book0 => false).
      repeat split; try exact I.
      intros y _ h. exfalso. apply h. reflexivity.
  - split.
    + split.
      * intros v x y _ rel. change (y=x) in rel. subst y.
        split; [exact I|]. intros. reflexivity.
      * intros [|].
        -- exists tt, negb. repeat split; try exact I.
           intros [|] _ h; [exfalso; apply h|]; reflexivity.
        -- exists tt, (fun y:bool => y). repeat split; try exact I.
           intros [|] _ h; [|exfalso; apply h]; reflexivity.
    + split.
      * intro sep. destruct (sep false) as [[] [t [_ [work [fails pass]]]]].
        pose proof (pass true I (fun e: true=false => Bool.diff_true_false e)) as ok.
        rewrite (work false true eq_refl), fails in ok. discriminate.
      * intro h. pose proof (proj1 (h other false true eq_refl eq_refl)) as bad.
        discriminate.
Qed.
