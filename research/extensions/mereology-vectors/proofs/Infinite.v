Require Import Mereology Hovda Infinite_spec.
From Coq Require Import NArith Lia Bool.
Open Scope N_scope.
Lemma one i j : mem (single i) j <-> i=j.
Proof.
 unfold mem,single. rewrite N.pow2_bits_eqb,N.eqb_eq.
 split;[intros [h|h];[exfalso;exact (N.pow_nonzero 2 i ltac:(discriminate) h)|auto]|auto].
Qed.
Lemma some_bit x : mem x (N.log2 x).
Proof. destruct (N.eq_dec x 0);[left|right;apply N.bit_log2];auto. Qed.
Lemma from_top x : inc 0 x -> x=0.
Proof.
 intro sub. destruct (sub (N.succ (N.log2 x)) (or_introl eq_refl)) as [h|h];auto.
 rewrite N.bits_above_log2 in h by lia. discriminate.
Qed.
Lemma order_inc : Order inc.
Proof.
 split;[firstorder|]. split;[unfold Trans,inc; eauto|].
 intros x y xy yx.
 destruct (N.eq_dec x 0) as [->|nx];[symmetry;now apply from_top|].
 destruct (N.eq_dec y 0) as [->|ny];[now apply from_top|].
 apply N.bits_inj. intro i. apply Bool.eq_true_iff_eq.
 split;intro b;[destruct (xy i (or_intror b))|destruct (yx i (or_intror b))];tauto.
Qed.
Lemma inc_bit i x : inc (single i) x <-> mem x i.
Proof.
 split;[intro h;apply h;now apply one|intros h j a;apply one in a;now subst].
Qed.
Lemma common x y : Over inc x y <-> exists i, mem x i /\ mem y i.
Proof.
 split.
 - intros [u [a b]]. exists (N.log2 u). split;[apply a|apply b];apply some_bit.
 - intros [i [a b]]. exists (single i). now rewrite !inc_bit.
Qed.
Lemma strong_inc : Strong inc.
Proof.
 intros x y over i h.
 destruct (proj1 (common _ _) (over (single i) (proj2 (inc_bit i x) h))) as [j [a b]].
 apply one in a. now subst.
Qed.
Lemma plus_mem x y i : mem (plus x y) i <-> mem x i \/ mem y i.
Proof.
 unfold plus,mem. destruct (N.eq_dec x 0) as [->|nx];[simpl;tauto|].
 destruct (N.eq_dec y 0) as [->|ny];[rewrite orb_true_r;tauto|].
 rewrite (proj2 (N.eqb_neq x 0) nx), (proj2 (N.eqb_neq y 0) ny).
 cbn [orb]. rewrite N.lor_spec,orb_true_iff,N.lor_eq_0_iff. tauto.
Qed.
Lemma binary : BinaryFusion inc plus.
Proof.
 intros x y. split.
 - intros a [->| ->] i h;apply plus_mem;auto.
 - intros a sub. destruct (proj1 (plus_mem _ _ _) (sub _ (some_bit a))) as [h|h].
   + exists x. split;[now left|apply common;exists (N.log2 a);auto using some_bit].
   + exists y. split;[now right|apply common;exists (N.log2 a);auto using some_bit].
Qed.
Lemma lub_infinite : LUB inc family 0.
Proof.
 split;[intros x _ i _;now left|].
 intros y up. set (i:=N.succ (N.log2 y)).
 assert (hi:mem y i) by (apply inc_bit;apply up;exists i;unfold i;split;[lia|auto]).
 destruct hi as [->|b];[apply (proj1 order_inc)|].
 unfold i in b. rewrite N.bits_above_log2 in b by lia. discriminate.
Qed.
Lemma missed : ~ Filtration inc.
Proof.
 intro f. assert (ne:exists x,family x) by (exists (single 1),1;split;[lia|auto]).
 destruct (f _ _ ne lub_infinite (single 0) (fun _ _ => or_introl eq_refl)) as [x [[i [pos ->]] ov]].
 apply common in ov. destruct ov as [j [a b]]. apply one in a,b. lia.
Qed.

Lemma cut x y (nx:x<>0) (ny:y<>0) (nz:N.land x y<>0) i :
 mem (N.land x y) i <-> mem x i /\ mem y i.
Proof. unfold mem. rewrite N.land_spec,andb_true_iff. tauto. Qed.
Lemma disjoint_bits x y (nx:x<>0) (ny:y<>0) (z:N.land x y=0) i :
 mem x i -> mem y i -> False.
Proof.
 intros [e|b] [e'|c];try contradiction.
 pose proof (N.land_spec x y i) as t. rewrite z,N.bits_0,b,c in t. discriminate.
Qed.
Lemma binary_dist : dist.
Proof.
 intros x y z sub. destruct (N.eq_dec y 0) as [->|ny];[left;intros i _;now left|].
 destruct (N.eq_dec z 0) as [->|nz];[right;left;intros i _;now left|].
 assert (nx:x<>0).
 { intro h. subst. apply from_top in sub. unfold plus in sub.
   rewrite (proj2 (N.eqb_neq _ _) ny),(proj2 (N.eqb_neq _ _) nz) in sub.
   apply N.lor_eq_0_iff in sub. tauto. }
 destruct (N.eq_dec (N.land x y) 0) as [d|a].
 { right;left;intros i h. destruct (proj1 (plus_mem _ _ _) (sub i h)) as [k|k];auto.
   exfalso. exact (disjoint_bits _ _ nx ny d i h k). }
 destruct (N.eq_dec (N.land x z) 0) as [d|b].
 { left;intros i h. destruct (proj1 (plus_mem _ _ _) (sub i h)) as [k|k];auto.
   exfalso. exact (disjoint_bits _ _ nx nz d i h k). }
 right;right. exists (N.land x y),(N.land x z).
 pose proof (cut _ _ nx ny a) as cy. pose proof (cut _ _ nx nz b) as cz.
 split;[intros i h;now apply cy in h as [_ h]|].
 split;[intros i h;now apply cz in h as [_ h]|].
 apply (proj2 (proj2 order_inc));intros i h.
 - apply plus_mem. rewrite cy,cz. pose proof (proj1 (plus_mem _ _ _) (sub i h)). tauto.
 - rewrite plus_mem,cy,cz in h. tauto.
Qed.
Theorem infinite_countermodel : infinite_statement.
Proof. exact (conj order_inc (conj strong_inc (conj binary (conj binary_dist (conj lub_infinite missed))))). Qed.

(* The universal existence claim uses an explicit logical premise.
   For an inhabited family, intersect finite upper bounds until minimal. *)
Lemma strict_code x y (ny:y<>0) : inc x y -> x<>y -> x<y.
Proof.
 intros sub ne. assert (nx:x<>0) by (intro h;subst;apply ny;now apply from_top).
 assert (land:N.land x y=x).
 { apply N.bits_inj. intro i. rewrite N.land_spec.
   destruct (N.testbit x i) eqn:h;[destruct (sub i (or_intror h)) as [e|b];[contradiction|now rewrite b]|auto]. }
 pose proof (N.land_le_r x y). lia.
Qed.
Theorem complete_if_classical : complete_statement.
Proof.
 intros em P [p hp].
 destruct (em (exists y,y<>0 /\ Upper inc P y)) as [[y [ny up]]|none].
 - revert ny up. induction y as [y rec] using (well_founded_induction N.lt_wf_0).
   intros ny up.
   destruct (em (exists z,Upper inc P z /\ ~inc y z)) as [[z [u bad]]|least].
   + assert (nz:z<>0) by (intros ->;apply bad;intros i _;now left).
     assert (n:N.land y z<>0).
     { intro zero. exact (disjoint_bits _ _ ny nz zero _ (up p hp _ (some_bit p)) (u p hp _ (some_bit p))). }
     pose proof (cut _ _ ny nz n) as c.
     apply (rec (N.land y z));auto.
     * apply strict_code;auto.
       -- intros i h. apply c in h. tauto.
       -- intro eq. apply bad. intros i h. apply (proj2 (proj1 (c i) (eq_ind_r (fun w=>mem w i) h eq))).
     * intros x hx i h. apply c. split;[apply (up x hx)|apply (u x hx)];auto.
   + exists y. split;auto. intros z u. destruct (em (inc y z));auto.
     exfalso. apply least. exists z;auto.
 - exists 0. split;[intros x _ i _;now left|]. intros z u.
   destruct (N.eq_dec z 0) as [->|nz];[apply (proj1 order_inc)|].
   exfalso. apply none. exists z;auto.
Qed.
