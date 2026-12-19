(* The positive formulation of StrongSup on p.17 is used throughout.
   Reconstruct the transitivity-only argument of n.22 without classical axioms. *)
Require Import Mereology.
Section Theory.
Context {A:Type} (R:A->A->Prop).
Lemma fusion_to_overlap : Trans R -> forall P t, Fu2 R P t -> Fu1 R P t.
Proof.
 intros tr P t [up fill] y. split.
 - intros [a [ay at']]. destruct (fill a at') as [x [px [b [ba bx]]]].
   exists x. split;[auto|exists b;split;[exact (tr b a y ba ay)|auto]].
 - intros [x [px [b [by' bx]]]]. exists b. split;[auto|exact (tr b x t bx (up x px))].
Qed.
Lemma overlap_to_fusion : Order R -> Strong R -> forall P t, Fu1 R P t -> Fu2 R P t.
Proof.
 intros [rf _] strong P t one. split.
 - intros x px. apply strong. intros y yx. apply (proj2 (one y)).
   exists x. split;[auto|exists y;auto].
 - intros y yt. apply (proj1 (one y)). exists y;auto.
Qed.
Lemma fusion_to_lub : Trans R -> Strong R -> forall P t, Fu2 R P t -> LUB R P t.
Proof.
 intros tr strong P t [up full]. split;[exact up|].
 intros z upper. apply strong. intros y yt.
 destruct (full y yt) as [x [px [a [ay ax]]]]. exists a.
 split;[assumption|exact (tr a x z ax (upper x px))].
Qed.
Lemma unique_two : Tarski R -> forall P x y, Fu2 R P x -> Fu2 R P y -> x=y.
Proof.
 intros [tr ex] P x y hx hy.
 destruct hx as [ux fx].
 destruct (ex (fun z => z=x) (ex_intro _ x eq_refl)) as [w [[wx ww] _]].
 destruct (ww x (wx x eq_refl)) as [b [-> [r [rx _]]]].
 destruct (fx r rx) as [a [pa _]].
 destruct (ex P (ex_intro _ a pa)) as [m [_ uniq]].
 transitivity m; [symmetry;apply uniq;split;assumption|now apply uniq].
Qed.
Lemma tarski_order : Tarski R -> Order R.
Proof.
 intros H. destruct H as [tr ex].
 assert (self : forall x, Over R x x).
 { intro x. destruct (ex (fun z => z=x) (ex_intro _ x eq_refl)) as [u [[up full] _]].
   destruct (full x (up x eq_refl)) as [v [-> h]]. exact h. }
 assert (parts : forall x, Fu2 R (fun u => R u x) x).
 { intro x. split;[intros a h;exact h|intros y yx;exists y;auto]. }
 assert (rf:forall x,R x x).
 { intro x. destruct (ex (fun z => z=x) (ex_intro _ x eq_refl)) as [a [[up full] _]].
   pose proof (up x eq_refl) as xa.
   assert (ax:Fu2 R (fun u => R u x) a).
   { split;[intros u ux;exact (tr u x a ux xa)|]. intros y ya.
     destruct (full y ya) as [z [-> [b [by' bx]]]].
     exists b. split;[exact bx|]. destruct (self b) as [w [wb _]].
     exists w. split;[exact (tr w b y wb by')|exact wb]. }
   now rewrite (unique_two (conj tr ex) _ _ _ ax (parts x)) in xa. }
 split;[exact rf|]. split;[exact tr|]. intros x y xy yx.
 eapply (unique_two (conj tr ex) _ _ _ (parts x)).
 split;[intros u ux;exact (tr u x y ux xy)|].
 intros u uy. exists u;split;[exact (tr u y x uy yx)|auto].
Qed.
Lemma tarski_strong : Tarski R -> Strong R.
Proof.
 intro H. destruct (tarski_order H) as [rf [tr _]].
 intros a b premise.
 destruct (proj2 H (Pair a b) (ex_intro _ a (or_introl eq_refl))) as [z [[up full] _]].
 assert (zb:z=b).
 { eapply (unique_two H (fun x => x=b)).
   - split;[intros x ->;apply up;right;auto|]. intros y yz. exists b. split;[auto|].
     destruct (full y yz) as [x [[->| ->] [w [wy wx]]]].
     + destruct (premise w wx) as [v [vw vb]]. exists v. split;[exact (tr v w y vw wy)|auto].
     + exists w;auto.
   - split;[intros x ->;apply rf|]. intros y yb. exists b;split;[auto|exists y;auto]. }
 rewrite <- zb. apply up;left;auto.
Qed.
Lemma upper_unique : Order R -> forall P x y, LUB R P x -> LUB R P y -> x=y.
Proof.
 intros [_ [_ anti]] P x y [ux lx] [uy ly]. apply anti;auto.
Qed.
Lemma tarski_lub : Tarski R -> forall P z, (exists x, P x) -> (Fu2 R P z <-> LUB R P z).
Proof.
 intros H P z ne. pose proof (fusion_to_lub (proj1 H) (tarski_strong H)) as lub.
 split;[apply lub|]. intro l. destruct (proj2 H P ne) as [w [fw _]].
 now rewrite (upper_unique (tarski_order H) P z w l (lub _ _ fw)).
Qed.
Lemma build_tarski : Order R -> Strong R -> HasSums (Fu2 R) -> Tarski R.
Proof.
 intros ord ss ex. pose proof (proj1 (proj2 ord)) as tr. split;[exact tr|].
 intros P ne. destruct (ex P ne) as [x fx]. exists x. split;[exact fx|].
 intros y fy. apply (upper_unique ord P);apply (fusion_to_lub tr ss);assumption.
Qed.
End Theory.

Theorem three_fusions : three_statement.
Proof.
 intros A R h p z ne. split;[|now apply tarski_lub].
 split;[apply overlap_to_fusion;[now apply tarski_order|now apply tarski_strong]|
 apply fusion_to_overlap;exact (proj1 h)].
Qed.
Theorem hovda_equivalences : hovda_statement.
Proof.
 intros A R. split;split.
 - intro H. split;[now apply tarski_order|]. split;[now apply tarski_strong|].
   intros P ne. destruct (proj2 H P ne) as [z [f _]].
   exists z. exact (fusion_to_overlap _ (proj1 H) _ _ f).
 - intros [o [s ex]]. apply build_tarski;try assumption.
   intros P ne. destruct (ex P ne) as [x hx]. exists x. now apply overlap_to_fusion.
 - intro H. split;[now apply tarski_order|]. split;[now apply tarski_strong|]. split.
   + intros P z ne l. exact (proj2 (proj2 (tarski_lub R H P z ne) l)).
   + intros P ne. destruct (proj2 H P ne) as [z [f _]].
     exists z. now apply (tarski_lub R H P z ne).
 - intros [o [s [fil ex]]]. apply build_tarski;try assumption.
   intros P ne. destruct (ex P ne) as [z l]. exists z. split;[exact (proj1 l)|].
   exact (fil P z ne l).
Qed.
Example empty_family_boundary :
 Tarski (fun _ _:unit => True) /\
 LUB (fun _ _:unit => True) (fun _ => False) tt /\
 ~ Fu2 (fun _ _:unit => True) (fun _ => False) tt.
Proof.
 split.
 - split;[unfold Trans;auto|]. intros P [x px]. exists tt. split;[|now intros []].
   split;[unfold Upper;auto|]. intros y _. exists x;split;[auto|exists tt;auto].
 - split;[unfold LUB,Upper;auto|]. intros [_ fill]. destruct (fill tt I) as [x [[] _]].
Qed.
