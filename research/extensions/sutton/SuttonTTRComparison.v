(* The comparison imports two independently usable analyses. Both use the
   same library and salient alternatives. A book can carry data beyond
   its copy and work labels, so projection need not be injective. *)
From Coq Require Import List.
Require SuttonTTR DisplayMTT.
Module N := SuttonTTR.
Module M := DisplayMTT.

Definition observe d b := N.row (M.copy_of d b) (M.work_of d b).
Definition interpret d :=
  N.library (fun x i => exists b, In b (M.stock d) /\ observe d b = N.row x i)
    (M.in_pile d) (M.insightful d) (M.damaged d) (M.torn d) (M.memorised d).
Definition scope s := match s with M.OpenStock => N.OpenStock | M.Named p => N.Named p end.
Definition base r := match r with M.Copies => N.Copies | M.Works => N.Works | M.Double => N.Double end.
Definition qud q := match q with M.Individuation => N.Individuation | M.Display ns => N.Display ns end.
Definition action a := match a with M.Unmodified => N.Unmodified | M.TorePage => N.TorePage | M.MemorisedPage => N.MemorisedPage end.

Lemma pile_agreement d p : N.insightful_pile (interpret d) p <-> M.sorted d p.
Proof.
  unfold N.insightful_pile, M.sorted.
  setoid_rewrite N.pile_row_iff. setoid_rewrite N.insight_witness_iff.
  split; intros [Hex Hall]; split.
  - destruct Hex as [[x i] [[b [Hin E]] Hp]]. injection E as Ex Ei.
    exists b. split; [exact Hin|rewrite Ex; exact Hp].
  - intros b [Hin Hp]. apply (Hall (observe d b)). split; [exists b; auto|exact Hp].
  - destruct Hex as [b [Hin Hp]]. exists (observe d b). split; [exists b; auto|exact Hp].
  - intros [x i] [[b [Hin E]] Hp]. injection E as Ex Ei.
    assert (M.member d p b) by (split; [exact Hin|rewrite Ex; exact Hp]).
    specialize (Hall b H). cbn. rewrite <- Ei. exact Hall.
Qed.
Theorem discourse_agreement d q s :
  N.cooper_referent (interpret d) (qud q) (scope s) <-> M.referent d q s.
Proof. destruct q,s; cbn [qud scope N.cooper_referent M.referent]; try rewrite pile_agreement; tauto. Qed.

Lemma apart_agrees d r b c : ~ M.same d r b c <-> N.apart (base r) (observe d b) (observe d c).
Proof. destruct r; cbn; unfold M.IC.dot_kappa; cbn; tauto. Qed.
Definition valid d s r a b := M.eligible d s b /\ M.predicate d a b /\ M.permits s r a.
Lemma qualified_pair d s r a t :
  (match s with M.OpenStock => True | M.Named p => M.sorted d p end) ->
  (N.qualifies (interpret d) (scope s) (base r) (action a) t <->
   exists b, observe d b = t /\ valid d s r a b).
Proof.
  intro Hsort. rewrite N.qualified_iff. destruct t as [x i].
  unfold N.meaning, N.action_meaning, valid, M.predicate. cbn [interpret N.contents N.physical N.informational].
  split.
  - intros [[[b [Hin E]] Hrest] Hact]. exists b. split; [exact E|].
    injection E as Ex Ei. destruct s,r,a; cbn in *; unfold M.member, M.permits; cbn; intuition congruence.
  - intros [b [E [Helig [Hpred Hperm]]]]. injection E as Ex Ei. subst x i.
    unfold M.permits in Hperm.
    assert (Hin : In b (M.stock d)) by (destruct s; exact (proj1 Helig)).
    split; [split; [exists b; auto|]|].
    all: destruct s as [|p]; try (specialize (proj2 Hsort b Helig) as Hpositive);
      destruct r,a; cbn in *; unfold M.member in *; intuition.
Qed.

Theorem sutton_and_mtt d q s r a :
  (N.cooper_referent (interpret d) (qud q) (scope s) /\
   N.three (interpret d) (scope s) (base r) (action a)) <->
  (M.referent d q s /\ M.reading d s r a).
Proof.
  rewrite discourse_agreement. assert (Hcount : M.referent d q s ->
    (N.three (interpret d) (scope s) (base r) (action a) <-> M.reading d s r a)).
  { intro Href. assert (Hsort : match s with M.OpenStock => True | M.Named p => M.sorted d p end)
      by (destruct q,s; cbn in *; tauto).
    unfold N.three. setoid_rewrite (qualified_pair d s r a _ Hsort).
    split.
    - intros (u & v & w & Hu & Hv & Hw & Hxy & Hyz & Hxz).
      destruct Hu as (x & <- & Hx & Px & Hpermit).
      destruct Hv as (y & <- & Hy & Py & _).
      destruct Hw as (z & <- & Hz & Pz & _).
      split; [exact Hpermit|]. exists (exist _ x Hx),(exist _ y Hy),(exist _ z Hz).
      cbn [M.forget proj1_sig]. apply apart_agrees in Hxy,Hyz,Hxz. tauto.
    - intros (Hp & [x Hx] & [y Hy] & [z Hz] & Hxy & Hyz & Hxz & Px & Py & Pz).
      exists (observe d x),(observe d y),(observe d z).
      split; [exists x; unfold valid; tauto|].
      split; [exists y; unfold valid; tauto|].
      split; [exists z; unfold valid; tauto|].
      repeat apply conj; apply apart_agrees; assumption. }
  tauto.
Qed.
