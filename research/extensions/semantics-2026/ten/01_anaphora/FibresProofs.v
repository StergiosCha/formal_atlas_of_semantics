From Coq Require Import List Bool Lia.
Require Import FibresSpec.
Require mtt_ranta.Donkey_Sums mtt_ranta.Ranta_GQ dynamic.DPL.
Import ListNotations.
Section Results.
Context {S P F : Type}.

Theorem remember : forall r : @triples S P F, reads r (unlinked r).
Proof. firstorder. Qed.
Theorem erasure : @erasure_statement S P F.
Proof.
  intro r. split.
  - intro h. apply (proj1 (h r)). intros s p f H. exact H.
  - intros hr k. split; intros h s p f H; apply h.
    + exact (hr s p f H).
    + exact (remember r s p f H).
Qed.
Theorem escape : @escape_statement S P F.
Proof. unfold escape_statement, reads, flowers. firstorder. Qed.
Theorem dynamic : @dynamic_statement S P F.
Proof.
  intros r k g. split.
  - intros [h [e u]]. intros s p f hr.
    destruct (u (s,p,f) hr) as [z [-> hz]]. exact hz.
  - intro hk. exists g. split; [reflexivity|].
    intros [[s p] f] H. exists (s,p,f). split; [reflexivity|apply hk; exact H].
Qed.
Variables (ps : list P) (buy : @triples S P F) (has : S -> P -> bool).
Theorem nested : nesting_statement ps buy has.
Proof.
  intro k. split.
  - intros h s p f [hs hb].
    exact (h (exist _ s hs) (exist _ p (ex_intro _ f hb)) (exist _ f hb)).
  - intros h [s hs] [p hp] [f hf]. exact (h s p f (conj hs hf)).
Qed.
Theorem true_first : truthful_statement ps buy has.
Proof.
  intros h k. rewrite (nested k). unfold reads, keep. firstorder.
Qed.
Theorem nonempty : witnesses_statement ps buy has.
Proof.
  intros l ref s maj.
  pose proof (Ranta_GQ.most_c_some P ps (has s) maj) as H.
  unfold Ranta_GQ.some_c, Ranta_GQ.cnt in H.
  destruct (Ranta_GQ.length_pos_ex P _ H) as [p hp].
  apply filter_In in hp. destruct hp as [hp hit].
  apply ref in hit. destruct hit as [f hb]. exists p,f. auto.
Qed.
End Results.

Theorem matching_marginals :
  (forall s, students purchases s <-> students swapped s) /\
  (forall p, professors purchases p <-> professors swapped p) /\
  (forall f, flowers purchases f <-> flowers swapped f).
Proof.
  split; [intros []|split; intros x]; split; intros _.
  - exists true,false. discriminate.
  - exists true,true. reflexivity.
  - exists tt,(negb x). destruct x; discriminate.
  - exists tt,x. reflexivity.
  - exists tt,(negb x). destruct x; discriminate.
  - exists tt,x. reflexivity.
Qed.
Example lost_link : ~ reads (unlinked purchases) purchases.
Proof.
  intro h. apply diff_true_false. apply (h tt true false).
  split; [exists true,true|split; [exists tt,true|exists tt,false]]; reflexivity.
Qed.
Example single : let r : unit -> bool -> bool -> Prop :=
  fun _ p f => p = true /\ f = true in forall k, reads r k <-> reads (unlinked r) k.
Proof. intro r. apply (proj2 (erasure r)). unfold reads, unlinked, professors, flowers, r. firstorder. Qed.
