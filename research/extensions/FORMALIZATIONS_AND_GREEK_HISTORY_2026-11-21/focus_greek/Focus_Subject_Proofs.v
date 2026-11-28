(* Chatzikyriakidis, Michelioudakis, Spathas (5b), p.168, and (26), p.174.
   Charlow 2014, Def. 5.10, pp. 140-141. The comparison and explicit
   equality adapters are ours. All principles appear as ordinary premises. *)
Require Focus_Subject_spec.
Module F := Focus_Subject_spec.
Module S := F.S.
Module VP := F.VP.

Section Subject.
Variables Person World : Type.
Variable p : Person -> World -> Prop.
Variable selected : (Person -> World -> Prop) -> Prop.
Variable j : Person.

Theorem sentence_to_vp : F.forward_statement Person World p selected j.
Proof.
  intros _ compatible w [[_ [q [[r [hr hq]] [neq holds]]]] hp].
  subst q. split. { exact hp. }
  exists r. split. { exact hr. }
  split. { exact holds. } intro he. apply neq. exact (compatible r hr he).
Qed.

Theorem vp_to_sentence : F.converse_statement Person World p selected j.
Proof.
  intros _ w reflect [hp [r [hr [holds diff]]]]. split.
  - split. { intros q hq. exact hq. }
    exists (r j). split.
    + exists r. split. { exact hr. } reflexivity.
    + split. { exact (reflect r hr holds diff). } exact holds.
  - exact hp.
Qed.

(* Set-of-worlds identity, independently of equality between Rocq functions. *)
Definition same_at_subject (q : Person -> World -> Prop) :=
  forall v, q j v <-> p j v.

Definition pointwise_defined w :=
  p j w /\ exists q, selected q /\ q j w /\ ~ same_at_subject q.

Theorem pointwise_sentence_to_vp w :
  pointwise_defined w -> F.vp_truth Person World p selected j w.
Proof.
  intros [hp [q [hq [holds diff]]]]. split. { exact hp. }
  exists q. split. { exact hq. } split. { exact holds. }
  intro h. apply diff. exact (h j).
Qed.

Theorem pointwise_agrees_with_AB1 :
  (forall q, selected q -> same_at_subject q -> q j = p j) ->
  forall w, pointwise_defined w <->
    @S.defined_true World (F.greek_packet Person World p selected j) w.
Proof.
  intros compatible w. split.
  - intros [hp [q [hq [holds diff]]]]. split.
    + split. { intros r hr. exact hr. }
      exists (q j). split. { exists q. split. { exact hq. } reflexivity. }
      split. { intro he. apply diff. intro v. rewrite he. reflexivity. }
      exact holds.
    + exact hp.
  - intros [[_ [s [[q [hq he]] [diff holds]]]] hp]. subst s.
    split. { exact hp. } exists q. split. { exact hq. } split. { exact holds. }
    intro h. apply diff. exact (compatible q hq h).
Qed.
End Subject.

(* Each pair is a canonical two-world intension. Different worlds may
   nevertheless give different truth values for the same proposition. *)
Definition row := (bool * bool)%type.
Definition at_world (r : row) (w : bool) : Prop :=
  (if w then fst r else snd r) = true.

Lemma bool_truth_injective (a b : bool) :
  (a = true <-> b = true) -> a = b.
Proof. destruct a, b; cbn; intros h; try reflexivity; intuition discriminate. Qed.

Theorem rows_canonical (r s : row) :
  (forall w, at_world r w <-> at_world s w) -> r = s.
Proof.
  destruct r as [a b], s as [c d]. intro h.
  pose proof (bool_truth_injective a c (h true)) as ha.
  pose proof (bool_truth_injective b d (h false)) as hb.
  now subst.
Qed.

Theorem finite_subject_adapter {Person : Type}
  (r : Person -> row) (alts : (Person -> row) -> Prop) (j : Person) (w : bool) :
  let p := fun x => at_world (r x) in
  let selected := fun q : Person -> bool -> Prop =>
    exists u, alts u /\ q = (fun x => at_world (u x)) in
  pointwise_defined Person bool p selected j w <->
  @S.defined_true bool (F.greek_packet Person bool p selected j) w.
Proof.
  cbv zeta. apply pointwise_agrees_with_AB1.
  intros q [u [_ he]] h. subst q. apply f_equal. apply rows_canonical. exact h.
Qed.

Check sentence_to_vp. Print Assumptions sentence_to_vp.
Check vp_to_sentence. Print Assumptions vp_to_sentence.
Check pointwise_sentence_to_vp. Print Assumptions pointwise_sentence_to_vp.
Check pointwise_agrees_with_AB1. Print Assumptions pointwise_agrees_with_AB1.
Check rows_canonical. Print Assumptions rows_canonical.
Check finite_subject_adapter. Print Assumptions finite_subject_adapter.
