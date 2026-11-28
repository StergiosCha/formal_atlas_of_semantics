(* Scratch proofs about the anchoring policies stated for paragraphs 95-97. *)
Require Import Hegel.

Theorem policies_agree_exactly : agreement_iff_statement.
Proof. intros Time night [text when_] r. destruct text. split; exact (fun H => H). Qed.

Theorem no_truth_from_words_alone : words_alone_statement.
Proof.
  intros Time night t u different [answer correct].
  apply different. transitivity (answer now_is_night).
  - symmetry. exact (correct t).
  - exact (correct u).
Qed.

Theorem fresh_agreement : fresh_policies_agree_statement.
Proof. intros Time night t. reflexivity. Qed.

Theorem original_token_persists : forall (Time : Type) (night : Time -> bool) t r s,
  interpret night production t r = interpret night production t s.
Proof. reflexivity. Qed.

Theorem invariant_rule_applies_at_each_time : forall (Time : Type)
    (night : Time -> bool) (when_ : Time),
  interpret night encounter (fresh when_) when_ = night when_.
Proof. reflexivity. Qed.

Theorem truth_does_not_identify_time : time_from_truth_statement.
Proof.
  intros Time night t u distinct agree [recover right].
  apply distinct. change (forall r, recover (night r) = r) in right.
  transitivity (recover (night t)); [symmetry; apply right |].
  rewrite agree. apply right.
Qed.
Theorem two_nights_witness_failure : ~ exists recover : bool -> Moment,
  forall r, recover (interpret is_night encounter (fresh r) r) = anchor encounter (fresh r) r.
Proof.
  apply (truth_does_not_identify_time Moment is_night evening midnight); [discriminate | reflexivity].
Qed.
