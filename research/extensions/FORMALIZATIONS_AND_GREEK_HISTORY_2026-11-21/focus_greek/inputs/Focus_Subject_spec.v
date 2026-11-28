(* Statement checkpoint. Source fragments: Chatzikyriakidis, Michelioudakis
   and Spathas, pp. 167-168 (5b), p. 174 (26), and Charlow 2014,
   pp. 140-141, Definition 5.10. The comparison, its two context choices,
   and its finite door/gate examples are ours. *)
Require CH2_Focus_Alternatives AB1_Alternatives_spec.
Module VP := CH2_Focus_Alternatives.
Module S := AB1_Alternatives_spec.

Section Comparison.
Variables Person World : Type.
Definition property := Person -> World -> Prop.
Variable ordinary : property.
Variable selected : property -> Prop.
Variable subject : Person.

(* The sentence context and focus value here both equal the image of
   the selected properties. This fixes the choice of context. *)
Definition sentences := S.image (fun q : property => q subject) selected.
Definition greek_packet := @S.also World (ordinary subject) sentences sentences.
Definition vp_truth := @VP.also Person World (ordinary, selected) subject.

(* VP.peq compares meanings pointwise. S.also compares functions in Rocq.
   The forward statement displays the compatibility needed on this image. *)
Definition forward_statement : Prop :=
  selected ordinary ->
  (forall q, selected q -> @VP.peq Person World q ordinary ->
             q subject = ordinary subject) ->
  forall w, @S.defined_true World greek_packet w -> vp_truth w.

Definition converse_statement : Prop :=
  selected ordinary ->
  forall w,
    (forall q, selected q -> q subject w -> ~ @VP.peq Person World q ordinary ->
               q subject <> ordinary subject) ->
    vp_truth w -> @S.defined_true World greek_packet w.
End Comparison.

Module Door.
(* true as a subject denotes John, false denotes Dana. As a world,
   true is the world of evaluation, false is the other world. *)
Definition door (p w : bool) : Prop := if p then w = true else False.
Definition gate_lost (_ : bool) (w : bool) : Prop := w = true.
Definition gate_preserved (p _ : bool) : Prop := if p then True else False.
Definition alternatives (gate q : bool -> bool -> Prop) :=
  q = door \/ q = gate.

Example lost_on_supplying_john :
  vp_truth bool bool door (alternatives gate_lost) true true /\
  @S.assertion bool (greek_packet bool bool door (alternatives gate_lost) true) true /\
  ~ @S.presupposition bool (greek_packet bool bool door (alternatives gate_lost) true) true.
Proof.
  split.
  - split. { reflexivity. }
    exists gate_lost. split. { right. reflexivity. }
    split. { reflexivity. }
    intro same. exact (proj1 (same false true) eq_refl).
  - split. { reflexivity. }
    intros [_ [q [[r [hr hq]] [different _]]]].
    destruct hr as [hr | hr]; subst r; subst q; apply different; reflexivity.
Qed.

Example preserved_on_supplying_john :
  vp_truth bool bool door (alternatives gate_preserved) true true /\
  @S.defined_true bool (greek_packet bool bool door (alternatives gate_preserved) true) true.
Proof.
  split.
  - split. { reflexivity. }
    exists gate_preserved. split. { right. reflexivity. }
    split. { exact I. }
    intro same. discriminate (proj1 (same true false) I).
  - split.
    + split. { intros q hq. exact hq. }
      exists (gate_preserved true). split.
      * exists gate_preserved. split. { right. reflexivity. } reflexivity.
      * split.
        { intro heq.
          assert (h : door true false).
          { rewrite <- heq. exact I. }
          discriminate h. }
        exact I.
    + reflexivity.
Qed.
End Door.

Print Assumptions Door.lost_on_supplying_john.
Print Assumptions Door.preserved_on_supplying_john.
