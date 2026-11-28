(* OI1. Statement checkpoint, Rocq 8.20.1.
   Oikonomou, Exclusive and Inclusive Inferences under Non-identity (2026).
   Does the distinct film contribute the same information in alos and ke?
   General *_statement terms name propositions. All Examples are closed.
   Film membership in the wh comparison is held fixed across worlds. *)
Require Import AB1_Alternatives_spec KE2_DoubleAdditive_spec.
Set Implicit Arguments.

Section Nominal.
Context {D W : Type}.
Variables (noun : D -> Prop) (vp : D -> W -> Prop) (z : D).

(* Section 2, p. 67 (4b). z is the resolved antecedent. The predicate
   presupposes noun z even when the prospective witness is not z. *)
Definition alos_np (x : D) : packet W :=
  {| presupposition := fun _ => noun z;
     assertion := fun _ => noun x /\ x <> z |}.

(* Our existential composition for (1a), p. 64. The presupposition is
   independent of the bound variable. No exclusive implicature here. *)
Definition other_declarative : packet W :=
  {| presupposition := fun _ => noun z;
     assertion := fun w => exists x, assertion (alos_np x) w /\ vp x w |}.

(* Bridge to the existing KE2 individual-alternative operator, slide 6.
   Both sides use the same contextual noun restrictor. *)
Definition alos_ke_statement : Prop :=
  forall w, noun z ->
    (defined_true other_declarative w <->
       presupposition (original_additive vp noun z) w).

(* Section 3.2, pp. 79-80 (32)-(34). Entailment ranges over all W.
   The two alternatives are the existential prejacent and the VP at z. *)
Definition contextual_alternatives (q : W -> Prop) :=
  q = assertion other_declarative \/ q = vp z.
Definition exh (alts : (W -> Prop) -> Prop) (p : W -> Prop) w :=
  p w /\ forall q, alts q -> q w -> forall v, p v -> q v.
Definition exclusive_implicature_statement : Prop :=
  (exists v, assertion other_declarative v /\ ~ vp z v) ->
  forall w, exh contextual_alternatives (assertion other_declarative) w <->
            assertion other_declarative w /\ ~ vp z w.

(* Section 4, pp. 84-87 (42)-(49). A positive answer is indexed by a
   distinct film. AB1.image collects its proposition, AB1.true_answers
   tests that proposition at w. The nominal presupposition is separate.
   Restricting answer indices removes false dummy candidates, see the spec. *)
Definition plain_candidates := image vp noun.
Definition other_candidates := image vp (fun x => noun x /\ x <> z).

(* Chatzikyriakidis, Michelioudakis and Spathas (2015), p. 168 (5b),
   via AB1.also. For this comparison both contextual sets are the
   image of the noun restrictor. Distinctness is at the proposition level. *)
Definition propositional_ke := also (vp z) plain_candidates plain_candidates.
Definition propositional_ke_bridge_statement : Prop :=
  noun z -> (forall x, noun x -> x <> z -> vp x <> vp z) ->
    forall w, defined_true other_declarative w <-> presupposition propositional_ke w.
Definition positive_answer_statement : Prop :=
  forall w, noun z ->
   (defined_true other_declarative w <->
       exists q, true_answers other_candidates w q).
(* Distinct films need not denote distinct answer propositions. *)
Definition salient_answer_removed_statement : Prop :=
  (forall x, noun x -> x <> z -> vp x <> vp z) ->
  ~ other_candidates (vp z).
(* Section 4, pp. 85-87. In a context that rules out the salient
   answer, subtraction leaves the extension of true answers unchanged.
   Decidable identity at z is explicit. No general felicity algorithm. *)
Definition context_agreement_statement : Prop :=
  forall (context : W -> Prop),
    (forall x, noun x -> x = z \/ x <> z) ->
    (forall w, context w -> ~ vp z w) ->
    forall w, context w -> forall q,
    true_answers plain_candidates w q <-> true_answers other_candidates w q.
End Nominal.

(* Our finite witnesses for (1), (32)-(34), (46)-(49). Three films allow
   two live answers after removing Psycho. Camera is an out-of-domain control. *)
Module Cinema.
Inductive entity := Psycho | Vertigo | RearWindow | Camera.
Inductive world := VertigoOnly | RearOnly | PsychoAndVertigo | PsychoAndRear | NoFilm.
Definition film x := match x with Camera => False | _ => True end.
Definition watched x w : Prop :=
  match w, x with
  | VertigoOnly, Vertigo | RearOnly, RearWindow | PsychoAndVertigo, Psycho | PsychoAndVertigo, Vertigo
  | PsychoAndRear, Psycho | PsychoAndRear, RearWindow => True
  | _, _ => False
  end.
Definition other := other_declarative film watched Psycho.
Definition too := original_additive watched film Psycho.
Definition answers := other_candidates film watched Psycho.

Example watched_only_the_second :
  defined_true other VertigoOnly /\ presupposition too VertigoOnly /\
  ~ assertion too VertigoOnly.
Proof.
  split.
  - split. { exact I. } exists Vertigo. repeat split; discriminate.
  - split. { exists Vertigo. repeat split; discriminate. } cbn. tauto.
Qed.

Example watched_both :
  defined_true other PsychoAndVertigo /\ defined_true too PsychoAndVertigo.
Proof.
  split; split; try exact I.
  - exists Vertigo. repeat split; discriminate.
  - exists Vertigo. repeat split; discriminate.
Qed.

Example salient_nonfilm :
  ~ presupposition (other_declarative film watched Camera) VertigoOnly /\
  assertion (other_declarative film watched Camera) VertigoOnly.
Proof. split. { cbn. tauto. } exists Vertigo. repeat split; discriminate. Qed.

Example no_watched_alternative : ~ presupposition too NoFilm.
Proof. intros [x [_ [_ h]]]. destruct x; exact h. Qed.

Example focus_excludes_psycho_when_both_watched :
  assertion other PsychoAndVertigo /\
  ~ exh (contextual_alternatives film watched Psycho)
        (assertion other) PsychoAndVertigo.
Proof.
  split. { exact (proj2 (proj1 watched_both)). }
  intros [_ h].
  exact (h (watched Psycho) (or_intror eq_refl) I VertigoOnly
           (proj2 (proj1 watched_only_the_second))).
Qed.

Example focus_allows_the_exclusive_world :
  exh (contextual_alternatives film watched Psycho)
      (assertion other) VertigoOnly.
Proof.
  split. { exact (proj2 (proj1 watched_only_the_second)). }
  intros q [same | salient] true_q v h; subst q.
  - exact h.
  - contradiction.
Qed.

Example echo_context_negative_antecedent :
  ~ watched Psycho VertigoOnly /\ true_answers answers VertigoOnly (watched Vertigo).
Proof.
  split. { cbn. tauto. } split.
  - exists Vertigo. repeat split; discriminate.
  - exact I.
Qed.

Definition inclusive_context w := w = PsychoAndVertigo \/ w = PsychoAndRear.
(* Our test of the particular known answer in (46)-(47), not a complete
   felicity condition. Each remaining film can be the informative answer. *)
Example known_answer_and_two_live_answers :
  (forall w, inclusive_context w -> watched Psycho w) /\
  plain_candidates film watched (watched Psycho) /\ ~ answers (watched Psycho) /\
  true_answers answers PsychoAndVertigo (watched Vertigo) /\
  ~ watched Vertigo PsychoAndRear /\
  true_answers answers PsychoAndRear (watched RearWindow) /\
  ~ watched RearWindow PsychoAndVertigo.
Proof.
  split. { intros w [-> | ->]; exact I. }
  split. { exists Psycho. split; [exact I | reflexivity]. }
  split.
  { intros [x [[isfilm diff] e]]. destruct x.
    - apply diff. reflexivity.
    - assert (h : watched Psycho VertigoOnly) by (rewrite e; exact I). exact h.
    - assert (h : watched RearWindow PsychoAndVertigo) by (rewrite <- e; exact I). exact h.
    - exact isfilm. }
  split.
  { split. { exists Vertigo. repeat split; discriminate. } exact I. }
  split. { cbn. tauto. }
  split.
  { split. { exists RearWindow. repeat split; discriminate. } exact I. }
  cbn. tauto.
Qed.

Definition exclusive_context w := w = VertigoOnly \/ w = RearOnly.
Example excluded_film_does_no_work_in_true_answers :
  forall w, exclusive_context w -> forall q,
    true_answers (plain_candidates film watched) w q <-> true_answers answers w q.
Proof.
  intros w hw q. split.
  - intros [[x [movie eqn]] h]. subst q. split; [|exact h].
    exists x. split; [split; [exact movie |] | reflexivity].
    intros ->. destruct hw as [-> | ->]; exact h.
  - intros [[x [[movie _] eqn]] h].
    split; [exists x; split; assumption | exact h].
Qed.

(* If every film gives the same proposition, removing one film label
   does not remove that proposition from the answer set. *)
Example coincident_answer_meanings :
  other_candidates film (fun (_ : entity) (_ : world) => True) Psycho (fun _ : world => True).
Proof. exists Vertigo. repeat split; discriminate. Qed.

Example propositional_ke_in_separating_world :
  presupposition (propositional_ke film watched Psycho) VertigoOnly /\
  ~ assertion (propositional_ke film watched Psycho) VertigoOnly.
Proof.
  split; [split | cbn; tauto].
  - intros q h. exact h.
  - exists (watched Vertigo). split.
    { exists Vertigo. split; [exact I | reflexivity]. }
    split; [|exact I]. intro e.
    assert (h : watched Psycho VertigoOnly) by (rewrite <- e; exact I). exact h.
Qed.

Definition same_vp (_ : entity) (_ : world) := True.
Example entity_ke_and_proposition_ke_can_separate :
  defined_true (other_declarative film same_vp Psycho) VertigoOnly /\
  presupposition (original_additive same_vp film Psycho) VertigoOnly /\
  ~ presupposition (propositional_ke film same_vp Psycho) VertigoOnly.
Proof.
  split.
  - split. { exact I. } exists Vertigo. repeat split; discriminate.
  - split.
    + exists Vertigo. repeat split; discriminate.
    + intros [_ [q [[x [_ e]] [different _]]]]. subst q.
      apply different. reflexivity.
Qed.
End Cinema.
