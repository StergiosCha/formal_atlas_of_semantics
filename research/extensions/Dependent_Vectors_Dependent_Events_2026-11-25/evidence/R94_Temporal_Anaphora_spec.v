(* A. Ranta, Type-Theoretical Grammar (1994), sections 5.2-5.6,
   pp. 104-112, and 6.1-6.2, pp. 125-127. Statement checkpoint.
   Our finite valuations are semantic tests rather than historical data.
   The general propositions named _statement are only stated. *)
From Coq Require Import Arith.PeanoNat Lia.
Require mtt_ranta.Ranta.
Module R := mtt_ranta.Ranta.

(* Section 5.6, p. 111. In a context z : Sigma y.occupied(y), p(z) is
   the year and q(z) is evidence of an occupation at precisely that year. *)
Definition dated {T : Type} (A : T -> Type) : Type := R.some T A.
Definition at_time {T} {A : T -> Type} (z : dated A) : T := projT1 z.
Definition attestation {T} {A : T -> Type} (z : dated A) : A (at_time z) := projT2 z.
Definition exist_reading {T} (A : T -> Type) := exists t, inhabited (A t).

Definition forget_to_existence {T} {A : T -> Type} (z : dated A) : exist_reading A :=
  ex_intro _ (at_time z) (inhabits (attestation z)).

(* Sections 5.5-5.6, pp. 109-111. These are semantic values of the
   type-theoretic terms beneath their English sugarings. AT forms the
   surface adverbial. Here, the time argument goes directly to B. *)
Inductive expression := Pron | That | Modified | AnaphoricWhen.
Definition modified_time {T : Type} (A : T -> Type) (t : T) (_ : A t) := t.
Definition interpret_time {T} {A : T -> Type} (f : expression) (z : dated A) : T :=
  match f with
  | Pron | That => at_time z
  | Modified | AnaphoricWhen => modified_time A (at_time z) (attestation z)
  end.
Definition continue_at {T} {A : T -> Type} (B : T -> Type) f (z : dated A) :=
  B (interpret_time f z).
Definition passage {T} (A B : T -> Type) : Type := R.text2 T A B.

(* Our comparison relates a context that retains z to a proposed
   summary s(z). The tests here record truth values in Prop. A preserved
   truth value need not provide the original proof or the original date. *)
Definition factors {D S : Type} (summarize : D -> S) (test : D -> Prop) :=
  exists read : S -> Prop, forall z, test z <-> read (summarize z).
Definition constant_on_fibers {D S : Type} (summarize : D -> S) (test : D -> Prop) :=
  forall z z', summarize z = summarize z' -> (test z <-> test z').
Definition possible_at_summary {D S : Type} (summarize : D -> S) (test : D -> Prop) (s : S) :=
  exists z, summarize z = s /\ test z.
Definition can_read_time {T S} {A : T -> Type} (summarize : dated A -> S) (B : T -> Prop) :=
  factors summarize (fun z => B (at_time z)).
Definition success_only {T} {A : T -> Type} (_ : dated A) := tt.

Definition summary_criterion_statement : Prop :=
  forall (D S : Type) (summarize : D -> S) (test : D -> Prop),
    factors summarize test <-> constant_on_fibers summarize test.
Definition all_temporal_tests_statement : Prop :=
  forall (T S : Type) (A : T -> Type) (summarize : dated A -> S),
    (forall B : T -> Prop, can_read_time summarize B) <->
    (forall z z', summarize z = summarize z' -> at_time z = at_time z').
Definition existential_closure_statement : Prop :=
  forall (T : Type) (A B : T -> Type),
    inhabited (passage A B) <-> exists t, inhabited (A t) /\ inhabited (B t).
Definition four_expressions_statement : Prop :=
  forall (T : Type) (A : T -> Type) (z : dated A) f,
    interpret_time f z = at_time z.

(* Two years of occupation in an invented interpretation. Two independent
   reports for the later year give different evidence with the same date.
   Year C is outside the occupation. No real dates are assigned. *)
Inductive year := YearA | YearB | YearC.
Inductive occupation : year -> Type :=
| report_a : occupation YearA | report_b1 : occupation YearB | report_b2 : occupation YearB.
Definition over y := match y with YearA => Empty_set | _ => unit end.
Definition in_period y := match y with YearC => False | _ => True end.
Definition early : dated occupation := existT occupation YearA report_a.
Definition late : dated occupation := existT occupation YearB report_b1.
Definition late_other : dated occupation := existT occupation YearB report_b2.

Example same_first_sentence_opposite_continuations :
  exist_reading occupation /\
  ~ inhabited (continue_at over Pron early) /\ inhabited (continue_at over Pron late).
Proof.
  split; [exact (forget_to_existence early)|].
  split; [intros [[]]|constructor; exact tt].
Qed.
Example four_surface_alternatives_one_date :
  interpret_time Pron late = YearB /\ interpret_time That late = YearB /\
  interpret_time Modified late = YearB /\ interpret_time AnaphoricWhen late = YearB.
Proof. repeat split; reflexivity. Qed.
Example evidence_can_vary_at_a_single_date :
  attestation late <> attestation late_other /\
  at_time late = at_time late_other /\
  inhabited (continue_at over AnaphoricWhen late_other).
Proof. split; [discriminate|]. split; [reflexivity|constructor; exact tt]. Qed.
Definition first_archive {y} (certificate : occupation y) :=
  match certificate with report_a | report_b1 => true | report_b2 => false end.
Example date_answers_all_year_tests_but_not_an_archive_question :
  (forall B, can_read_time (@at_time year occupation) B) /\
  ~ factors (@at_time year occupation) (fun z => first_archive (attestation z) = true).
Proof.
  split; [intros B; exists B; intro z; reflexivity|].
  intros [read agree]. pose proof (proj1 (agree late) eq_refl) as yes.
  discriminate (proj2 (agree late_other) yes).
Qed.
Example erase_date_loses_the_followup :
  ~ can_read_time (@success_only year occupation) (fun y => inhabited (over y)).
Proof.
  intros [read agree].
  pose proof (proj1 (agree late) (inhabits tt)) as yes.
  destruct (proj2 (agree early) yes) as [[]].
Qed.
Example keeping_the_date_reads_the_followup :
  can_read_time (@at_time year occupation) (fun y => inhabited (over y)).
Proof. exists (fun y => inhabited (over y)). intro z. reflexivity. Qed.
Example existential_image_overaccepts_the_early_context :
  possible_at_summary (@success_only year occupation) (fun z => inhabited (over (at_time z)))
    (success_only early) /\ ~ inhabited (over (at_time early)).
Proof.
  split; [exists late; split; [reflexivity|constructor; exact tt]|intros [[]]].
Qed.
Example erasure_can_preserve_a_constant_reading :
  can_read_time (@success_only year occupation) in_period.
Proof.
  exists (fun _ => True). intros [y certificate]. destruct certificate; reflexivity.
Qed.
Example passage_can_be_inhabited_when_selected_year_fails :
  inhabited (passage occupation over) /\ ~ inhabited (continue_at over Pron early).
Proof.
  split; [constructor; exists late; exact tt|intros [[]]].
Qed.
(* The existing Atlas result packages an instance of the two-sentence
   context. Ranta distinguishes sequential assertion from a conjunction. *)
Example reuse_existing_text_flattening :
  inhabited (R.some year (fun t => R.rand (occupation t) (over t))).
Proof.
  constructor. apply (fst (R.text2_flatten year occupation over)).
  exists late. exact tt.
Qed.
Definition only_early y := match y with YearA => unit | _ => Empty_set end.
Definition only_late y := match y with YearB => unit | _ => Empty_set end.
Example independent_existentials_do_not_bind_then :
  exist_reading only_early /\ exist_reading only_late /\
  ~ inhabited (passage only_early only_late).
Proof.
  split; [exists YearA; constructor; exact tt|].
  split; [exists YearB; constructor; exact tt|].
  intros [[[y a] b]]. destruct y; simpl in *; contradiction.
Qed.

(* Sections 5.2-5.3, pp. 104-106. Two days within one year. A
   year-based continuation survives projection to year, a day-based
   one can distinguish the dates. The finite calendar is our control. *)
Inductive day := FirstDay | SecondDay | NextYearDay.
Definition year_of d := match d with NextYearDay => YearB | _ => YearA end.
Definition diary (_ : day) := unit.
Definition first_day : dated diary := existT diary FirstDay tt.
Definition second_day : dated diary := existT diary SecondDay tt.
Definition diary_year (z : dated diary) := year_of (at_time z).
Example calendar_coarsening_separates_tests :
  can_read_time diary_year (fun d => year_of d = YearA) /\
  ~ can_read_time diary_year (fun d => d = FirstDay).
Proof.
  split.
  - exists (fun y => y = YearA). intros z. reflexivity.
  - intros [read agree]. pose proof (proj1 (agree first_day) eq_refl) as p.
    discriminate (proj2 (agree second_day) p).
Qed.

(* Section 5.5, pp. 110-111: anaphoric when requires a date and
   evidence. Connective when/whenever quantifies over all such pairs. *)
Definition whenever {T} (A B : T -> Type) : Type :=
  R.every (dated A) (fun z => B (at_time z)).
Definition no_switch (_ : year) := Empty_set.
Example whenever_with_no_switch_on :
  inhabited (whenever no_switch only_late) /\ ~ inhabited (dated no_switch).
Proof.
  split; [constructor; intros [t impossible]; destruct impossible|intros [[t []]]].
Qed.
Example one_witness_does_not_satisfy_whenever :
  inhabited (continue_at over AnaphoricWhen late) /\ ~ inhabited (whenever occupation over).
Proof. split; [constructor; exact tt|intros [f]; destruct (f early)]. Qed.

(* Section 5.6, pp. 111-112, after Partee 1973. The following time
   scale distinguishes successive hours. "Always" binds every eating
   witness. It does not choose a contextually convenient meal. *)
Definition always_later {T} (after : T -> T) (Meal Hungry : T -> Type) : Type :=
  whenever Meal (fun t => Hungry (after t)).
Inductive meal : nat -> Type := breakfast : meal 9 | supper : meal 18.
Definition hungry_after_both t := ((t = 10) + (t = 19))%type.
Definition hungry_after_breakfast t := t = 10.
Definition breakfast_context : dated meal := existT meal 9 breakfast.
Definition supper_context : dated meal := existT meal 18 supper.
Example an_hour_after_each_meal :
  inhabited (always_later S meal hungry_after_both).
Proof.
  constructor. intros [n m]. destruct m; simpl; [left|right]; reflexivity.
Qed.
Example a_single_successful_meal_does_not_justify_always :
  hungry_after_breakfast (S (at_time breakfast_context)) /\
  ~ inhabited (always_later S meal hungry_after_breakfast).
Proof. split; [reflexivity|intros [f]; discriminate (f supper_context)]. Qed.
Example hungry_after_is_not_hungry_at_the_meal :
  inhabited (always_later S meal hungry_after_both) /\ ~ inhabited (whenever meal hungry_after_both).
Proof.
  split; [exact an_hour_after_each_meal|].
  intros [f]. destruct (f breakfast_context) as [bad|bad]; discriminate.
Qed.

(* Section 5.6, p. 112, after Hintikka and Carlson. The antecedent
   returns a day and a present for the selected child. Both projections
   in the consequent read the same result of applying the antecedent.
   Give includes the source's Christmas qualification as a lexical input. *)
Section Gifts.
  Context {Child Day Gift : Type} (Give : Child -> Day -> Gift -> Type).
  Definition assignments := R.every Child (fun c => R.some Day (fun d => R.some Gift (Give c d))).
  Definition opens_same_day (z : assignments) (Opens : Child -> Gift -> Day -> Type) : Type :=
    R.some Child (fun c =>
      let item := z c in Opens c (projT1 (projT2 item)) (projT1 item)).
  Definition gift_conditional (Opens : Child -> Gift -> Day -> Type) : Type :=
    R.every assignments (fun z => opens_same_day z Opens).
End Gifts.

Inductive child := Alex | Bea.
Inductive gift := Drum | Kite.
Inductive gave : child -> day -> gift -> Type :=
  alex_given : gave Alex FirstDay Drum | bea_given : gave Bea SecondDay Kite.
Definition assigned : assignments gave.
Proof.
  intros [|]; [exists FirstDay, Drum; exact alex_given|exists SecondDay, Kite; exact bea_given].
Defined.
Inductive aligned : child -> gift -> day -> Set := opened_on_time : aligned Alex Drum FirstDay.
Inductive crossed : child -> gift -> day -> Type :=
| alex_own_gift_wrong_day : crossed Alex Drum SecondDay
| bea_own_gift_wrong_day : crossed Bea Kite FirstDay
| alex_other_gift_right_day : crossed Alex Kite FirstDay
| bea_other_gift_right_day : crossed Bea Drum SecondDay.
Example both_pronouns_read_one_assignment :
  inhabited (opens_same_day gave assigned aligned).
Proof. constructor. exists Alex. exact opened_on_time. Qed.
Example opening_the_right_gift_and_opening_something_on_the_day_can_come_apart :
  (forall c, exists d, inhabited (crossed c (projT1 (projT2 (assigned c))) d)) /\
  (forall c, exists g, inhabited (crossed c g (projT1 (assigned c)))) /\
  ~ inhabited (opens_same_day gave assigned crossed).
Proof.
  split.
  - intros [|]; [exists SecondDay|exists FirstDay]; constructor; constructor.
  - split.
    + intros [|]; [exists Kite|exists Drum]; constructor; constructor.
    + intros [[[|] opening]]; cbn in opening; inversion opening.
Qed.
Example full_gift_conditional_distinguishes_the_models :
  inhabited (gift_conditional gave aligned) /\ ~ inhabited (gift_conditional gave crossed).
Proof.
  split.
  - constructor. intro z. exists Alex. cbn. destruct (z Alex) as [d [g certificate]].
    simpl. inversion certificate; subst. exact opened_on_time.
  - intros [f]. apply (proj2 (proj2 opening_the_right_gift_and_opening_something_on_the_day_can_come_apart)).
    constructor. exact (f assigned).
Qed.
