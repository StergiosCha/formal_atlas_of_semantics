(* Ranta, Type-Theoretical Grammar, Oxford 1994. Section and printed
   page references below. These are individually scoped constructions.
   R.some and R.every are the existing Atlas dependent sum and product. *)
From Coq Require Import List Bool Arith Lia.
Require mtt_ranta.Ranta.
Module R := mtt_ranta.Ranta.
Import ListNotations.

(* 2.25 p. 52: Leibniz transport by equality elimination. 3.3,
   pp. 61-62, modified nouns contain evidence. 3.7 pp. 70-71:
   owning every donkey supplies a function on donkeys. *)
Definition transport {A} (B:A->Type) {a b} (p:a=b) (u:B a) : B b :=
 match p with eq_refl => u end.
Definition owned_some {D} (Own:D->Type) := R.some D Own.
Definition owned_every {D} (Own:D->Type) := R.every D Own.
Definition supplied_donkey {D} {Own:D->Type} (z:owned_some Own) := projT1 z.
Definition every_supplies_one_statement : Prop :=
 ~ (forall (D:Type) (Own:D->Type), owned_every Own -> inhabited (owned_some Own)).
Example universal_owning_with_empty_donkey_domain :
 inhabited (@owned_every Empty_set (fun _=>unit)) /\ ~inhabited (@owned_some Empty_set (fun _=>unit)).
Proof. split; [constructor; intros []|intros [[[] _]]]. Qed.
Example substitution_returns_the_supplied_evidence :
 transport (fun _ : bool=>nat) (eq_refl true) 17 = 17.
Proof. reflexivity. Qed.

(* 4.6-4.7 pp. 86-87. A spectrum lists the possible forms for an
   object. The excerpt tracks 'it', 'the donkey', and possessives. *)
Inductive owner := Pedro | Mary | Bill.
Inductive form := It | TheDonkey | His | Her | Named (p:owner).
Definition form_eq : forall x y:form, {x=y}+{x<>y}.
Proof. decide equality; decide equality. Defined.
Inductive donkey := D1 | D2.
Definition spectrum (p:owner) := [It; TheDonkey; match p with Mary=>Her | _=>His end; Named p].
Definition owners (other:owner) d := match d with D1=>Pedro | D2=>other end.
Definition candidates_other other f :=
 filter (fun d=>if in_dec form_eq f (spectrum (owners other d)) then true else false) [D1;D2].
Definition usable other f d := candidates_other other f = [d].
Definition spectrum_unique_statement : Prop := forall other f d,
 usable other f d <-> In f (spectrum (owners other d)) /\
 forall e, In f (spectrum (owners other e)) -> e=d.
Example pedro_mary_pronouns : candidates_other Mary It=[D1;D2] /\
 candidates_other Mary TheDonkey=[D1;D2] /\ usable Mary His D1 /\ usable Mary Her D2.
Proof. repeat split; reflexivity. Qed.
Example replacing_mary_with_bill :
 candidates_other Bill His=[D1;D2] /\ usable Bill (Named Pedro) D1 /\ usable Bill (Named Bill) D2.
Proof. repeat split; reflexivity. Qed.

(* 5.7 pp. 112-113, Train 55. Strict anteriority on the chosen
   minute scale. Table 5.1 places the arrival at 14:37 (minute 877). *)
Definition perfect (A:nat->Type) (now:nat) := {t:nat & ((t<now) * A t)%type}.
Definition arrival (t:nat):Type := t=877.
Example arrived_by_three : inhabited (perfect arrival 900) /\ ~inhabited (perfect arrival 877).
Proof.
 split; [constructor; exists 877; split; [lia|reflexivity]|].
 intros [[t [before occurs]]]. unfold arrival in occurs. lia.
Qed.

(* 6.11-6.14 pp. 137-142. Giving a single who-which answer and
   supplying an exhaustive list are different obligations (pp. 140-141). *)
Inductive reader := Diana | Thomas.
Inductive volume := First | Second.
Definition pair_eq : forall a b:reader*volume, {a=b}+{a<>b}.
Proof. decide equality; decide equality. Defined.
Definition one_answer (read:reader->volume->Type) :=
 R.some reader (fun r=>R.some volume (read r)).
Definition exhaustive (read:reader->volume->Type) (xs:list (reader*volume)) :=
 forall r b, In (r,b) xs <-> inhabited (read r b).
Definition has_read (r:reader) (b:volume) : Type :=
 match r,b with Diana,First | Thomas,Second=>unit | _,_=>Empty_set end.
Definition respondent := existT (fun r=>R.some volume (has_read r))
 Diana (existT (has_read Diana) First tt).
Example one_answer_is_not_a_complete_list :
 inhabited (one_answer has_read) /\ ~exhaustive has_read [(Diana,First)].
Proof. split; [exact (inhabits respondent)|]. intros h.
 destruct (proj2 (h Thomas Second) (inhabits tt)) as [bad|bad]; [discriminate|exact bad]. Qed.
Example a_complete_list_for_two_readers : exhaustive has_read [(Diana,First);(Thomas,Second)].
Proof. intros [] []; cbn; split; try (intros _; constructor; exact tt);
 try (intros [[]]); intuition congruence. Qed.
Example an_empty_complete_answer :
 exhaustive (fun _ _ => Empty_set) [] /\ ~inhabited (one_answer (fun _ _ => Empty_set)).
Proof. split; [intros r b; cbn; split; [contradiction|intros [[]]]|intros [[r [b []]]]]. Qed.
Definition list_to_one_statement : Prop := forall read x xs,
 exhaustive read (x::xs) -> inhabited (one_answer read).

(* 6.14 pp. 141-142: Thomas can question Diana about her lion. A
   witness in Diana's context licenses a question about its sex. *)
Inductive lion := Lion.
Definition in_garden speaker (_:lion) : Type := match speaker with Diana=>unit | Thomas=>Empty_set end.
Definition lion_context speaker:=R.some lion (in_garden speaker).
Definition male (l:lion):Type := unit.
Definition question_in speaker (z:lion_context speaker) :=
 (male (projT1 z) + (male (projT1 z)->Empty_set))%type.
Example dianas_commitment_suffices :
 (forall z:lion_context Diana, inhabited (question_in Diana z)) /\ ~inhabited (lion_context Thomas).
Proof. split; [intros z; constructor; left; exact tt|intros [[l []]]]. Qed.

(* 7.8, pp. 157-159. Hob and Nob restrict to a shared belief context.
   On the second analysis Nob extends Hob and inherits Hob's judgment.
   Fact families over shared referents make that last premise explicit. *)
Section Belief.
 Context {Common Hob Nob:Type} (h:Hob->Common) (n:Nob->Common)
  (W:Common->Type) (focus:forall c,W c).
 Definition shared_hob x := focus (h x).
 Definition shared_nob y := focus (n y).
 Definition transfer_report (C:forall c,W c->Type) (knows:forall x,C (h x) (shared_hob x))
    (extends:Nob->Hob) (agrees:forall y,h (extends y)=n y) (y:Nob) : C (n y) (shared_nob y) :=
   transport (fun c=>C c (focus c)) (agrees y) (knows (extends y)).
End Belief.
Definition blighted (c:bool) (_:unit) : Type := if c then unit else Empty_set.
Definition common_witch (_:bool):=tt.
Example same_referent_does_not_transfer_hobs_report :
 @shared_hob bool unit (fun _=>true) (fun _=>unit) common_witch tt =
 @shared_nob bool unit (fun _=>false) (fun _=>unit) common_witch tt /\
 inhabited (blighted true tt) /\ ~inhabited (blighted false tt) /\
 ~exists e:unit->unit, forall y, (fun _:unit=>true) (e y) = (fun _:unit=>false) y.
Proof. split; [reflexivity|]. split; [constructor; exact tt|]. split; [intros [[]]|intros [e H]; discriminate (H tt)]. Qed.
Example an_extension_agreeing_on_the_shared_context_transfers_the_report :
 inhabited (@blighted true tt).
Proof. constructor. exact (@transfer_report bool unit unit (fun _=>true) (fun _=>true)
 (fun _=>unit) common_witch blighted (fun _=>tt) (fun _=>tt) (fun _=>eq_refl) tt). Qed.

(* 4.12 and 8.7, p. 170. Timed stop needs evidence of B(x,t).
   Start has no such argument in the displayed lexical type. *)
Definition stop_args {A T} (B:A->T->Type) := {x:A & {t:T & B x t}}.
Definition start_args (A T:Type) := (A*T)%type.
Definition erase_stop {A T} {B:A->T->Type} (z:stop_args B) : start_args A T :=
 (projT1 z,projT1 (projT2 z)).
Definition available (_:unit) (t:bool):Type := if t then unit else Empty_set.
Definition stop_lift_statement : Prop := forall (A T:Type) (B:A->T->Type) x t,
 (exists z:stop_args B, erase_stop z=(x,t)) <-> inhabited (B x t).
Example start_arguments_can_be_unavailable_to_stop :
 (exists z:stop_args available, erase_stop z=(tt,true)) /\
 ~exists z:stop_args available, erase_stop z=(tt,false).
Proof. split; [exists (existT _ tt (existT _ true tt)); reflexivity|].
 intros [[[] [[] b]] eq]; [discriminate|destruct b]. Qed.

(* 7.8, p. 158. Two separately quantified reports need not have a
   common focus. The blue/red alternatives are our two-element model. *)
Definition two_private_focus := (R.some bool (fun w => w=true) *
                                  R.some bool (fun w => w=false))%type.
Definition one_common_focus := R.some bool (fun w=>((w=true)*(w=false))%type).
Example separate_witnesses_do_not_establish_a_shared_focus :
 inhabited two_private_focus /\ ~inhabited one_common_focus.
Proof. split; [constructor; split; [exists true|exists false]; reflexivity|].
 intros [[w [h k]]]. congruence. Qed.

(* 6.11-6.12, pp. 138-139: yes/no requires evidence on the chosen
   side. A failure of a finite evidence lookup supplies no refutation. *)
Definition yes_no (A:Type) := (A+(A->Empty_set))%type.
Definition evidence_db {A:Type} (facts:list A) : option A := hd_error facts.
Example empty_lookup_can_coexist_with_a_positive_answer :
 @evidence_db unit []=None /\ inhabited (yes_no unit) /\ ~inhabited (unit->Empty_set).
Proof. split; [reflexivity|]. split; [constructor; left; exact tt|intros [f]; destruct (f tt)]. Qed.

(* 5.8 pp. 115-117, Table 5.1. Ordinary minute coordinates for the
   printed timetable. Our half-open convention assigns boundary instants
   to the new state. The observations below use interior times. *)
Definition hm h m := 60*h+m.
Definition between a b t := a<=t /\ t<b.
Definition standing_hallsberg := between (hm 10 2) (hm 10 7).
Definition running_to_oslo := between (hm 10 7) (hm 14 37).
Example timetable_states_and_trip_length :
 standing_hallsberg (hm 10 5) /\ ~running_to_oslo (hm 10 5) /\
 running_to_oslo (hm 12 0) /\ hm 14 37 - hm 8 22 = 6*60+15.
Proof. unfold standing_hallsberg, running_to_oslo, between, hm. intuition lia. Qed.

(* 5.9 pp. 120-121, 5.10 pp. 122-123: now and comparison time
   are distinct arguments. The earlier event may precede speech. *)
Definition temporal_past (A:nat->Type) now t (_:t<now) := A t.
Definition temporal_future (A:nat->Type) now t (_:now<t) := A t.
Definition future_perfect (A:nat->Type) now reference :=
 ((now<reference) * perfect A reference)%type.
Definition between_speech_and_reference (A:nat->Type) now reference :=
 {e:nat & ((now<e) * (e<reference) * A e)%type}.
Definition stronger_future_statement : Prop := forall A now reference,
 inhabited (between_speech_and_reference A now reference) -> inhabited (future_perfect A now reference).
Example train_already_arrived_at_speech :
 inhabited (future_perfect arrival 900 1440) /\
 ~inhabited (between_speech_and_reference arrival 900 1440).
Proof. split.
 - constructor. split; [lia|exists 877; split; [lia|reflexivity]].
 - intros [[e [[h k] a]]]. unfold arrival in a. lia.
Qed.
Example train_arrives_after_speech_both_readings :
 inhabited (between_speech_and_reference arrival 800 1440) /\ inhabited (future_perfect arrival 800 1440).
Proof. split; constructor.
 - exists 877. repeat split; lia.
 - split; [lia|exists 877; split; [lia|reflexivity]].
Qed.
