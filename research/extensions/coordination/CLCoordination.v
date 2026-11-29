(* Chatzikyriakidis and Luo, author copy pp. 6-7, Fig. 1 and (18)-(20).
   An open interface for the positive formation rules. Evidence is explicit
   in Rocq; the source gives Russell-style judgements. *)
Set Universe Polymorphism.

Record Fragment := {
  CN : Type;
  El : CN -> Type;
  Linguistic : Type -> Type;
  Predicative : Type -> Type;
  truthP : Predicative Prop;
  piP : forall A (B : A -> Type),
      Linguistic A -> (forall x, Predicative (B x)) ->
      Predicative (forall x : A, B x);
  noun_universe : Linguistic CN;
  noun_type : forall n, Linguistic (El n);
  includeP : forall A, Predicative A -> Linguistic A
}.

Section Formation.
Variable F : Fragment.
Definition pred_arrow (A B : Type) (a : Linguistic F A) (b : Predicative F B)
  : Predicative F (A -> B) := piP F A (fun _ => B) a (fun _ => b).
Definition vp (n : CN F) : Predicative F (El F n -> Prop) :=
  pred_arrow _ _ (noun_type F n) (truthP F).
Definition quantifier_category :
  Linguistic F (forall n : CN F, (El F n -> Prop) -> Prop) :=
  includeP F _ (piP F _ _ (noun_universe F) (fun n =>
    pred_arrow _ _ (includeP F _ (vp n)) (truthP F))).
Definition adverb_category :
  Linguistic F (forall n : CN F, (El F n -> Prop) -> (El F n -> Prop)) :=
  includeP F _ (piP F _ _ (noun_universe F) (fun n =>
    pred_arrow _ _ (includeP F _ (vp n)) (vp n))).

Definition Coordinator := forall A : Type, Linguistic F A -> A -> A -> A.
Definition and_at_truth (op : Coordinator) : Prop :=
  forall p q : Prop, op Prop (includeP F _ (truthP F)) p q <-> p /\ q.
End Formation.

(* Our test interpretation: the witness for membership is an element.
   Figure 1 does not require this interpretation. *)
Inductive Noun := Man | Woman | Human.
Inductive ManD := john.
Inductive WomanD := mary.
Inductive HumanD := J | M.
Definition carrier (n : Noun) : Type :=
  match n with Man => ManD | Woman => WomanD | Human => HumanD end.
Definition pointed_fragment : Fragment :=
  {| CN := Noun; El := carrier;
     Linguistic := fun A => A; Predicative := fun A => A;
     truthP := True; piP := fun _ _ _ sections => sections;
     noun_universe := Human;
     noun_type := fun n => match n return carrier n with
                           | Man => john | Woman => mary | Human => J end;
     includeP := fun _ witness => witness |}.

Example empty_is_unavailable : Linguistic pointed_fragment Empty_set -> False.
Proof. exact (fun impossible => match impossible with end). Qed.
Definition as_human_man (_ : ManD) := J.
Definition as_human_woman (_ : WomanD) := M.
(* Test the source's Appendix A.1 at two proposed common types. *)
Definition at_noun (op : Coordinator pointed_fragment) (n : Noun) :=
  op (carrier n) (noun_type pointed_fragment n).
Fail Check (fun op : Coordinator pointed_fragment => at_noun op Man john mary).
Definition coordinated_names (op : Coordinator pointed_fragment) : HumanD :=
  at_noun op Human (as_human_man john) (as_human_woman mary).

Definition left_reading : Coordinator pointed_fragment := fun A _ x _ => x.
Example type_alone_allows_left : ~ and_at_truth pointed_fragment left_reading.
Proof. intro law. exact (proj2 (proj1 (law True False) I)). Qed.

(* The open interface allows larger interpretations of admission as well. *)
Definition unrestricted_fragment : Fragment :=
  {| CN := Noun; El := carrier;
     Linguistic := fun _ => unit; Predicative := fun _ => unit;
     truthP := tt; piP := fun _ _ _ _ => tt; noun_universe := tt;
     noun_type := fun _ => tt; includeP := fun _ _ => tt |}.
Example empty_admitted_in_extension : Linguistic unrestricted_fragment Empty_set.
Proof. exact tt. Qed.


(* Statements for review. The second tests the information supplied by (20)
   in every interpretation of the positive rules of Figure 1. *)
Definition open_admission_statement : Prop :=
  (exists F, inhabited (Linguistic F Empty_set)) /\
  (exists F, Linguistic F Empty_set -> False).
Definition typing_freedom_statement : Prop :=
  forall F, exists op : Coordinator F, ~ and_at_truth F op.
