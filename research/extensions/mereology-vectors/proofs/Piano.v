Require Import Mereology Link_spec AtomicSums KrifkaExamples
 DVE_Selection DVE_Unification Vectors_spec VectorSums Piano_spec.
From Coq Require Import Vectors.Vector List.
Section Transfer.
Context {A E:Type} (agent:E->A->Prop) (good:E->Prop).
Definition distribute_witness p (joint:JointWitness agent good p) :
 EachWitness agent good p.
Proof.
 destruct joint as [e [ok eq]]. intros x px.
 exists (exist _ e (proj2 (eq x) px)). exact ok.
Defined.
Lemma joint_to_each p : Together agent good p -> Each agent good p.
Proof.
 intros [e [ok eq]] x px. exists (exist _ e (proj2 (eq x) px)). exact ok.
Qed.
Lemma reading_transfer p q : same_extension p q ->
 (Each agent good p -> Each agent good q) /\
 (Together agent good p -> Together agent good q).
Proof.
 intro eq. split.
 - intros h x hx. apply h. now apply eq.
 - intros [e [ok same]]. exists e;split;auto. intro x. transitivity (p x);auto.
Qed.
End Transfer.
Theorem piano : piano_statement.
Proof.
 intros A E R agent good ord n v x f. pose proof (vector_atoms _ ord _ v x f) as eq.
 destruct (reading_transfer agent good _ _ eq).
 destruct (reading_transfer agent good (support v) (atoms R x) (fun a=>iff_sym (eq a))).
 split;[tauto|]. split;[tauto|apply joint_to_each].
Qed.

(* Reuse the three-atom algebra, renaming the three atoms as people.
   Nonatomic objects are never agents of solo moves. *)
Definition Ada := a.
Definition Ben := b.
Definition Cy := c.
Definition porters := Vector.of_list (Ada::Ben::Cy::nil).
Definition crew := support porters.
Lemma crew_sum : fuses in3 porters abc.
Proof.
 split.
 - intros p [<-|[<-|[<-|[]]]];intros [] h;try reflexivity;discriminate.
 - split;[intros [] _;reflexivity|].
   intros [] _;solve
    [exists Ada;split;[now left|exists Ada;split;reflexivity]
    |exists Ben;split;[right;now left|exists Ben;split;reflexivity]
    |exists Cy;split;[right;right;now left|exists Cy;split;reflexivity]].
Qed.
Inductive Solo := first | second | third.
Definition mover e := match e with first=>Ada | second=>Ben | third=>Cy end.
Definition journey e := match e with first=>solo1 | second=>solo2 | third=>solo3 end.
Definition solo_agent e x := mover e=x.
Definition qualifies e := east (journey e).
Definition group_agent (_:unit) := crew.
Definition group_east (_:unit) := east solo1.
Definition group_west (_:unit) := east west.

Definition handovers : EachWitness solo_agent qualifies crew.
Proof.
 intros x member.
 assert (m:mover (match x with a=>first | b=>second | _=>third end)=x).
 { destruct member as [<-|[<-|[<-|[]]]];reflexivity. }
 exists (exist (fun e => solo_agent e x) (match x with a=>first | b=>second | _=>third end) m). destruct x;split;reflexivity.
Defined.
Definition shared_move : JointWitness group_agent group_east crew.
Proof. exists tt. split;[split;reflexivity|intro x;reflexivity]. Defined.
Example handover_readings :
 Each solo_agent qualifies crew /\ ~Together solo_agent qualifies crew.
Proof.
 split.
 - intros x hx. destruct (handovers x hx) as [e ok]. exists e;auto.
 - intros [e [_ eq]].
   pose proof (proj2 (eq Ada) (or_introl eq_refl)) as h.
   pose proof (proj2 (eq Ben) (or_intror (or_introl eq_refl))) as k.
   unfold solo_agent in *. rewrite h in k. discriminate.
Qed.
Example joint_readings :
 Each group_agent group_east crew /\ Together group_agent group_east crew.
Proof.
 assert (h:Together group_agent group_east crew) by (destruct shared_move as [e he];exists e;auto).
 split;[now apply joint_to_each|auto].
Qed.
Example wrong_direction :
 ~Each group_agent group_west crew /\ ~Together group_agent group_west crew.
Proof.
 assert (h:~Each group_agent group_west crew).
 { intros all. destruct (all Ada (or_introl eq_refl)) as [[[] _] [_ eq]]. discriminate. }
 split;[auto|intro k;apply h;now apply joint_to_each].
Qed.
(* A classifier observing only the group sum and the common displacement
   cannot be both sound and complete for these histories. *)
Definition displacement e := Plane.sub (finish e) (start e).
Definition joint_facts := (abc,displacement solo1,displacement solo1,displacement solo1).
Definition solo_facts :=
 (union3 (mover first) (union3 (mover second) (mover third)),
  displacement (journey first),displacement (journey second),displacement (journey third)).
Definition observed (history:bool) := if history then joint_facts else solo_facts.
Example observations_match : observed true=observed false.
Proof. reflexivity. Qed.
Definition shared (history:bool) :=
 if history then Together group_agent group_east crew else Together solo_agent qualifies crew.
Example no_recovery :
 ~exists test,forall h,shared h <-> test (observed h).
Proof.
 intros [test eq]. apply (proj2 handover_readings). apply (proj2 (eq false)).
 rewrite <- observations_match. apply (proj1 (eq true)). exact (proj2 joint_readings).
Qed.
