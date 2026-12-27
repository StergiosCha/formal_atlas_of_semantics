(* Chatzikyriakidis & Luo, Gradability in MTT-Semantics, author PDF
   sec.3.3 pp.11-12 (29)-(35), Appendix A.2 pp.22-23.
   Fix one human throughout. The panel, reflection and exception test
   are Atlas choices. The source does not define an except operator. *)
From Coq Require Export List Bool Lia.
Require Export mtt_ranta.MTT mtt_ranta.Ranta_GQ.
Import ListNotations.

Section Profile.
Context {D:Type} (H:D->Prop).
Definition Healthy := MTT.every D H.
Definition Sick := ~Healthy.
Definition reflects (b:D->bool) := forall a, b a=true <-> H a.
Definition Except (l:list D) a :=
 In a l /\ ~ H a /\ forall d,In d l -> d<>a -> H d.
End Profile.
Section Panel.
Context {D:Type} (b:D->bool).
Definition failed (l:list D) := filter (fun d=>negb (b d)) l.
Definition AllD (l:list D) := Ranta_GQ.every_c D l b.
Definition MostD (l:list D) := Ranta_GQ.most_c D l b.
Definition SomeD (l:list D) := Ranta_GQ.some_c D l b.
Definition healthy_statement : Prop :=
 forall (H:D->Prop) l, reflects H b -> (forall a,In a l) ->
 (Healthy H <-> AllD l) /\ (Sick H <-> exists d,~H d) /\
 (MTT.some D H <-> SomeD l).
Definition exception_statement : Prop :=
 forall (H:D->Prop) l a, reflects H b -> NoDup l ->
 (Except H l a <-> failed l=[a]).
Definition panel_statement : Prop :=
 forall (l k:list D),
 (MostD (l++k) <->
  Ranta_GQ.cnt D l b + Ranta_GQ.cnt D k b > length (failed l) + length (failed k)).
Definition pivot_statement : Prop :=
 forall l a,
 (MostD l /\ ~MostD (a::l) <-> b a=false /\
     Ranta_GQ.cnt D l b=S (length (failed l))) /\
 (~MostD l /\ MostD (a::l) <-> b a=true /\
     Ranta_GQ.cnt D l b=length (failed l)).
End Panel.

Inductive Health := Heart | Blood | Cholesterol.
Definition panel := [Heart;Blood;Cholesterol].
Definition two_ok d := match d with Blood=>false|_=>true end.
Definition just_heart d := match d with Heart=>true|_=>false end.
Definition dan d := two_ok d=true.
Example three_readings :
 AllD (fun _=>true) panel /\ MostD two_ok panel /\ ~AllD two_ok panel /\
 SomeD just_heart panel /\ ~MostD just_heart panel.
Proof.
 unfold AllD,MostD,SomeD,every_c,most_c,some_c,cnt. simpl;lia.
Qed.

(* Atlas extension. A list covers the exceptions if all panel members
   outside it pass. The list need not include only panel members. *)
Definition covers_except {D:Type} (H:D->Prop) (l removed:list D) :=
 forall d, In d l -> ~In d removed -> H d.
(* Use an explicit positive classification in the constructive budget
   test so that a repair supplies actual membership or a passing check. *)
Definition repair {D:Type} (H:D->Prop) (l removed:list D) :=
 forall d, In d l -> In d removed \/ H d.
Definition budget_statement {D:Type} (b:D->bool) : Prop :=
 forall (H:D->Prop) l k, reflects H b -> NoDup l ->
 ((exists removed, length removed <= k /\ repair H l removed) <->
  length (failed b l) <= k).
Check healthy_statement.
Check exception_statement.
Check panel_statement.
Check pivot_statement.
Check three_readings.
Print Assumptions three_readings.
Check budget_statement.
