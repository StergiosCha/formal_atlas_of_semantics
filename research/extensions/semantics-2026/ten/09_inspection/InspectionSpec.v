(* Statement file. When does sequential inspection guarantee knowledge?
   VGW = van Eijck, Gattinger & Wang, Knowing Values and Public Inspection,
   arXiv:1609.03338v2. All bridges and encodings are ours. *)
Require Import List inquisitive.InqB inquisitive.Questions_Partitions.
Import ListNotations.
Set Implicit Arguments.

Section Inspection.
Context {W D : Type}.
(* VGW Def. 2 p. 4. A constant is represented by its denotation V(-,c). *)
Definition inspect (s : state W) (w : W) (c : W -> D) : state W :=
  fun v => s v /\ c w = c v.
(* VGW Def. 4 p. 6. The same actual world anchors every step. *)
Fixpoint run (s : state W) (w : W) (cs : list (W -> D)) : state W :=
  match cs with
  | [] => s
  | c :: rest => run (inspect s w c) w rest
  end.
Definition kv (w : W) (cs ds : list (W -> D)) : Prop :=
  forall d, In d ds -> forall v, run (fun _ => True) w cs v -> d w = d v.

(* Our static Atlas interpretation. Empty observation has one cell
   on any nonempty domain. *)
Fixpoint combined (cs : list (W -> D)) : question W :=
  match cs with
  | [] => fun _ _ => True
  | c :: rest => meet W (of_denotation W c) (combined rest)
  end.

Definition update_statement : Prop :=
  forall (s : state W) w (cs : list (W -> D)) v,
    run s w cs v <-> s v /\ answer W (combined cs) w v.
Definition local_statement : Prop :=
  forall (w : W) (cs ds : list (W -> D)),
    kv w cs ds <-> issue W (combined ds) (run (fun _ => True) w cs).
Definition global_statement : Prop :=
  forall (cs ds : list (W -> D)),
    (forall w, kv w cs ds) <-> entails W (combined cs) (combined ds).
Definition issue_statement : Prop :=
  forall (cs ds : list (W -> D)),
    (forall w, kv w cs ds) <->
    InqB.refines W (issue W (combined cs)) (issue W (combined ds)).
(* VGW Lemma 3 p. 7. Semantic half only. *)
Definition armstrong_statement : Prop :=
  forall (w : W) (cs ds es : list (W -> D)),
    (incl ds cs -> kv w cs ds) /\
    (kv w cs ds -> kv w ds es -> kv w cs es) /\
    (kv w cs ds -> kv w cs es -> kv w cs (ds ++ es)).
End Inspection.

(* Our three-world test. *)
Inductive row := red | blue1 | blue2.
Definition colour (w : row) := match w with red => 0 | _ => 1 end.
Definition number (w : row) :=
  match w with red => 0 | blue1 => 1 | blue2 => 2 end.
Definition merged (w : row) :=
  match w with red => 0 | _ => 7 end.
Example blue_peer : run (fun _ => True) blue1 [colour] blue2.
Proof. split; auto. Qed.
Example blue_split : ~ run (fun _ => True) blue1 [colour; number] blue2.
Proof. intros [_ H]. discriminate. Qed.

(* VGW Example 4 p. 10, rows (1,1,3), (1,1,2), (2,2,1), (2,3,1). *)
Inductive record4 := r113 | r112 | r221 | r231.
Definition col_c (w : record4) :=
  match w with r113 | r112 => 1 | _ => 2 end.
Definition col_d (w : record4) :=
  match w with r221 => 2 | r231 => 3 | _ => 1 end.
Definition col_e (w : record4) :=
  match w with r113 => 3 | r112 => 2 | _ => 1 end.
Definition pointed_statement : Prop :=
  (forall w, kv w [col_c] [col_d] \/ kv w [col_c] [col_e]) /\
  ~ ((forall w, kv w [col_c] [col_d]) \/ (forall w, kv w [col_c] [col_e])).
