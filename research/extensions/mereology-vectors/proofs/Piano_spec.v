(* December 1 manuscript, Example 1 and "One event or one per porter".
   Our exact agency reading includes only participants from the vector.
   Quantifying over members treats repeated indices alike for truth. *)
From Coq Require Import Vectors.Vector List ZArith.
Require Import Mereology Link_spec DVE_Selection DVE_Unification Vectors_spec.
Section Agents.
Context {A E:Type} (agent:E->A->Prop) (good:E->Prop).
Definition role x := {e:E | agent e x}.
Definition hits := hit A role (fun p => good (proj1_sig (projT2 p))).
Definition Each (p:A->Prop) := forall x,p x -> hits x.
Definition Together (p:A->Prop) := exists e,good e /\ same_extension (agent e) p.
Definition EachWitness (p:A->Prop) :=
 forall x,p x -> {e:role x | good (proj1_sig e)}.
Definition JointWitness (p:A->Prop) :=
 {e:E | good e /\ same_extension (agent e) p}.
End Agents.
Definition piano_statement :=
 forall A E (R:A->A->Prop) (agent:E->A->Prop) good,
 Order R -> forall n (v:Vector.t A n) x, fuses R v x ->
 (Each agent good (support v) <-> Each agent good (atoms R x)) /\
 (Together agent good (support v) <-> Together agent good (atoms R x)) /\
 (Together agent good (support v) -> Each agent good (support v)).
Inductive Patient := Piano | Other.
Record Move := move { patient:Patient; start:Plane.V; finish:Plane.V }.
Open Scope Z_scope.
Definition east e := patient e=Piano /\ Plane.sub (finish e) (start e)=(10,0).
Definition solo1 := move Piano (0,0) (10,0).
Definition solo2 := move Piano (10,0) (20,0).
Definition solo3 := move Piano (20,0) (30,0).
Definition west := move Piano (0,0) (-10,0).
Example distances : east solo1 /\ east solo2 /\ east solo3 /\ ~east west.
Proof. repeat split;intros [_ bad];discriminate. Qed.
