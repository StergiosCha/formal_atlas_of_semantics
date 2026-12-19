(* Hovda draft pp.16-17 n.19. Atlas encoding of nonempty finite
   subsets of N, together with N itself. Zero codes the whole domain. *)
From Coq Require Import NArith.
Require Import Mereology.
Open Scope N_scope.
Definition mem (x i:N) := x=0 \/ N.testbit x i=true.
Definition inc x y := forall i, mem x i -> mem y i.
Definition single (i:N) := 2^i.
Definition plus x y := if orb (x =? 0) (y =? 0) then 0 else N.lor x y.
Definition family x := exists i, 0<i /\ x=single i.
Definition dist := forall x y z, inc x (plus y z) ->
 inc x y \/ inc x z \/ exists a b, inc a y /\ inc b z /\ x=plus a b.
Definition infinite_statement :=
 Order inc /\ Strong inc /\ BinaryFusion inc plus /\ dist /\
 LUB inc family 0 /\ ~ Filtration inc.
Definition complete_statement :=
 (forall P:Prop, P \/ ~P) -> HasSums (LUB inc).
Example fresh_part : mem 0 0 /\ ~mem (single 1) 0.
Proof. split;[now left|intros [h|h];discriminate]. Qed.
