(* Szymanik (2010), sec. 3.2 p.226 Def.17, sec.3.6 pp.231-233
   Def.20 and (19)-(20). Two sorts and finite threshold implementation
   are ours. Def.20 prints the witness before its restrictor. *)
From Coq Require Export List Bool Arith Lia.
Require Export model_theoretic.GQ_Properties.
Import ListNotations.

(* Our fixed-size, order-preserving selections. *)
Fixpoint selections {U:Type} (m:nat) (E:list U) : list (list U) :=
 match m,E with
 | 0,_ => [[]]
 | S _,[] => []
 | S k,x::xs => map (cons x) (selections k xs) ++ selections (S k) xs
 end.

Definition side {U:Type} (E:list U) (A:U->bool) (m:nat) (xs:list U) :=
 NoDup xs /\ length xs=m /\ incl xs (filter A E).

Section B.
Context {U V:Type} (E:list U) (F:list V) (A:U->bool) (B:V->bool)
        (R:U->V->bool) (m n:nat).
Definition branching :=
 exists (X:U->bool) (Y:V->bool),
 sub E X A /\ sub F Y B /\
 at_least E m X A=true /\ at_least F n Y B=true /\
 forall x y, In x E -> In y F -> X x=true -> Y y=true -> R x y=true.
Definition iterated := at_least E m A (fun x=>at_least F n B (R x)).
Definition rectangle (xs:list U) (ys:list V) :=
 side E A m xs /\ side F B n ys /\
 forall x y, In x xs -> In y ys -> R x y=true.

(* Our search enumerates only the left side. *)
Definition common xs := filter (fun y=>B y && forallb (fun x=>R x y) xs) F.
Definition enough xs := n <=? length (common xs).
Definition search :=
 match find enough (selections m (filter A E)) with
 | Some xs => Some (xs,firstn n (common xs))
 | None => None
 end.

Definition iteration_statement : Prop := branching -> iterated=true.
Definition sound_statement : Prop := NoDup E -> NoDup F ->
 forall xs ys, search=Some (xs,ys) -> rectangle xs ys.
Definition complete_statement : Prop := branching -> exists xs ys, search=Some (xs,ys).
Definition certificate_statement : Prop := NoDup E -> NoDup F ->
 (forall x y:U,{x=y}+{x<>y}) -> (forall x y:V,{x=y}+{x<>y}) ->
 (branching <-> exists xs ys, rectangle xs ys) /\
 (branching <-> exists xs ys, search=Some (xs,ys)) /\
 (search=None <-> ~branching).
End B.

(* Atlas tests with disjoint and shared lists at fixed row counts. *)
Definition students := [0;1].
Definition books := [0;1;2;3].
Definition disjoint_reads (x y:nat) := Nat.eqb x (y / 2).
Definition shared_reads (x y:nat) := y <? 2.
Example disjoint_run :
 iterated students books full full disjoint_reads 2 2=true /\
 search students books full full disjoint_reads 2 2=None.
Proof. split;reflexivity. Qed.
Example shared_run :
 iterated students books full full shared_reads 2 2=true /\
 search students books full full shared_reads 2 2=Some ([0;1],[0;1]).
Proof. split;reflexivity. Qed.
Example boundary_runs :
 search students books full full disjoint_reads 0 4=Some ([],books) /\
 search students books full full disjoint_reads 2 0=Some (students,[]) /\
 search students books full full shared_reads 3 1=None /\
 search [0;0] books full full shared_reads 2 2=Some ([0;0],[0;1]).
Proof. repeat split. Qed.

(* Our stronger test uses two 2-regular relations on four-by-four
   domains. The same row and column counts hide different overlaps. *)
Definition four := [0;1;2;3].
Definition blocks (x y:nat) := Nat.eqb (x/2) (y/2).
Definition cycle4 (x y:nat) := Nat.eqb x y || Nat.eqb ((x+1) mod 4) y.
Definition degrees (R:nat->nat->bool) :=
 (map (fun x=> card four (R x)) four,
  map (fun y=> card four (fun x=>R x y)) four).
Example equal_degrees :
 degrees blocks = ([2;2;2;2],[2;2;2;2]) /\ degrees blocks=degrees cycle4 /\
 search four four full full blocks 2 2=Some ([0;1],[0;1]) /\
 search four four full full cycle4 2 2=None.
Proof. repeat split. Qed.

(* Szymanik 2010 sec.3.6 p.232 (19)-(20), p.233 discussion following
   Def.22. Numeric bounds replace the two parameter-set cardinalities. *)
Definition more_branch {U V:Type} (E:list U) (F:list V) (A:U->bool) (B:V->bool)
 (R:U->V->bool) (k l:nat) :=
 exists (X:U->bool) (Y:V->bool),
 sub E X A /\ sub F Y B /\
 k < card E X /\ l < card F Y /\
 forall x y, In x E -> In y F -> X x=true -> Y y=true -> R x y=true.
Check disjoint_run.
Print Assumptions disjoint_run.
Check shared_run.
Print Assumptions shared_run.
Check boundary_runs.
Print Assumptions boundary_runs.
Check equal_degrees.
Print Assumptions equal_degrees.
