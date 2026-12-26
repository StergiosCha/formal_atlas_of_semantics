(* Yalcin (2007), Mind 116:983-1026, author-hosted final PDF.
   Sec.3 p.994: Might, Boolean connectives; pp.995-996: Suppose;
   sec.4 p.1004: acceptance. Finite Boolean implementation is ours.
   Veltman bridge and InqB representation bridge are ours. *)
From Coq Require Import List Bool.
Require Import V1_Veltman_spec inquisitive.InqB.
Import ListNotations.
Module YalcinFinite.
Inductive form := Atom (n:nat) | Neg (p:form) | Conj (p q:form)
 | Disj (p q:form) | Might (p:form) | Suppose (agent:nat) (p:form).
Fixpoint embed (p:V1_Veltman_spec.formula) : form :=
 match p with
 | V1_Veltman_spec.Atom n => Atom n
 | V1_Veltman_spec.Not q => Neg (embed q)
 | V1_Veltman_spec.And q r => Conj (embed q) (embed r)
 | V1_Veltman_spec.Or q r => Disj (embed q) (embed r) end.
Section Model.
Context {W:Type}.
Variable worlds:list W.
Variable val:W -> nat -> bool.
Variable attitude:nat -> W -> W -> bool.
Fixpoint eval (p:form) (s:W->bool) (w:W) : bool :=
 match p with
 | Atom n => val w n
 | Neg q => negb (eval q s w)
 | Conj q r => eval q s w && eval r s w
 | Disj q r => eval q s w || eval r s w
 | Might q => existsb (fun v => s v && eval q s v) worlds
 | Suppose a q => let t := attitude a w in
                  forallb (fun v => negb (t v) || eval q t v) worlds end.
Definition accepts (s:W->bool) p :=
 forall w, In w worlds -> s w = true -> eval p s w = true.
Definition inhabited (s:W->bool) := exists w, In w worlds /\ s w = true.
(* Explicit reuse of InqB's predicate-state carrier and inclusion. *)
Definition information (s:W->bool) : InqB.state W :=
 fun w => In w worlds /\ s w = true.
Definition truthset s p : InqB.state W := fun w => eval p s w = true.
Definition acceptance_inclusion_statement : Prop := forall s p,
 accepts s p <-> InqB.sub (information s) (truthset s p).
Definition factual_preservation_statement : Prop := forall p s w,
 eval (embed p) s w = V1_Veltman_spec.truth val p w.
Definition contradiction_statement : Prop := forall s p,
 inhabited s -> ~ accepts s (Conj p (Might (Neg p))).
Definition acceptance_might_statement : Prop := forall s p,
 inhabited s -> (accepts s (Might p) <->
 exists w, In w worlds /\ s w = true /\ eval p s w = true).
Definition supposition_shift_statement : Prop := forall a p s w,
 eval (Suppose a p) s w = true <-> accepts (attitude a w) p.
Definition supposition_might_statement : Prop := forall a p s w,
 inhabited (attitude a w) ->
 (eval (Suppose a (Might p)) s w = true <->
 exists v, In v worlds /\ attitude a w v = true /\
 eval p (attitude a w) v = true).
Definition supposition_contradiction_statement : Prop := forall a p s w,
 inhabited (attitude a w) ->
 eval (Suppose a (Conj p (Might (Neg p)))) s w = false.
Definition veltman_bridge_statement : Prop := forall p s,
 inhabited s ->
 (accepts s (Might (embed p)) <->
 V1_Veltman_spec.beq (V1_Veltman_spec.might worlds val p s) s).
Definition supposition_veltman_statement : Prop := forall a p s w,
 inhabited (attitude a w) ->
 (eval (Suppose a (Might (embed p))) s w = true <->
 V1_Veltman_spec.beq
 (V1_Veltman_spec.might worlds val p (attitude a w)) (attitude a w)).
End Model.
Module Weather.
Definition worlds := [true;false].
Definition val (w:bool) (_:nat) := w.
Definition all (_:bool) := true.
Definition rainy (w:bool) := w.
Definition attitudes (_:nat) (_:bool) := rainy.
Definition run := eval worlds val attitudes.
Definition rain := Atom 0.
Definition paradox := Conj rain (Might (Neg rain)).
Example pointwise_paradox : run paradox all true = true.
Proof. reflexivity. Qed.
Example singleton_blocks : run paradox rainy true = false.
Proof. reflexivity. Qed.
Example shift_matters : run (Might (Neg rain)) all true = true /\
 run (Suppose 0 (Might (Neg rain))) all true = false.
Proof. split; reflexivity. Qed.
Example supposition_consistent : run (Suppose 0 rain) all false = true.
Proof. reflexivity. Qed.
Example empty_attitude_boundary :
 eval worlds val (fun _ _ _ => false) (Suppose 0 paradox) all true = true.
Proof. reflexivity. Qed.
Example nonempty_instance : inhabited worlds rainy.
Proof. exists true; split; simpl; auto. Qed.
End Weather.
End YalcinFinite.

Check YalcinFinite.Weather.pointwise_paradox.
Print Assumptions YalcinFinite.Weather.pointwise_paradox.
Check YalcinFinite.Weather.singleton_blocks.
Print Assumptions YalcinFinite.Weather.singleton_blocks.
Check YalcinFinite.Weather.shift_matters.
Print Assumptions YalcinFinite.Weather.shift_matters.
Check YalcinFinite.Weather.supposition_consistent.
Print Assumptions YalcinFinite.Weather.supposition_consistent.
Check YalcinFinite.Weather.empty_attitude_boundary.
Print Assumptions YalcinFinite.Weather.empty_attitude_boundary.
Check YalcinFinite.Weather.nonempty_instance.
Print Assumptions YalcinFinite.Weather.nonempty_instance.
