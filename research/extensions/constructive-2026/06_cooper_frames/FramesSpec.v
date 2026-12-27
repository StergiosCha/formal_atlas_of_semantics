(* Cooper 2017, Adapting Type Theory with Records for Natural Language
   Semantics, printed p.88 (35)-(36): run(r.x) versus rise(r).
   Our exact erasure criterion; our finite two-observation rise model.
   Direct TTR_Model reuse. Record arguments are represented by meta-level
   dependent type codes because TTR.resolve_arg supports atomic arguments. *)
From Coq Require Import List Arith Lia.
Require Import ttr.TTR ttr.TTR_Model.
Import ListNotations.
Module Frames.
Definition record := TTR.rec nat.
Definition current (r:record) := TTR.rlookup r 0.
Definition frame (r:record) : Prop := TTR.wf_rec nat r /\
 exists n, current r = Some (TTR.VBase n).
Definition canonical n : record := [(0,TTR.VBase n)].
Definition model_for (R:record->Prop) : TTR_Model.model nat unit record :=
 {| basic_extension := fun _ _ => True;
    ptype_extension := fun r ds v => ds=[] /\ R r /\ v=TTR.VBase 0 |}.
Definition argument_type : TTR.ty unit record := TTR.TRec [(0,TTR.TBase tt)].
Definition argument_statement : Prop := forall R r,
 frame r <-> TTR.wf_rec nat r /\ TTR_Model.typing (model_for R) [] (TTR.VRec r) argument_type.
Definition content (r:record) : TTR.ty unit record :=
 TTR.TRec [(2,TTR.TPty r [])].
Definition evidence : TTR.val nat := TTR.VRec [(2,TTR.VBase 0)].
Definition says (R:record->Prop) r := TTR_Model.inhabited_at (model_for R) (content r).
Definition erased (P:nat->Prop) (r:record) :=
 exists n, current r=Some (TTR.VBase n) /\ P n.
Definition factors (R:record->Prop) := exists P:nat->Prop,
 forall r, frame r -> (says R r <-> erased P r).
Definition invariant (R:record->Prop) := forall r s n,
 frame r -> frame s -> current r=Some (TTR.VBase n) ->
 current s=Some (TTR.VBase n) -> (R r <-> R s).
Definition witness_statement : Prop := forall R r,
 (says R r <-> R r) /\
 (R r -> TTR_Model.typing (model_for R) [] evidence (content r)).
Definition erasure_exact_statement : Prop := forall R, factors R <-> invariant R.
Definition run_statement : Prop := forall P:nat->Prop, factors (erased P).
Definition rise (r:record) : Prop := exists n old,
 current r=Some (TTR.VBase n) /\
 TTR.rlookup r 1=Some (TTR.VBase old) /\ old<n.
Definition warm : record := [(0,TTR.VBase 20);(1,TTR.VBase 10)].
Definition cool : record := [(0,TTR.VBase 20);(1,TTR.VBase 30)].
Definition separation_statement : Prop :=
 frame warm /\ frame cool /\ current warm=current cool /\
 says rise warm /\ ~says rise cool /\ ~factors rise.
Definition history_statement : Prop := forall r s,
 current r=current s -> TTR.rlookup r 1=TTR.rlookup s 1 ->
 (says rise r <-> says rise s).
Definition compose_statement : Prop := forall R S,
 factors R -> factors S -> factors (fun r => R r /\ S r).
Example current_agrees : current warm=current cool.
Proof. reflexivity. Qed.
Example rise_instance : rise warm.
Proof. exists 20,10; repeat split; try reflexivity; lia. Qed.
Example no_rise_instance : ~rise cool.
Proof. intros [n [p [H [K L]]]]; inversion H; inversion K; subst; lia. Qed.
End Frames.
