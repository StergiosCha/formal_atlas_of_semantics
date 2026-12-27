(* Hough & Purver 2017, printed pp.194-195 Definitions 1-2 and
   sections 3.1.2-3; pp.199-201 Fig.2. Our constructive finite fragment:
   independent Boolean singleton fields, incremental witnesses, meet
   merge and minimal non-disjunctive common requirements. No probability. *)
From Coq Require Import List Bool Arith.
Require Import ttr.TTR ttr.TTR_Model.
Import ListNotations.
Module RecordLattices.
Definition schema := list (nat*bool).
Definition record := TTR.rec bool.
Definition field_types (F:schema) : TTR.rty bool unit :=
 map (fun lb => (fst lb, TTR.TBase (snd lb))) F.
Definition object_model : TTR_Model.model bool bool unit :=
 {| basic_extension := fun d b => d=b;
    ptype_extension := fun _ _ _ => False |}.
Definition typed (r:record) F := TTR_Model.record_typing object_model r (field_types F).
Definition requirements (r:record) (F:schema) := forall l b,
 In (l,b) F -> TTR.rlookup r l=Some(TTR.VBase b).
Definition realize (F:schema) : record :=
 map (fun lb => (fst lb,TTR.VBase(snd lb))) F.
Definition fresh (A B:schema) := forall l b c, In(l,b) A -> ~In(l,c) B.
Definition precise (A B:schema) := incl B A.
Definition pair_eq_dec : forall x y:nat*bool, {x=y}+{x<>y}.
Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Definition common (A B:schema) := filter (fun p => if in_dec pair_eq_dec p B then true else false) A.
Definition merged (A B:schema) := TTR.merge_ty bool unit Bool.eqb (fun _ _=>true)
 (TTR.TRec(field_types A)) (TTR.TRec(field_types B)).
Definition typing_statement : Prop := forall r F, typed r F <-> requirements r F.
Definition realization_statement : Prop := forall F,
 NoDup(map fst F) -> typed (realize F) F /\ TTR.wf_rec bool (realize F).
Definition incremental_statement : Prop := forall A B r,
 NoDup(map fst A) -> fresh A B -> typed r B ->
 typed (realize A ++ r) (A++B).
Definition functional_incremental_statement : Prop := forall A B r,
 NoDup(map fst A) -> fresh A B -> TTR.wf_rec bool r ->
 (forall l b, In(l,b) A -> ~In l (map fst r)) -> typed r B ->
 typed (realize A++r) (A++B) /\ TTR.wf_rec bool (realize A++r).
Definition subtype_statement : Prop := forall A B,
 NoDup(map fst A) ->
 ((forall r, typed r A -> typed r B) <-> precise A B).
Definition minimal_statement : Prop := forall A B H,
 NoDup(map fst A) -> NoDup(map fst B) ->
 (((forall r, typed r A -> typed r H) /\ (forall r, typed r B -> typed r H)) <->
  forall r, typed r (common A B) -> typed r H).
Definition merge_statement : Prop := forall A B r,
 NoDup(map fst B) ->
 (TTR_Model.typing object_model [] (TTR.VRec r) (merged A B) <->
 typed r A /\ typed r B).
Definition lattice_statement : Prop := forall A B H,
 precise A (common A B) /\ precise B (common A B) /\
 ((precise A H /\ precise B H) <-> precise (common A B) H) /\
 precise (A++B) A /\ precise (A++B) B /\
 ((precise H A /\ precise H B) <-> precise H (A++B)).
Definition candidate_statement : Prop := forall r A B,
 (typed r (A++B) <-> typed r A /\ typed r B) /\
 ((typed r A \/ typed r B) -> typed r (common A B)).
Definition conflict_statement : Prop := forall A B l,
 In(l,true) A -> In(l,false) B -> forall r, ~typed r (A++B).
Definition redsquare : schema := [(0,true);(1,true)].
Definition bluecircle : schema := [(0,false);(1,false)].
Definition redcircle : record := realize [(0,true);(1,false)].
Definition separation_statement : Prop :=
 common redsquare bluecircle=[] /\
 typed redcircle (common redsquare bluecircle) /\
 ~typed redcircle redsquare /\ ~typed redcircle bluecircle.
Example two_steps_witness : typed (realize [(0,true)] ++ realize [(1,false)]) [(0,true);(1,false)].
Proof. cbn; auto. Qed.
Example inconsistent_fields : ~typed (realize [(0,true)]) [(0,true);(0,false)].
Proof. cbn; intuition discriminate. Qed.
End RecordLattices.
