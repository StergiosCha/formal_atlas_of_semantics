(* Independent representation theorem: its input premise only mentions an
   ordinary natural-counter program and the wire numbering of finite data. *)
From Coq Require Import List.
From General Require Import JointCodec RepresentationStatements FixedCalculus
  TreeSimulation Wire NaturalAdequacy EnlargedArrow.
Import ListNotations.
Definition computes_property k (p:counter_program) (g:J.obj->J.ty) :=
 forall r,input_at k r ->
   counter_halts p (wire_number (encode_obj r)) 0 (wire_number (encode_ty (g r))).
Definition counter_representation_statement := forall k p g,
 computes_property k p g ->
 (forall r,input_at k r -> available k (g r)) ->
 let q:=compile_tree_function p in let f:=program_value k q in
 (domain_total k q /\ output_safe k q) /\
 (forall w, admitted k w f) /\
 (forall r,input_at k r -> forall y,
    TM.halts q (encode_obj r) y <-> y=encode_ty (g r)) /\
 (forall w i, let r:=bearing k i q in
   J.W (S k) w J.Arg r /\ J.projection (S k) r 2=Some f /\
   application k f r (J.code (g r)) /\ J.W (S k) w (J.rec_univ k) (J.code (g r)) /\
   evaluates k nil (self_term q i) (J.code (g r))).
Definition counter_graph_statement := C.X.classical_cases -> forall k p g,
 computes_property k p g -> (forall r,input_at k r -> available k (g r)) ->
 let f:=program_value k (compile_tree_function p) in forall r y,
 application k f r y <-> input_at k r /\ y=J.code (g r).

Example counter_constant r :
 counter_halts [OutNat (wire_number (encode_ty J.Arg))]
  (wire_number (encode_obj r)) 0 (wire_number (encode_ty J.Arg)).
Proof. exists 1; reflexivity. Qed.
