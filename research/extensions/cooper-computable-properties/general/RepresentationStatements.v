(* Source p.104 and A4, A10-A11. The additional arrow is an applicative
   extension at fixed order, on the same objects, records, and types as W.
   Its witnesses are actual tagged program data. Its outputs are arbitrary
   formed record codes of the OLD joint grammar, including dependent ones. *)
From Coq Require Import List Arith Bool.
From Programmable Require CooperExistence CooperProperty.
From General Require Import JointCodec TreeMachine TreeNumbering.
Import ListNotations.
Module P := CooperProperty.
Module TM := TreeMachine.
Definition input_at k (r:J.obj) := exists i, J.projection (S k) r 0 = Some (J.ind i).
Definition available k t := J.formed t k=true /\ J.rectype t.
Definition program_value k p := J.record (J.slot 0 (J.ind k)
                                  (J.slot 0 (J.ind (source_number p)) J.no_fields)).
Definition read_value k v :=
 match v with
 | J.record (J.slot 0 (J.ind j) (J.slot 0 (J.ind n) J.no_fields)) =>
   if Nat.eqb j k then read_source n else None
 | _ => None end.
Definition bearing k i p := J.record (J.slot 0 (J.ind i)
                                   (J.slot 1 (program_value k p) J.no_fields)).
Definition typed_result k p r t := input_at k r /\ available k t /\
  TM.halts p (encode_obj r) (encode_ty t).
(* The source spec asks for ordinary totality and well-typed output. These
   premises speak about raw machine execution, independently of the arrow. *)
Definition domain_total k p := forall r, input_at k r ->
  exists out, TM.halts p (encode_obj r) out.
Definition output_safe k p := forall r out, input_at k r ->
  TM.halts p (encode_obj r) out -> exists t, available k t /\ out=encode_ty t.
Definition sound_program k p := forall r, input_at k r ->
  exists t, available k t /\ TM.halts p (encode_obj r) (encode_ty t).
Definition property k f := exists p, f=program_value k p /\ sound_program k p.
Definition application k f r y := exists p t,
  read_value k f=Some p /\ y=J.code t /\ typed_result k p r t.

Definition input_alignment_statement : Prop := forall k w r,
 input_at k r <-> J.W (S k) w J.Arg r.
Definition output_alignment_statement : Prop := forall k w t,
 available k t <-> J.W (S k) w (J.rec_univ k) (J.code t).
Definition readback_statement : Prop := forall k p, read_value k (program_value k p)=Some p.
Definition fixed_order_representation_statement : Prop := forall k p,
 (domain_total k p /\ output_safe k p) <->
 (property k (program_value k p) /\ forall r t,
  application k (program_value k p) r (J.code t) <-> typed_result k p r t).
Definition self_input_statement : Prop := forall k w i p,
 sound_program k p -> let f:=program_value k p in let r:=bearing k i p in
 J.W (S k) w J.Arg r /\ J.projection (S k) r 2=Some f /\ property k f /\
 exists t, application k f r (J.code t) /\ J.W (S k) w (J.rec_univ k) (J.code t).
Definition graph_domain_statement : Prop := forall k f,
 property k f -> forall r, input_at k r <-> exists y, application k f r y.
Definition graph_unique_statement : Prop := C.X.classical_cases -> forall k f r y z,
 application k f r y -> application k f r z -> y=z.

Definition extensional_graph k (G:J.obj->J.obj->Prop) := exists p,
 domain_total k p /\ output_safe k p /\
 forall r y, G r y <-> exists t, y=J.code t /\ typed_result k p r t.
Definition exact_represented_graphs_statement : Prop := forall k G,
 extensional_graph k G <->
 exists f, property k f /\ forall r y, G r y <-> application k f r y.

Example constant_arg_u : available 0 J.Arg.
Proof. split; [reflexivity|exact I]. Qed.
Example constant_arg_run : TM.execute 1 [TM.Return (encode_ty J.Arg)]
   (encode_obj (P.argument 0))=Some (encode_ty J.Arg).
Proof. reflexivity. Qed.
