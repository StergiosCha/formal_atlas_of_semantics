(* The ordinary arrow extends the existing property witnesses on the same
   objects. Internal dependent-family names in the joint syntax keep their
   old interpretation. Distinguish raw evaluation from the exact typed graph. *)
From Coq Require Import List Bool.
From Programmable Require CooperExistence CooperProperty CooperCalculus.
From General Require Import JointCodec TreeMachine RepresentationStatements RepresentationProofs CodecProofs.
Import ListNotations.
Definition admitted k w f := J.W (S k) w (J.PropTy k) f \/ property k f.
Definition presented k f := match f with J.named _ => True
 | _ => exists p, f=program_value k p end.
Definition raw_call k f r y := match f with
 | J.named _ => J.apply_obj f r=Some y
 | _ => exists p t, read_value k f=Some p /\ y=J.code t /\
          TM.halts p (encode_obj r) (encode_ty t)
 end.
Definition arrow_graph k f r y := match f with
 | J.named _ => J.apply_obj f r=Some y
 | _ => input_at k r /\ raw_call k f r y end.
Definition exact_arrow k w f :=
 presented k f /\ (forall r,input_at k r <-> exists y, arrow_graph k f r y) /\
 (forall r y, arrow_graph k f r y -> J.W (S k) w (J.rec_univ k) y) /\
 (forall r y z, arrow_graph k f r y -> arrow_graph k f r z -> y=z).
Definition arrow_characterization_statement := C.X.classical_cases -> forall k w f,
 admitted k w f <-> exact_arrow k w f.
Definition legacy_inclusion_statement := forall k w f,
 J.W (S k) w (J.PropTy k) f -> admitted k w f.
Definition legacy_boundary_statement := forall k w p,
 ~ J.W (S k) w (J.PropTy k) (program_value k p).
Definition sound_application_statement := forall k w f r,
 admitted k w f -> J.W (S k) w J.Arg r ->
 (exists y, raw_call k f r y /\ J.W (S k) w (J.rec_univ k) y).
Definition no_wrong_results_statement := C.X.classical_cases -> forall k w f r y,
 admitted k w f -> J.W (S k) w J.Arg r -> raw_call k f r y ->
 J.W (S k) w (J.rec_univ k) y.
Example typed_graph_is_restriction :
 raw_call 0 (program_value 0 [TM.Return (encode_ty J.Arg)]) J.junk (J.code J.Arg) /\
 ~ arrow_graph 0 (program_value 0 [TM.Return (encode_ty J.Arg)]) J.junk (J.code J.Arg).
Proof.
 split; [|intros [[i H] _]; discriminate]. cbn [raw_call program_value].
 exists [TM.Return (encode_ty J.Arg)],J.Arg. split; [apply readback|].
 split; [reflexivity|exists 1; reflexivity].
Qed.
