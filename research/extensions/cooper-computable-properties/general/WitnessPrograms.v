(* Concrete machine code and semantic tests for the general representation. *)
From Coq Require Import List Arith Bool.
From General Require Import JointCodec TreeMachine RepresentationStatements.
Import ListNotations.

Definition constant_type (t:J.ty) : program := [Return (encode_ty t)].
(* An admissible argument begins with ordinary label zero carrying an ind.
   Read its number, and construct the real joint syntax for [e : dog(i)]. *)
Definition dog_program : program := [
 Split 0 8 1 14 1; Split 1 8 2 14 2; Split 2 3 8 14 3; Split 3 8 4 14 4;
 SetTree 5 (leaf 1) 5; Pair 4 5 4 6;
 SetTree 6 (leaf 0) 7; Pair 4 4 6 8; Pair 4 5 4 9; Pair 4 6 4 10;
 SetTree 7 (leaf 13) 11; Pair 4 7 4 12; Stop 4;
 Return (encode_ty J.Rec); Return (encode_ty J.Rec)].
(* Search the ordered fields for absolute label 3 by subtracting each gap.
   At a hit return Arg if it contains individual 1; otherwise return Rec.
   x and cont occupy absolute labels 0 and 2 in the separating example. *)
Definition third_program : program := [
 Split 0 9 1 13 1; SetTree 2 (leaf 3) 2; Split 1 3 4 13 3;
 Split 4 5 1 13 4; Dec 3 6 5; Dec 2 13 4;
 Dec 2 7 2; Split 5 6 7 13 8; Dec 6 9 13;
 Split 7 8 9 10 13; Dec 7 13 11; Dec 7 12 13;
 Return (encode_ty J.Arg); Return (encode_ty J.Rec)].
Definition triple i c v := J.record (J.slot 0 (J.ind i)
   (J.slot 1 c (J.slot 0 (J.ind v) J.no_fields))).

Definition examples_claim := forall k,
 sound_program k (constant_type J.Arg) /\ sound_program k dog_program /\
 sound_program k third_program /\
 (forall r i, J.projection (S k) r 0=Some (J.ind i) ->
    halts dog_program (encode_obj r) (encode_ty (J.Res i))) /\
 (forall i, let c:=program_value k third_program in
    J.projection (S k) (triple i c 1) 0=J.projection (S k) (triple i c 2) 0 /\
    J.projection (S k) (triple i c 1) 2=J.projection (S k) (triple i c 2) 2 /\
    typed_result k third_program (triple i c 1) J.Arg /\
    typed_result k third_program (triple i c 2) J.Rec).
Example dog_instance : execute 13 dog_program (encode_obj (P.argument 4))=Some (encode_ty (J.Res 4)).
Proof. reflexivity. Qed.
Example third_instances :
 execute 45 third_program (encode_obj (triple 2 (J.ind 9) 1))=Some (encode_ty J.Arg) /\
 execute 45 third_program (encode_obj (triple 2 (J.ind 9) 2))=Some (encode_ty J.Rec).
Proof. split; reflexivity. Qed.
