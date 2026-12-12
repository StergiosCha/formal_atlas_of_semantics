(* Alternative with the same joint clauses and dog property. Extra witnesses
   can observe x and the numerical content field; their possible answers
   are the actual record types Rec and ERec. Total computability throughout
   is relative to the register machine of the 11 December checkpoint. *)
From Coq Require Import List Bool Arith.
From Programmable Require Import Classifiers CooperJoint CooperExistence CooperProperty.
Module K := Classifiers.K.

Definition carries n i c := record (slot 0 (ind i) (slot 1 (named (record_test n c)) no_fields)).
Definition classifier_typed_statement : Prop := forall k w c,
 W (S k) w (PropTy k) (named (record_test (S k) c)).
Definition coverage_statement : Prop := C.X.classical_cases -> forall p, K.total p ->
 exists c, forall k w,
 W (S k) w (PropTy k) (named (record_test (S k) c)) /\
 forall r i b, projection (S k) r 0 = Some (ind i) ->
   (apply_name (record_test (S k) c) r = Some (choice_result b) <->
    K.halts p (observe (S k) r i) b).
Definition classifier_storage_statement : Prop := forall k w c i,
 let n := S k in let r := carries n i c in
 W n w Arg r /\ W n w (Store k) r /\
 exists f b, projection n r 2 = Some f /\ W n w (PropTy k) f /\
   apply_obj f r = Some (choice_result b) /\ W n w (rec_univ k) (choice_result b) /\
   K.halts (C.program_of c) {|K.individual:=i; K.content:=Some (C.number_of c)|} b.
Definition separating_program_statement : Prop := C.X.classical_cases -> exists c,
 forall k w, W (S k) w (PropTy k) (named (record_test (S k) c)) /\
   apply_name (record_test (S k) c) (argument 0) = Some (code empty_rec) /\
   apply_name (record_test (S k) c) (carries (S k) 0 c) = Some (code Rec).
(* Classifier extensionality is meaningful since every observable input is
   represented by a typed sample record, including arbitrary raw program data. *)
Definition exact_space_statement : Prop := forall k w f,
 W (S k) w (PropTy k) f <->
   f = named (record_dog (S k)) \/ exists c, f = named (record_test (S k) c).
(* A further computable property returns a structurally different, inhabited
   record type on every typed input, independently of x and cont. *)
Definition const_ind_record n r :=
 match projection n r 0 with Some (ind _) => Some (code Arg) | _ => None end.
Definition strict_limit_statement : Prop := forall k w,
 (forall r, W (S k) w Arg r <-> const_ind_record (S k) r <> None) /\
 (forall r y, const_ind_record (S k) r = Some y -> W (S k) w (rec_univ k) y) /\
 ~ exists f, W (S k) w (PropTy k) f /\
     forall r, W (S k) w Arg r -> apply_obj f r = const_ind_record (S k) r.

Example explicit_observation : observe 1 (record (slot 0 (ind 8) (slot 1 (ind 13) no_fields))) 8 =
  {|K.individual := 8; K.content := Some 13|}.
Proof. reflexivity. Qed.
Example distinct_type_codes : choice_result true <> choice_result false /\
 code (Res 0) <> code Arg /\ choice_result true <> code Arg /\ choice_result false <> code Arg.
Proof. repeat split; discriminate. Qed.
