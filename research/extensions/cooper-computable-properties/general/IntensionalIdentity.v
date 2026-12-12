From Coq Require Import List Bool Arith.
From General Require Import JointCodec TreeMachine TreeNumbering RepresentationStatements RepresentationProofs
 WitnessPrograms WitnessProgramProofs.
Import ListNotations.
Definition first_constant := constant_type J.Arg.
Definition second_constant : program := [Return (encode_ty J.Arg);Stop 0].
Definition program_identity_statement := forall k,
 property k (program_value k first_constant) /\ property k (program_value k second_constant) /\
 (forall r y, application k (program_value k first_constant) r y <->
              application k (program_value k second_constant) r y) /\
 program_value k first_constant<>program_value k second_constant /\
 read_value k (program_value k first_constant)=Some first_constant /\
 read_value k (program_value k second_constant)=Some second_constant.
Example second_returns : execute 1 second_constant (leaf 0)=Some (encode_ty J.Arg).
Proof. reflexivity. Qed.
Lemma constant_graph p : (forall r, TM.halts p (encode_obj r) (encode_ty J.Arg)) ->
 forall k r y, application k (program_value k p) r y <->
 exists t, y=J.code t /\ input_at k r /\ available k t /\ encode_ty J.Arg=encode_ty t.
Proof.
 intros Always k r y. rewrite stored_application. split.
 - intros [t [E [R [A Run]]]]. exists t;split;[exact E|];split;[exact R|].
   split; [exact A|eapply TM.deterministic; [apply Always|exact Run]].
 - intros [t [E [R [A V]]]]. exists t;split;[exact E|];split;[exact R|].
   split;[exact A|rewrite <-V;apply Always].
Qed.
Theorem program_identity : program_identity_statement.
Proof.
 intro k. assert (A:forall r, TM.halts first_constant (encode_obj r) (encode_ty J.Arg))
 by (intro r;exists 1;reflexivity).
 assert (B:forall r, TM.halts second_constant (encode_obj r) (encode_ty J.Arg))
 by (intro r;exists 1;reflexivity).
 split; [apply stored_property,constant_ok; split;[reflexivity|exact I]|].
 split;[apply stored_property;intros r R;exists J.Arg;split;[split;[reflexivity|exact I]|apply B]|].
 split;[intros r y;rewrite (constant_graph _ A),(constant_graph _ B);reflexivity|].
 split;[intro E;apply program_value_injective in E;discriminate|].
 split;apply readback.
Qed.
