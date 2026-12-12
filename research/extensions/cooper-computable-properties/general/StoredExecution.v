(* Executable entry point for stored programs on objects of the joint model.
   A4, p. 401 requires an exact function domain. Record projection at the
   current order determines domain membership before any machine steps.
   The returned finite tree is the representation of a type code. *)
From Coq Require Import List.
From General Require Import JointCodec TreeMachine RepresentationStatements
  WitnessPrograms TreeSimulation NaturalAdequacy CounterStatements.
Import ListNotations.

Definition run_stored k f r fuel : option tree :=
  match J.projection (S k) r 0 with
  | Some (J.ind _) =>
    match read_value k f with
    | Some p => TM.execute fuel p (encode_obj r)
    | None => None
    end
  | _ => None
  end.

Definition returns k f r out := exists fuel, run_stored k f r fuel = Some out.

Definition stored_run_statement := forall k p r out,
  returns k (program_value k p) r out <->
  input_at k r /\ TM.halts p (encode_obj r) out.

Definition executable_domain_statement := forall k w p,
  sound_program k p -> forall r,
  J.W (S k) w J.Arg r <-> exists out, returns k (program_value k p) r out.

Definition application_execution_statement := forall k p r t,
  application k (program_value k p) r (J.code t) <->
  available k t /\ returns k (program_value k p) r (encode_ty t).

Definition executable_counter_graph_statement := forall k p g,
  computes_property k p g -> forall r out,
  returns k (program_value k (compile_tree_function p)) r out <->
  input_at k r /\ out = encode_ty (g r).

Example rejects_junk_before_execution k fuel :
  let p := constant_type J.Arg in
  TM.execute 1 p (encode_obj J.junk) = Some (encode_ty J.Arg) /\
  run_stored k (program_value k p) J.junk fuel = None.
Proof. split; reflexivity. Qed.
