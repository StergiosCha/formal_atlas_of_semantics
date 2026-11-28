Require Import ACG_Unicorn_spec.
Import ACG_Unicorn.
From Coq Require Import List.
Import ListNotations.

(* The variable is absent from a term asserted to consume it. *)
Fail Definition discard_np : term [] (Lolli NP NP) :=
  abstraction (constant J).

(* The two arguments consume two assumptions. One assumption cannot
   supply both arguments of seek through this term constructor. *)
Fail Definition copy_np : term [NP] S :=
  application (application (constant Sre) (variable NP)) (variable NP).

(* Supplying the bare noun as the NP argument of the verb is ill-typed. *)
Fail Definition noun_as_subject : term [] (Lolli NP S) :=
  application (constant Sre) (constant U).

(* Reducing at an arbitrary model leaves precisely the source readings.
   These are conversion checks in the probe, with no exported theorem. *)
Section SymbolicImages.
  Variable m : model.
  Goal reading m de_re =
    (exists x, is_unicorn m x /\
     try_to m (john m) (fun z => ACG_Unicorn.find m z x)).
  Proof. reflexivity. Abort.
  Goal reading m de_dicto =
    try_to m (john m) (fun y =>
      exists x, is_unicorn m x /\ ACG_Unicorn.find m y x).
  Proof. reflexivity. Abort.
End SymbolicImages.

Check reading_equations_statement.
Print reading_equations_statement.
Check surface_reflection_fails_statement.
Print surface_reflection_fails_statement.
Check same_yield.
Print Assumptions same_yield.
Check false_de_re.
Print Assumptions false_de_re.
Check true_de_dicto.
Print Assumptions true_de_dicto.
Check separating_instance.
Print Assumptions separating_instance.
Check subject_frame_yield.
Print Assumptions subject_frame_yield.
