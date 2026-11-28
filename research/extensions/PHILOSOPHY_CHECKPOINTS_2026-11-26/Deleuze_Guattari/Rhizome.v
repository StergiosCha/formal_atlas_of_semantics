(* Statement checkpoint. Deleuze and Guattari, A Thousand Plateaus,
   "Introduction: Rhizome", principle 4, Massumi translation pp. 9-10.
   This labelled transmission experiment and update rule are ours. *)
From Coq Require Import List Bool.
Import ListNotations.
Inductive Node := source | relay | carrier | destination.
Inductive Kind := direct | established_in | established_out | visit | carriage.
Record Network := network {
  direct_on : bool; entry_on : bool; delivery_on : bool;
  visit_on : bool; carriage_on : bool
}.
Definition initial := network true true true true false.
Definition cut g := network false (entry_on g) (delivery_on g) (visit_on g) (carriage_on g).
Definition interrupt_delivery g :=
  network (direct_on g) (entry_on g) false (visit_on g) (carriage_on g).
Definition regrow enabled g := network (direct_on g) (entry_on g) (delivery_on g)
  (visit_on g) (carriage_on g || (enabled && visit_on g)).
Inductive edge (g : Network) : Node -> Kind -> Node -> Prop :=
| shortcut : direct_on g = true -> edge g source direct destination
| enter : entry_on g = true -> edge g source established_in relay
| deliver : delivery_on g = true -> edge g relay established_out destination
| encounter : visit_on g = true -> edge g source visit carrier
| carry : carriage_on g = true -> edge g carrier carriage destination.

(* Paths are finite and unbounded in length. The endpoint observation erases
   the ordered labels. snoc retains chronological order by appending k. *)
Inductive path (g : Network) (a : Node) : list Kind -> Node -> Prop :=
| stop : path g a [] a
| snoc ks b k c : path g a ks b -> edge g b k c -> path g a (ks ++ [k]) c.
Definition transmits g := exists ks, path g source ks destination.
Definition old_route := [established_in; established_out].
Definition new_route := [visit; carriage].
Definition after_cut := cut initial.
Definition two_breaks := interrupt_delivery after_cut.
Definition old_trace := forall g, entry_on g = true -> delivery_on g = true ->
  path g source old_route destination.
Definition can_create_statement := forall g,
  visit_on g = true -> carriage_on g = false ->
  ~ edge g carrier carriage destination /\
  edge (regrow true g) carrier carriage destination /\
  path (regrow true g) source new_route destination.
Definition all_paths_without_carriage_statement := forall g,
  carriage_on g = false -> forall a ks b, path g a ks b -> ~ In carriage ks.
Definition endpoint_observation_loses_history_statement :=
  transmits after_cut /\ transmits (regrow true after_cut) /\
  ~ path after_cut source new_route destination /\
    path (regrow true after_cut) source new_route destination.

Example unbroken_direct : path initial source [direct] destination.
Proof. apply (snoc _ _ [] source direct); [constructor | constructor; reflexivity]. Qed.
Example old_route_survives : path after_cut source old_route destination.
Proof.
  apply (snoc _ _ [established_in] relay established_out); [|constructor; reflexivity].
  apply (snoc _ _ [] source established_in); [constructor | constructor; reflexivity].
Qed.
Example new_route_enabled : path (regrow true after_cut) source new_route destination.
Proof.
  apply (snoc _ _ [visit] carrier carriage); [|constructor; reflexivity].
  apply (snoc _ _ [] source visit); [constructor | constructor; reflexivity].
Qed.
Example dormant_edge_missing : ~ edge after_cut carrier carriage destination.
Proof. intro H; inversion H; discriminate. Qed.
Example inactive_rule : regrow false after_cut = after_cut.
Proof. reflexivity. Qed.
Example no_visit_no_new_edge : ~ edge (regrow true (network false false false false false))
  carrier carriage destination.
Proof. intro H; inversion H; discriminate. Qed.
Example twice_cut_no_transmission : ~ transmits two_breaks.
Proof.
  intros [ks H]. inversion H; subst. match goal with
  | E : edge _ _ _ destination |- _ => inversion E; discriminate end.
Qed.
Example twice_cut_resumes : path (regrow true two_breaks) source new_route destination.
Proof.
  apply (snoc _ _ [visit] carrier carriage); [|constructor; reflexivity].
  apply (snoc _ _ [] source visit); [constructor | constructor; reflexivity].
Qed.

(* The same final graph can arise by keeping an edge or acquiring it.
   This temporal distinction matters even when every label is visible. *)
Definition acquired g h := ~ edge g carrier carriage destination /\ edge h carrier carriage destination.
Definition snapshot_history_statement := ~ exists classify : Network -> bool,
  forall g enabled,
    (classify (regrow enabled g) = true <-> acquired g (regrow enabled g)).

(* Both histories can start from the very same cut network and take exactly
   two time steps. Delay or advance the enabling event by one step. *)
Definition shared_start_history_statement :=
  let base := after_cut in
  let late := regrow false base in
  let early := regrow true base in
  regrow true late = regrow false early /\
  acquired late (regrow true late) /\ ~ acquired early (regrow false early).
