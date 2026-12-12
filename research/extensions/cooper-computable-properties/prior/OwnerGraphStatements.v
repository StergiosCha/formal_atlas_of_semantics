(* Cooper 2023 Appendix A4, pp. 401-403, and the proposed dog-owner
   reading. An actual dependent graph must have precisely the typed inputs
   as its domain. Raw lookup is executable on any correctly shaped key. *)
From Checkpoint Require Import OwnerStatements.

Definition selection rows r : option (nat*nat) :=
  match read_dog r with Some d => first_hit Nat.eqb d rows | None => None end.
Definition selected_record rows r : option (T.rec atom) :=
  option_map (fun oe => owner_record (fst oe) (snd oe)) (selection rows r).
Definition owner_graph w rows r out :=
  dog_input w r /\ selected_record rows r = Some out.
Definition dog_owner_pi w (G : T.rec atom -> T.rec atom -> Prop) :=
  (forall r, dog_input w r <-> exists out, G r out) /\
  (forall r out, G r out -> exists d, read_dog r = Some d /\
     M.record_typing (model w) out (owner_type d)) /\
  (forall r a b, G r a -> G r b -> a = b).
Definition exact_dependent_graph_statement : Prop := forall w rows,
  dog_owner_pi w (owner_graph w rows) <-> sound_cover w rows.
Definition graph_execution_statement : Prop := forall rows r,
  run_owner rows r = option_map (fun s => encode (T.VRec s)) (selected_record rows r).
Example excluded_bad_input :
  run_owner table (dog_record 0 99) = Some (encode (T.VRec (owner_record 2 20))) /\
  ~ exists out, owner_graph village table (dog_record 0 99) out.
Proof.
  split; [reflexivity|]. intros [out [[_ H] _]]. cbn in H. intuition discriminate.
Qed.
