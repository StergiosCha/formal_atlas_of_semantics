(* Dowty 1991, Language 67, section 7 (27)-(28), pp. 572-574,
   section 8.1 (31)-(35), pp. 576-577. Lexical profiles index the
   two argument positions before either position has a grammatical role.
   Values record entailments. False means "not counted as entailed".
   Inventory switches, count tolerance and diagnostic profiles are ours. *)
From Coq Require Import List Bool Arith.
Require dowty_roles.
Import ListNotations.

Inductive agent_feature := Volition | Sentience | Cause | Moves | Independent.
Inductive patient_feature := Change | Incremental | Affected | Stationary | Dependent.
Record profile := {
  entails_agent : agent_feature -> bool;
  entails_patient : patient_feature -> bool
}.
Definition agent_inventory include_existence :=
  [Volition; Sentience; Cause; Moves] ++ if include_existence : bool then [Independent] else [].
Definition patient_inventory include_existence :=
  [Change; Incremental; Affected; Stationary] ++ if include_existence : bool then [Dependent] else [].
Definition counts full p :=
  (length (filter (entails_agent p) (agent_inventory full)),
   length (filter (entails_patient p) (patient_inventory full))).

(* A lexicalization is eligible when neither competing argument has a
   decisive advantage over its assigned rival. Swapping the inputs tests
   the other basic lexicalization. Tolerance zero gives exact ties.
   A positive tolerance is a sensitivity test for (32). *)
Definition licensed full margin subject object :=
  let '(sa, sp) := counts full subject in
  let '(oa, op) := counts full object in
  (oa <=? sa + margin) && (sp <=? op + margin).

Definition availability full margin arg1 arg2 :=
  (licensed full margin arg1 arg2, licensed full margin arg2 arg1).

(* Dowty explicitly assigns all of (27) and (28) to the relevant
   arguments of build on p.572. See our accompanying input table
   for the status of the two opposite inventories. *)
Definition builder := {| entails_agent := fun _ => true;
                         entails_patient := fun _ => false |}.
Definition house := {| entails_agent := fun _ => false;
                       entails_patient := fun _ => true |}.

(* Constructed profiles, independent of the lexical judgments for build. *)
Definition initiator := {| entails_agent := fun f =>
    match f with Sentience | Cause => true | _ => false end;
  entails_patient := fun p => match p with Change => true | _ => false end |}.
Definition undergoer := {| entails_agent := fun f =>
    match f with Sentience => true | _ => false end;
  entails_patient := fun p => match p with Change | Affected => true | _ => false end |}.

Definition presence4 p := existsb (entails_agent p) (agent_inventory false).

Definition presence_bridge_statement : Prop := forall p,
  presence4 p = true <-> 0 < fst (counts false p).
Definition tie_statement : Prop := forall full a b,
  counts full a = counts full b -> availability full 0 a b = (true,true).
Definition reversal_statement : Prop := forall full a b,
  fst (counts full a) > fst (counts full b) ->
  snd (counts full b) > snd (counts full a) ->
  availability full 0 a b = (true,false).

Example build_selection :
  counts true builder = (5,0) /\ counts true house = (0,5) /\
  availability true 0 builder house = (true,false) /\
  availability false 0 builder house = (true,false).
Proof. repeat split; reflexivity. Qed.

Example binary_score_loses_preference :
  presence4 initiator = true /\ presence4 undergoer = true /\
  counts false initiator = (2,1) /\ counts false undergoer = (1,2) /\
  availability false 0 initiator undergoer = (true,false) /\
  availability false 0 undergoer initiator = (false,true).
Proof. repeat split; reflexivity. Qed.

Example equal_and_approximate :
  availability false 0 initiator initiator = (true,true) /\
  availability false 1 initiator undergoer = (true,true).
Proof. split; reflexivity. Qed.

(* Changing only patient information can settle an agent tie. *)
Definition affected_initiator := {| entails_agent := entails_agent initiator;
                                    entails_patient := entails_patient undergoer |}.
Example patient_breaks_agent_tie :
  availability false 0 initiator affected_initiator = (true,false).
Proof. reflexivity. Qed.

(* Footnote 16, p.572. A two-token illustration of the difference
   between an observation and an entailment. Both tokens count as slaps.
   Only the human object is stipulated to perceive the event. *)
Inductive slap_token := slap_awake_human | slap_table.
Definition object_perceives s :=
  match s with slap_awake_human => true | slap_table => false end.
Example slap_token_not_lexical :
  object_perceives slap_awake_human = true /\
  ~ (forall s, object_perceives s = true).
Proof. split; [reflexivity|intro h; discriminate (h slap_table)]. Qed.

(* Compare the released declaration at its actual type. Its hypotheses
   refer to an event and its entities. Our lexical table is a separate input. *)
Example released_score_on_two_positive_arguments : forall x y e,
  dowty_roles.ProtoAgent_feats x e -> dowty_roles.ProtoAgent_feats y e ->
  dowty_roles.score dowty_roles.ProtoAgent_feats x e =
  dowty_roles.score dowty_roles.ProtoAgent_feats y e.
Proof.
  intros x y e hx hy. transitivity 1.
  - exact (dowty_roles.score_true _ _ _ hx).
  - symmetry. exact (dowty_roles.score_true _ _ _ hy).
Qed.

Check presence_bridge_statement. Check tie_statement. Check reversal_statement.
Print Assumptions build_selection.
Print Assumptions binary_score_loses_preference.
Print Assumptions equal_and_approximate.
Print Assumptions patient_breaks_agent_tie.
Print Assumptions slap_token_not_lexical.
Check released_score_on_two_positive_arguments.
Print Assumptions released_score_on_two_positive_arguments.

