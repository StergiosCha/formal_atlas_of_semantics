(* Atlas follow-up to the exploration of Krifka (51). Express failure
   by actual nested witnesses, avoiding double-negation elimination. *)
Require Import Mereology Link_spec Krifka_spec KrifkaExamples.
Definition nested (P:Fruit->Prop) := exists e f, projects rival P e /\
 projects rival P f /\ Proper sub f e.
Definition only_failure_statement := forall P,
 (Qua in3 P /\ nested P) <-> forall x,P x <-> noun x.
Example displayed : nested noun.
Proof.
 exists Both,Left. split;[exists ab;split;[now left|constructor]|].
 split;[exists c;split;[now right|constructor]|split;[now right|discriminate]].
Qed.
