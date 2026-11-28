(* Boldini and Bourdeau, "La theorie constructive des types", printed
   p. 10 (2004), give the sentence and attribute the analysis to Sundholm.
   The strong reading and the encoding below are our choice. We reuse
   the Atlas's Ranta machinery for the conditional and supply the bridge
   from the French relative-clause subject. *)
Require mtt_ranta.Ranta.

Section Relative.
Variables Man Donkey : Type.
Variables owns beats : Man -> Donkey -> Type.

(* "homme qui possede un ane": retain the particular donkey with the
   evidence that this man owns it. *)
Definition owner_with_donkey :=
  Ranta.subset_cn Man (fun x => Ranta.some Donkey (owns x)).
Definition relative_reading :=
  Ranta.every owner_with_donkey
    (fun u => beats (projT1 u) (projT1 (projT2 u))).

Theorem relative_and_conditional :
  relative_reading = Ranta.donkey_sentence Man Donkey owns beats.
Proof. reflexivity. Qed.

Theorem relative_strong_reading :
  Ranta.tequiv relative_reading (forall x y, owns x y -> beats x y).
Proof. exact (Ranta.donkey_curry Man Donkey owns beats). Qed.
End Relative.

(* Our separating example. Forgetting which donkey was supplied makes
   "le bat" impossible to reproduce from the remaining owner alone in
   this model. We use two records for one man and unequal truth values. *)
Module TwoDonkeys.
Definition owns (_ : unit) (_ : bool) := unit.
Definition context := owner_with_donkey unit bool owns.
Definition left : context := existT _ tt (existT _ true tt).
Definition right : context := existT _ tt (existT _ false tt).
Definition beats_it (u : context) := projT1 (projT2 u) = true.

Example forgetting_the_donkey_loses_the_pronoun :
  projT1 left = projT1 right /\ beats_it left /\ ~ beats_it right /\
  ~ exists H : unit -> Prop, forall u : context, beats_it u <-> H (projT1 u).
Proof.
  split; [reflexivity |]. split; [reflexivity |]. split.
  - discriminate.
  - intros [H factors].
    pose proof (proj1 (factors left) eq_refl) as good.
    pose proof (proj2 (factors right) good) as bad. discriminate.
Qed.
End TwoDonkeys.
