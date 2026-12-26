(* Atlas comparison. Grudzinska and Zawadowski v2 sec.3.5 (5)
   pp.20-21 and Szymanik 2010 pp.226,231-233, Defs 17 and 20.
   The finite thresholds and test relations here are ours. *)
Require Export FibresSpec BranchingSpec.
Require mtt_ranta.Donkey_Sums mtt_ranta.Ranta_GQ.
Import ListNotations.

Section Recipients.
Context {S P F:Type} (ss:list S) (ps:list P) (has:S->P->bool).
Definition majority := length ps / 2 + 1.
Definition individual := iterated ss ps full full has (length ss) majority=true.
Definition shared := branching ss ps full full has (length ss) majority.
Definition individual_statement : Prop :=
 Donkey_Sums.listing ss -> (first ps has <-> individual).
Definition shared_statement (buy:@triples S P F) : Prop :=
 Donkey_Sums.listing ss -> Donkey_Sums.listing ps -> ss<>[] ->
 reflection_ok buy has -> reads (unlinked buy) buy ->
 (first ps has <-> shared).
End Recipients.

(* The three professors are A, B and C. *)
Inductive Prof := A | B | C.
Definition class_list := [true;false].
Definition faculty := [A;B;C].
Definition overlap (s:bool) p :=
 match p with A => s | B => true | C => negb s end.
Definition common_ab (_:bool) p :=
 match p with A | B => true | C => false end.
Definition one_flower (r:bool->Prof->bool) s p (_:unit) := r s p=true.

Example overlapping_rows :
 individual class_list faculty overlap /\
 search class_list faculty full full overlap 2 2=None.
Proof. split;reflexivity. Qed.
Example identical_rows :
 individual class_list faculty common_ab /\
 search class_list faculty full full common_ab 2 2=Some (class_list,[A;B]).
Proof. split;reflexivity. Qed.
Check overlapping_rows.
Print Assumptions overlapping_rows.
Check identical_rows.
Print Assumptions identical_rows.
