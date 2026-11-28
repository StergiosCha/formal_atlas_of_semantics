(* Statement checkpoint, 15 November 2026. Not integrated.
   Karttunen 1977, scanned printed pp. 10-17, especially PQ (23), AQ (24),
   YNQ (26), and ambiguity (27)-(28). Formulas checked on page images.
   Scope: binary alternative and yes/no questions over CLOSED IL clauses.
   Not a parser, not all WH rules, not an implementation of know/tell.
   The translation reuses the existing MontaguePTQ syntax and models.
   Model parameters contain BooleanTruth and FunExt: see full type/log.
   No claim of a constructive model for that classical PTQ interface.
   General candidates are only stated. Examples use a separate finite
   four-world interpretation and DO NOT prove the compiler theorem. *)
From Coq Require Import List Bool.
From MontaguePTQ Require Import Syntax Models.
Require Import AB1_Alternatives_spec.
Import ListNotations.
Set Implicit Arguments.

Definition question_type := arr (intens t) t.
Definition question_category := slash ct ct.
Example category_has_source_type : category_type question_category = question_type.
Proof. reflexivity. Qed.

(* PQ (23): lambda p. Down p AND p = Up phi. *)
Definition pq {G} (phi : tm G t) : tm G question_type :=
  Lam (And (Down (Var vz)) (Eq (Var vz) (Up (weaken phi)))).
(* Binary fragment of AQ (24). *)
Definition aq {G} (q r : tm G question_type) : tm G question_type :=
  Lam (Or (App (weaken q) (Var vz)) (App (weaken r) (Var vz))).
Definition has_answer {G} (q : tm G question_type) : tm G t :=
  Ex (App (weaken q) (Var vz)).
(* Literal YNQ (26), not its already simplified polar meaning. *)
Definition ynq {G} (q : tm G question_type) : tm G question_type :=
  Lam (Or (App (weaken q) (Var vz))
    (And (Neg (weaken (has_answer q)))
      (Eq (Var vz) (Up (Neg (weaken (has_answer q))))))).
(* OUR small analysis datatype. Proto-questions remain intermediate.
   No constructor pretends to implement a complete English grammar. *)
Inductive question :=
| Alternative (phi psi : tm [] t)
| Polar (phi : tm [] t).
Definition translate (q : question) : tm [] question_type :=
  match q with
  | Alternative phi psi => aq (pq phi) (pq psi)
  | Polar phi => ynq (pq phi)
  end.

Section Comparison.
Variable M : model.
Variable sigma : free_env M.
Definition intension (phi : tm [] t) :=
  fun i => eval M phi (empty_env M) sigma i.
Definition candidates (q : question) (p : index (carrier M) -> bool) : Prop :=
  match q with
  | Alternative phi psi => p = intension phi \/ p = intension psi
  | Polar phi => p = intension phi \/ p = intension (Neg phi)
  end.
Definition direct (q : question) i p := candidates q p /\ p i = true.
Definition translation_preservation_statement : Prop :=
  forall q i p, eval M (translate q) (empty_env M) sigma i p = true <-> direct q i p.
Definition polar_normalization_statement : Prop :=
  forall phi i p,
  eval M (ynq (pq phi)) (empty_env M) sigma i p = true <->
  p i = true /\ (p = intension phi \/ p = intension (Neg phi)).
Definition reflect (p : index (carrier M) -> bool) := fun i => p i = true.
(* Comparison-added map from Boolean PTQ intensions to AB1 propositions.
   The image retains intensions, rather than identifying candidates just
   because they have the same current truth value. *)
Definition shared_bridge_statement : Prop :=
  forall q i r,
  image reflect (fun p => direct q i p) r <->
  true_answers (image reflect (candidates q)) i r.
End Comparison.

Module AmbiguityExample.
Definition W := (bool * bool)%type.
Definition smokes (w : W) : Prop := fst w = true.
Definition drinks (w : W) : Prop := snd w = true.
Definition disj (w : W) : Prop := smokes w \/ drinks w.
Definition possible_AQ q := q = smokes \/ q = drinks.
Definition possible_YNQ q := q = disj \/ q = (fun w => ~ disj w).
Definition AQ := true_answers possible_AQ.
Definition YNQ := true_answers possible_YNQ.
Example no_true_alternative_at_neither : forall q, ~ AQ (false, false) q.
Proof.
  intros q [[H | H] K]; subst q; discriminate.
Qed.
Example negative_polar_answer_at_neither :
  YNQ (false, false) (fun w => ~ disj w).
Proof.
  split; [right; reflexivity |]. intros [H | H]; discriminate.
Qed.
Example both_alternatives_can_be_true :
  AQ (true, true) smokes /\ AQ (true, true) drinks.
Proof. split; split; try reflexivity; [left | right]; reflexivity. Qed.
(* Source p.15 explicitly leaves the exactly-one presupposition untreated.
   We have not silently added it to AQ. *)
Example distinct_alternative_intensions : smokes <> drinks.
Proof.
  intro H. assert (K : smokes (true, false)) by reflexivity.
  rewrite H in K. discriminate.
Qed.
(* World-indexed true answers forget false candidates at that world. *)
Example truth_filter_loses_candidate_information :
  (forall q, true_answers (fun r => r = smokes) (false, false) q <->
             true_answers (fun r => r = drinks) (false, false) q) /\
  ~ seteq (fun q => q = smokes) (fun q => q = drinks).
Proof.
  split.
  - intro q. split; intros [H K]; subst q; discriminate.
  - intro H. apply distinct_alternative_intensions.
    apply (proj1 (H smokes)). reflexivity.
Qed.
End AmbiguityExample.
Check translation_preservation_statement.
Check polar_normalization_statement.
Check shared_bridge_statement.
Print Assumptions category_has_source_type.
Print Assumptions AmbiguityExample.no_true_alternative_at_neither.
Print Assumptions AmbiguityExample.negative_polar_answer_at_neither.
Print Assumptions AmbiguityExample.both_alternatives_can_be_true.
Print Assumptions AmbiguityExample.distinct_alternative_intensions.
Print Assumptions AmbiguityExample.truth_filter_loses_candidate_information.
