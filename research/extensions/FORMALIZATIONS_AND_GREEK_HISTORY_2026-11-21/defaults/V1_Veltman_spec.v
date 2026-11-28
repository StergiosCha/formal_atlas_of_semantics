(* Statement checkpoint, 15 November 2026. Not integrated.
   Veltman, Defaults in Update Semantics, consulted 43-page typescript,
   pp.8-12 (2.1)-(2.3), examples 2.7, pp.13-17 (3.2)-(3.9), 3.10.
   The page numbers are TYPESCRIPT numbers, not asserted journal pages.
   Our finite executable implementation: lists enumerate worlds, Boolean
   predicates implement finite sets, None represents the single absurd
   state of 3.8. Some(eps,s) represents its nonabsurd states.
   No full language of section 4, restricted defaults, or specificity.
   General statements are not proved. Closed examples use the full four
   valuations of two atoms, as in the source's explanation of 3.10. *)
From Coq Require Import List Bool.
Import ListNotations.
Set Implicit Arguments.

Inductive formula := Atom (n : nat) | Not (p : formula)
  | And (p q : formula) | Or (p q : formula).
Section Finite.
Variable W : Type.
Variable worlds : list W.
Variable val : W -> nat -> bool.
Definition complete := forall w, In w worlds.
Definition bstate := W -> bool.
Fixpoint truth (p : formula) (w : W) : bool :=
  match p with
  | Atom n => val w n | Not p => negb (truth p w)
  | And p q => truth p w && truth q w | Or p q => truth p w || truth q w
  end.
(* Literal recursive clauses of 2.3, separately from classical truth. *)
Fixpoint factual_update (p : formula) (s : bstate) (w : W) : bool :=
  match p with
  | Atom n => s w && val w n
  | Not p => s w && negb (factual_update p s w)
  | And p q => factual_update p s w && factual_update q s w
  | Or p q => factual_update p s w || factual_update q s w
  end.
Definition compatible (p : formula) (s : bstate) :=
  existsb (fun w => s w && truth p w) worlds.
Definition might p s : bstate := if compatible p s then s else fun _ => false.
Definition beq (s t : bstate) := forall w, s w = t w.
Definition pattern := W -> W -> bool.
Definition preorder (eps : pattern) :=
  (forall w, eps w w = true) /\
  (forall u v w, eps u v = true -> eps v w = true -> eps u w = true).
Definition normal (eps : pattern) w := forallb (eps w) worlds.
Definition optimal (eps : pattern) (s : bstate) w :=
  s w && negb (existsb (fun v => s v && eps v w && negb (eps w v)) worlds).
Definition refine (eps : pattern) (p : formula) : pattern :=
  fun v w => eps v w && (negb (truth p w) || truth p v).
Definition dstate := option (pattern * bstate).
Definition valid (s : dstate) :=
  match s with
  | None => True
  | Some (eps,s) => preorder eps /\
      existsb (normal eps) worlds = true /\ existsb s worlds = true
  end.
Definition initial : dstate := Some ((fun _ _ => true), (fun _ => true)).
Inductive clause := Fact (p : formula) | Normally (p : formula) | Presumably (p : formula).
Definition update (c : clause) (sigma : dstate) : dstate :=
  match sigma with
  | None => None
  | Some (eps,s) =>
    match c with
    | Fact p => let s' := fun w => s w && truth p w in
        if existsb s' worlds then Some (eps,s') else None
    | Normally p =>
        if existsb (fun w => normal eps w && truth p w) worlds
        then Some (refine eps p,s) else None
    | Presumably p =>
        if forallb (fun w => negb (optimal eps s w) || truth p w) worlds
        then sigma else None
    end
  end.
Definition deq (s t : dstate) :=
  match s,t with
  | None,None => True
  | Some(eps,x),Some(eta,y) =>
      (forall u v, eps u v = eta u v) /\ beq x y
  | _,_ => False
  end.
Definition nonabsurd (s : dstate) := match s with None => False | Some _ => True end.
Definition classical_reduction_statement : Prop :=
  forall p s w, factual_update p s w = (s w && truth p w).
Definition might_compatibility_statement : Prop :=
  complete -> forall p s, existsb s worlds = true ->
  (beq (might p s) s <-> compatible p s = true).
Definition valid_update_statement : Prop :=
  complete -> forall c s, valid s -> valid (update c s).
Definition normal_refinement_statement : Prop :=
  complete -> forall eps p,
  preorder eps -> existsb (fun w => normal eps w && truth p w) worlds = true ->
  forall w, normal (refine eps p) w = (normal eps w && truth p w).
Definition default_persistence_statement : Prop :=
  complete -> forall eps s p q,
  valid (Some(eps,s)) -> deq (update (Normally p) (Some(eps,s))) (Some(eps,s)) ->
  deq (update (Normally p) (update (Fact q) (Some(eps,s))))
      (update (Fact q) (Some(eps,s))).
End Finite.

Module Weather.
Definition W := (bool * bool)%type.
Definition ws : list W := [(false,false); (true,false); (false,true); (true,true)].
Definition valuation (w : W) n := if Nat.eqb n 0 then fst w else snd w.
Definition p := Atom 0.
Definition all : W -> bool := fun _ => true.
Definition step := update ws valuation.
Definition start : dstate W := initial W.
Definition rain_default := step (Normally p) start.
Definition exceptional_day := step (Fact (Not p)) rain_default.
Example enumeration_complete : complete ws.
Proof. intros [x y]; destruct x,y; simpl; auto. Qed.
Example start_is_valid : valid ws start.
Proof. repeat split; reflexivity. Qed.
Example exception_is_not_inconsistency : nonabsurd exceptional_day.
Proof. exact I. Qed.
Example conflicting_defaults_are_inconsistent :
  step (Normally (Not p)) rain_default = None.
Proof. reflexivity. Qed.
Example expectation_is_defeasible :
  nonabsurd (step (Presumably p) rain_default) /\
  step (Presumably p) exceptional_day = None.
Proof. split; [exact I | reflexivity]. Qed.
Example rule_survives_exception :
  deq (step (Normally p) exceptional_day) exceptional_day.
Proof. split; [intros [x y] [u v]; destruct x,y,u,v | intros [x y]; destruct x,y]; reflexivity. Qed.
Example might_order_matters :
  existsb (factual_update valuation p (might ws valuation (Not p) all)) ws = true /\
  existsb (might ws valuation (Not p) (factual_update valuation p all)) ws = false.
Proof. split; reflexivity. Qed.
End Weather.
Check valid_update_statement.
Check normal_refinement_statement.
Print Assumptions Weather.enumeration_complete.
Print Assumptions Weather.start_is_valid.
Print Assumptions Weather.exception_is_not_inconsistency.
Print Assumptions Weather.conflicting_defaults_are_inconsistent.
Print Assumptions Weather.expectation_is_defeasible.
Print Assumptions Weather.rule_survives_exception.
Print Assumptions Weather.might_order_matters.
