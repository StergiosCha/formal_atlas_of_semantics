(* De Groote, Towards Abstract Categorial Grammars (ACL 2001), section 2.3
   pp.254-255, section 5.2 p.258. The variable inside EXISTS occurs in
   both (P x) and (Q x). The paper gives EXISTS type (e -> t) -o t.
   Our annotated term language checks this one extension. The metalanguage
   interpretation of AND, EXISTS and arrows is intentionally extensional.
   Compare the original semantic entry in ACG_Unicorn_spec directly. *)
From Coq Require Import List Bool Arith.
Require ACG_Unicorn_spec.
Module Old := ACG_Unicorn_spec.ACG_Unicorn.
Import ListNotations.

Inductive usage := linear | ordinary.
Inductive ty := E | T | arrow (u : usage) (a b : ty).
Inductive var : list ty -> ty -> Type :=
| zero {g a} : var (a::g) a
| shift {g a b} (v : var g a) : var (b::g) a.
Inductive term (g : list ty) : ty -> Type :=
| variable {a} (v : var g a) : term g a
| conjunction : term g (arrow linear T (arrow linear T T))
| existential (u : usage) : term g (arrow linear (arrow u E T) T)
| app {u a b} : term g (arrow u a b) -> term g a -> term g b
| lam (u : usage) (a : ty) {b} : term (a::g) b -> term g (arrow u a b).
Arguments variable {g a} _.
Arguments conjunction {g}.
Arguments existential {g} _.
Arguments app {g u a b} _ _.
Arguments lam {g} _ _ {b} _.
Fixpoint position {g a} (v : var g a) : nat :=
  match v with zero => 0 | shift w => S (position w) end.
Fixpoint uses {g a} (e : term g a) (n : nat) : nat :=
  match e with
  | variable v => if Nat.eqb (position v) n then 1 else 0
  | conjunction | existential _ => 0
  | app f x => uses f n + uses x n
  | lam _ _ body => uses body (S n)
  end.
(* An ordinary arrow may copy its argument. Its argument term may
   therefore depend only on unrestricted assumptions. *)
Fixpoint promotable {g a} (e : term g a) (modes : list usage) n : bool :=
  match modes with
  | [] => true
  | linear :: tail => (uses e n =? 0) && promotable e tail (S n)
  | ordinary :: tail => promotable e tail (S n)
  end.
Fixpoint resource_ok {g a} (e : term g a) (modes : list usage) : bool :=
  match e with
  | variable _ | conjunction | existential _ => true
  | @app _ u _ _ f x =>
      resource_ok f modes && resource_ok x modes &&
        match u with linear => true | ordinary => promotable x modes 0 end
  | lam u _ body => resource_ok body (u::modes) &&
        match u with linear => (uses body 0 =? 1) | ordinary => true end
  end.
Definition accepted {a} (e : term [] a) := resource_ok e [].

Definition pred_ty := arrow linear E T.
Definition det_ty := arrow linear pred_ty (arrow linear pred_ty T).
(* In the body of the inner abstraction the context is x,Q,P. *)
Definition shared_body : term [E;pred_ty;pred_ty] T :=
  app (app conjunction (app (variable (shift (shift zero))) (variable zero)))
                       (app (variable (shift zero)) (variable zero)).
Definition det (u : usage) : term [] det_ty :=
  lam linear pred_ty (lam linear pred_ty
    (app (existential u) (lam u E shared_body))).

Example which_resource_is_reused :
  map (uses shared_body) [0;1;2] = [2;1;1] /\
  accepted (det linear) = false /\ accepted (det ordinary) = true.
Proof. repeat split; reflexivity. Qed.
Example cannot_promote_a_linear_individual :
  accepted (lam linear (arrow ordinary E T)
    (lam linear E (app (variable (shift zero)) (variable zero)))) = false.
Proof. reflexivity. Qed.
Example ordinary_argument_accepted :
  accepted (lam linear (arrow ordinary E T)
    (lam ordinary E (app (variable (shift zero)) (variable zero)))) = true.
Proof. reflexivity. Qed.

Fixpoint meaning (individual : Type) (a : ty) : Type :=
  match a with E => individual | T => Prop
  | arrow _ b c => meaning individual b -> meaning individual c end.
Definition env individual g := forall a, var g a -> meaning individual a.
Definition extend {individual g a} (rho : env individual g) (x : meaning individual a)
  : env individual (a::g).
Proof.
  intros b v. refine (match v in var gs b' return
    match gs with [] => unit | h::rest =>
      meaning individual h -> env individual rest -> meaning individual b' end
    with zero => fun y _ => y | shift t => fun _ r => r _ t end x rho).
Defined.
Fixpoint interpret {individual g a} (e : term g a) : env individual g -> meaning individual a :=
  match e in term _ a' return env individual g -> meaning individual a' with
  | variable v => fun rho => rho _ v
  | conjunction => fun _ p q => p /\ q
  | existential _ => fun _ p => exists x, p x
  | app f x => fun rho => interpret f rho (interpret x rho)
  | lam _ _ body => fun rho x => interpret body (extend rho x)
  end.
Definition empty_env individual : env individual [].
Proof. intros a v. inversion v. Defined.
Definition determiner_agreement_statement : Prop := forall (m : Old.model)
    (p q : Old.entity m -> Prop),
  interpret (det ordinary) (empty_env (Old.entity m)) p q <->
  Old.L13 m _ Old.A p q.
Example different_witnesses_do_not_suffice :
  (exists x : bool, x = false) /\ (exists x : bool, x = true) /\
  ~ interpret (det ordinary) (empty_env bool) (fun x => x=false) (fun x => x=true).
Proof.
  split; [exists false; reflexivity|]. split; [exists true; reflexivity|].
  change (~ exists x : bool, x=false /\ x=true). intros [x [h k]]. congruence.
Qed.
Example shared_witness_suffices :
  interpret (det ordinary) (empty_env bool) (fun x => x=true) (fun x => x=true).
Proof. exists true. split; reflexivity. Qed.
Print determiner_agreement_statement.
Print Assumptions which_resource_is_reused. Print Assumptions cannot_promote_a_linear_individual.
Print Assumptions ordinary_argument_accepted. Print Assumptions different_witnesses_do_not_suffice.
Print Assumptions shared_witness_suffices.


Example recovers_previous_entry_at_a_model :
  let p := fun x : bool => x=false in let q := fun x : bool => x=true in
  interpret (det ordinary) (empty_env bool) p q <->
  Old.L13 Old.separating_model _ Old.A p q.
Proof. apply iff_refl. Qed.
Print Assumptions recovers_previous_entry_at_a_model.
