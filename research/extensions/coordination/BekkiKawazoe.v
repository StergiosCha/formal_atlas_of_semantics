(* Stated and checked on instances. Bekki and Kawazoe, LACL 2016,
   pp. 52-54, rules (1)-(4) and Definition 1. Here category variables
   have already been resolved. Typed terms and the compiler are ours. *)
From Coq Require Import Lists.List Classes.RelationClasses.
Require Import CLCoordination ParteeRooth.
Import ListNotations.

Inductive Direction := forward | backward.
Inductive Cat := sentence | np | slash (d : Direction) (result arg : Cat).
Fixpoint semtype (c : Cat) : Ty :=
  match c with sentence => t | np => e
  | slash _ r a => arr (semtype a) (semtype r) end.
Fixpoint plan (c : Cat) : option Tail :=
  match c with sentence => Some done | np => None
  | slash _ r a => option_map (bind (semtype a)) (plan r) end.
Definition plan_statement : Prop :=
  forall c s, plan c = Some s <-> erase s = semtype c.

(* Intrinsically typed de Bruijn variables and terms. In the environment,
   the most recently bound argument is at the head. *)
Inductive Index : list Ty -> Ty -> Type :=
| first {G a} : Index (a::G) a
| older {G a b} : Index G a -> Index (b::G) a.
Inductive Term (G : list Ty) : Ty -> Type :=
| use {a} : Index G a -> Term G a
| name : HumanD -> Term G e
| app {a b} : Term G (arr a b) -> Term G a -> Term G b
| lam {a b} : Term (a::G) b -> Term G (arr a b)
| both : Term G t -> Term G t -> Term G t.
Arguments use {G a}.
Arguments name {G}.
Arguments app {G a b}.
Arguments lam {G a b}.
Arguments both {G}.

Definition Ren (G D : list Ty) := forall a, Index G a -> Index D a.
Definition under {G D : list Ty} (b : Ty) (r : Ren G D) : Ren (b::G) (b::D).
Proof.
  intros a i. inversion i; subst.
  - exact first.
  - apply older. apply r. assumption.
Defined.
Fixpoint rename {G a} (u : Term G a) {D} (r : Ren G D) : Term D a :=
  match u with
  | use i => use (r _ i) | name x => name x
  | app f x => app (rename f r) (rename x r)
  | lam body => lam (rename body (under _ r))
  | both p q => both (rename p r) (rename q r)
  end.
Definition weaken {G a} (b : Ty) (u : Term G a) : Term (b::G) a :=
  rename u (fun _ i => older i).

Fixpoint Env (E : Type) (G : list Ty) : Type :=
  match G with [] => unit | a::rest => (interp E a * Env E rest)%type end.
Fixpoint lookup {E G a} (i : Index G a) : Env E G -> interp E a :=
  match i in Index ctx ty return Env E ctx -> interp E ty with
  | first => fun rho => fst rho
  | older j => fun rho => lookup j (snd rho)
  end.
Fixpoint eval_in {E : Type} (names : HumanD -> E) {G a}
  (u : Term G a) (rho : Env E G) : interp E a :=
  match u with
  | use i => lookup i rho | name x => names x
  | app f x => eval_in names f rho (eval_in names x rho)
  | lam body => fun x => eval_in names body (x, rho)
  | both p q => eval_in names p rho /\ eval_in names q rho
  end.
Definition closed_env : Env HumanD [] := tt.
Definition eval {G a} (u : Term G a) := eval_in (fun x : HumanD => x) u.

(* Rule (2). A slash adds a binder, weakens each conjunct under it and
   applies both to the new variable. Recursion follows the result branch. *)
Fixpoint compile (c : Cat) (G : list Ty) :
  Term G (semtype c) -> Term G (semtype c) -> option (Term G (semtype c)) :=
  match c as k return Term G (semtype k) -> Term G (semtype k) ->
                        option (Term G (semtype k)) with
  | sentence => fun f g => Some (both f g)
  | np => fun _ _ => None
  | slash _ r a => fun f g =>
      let dom := semtype a in
      option_map (fun body => lam body)
        (compile r (dom::G) (app (weaken dom f) (use first))
                            (app (weaken dom g) (use first)))
  end.

(* Rule (1), backward type raising of an NP. *)
Definition raised_cat r := slash backward r (slash forward r np).
Definition lifted (r : Cat) (x : HumanD) : Term [] (semtype (raised_cat r)) :=
  lam (app (use first) (name x)).
Definition example_at r := compile (raised_cat r) [] (lifted r J) (lifted r M).
Definition vp_cat := slash backward sentence np.
Definition tv_cat := slash forward vp_cat np.

Example direct_plan :
  plan (raised_cat vp_cat) = Some (bind (arr e (arr e t)) (bind e done)).
Proof. reflexivity. Qed.
Example indirect_plan :
  plan (raised_cat tv_cat) =
  Some (bind (arr e (arr e (arr e t))) (bind e (bind e done))).
Proof. reflexivity. Qed.
Example direct_normal_reading : exists u, example_at vp_cat = Some u /\
  forall p x, eval u closed_env p x <-> p J x /\ p M x.
Proof. eexists. split; [reflexivity | intros; reflexivity]. Qed.
Example indirect_normal_reading : exists u, example_at tv_cat = Some u /\
  forall p y x, eval u closed_env p y x <-> p J y x /\ p M y x.
Proof. eexists. split; [reflexivity | intros; reflexivity]. Qed.
Example raw_names_rejected : compile np [] (name J) (name M) = None.
Proof. reflexivity. Qed.

(* Same type and arity for the final two positions. Our model still
   discriminates their order by assigning different semantic roles. *)
Definition role_test (_ y x : HumanD) : Prop := y = M /\ x = J.
Example argument_order_matters : exists u, example_at tv_cat = Some u /\
  eval u closed_env role_test M J /\ ~ eval u closed_env role_test J M.
Proof.
  eexists. split; [reflexivity |]. split.
  - repeat split.
  - intros [[bad _] _]. discriminate.
Qed.

(* A proposed comparison with section III of Partee/Rooth. The existential
   requires successful term generation. Every environment and all arguments
   are observations, including for open conjuncts. *)
Definition retype {E : Type} {a b} (h : a = b) (x : interp E a) : interp E b :=
  match h with eq_refl => x end.
Definition compiler_preservation_statement : Prop :=
  forall c s, plan c = Some s ->
  exists h : semtype c = erase s, forall G (f g : Term G (semtype c)),
    exists u, compile c G f g = Some u /\
    forall (E : Type) (names : HumanD -> E) (rho : Env E G),
       obs E s (retype h (eval_in names u rho))
         (meet E s (retype h (eval_in names f rho)) (retype h (eval_in names g rho))).

Example direct_meet_instance :
  exists u, example_at vp_cat = Some u /\
  forall p x, eval u closed_env p x <->
    meet HumanD (bind (arr e (arr e t)) (bind e done))
      (eval (lifted vp_cat J) closed_env) (eval (lifted vp_cat M) closed_env) p x.
Proof. eexists. split; [reflexivity | intros; reflexivity]. Qed.

(* Coordination under a new binder must preserve the distinct free
   predicates. The environment makes capture or aliasing observable. *)
Example open_predicates :
  let G := [arr e t; arr e t] in
  let f : Term G (arr e t) := use first in
  let g : Term G (arr e t) := use (older first) in
  exists u, compile vp_cat G f g = Some u /\
    forall (p q : HumanD -> Prop) x, eval u (p, (q, tt)) x <-> p x /\ q x.
Proof. eexists. split; [reflexivity | intros; reflexivity]. Qed.
