(* ACG_Unicorn_spec.v. Statement checkpoint, 21 November 2026.
   Source: Philippe de Groote, Towards Abstract Categorial Grammars,
   ACL 2001, pp. 252-259. Sections 2.1-2.2 (pp. 252-254): linear terms,
   typing and lexicons. Section 2.3 (pp. 254-255): G12, G13 and terms
   (2)-(3). Section 5.2 (p. 258): quantification and nonlinearity.

   The abstract syntax below is a restricted linear calculus. A variable
   consumes a singleton context, application splits the context, and
   abstraction consumes the first assumption. Contexts are ordered here.
   The source permits exchange. Neither source term uses a free variable,
   abstraction or exchange. The object lexicons are interpreted directly:
   token lists for strings, Rocq functions and propositions for meanings.
   Object-language beta-reduction and exponentials are outside this file.
   The author's second semantic lexicon assumes quantification as a logical
   primitive. The entity in the determiner interpretation occurs twice.
   Our two-element model and extra one-hole template are test instances.
   Definitions ending in _statement are obligations. Examples cover only
   the concrete cases in their types. *)

From Coq Require Import List Bool.
Import ListNotations.

Module ACG_Unicorn.

Inductive category := N | NP | S | Lolli (domain codomain : category).

Inductive symbol : category -> Type :=
| J : symbol NP
| Sre : symbol (Lolli NP (Lolli NP S))
| Sdicto : symbol (Lolli NP (Lolli NP S))
| A : symbol (Lolli N NP)
| U : symbol N.

Inductive term : list category -> category -> Type :=
| variable (t : category) : term [t] t
| constant {t} : symbol t -> term [] t
| abstraction {g a b} : term (a :: g) b -> term g (Lolli a b)
| application {g d a b} :
    term g (Lolli a b) -> term d a -> term (g ++ d) b.

Definition a_unicorn : term [] NP := application (constant A) (constant U).
Definition de_re : term [] S :=
  application (application (constant Sre) (constant J)) a_unicorn.
Definition de_dicto : term [] S :=
  application (application (constant Sdicto) (constant J)) a_unicorn.

(* Interpreting a lexicon changes the object values of the abstract types.
   Its symbol map supplies a value of the translated type for every entry. *)
Record objects := { noun : Type; noun_phrase : Type; sentence : Type }.

Fixpoint value (o : objects) (a : category) : Type :=
  match a with
  | N => noun o
  | NP => noun_phrase o
  | S => sentence o
  | Lolli s t => value o s -> value o t
  end.

Definition lexicon (o : objects) := forall a, symbol a -> value o a.

Fixpoint environment (o : objects) (g : list category) : Type :=
  match g with
  | [] => unit
  | a :: rest => (value o a * environment o rest)%type
  end.

Fixpoint split_environment (o : objects) (g d : list category) :
  environment o (g ++ d) -> (environment o g * environment o d)%type :=
  match g as g' return
    environment o (g' ++ d) -> (environment o g' * environment o d)%type
  with
  | [] => fun rho => (tt, rho)
  | a :: rest => fun rho =>
      let '(left_env, right_env) := split_environment o rest d (snd rho) in
      ((fst rho, left_env), right_env)
  end.

Fixpoint interpret {o : objects} (l : lexicon o) {g a} (u : term g a) :
  environment o g -> value o a :=
  match u in term g' a' return environment o g' -> value o a' with
  | variable _ => fun rho => fst rho
  | @constant t c => fun _ => l t c
  | @abstraction _ _ _ body => fun rho x => interpret l body (x, rho)
  | @application g1 g2 _ _ f x => fun rho =>
      let '(left_env, right_env) := split_environment o g1 g2 rho in
      interpret l f left_env (interpret l x right_env)
  end.

(* L12, p. 254, with the freely generated token list for string and ++ for +. *)
Inductive token := John | seeks | a_word | unicorn.
Definition string_objects : objects :=
  {| noun := list token; noun_phrase := list token; sentence := list token |}.

Definition L12 : lexicon string_objects :=
  fun t c => match c in symbol u return value string_objects u with
  | J => [John]
  | Sre => fun x y => x ++ [seeks] ++ y
  | Sdicto => fun x y => x ++ [seeks] ++ y
  | A => fun x => a_word :: x
  | U => [unicorn]
  end.

Definition surface (u : term [] S) : list token := interpret L12 u tt.

(* L13, p. 255. TRY_TO, FIND and UNICORN remain model parameters. *)
Record model := {
  entity : Type;
  john : entity;
  try_to : entity -> (entity -> Prop) -> Prop;
  find : entity -> entity -> Prop;
  is_unicorn : entity -> Prop
}.

Definition meaning_objects (m : model) : objects :=
  {| noun := entity m -> Prop;
     noun_phrase := (entity m -> Prop) -> Prop;
     sentence := Prop |}.

Definition L13 (m : model) : lexicon (meaning_objects m) :=
  fun t c => match c in symbol u return value (meaning_objects m) u with
  | J => fun p => p (john m)
  | Sre => fun p q =>
      q (fun x => p (fun y => try_to m y (fun z => find m z x)))
  | Sdicto => fun p q =>
      p (fun x => try_to m x (fun y => q (fun z => find m y z)))
  | A => fun p q => exists x, p x /\ q x
  | U => is_unicorn m
  end.

Definition reading (m : model) (u : term [] S) : Prop :=
  interpret (L13 m) u tt.

Definition reading_equations_statement : Prop :=
  forall m,
  (reading m de_re <->
   exists x, is_unicorn m x /\ try_to m (john m) (fun z => find m z x)) /\
  (reading m de_dicto <->
   try_to m (john m) (fun y => exists x, is_unicorn m x /\ find m y x)).

Definition surface_reflection_fails_statement : Prop :=
  ~ (forall (x y : term [] S), surface x = surface y ->
     forall m, reading m x <-> reading m y).

Definition separating_model : model :=
  {| entity := bool;
     john := false;
     try_to := fun _ p => p false /\ p true;
     find := fun y x => y = x;
     is_unicorn := fun _ => True |}.

Example same_yield :
  surface de_re = surface de_dicto /\
  surface de_re = [John; seeks; a_word; unicorn].
Proof. split; reflexivity. Qed.

Example false_de_re : ~ reading separating_model de_re.
Proof.
  intros [x [_ [left_value right_value]]].
  destruct x; discriminate.
Qed.

Example true_de_dicto : reading separating_model de_dicto.
Proof.
  split.
  - exists false. split; constructor.
  - exists true. split; constructor.
Qed.

Example separating_instance :
  surface de_re = surface de_dicto /\
  ~ (reading separating_model de_re <-> reading separating_model de_dicto).
Proof.
  split.
  - reflexivity.
  - intros [_ back]. exact (false_de_re (back true_de_dicto)).
Qed.

(* A subject variable supplies the entire left argument of Sre.
   This extra example exercises the context split and the abstraction rule. *)
Definition subject_frame : term [] (Lolli NP S) :=
  abstraction
    (application (application (constant Sre) (variable NP)) a_unicorn).

Example subject_frame_yield :
  surface (application subject_frame (constant J)) = surface de_re.
Proof. reflexivity. Qed.

End ACG_Unicorn.
