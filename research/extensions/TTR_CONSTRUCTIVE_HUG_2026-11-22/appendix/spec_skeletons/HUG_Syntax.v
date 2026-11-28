(* Independent constructive fragment. No model or Atlas imports.
   Cooper 2023, section 1.4.3, (17)-(19), pp. 22-23.
   Chatzikyriakidis and Luo 2020, section 2.2.2, pp. 30-32: dependent pairs.
   Betarte 1998, chapter 2, sections 2.2-2.3, pp. 11-14: pairs, labelled
   selection and record inclusion. The signature, term grammar and names
   below are ours. Only canonical atomic evidence, no general MLTT conversion. *)

Unset Automatic Proposition Inductives.

Inductive individual := Leo | Fido | Rex | Maria | Nikos.
Inductive term (V : Type) := variable (v : V) | named (i : individual).
Arguments variable {V} _.
Arguments named {V} _.

Definition substitute {V W} (s : V -> term W) (t : term V) : term W :=
  match t with variable v => s v | named i => named i end.
Definition denote {V} (env : V -> individual) (t : term V) : individual :=
  match t with variable v => env v | named i => i end.
Definition empty_elim {T : Type} (z : Empty_set) : T := match z with end.

Record signature := {
  event_name : Type;
  endpoints : event_name -> individual * individual
}.
Definition bare := {| event_name := Empty_set; endpoints := empty_elim |}.
Definition with_h := {| event_name := unit; endpoints := fun _ => (Leo, Fido) |}.

Record context (V : Type) := {
  hyp_name : Type;
  hyp_atom : hyp_name -> term V * term V
}.
Arguments hyp_name {V} _.
Arguments hyp_atom {V} _ _.
Definition no_hyp (V : Type) : context V :=
  {| hyp_name := Empty_set; hyp_atom := empty_elim |}.

Inductive hug_term (S : signature) {V} (G : context V) : term V -> term V -> Type :=
| declared (n : event_name S) :
    hug_term S G (named (fst (endpoints S n))) (named (snd (endpoints S n)))
| assumed (k : hyp_name G) :
    hug_term S G (fst (hyp_atom G k)) (snd (hyp_atom G k)).

Definition subst_context {V W} (s : V -> term W) (G : context V) : context W :=
  {| hyp_name := hyp_name G;
     hyp_atom := fun k => (substitute s (fst (hyp_atom G k)),
                          substitute s (snd (hyp_atom G k))) |}.
Definition subst_hug {S V W G x y} (s : V -> term W) (t : @hug_term S V G x y) :
  hug_term S (subst_context s G) (substitute s x) (substitute s y) :=
  match t with
  | declared _ _ n => declared S (subst_context s G) n
  | assumed _ _ k => assumed S (subst_context s G) k
  end.

(* Independent lexical declarations for the five-field example (18c).
   Name and variable expressions share the source's individual sort. *)
Inductive boy_term {V} : term V -> Type :=
| boy_leo : boy_term (named Leo).
Inductive dog_term {V} : term V -> Type :=
| dog_fido : dog_term (named Fido)
| dog_rex : dog_term (named Rex).

Definition package (S : signature) {V} (G : context V) : Type :=
  {x : term V & {_ : boy_term x & {y : term V & {_ : dog_term y & hug_term S G x y}}}}.
Definition subject {S V G} (r : @package S V G) := projT1 r.
Definition object {S V G} (r : @package S V G) := projT1 (projT2 (projT2 r)).
Definition event_field {S V G} (r : @package S V G) : hug_term S G (subject r) (object r) :=
  projT2 (projT2 (projT2 (projT2 r))).

Definition named_hug : hug_term with_h (no_hyp Empty_set) (named Leo) (named Fido) :=
  declared with_h (no_hyp Empty_set) tt.
Definition named_package : package with_h (no_hyp Empty_set) :=
  existT _ (named Leo) (existT _ boy_leo
    (existT _ (named Fido) (existT _ dog_fido named_hug))).

(* Exchange of independent groups of fields, Cooper (21)-(22), p. 24. *)
Definition dog_first (S : signature) {V} (G : context V) : Type :=
  {y : term V & {_ : dog_term y & {x : term V & {_ : boy_term x & hug_term S G x y}}}}.
Definition exchange {S V G} (r : @package S V G) : dog_first S G :=
  match r with existT _ x (existT _ b (existT _ y (existT _ d h))) =>
    existT _ y (existT _ d (existT _ x (existT _ b h))) end.
Definition unexchange {S V G} (r : @dog_first S V G) : package S G :=
  match r with existT _ y (existT _ d (existT _ x (existT _ b h))) =>
    existT _ x (existT _ b (existT _ y (existT _ d h))) end.

(* Betarte 1998, chapter 2, section 4.2.5, pp. 35-36.
   A small expression language for ONE hiding/extension sequence.  The
   presentation type determines which selections can be made.  The new
   reporter label is fresh in the visible base. Its previous assignment
   need not have been absent from the original object expression. *)
Inductive interface := five | six.
Inductive report_expr (P : Type) : interface -> Type :=
| base_report (p : P) : report_expr P five
| hide_reporter (r : report_expr P six) : report_expr P five
| add_reporter (r : report_expr P five) (i : individual) : report_expr P six.
Arguments base_report {P} _.
Arguments hide_reporter {P} _.
Arguments add_reporter {P} _ _.
Fixpoint five_fields {P k} (r : report_expr P k) : P :=
  match r with
  | base_report d => d
  | hide_reporter q => five_fields q
  | add_reporter q _ => five_fields q
  end.
Definition select_reporter {P} (r : report_expr P six) : individual :=
  match r with add_reporter _ i => i end.
Definition original_report := add_reporter (base_report named_package) Maria.
Definition revised_report := add_reporter (hide_reporter original_report) Nikos.

(* The sorted reading of Cooper (17b)/(18b), pp. 22-23. Independent noun
   types and explicit maps into individuals. The two lexical noun types,
   their maps, and the five-field expansion are ours. *)
Inductive boy_noun := leo_boy.
Inductive dog_noun := fido_dog | rex_dog.
Definition boy_ind (_ : boy_noun) := Leo.
Definition dog_ind (d : dog_noun) := match d with fido_dog => Fido | rex_dog => Rex end.
Definition boy_evidence {V} (b : boy_noun) : @boy_term V (named (boy_ind b)) := boy_leo.
Definition dog_evidence {V} (d : dog_noun) : @dog_term V (named (dog_ind d)) :=
  match d with fido_dog => dog_fido | rex_dog => dog_rex end.
Definition sorted_package (S : signature) {V} (G : context V) : Type :=
  {b : boy_noun & {d : dog_noun & hug_term S G (named (boy_ind b)) (named (dog_ind d))}}.
Definition expand_nouns {S V G} (r : @sorted_package S V G) : package S G :=
  match r with existT _ b (existT _ d h) =>
    existT _ (named (boy_ind b)) (existT _ (boy_evidence b)
      (existT _ (named (dog_ind d)) (existT _ (dog_evidence d) h))) end.
Definition sorted_named : sorted_package with_h (no_hyp Empty_set) :=
  existT _ leo_boy (existT _ fido_dog named_hug).
