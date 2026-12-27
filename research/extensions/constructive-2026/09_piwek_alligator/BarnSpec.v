(* Statement file. Piwek 2006, ALLIGATOR, PDF pp.4-5, Figure 1b.
   We interpret false as absurdity and separate the local instance of
   dn_pr from the inferential core. Additional comparisons are ours. *)
Require Import List.
Require mtt_ranta.Ranta.
Import ListNotations.
Set Implicit Arguments.

Definition encoded (p q : Prop) := (~ p -> q).
Definition stable (u : Prop) := ~ ~ u -> u.
Definition uniform (u : Prop) :=
  forall p q : Prop, (p -> u) -> (q -> u) -> encoded p q -> u.
Definition stability_statement : Prop := forall u, uniform u <-> stable u.
Definition decidable_statement : Prop :=
  forall p q u : Prop, {p} + {~ p} -> (p -> u) -> (q -> u) -> encoded p q -> u.

(* Our constructive implicational calculus over the three atoms and
   absurdity. The formulae in the context are Piwek's a1,a2,a3. *)
Inductive form := saw | drill | thing | bot | arr (a b : form).
Definition neg (a : form) := arr a bot.
Definition background :=
  [arr saw thing; arr drill thing; arr (neg saw) drill].
Inductive derives : list form -> form -> Prop :=
| given : forall G a, In a G -> derives G a
| intro_arrow : forall G a b, derives (a :: G) b -> derives G (arr a b)
| apply_arrow : forall G a b, derives G (arr a b) -> derives G a -> derives G b
| absurdity : forall G a, derives G bot -> derives G a.

(* Our Kripke test. false is the root, true its proper successor.
   An atom's valuation is required to persist. *)
Definition future (w v : bool) := w = true -> v = true.
Definition increasing (P : bool -> Prop) :=
  forall w v, future w v -> P w -> P v.
Section Semantics.
Variables P Q U : bool -> Prop.
Fixpoint forces (w : bool) (a : form) : Prop :=
  match a with
  | saw => P w | drill => Q w | thing => U w | bot => False
  | arr b c => forall v, future w v -> forces v b -> forces v c
  end.
Definition soundness_statement : Prop :=
  increasing P -> increasing Q -> increasing U ->
  forall G a, derives G a ->
    forall w, (forall b, In b G -> forces w b) -> forces w a.
End Semantics.

Definition boundary_statement : Prop :=
  derives background (neg (neg thing)) /\
  ~ derives background thing /\
  derives (arr (neg (neg thing)) thing :: background) thing.

(* Our witness refinement of the last paragraph of p.5. These are
   dependent pairs in Type. The first projection remembers the tool. *)
Section Witness.
Context {E : Type}.
Variables S D : E -> Type.
Definition tools := Ranta.ror (Ranta.some E S) (Ranta.some E D).
Definition identified := Ranta.some E (fun x => Ranta.ror (S x) (D x)).
Definition refinement_statement : Type :=
  { pack : tools -> identified &
    { unpack : identified -> tools |
      (forall t, unpack (pack t) = t) /\
      (forall z, pack (unpack z) = z) /\
      (forall s, projT1 (pack (inl s)) = projT1 s) /\
      (forall d, projT1 (pack (inr d)) = projT1 d) }}.
End Witness.

(* Our finite barn. Forgetting identity while observing only the
   branch collapses two saws. *)
Inductive tool := red_saw | blue_saw | green_drill.
Definition IsSaw (a : tool) : Type :=
  match a with green_drill => Empty_set | _ => unit end.
Definition IsDrill (a : tool) : Type :=
  match a with green_drill => unit | _ => Empty_set end.
Definition red : tools IsSaw IsDrill := inl (existT IsSaw red_saw tt).
Definition blue : tools IsSaw IsDrill := inl (existT IsSaw blue_saw tt).
Definition green : tools IsSaw IsDrill := inr (existT IsDrill green_drill tt).
Definition branch (t : tools IsSaw IsDrill) :=
  match t with inl _ => true | inr _ => false end.
Example same_branch : branch red = branch blue.
Proof. reflexivity. Qed.
Example distinct_branch : branch red <> branch green.
Proof. discriminate. Qed.
