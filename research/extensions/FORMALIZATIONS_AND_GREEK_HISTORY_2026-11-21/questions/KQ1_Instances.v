(* Actual translated clauses in a four-world Atlas IL frame. Source:
   Karttunen 1977, pp. 15-16, (25)-(28). Constants for the two closed
   clauses are ours. This is the IL model interface, with its two
   explicit logical premises. PTQ meaning postulates are not required. *)
From Coq Require Import List Bool.
From MontaguePTQ Require Import Syntax Models.
Require Import KQ1_Karttunen_spec KQ1_Proofs.
Import ListNotations.

Module FourWorldIL.

Definition four_worlds : frame.
Proof.
  refine {| entity := unit; world := (bool * bool)%type; time := unit;
            entity_nonempty := inhabits tt;
            world_nonempty := inhabits (false, false);
            time_nonempty := inhabits tt;
            time_le := fun _ _ => True |}.
  - auto.
  - auto.
  - intros [] []; reflexivity.
  - auto.
Defined.

Fixpoint default_value (a : ty) : domain four_worlds a :=
  match a with
  | e => tt
  | t => false
  | arr _ b => fun _ => default_value b
  | intens b => fun _ => default_value b
  end.

Definition atom_interpretation a (n : nat) (i : index four_worlds)
  : domain four_worlds a :=
  match a as b return domain four_worlds b with
  | t => match n with
         | 0 => fst (fst i)
         | 1 => snd (fst i)
         | _ => false
         end
  | e => tt
  | arr _ b => fun _ => default_value b
  | intens b => fun _ => default_value b
  end.

Definition four_world_model (b : BooleanTruth) (fe : FunExt) : model :=
  {| carrier := four_worlds; boolean_truth := b;
     function_extensionality := fe; constants := atom_interpretation |}.

Definition smokes : tm [] t := Con 0.
Definition drinks : tm [] t := Con 1.
Definition either_clause := Or smokes drinks.
Definition alternative := Alternative smokes drinks.
Definition polar := Polar either_clause.

Section Cases.
Variables (B : BooleanTruth) (FE : FunExt).
Let M := four_world_model B FE.
Let sigma : free_env M := fun a _ => default_value a.
Definition answer q (w : bool * bool) p :=
  eval M (translate q) (empty_env M) sigma (w, tt) p = true.
Definition smoke_answer := intension sigma smokes.
Definition drink_answer := intension sigma drinks.
Definition positive_either := intension sigma either_clause.
Definition negative_either := intension sigma (Neg either_clause).

Example distinct_whole_intensions : smoke_answer <> drink_answer.
Proof.
  intro equal. apply (f_equal (fun k => k ((true, false), tt))) in equal.
  discriminate.
Qed.

Example neither_alternative_none : forall p, ~ answer alternative (false, false) p.
Proof.
  intros p h. apply (karttunen_translation_preservation M sigma) in h.
  destruct h as [[-> | ->] observed]; discriminate.
Qed.

Example smokes_only_alternative : forall p,
  answer alternative (true, false) p <-> p = smoke_answer.
Proof.
  intro p. unfold answer. rewrite (karttunen_translation_preservation M sigma alternative ((true, false), tt) p).
  split.
  - intros [[same | same] observed]; [exact same | subst p; discriminate].
  - intro same. subst p. split; [left |]; reflexivity.
Qed.

Example drinks_only_alternative : forall p,
  answer alternative (false, true) p <-> p = drink_answer.
Proof.
  intro p. unfold answer. rewrite (karttunen_translation_preservation M sigma alternative ((false, true), tt) p).
  split.
  - intros [[same | same] observed]; [subst p; discriminate | exact same].
  - intro same. subst p. split; [right |]; reflexivity.
Qed.

Example both_alternative_exactly_two : forall p,
  answer alternative (true, true) p <-> p = smoke_answer \/ p = drink_answer.
Proof.
  intro p. unfold answer. rewrite (karttunen_translation_preservation M sigma alternative ((true, true), tt) p).
  split.
  - intros [candidate _]. exact candidate.
  - intros [same | same]; subst p; split; try reflexivity;
      [left | right]; reflexivity.
Qed.

Example neither_polar_negative : forall p,
  answer polar (false, false) p <-> p = negative_either.
Proof.
  intro p. unfold answer. rewrite (karttunen_translation_preservation M sigma polar ((false, false), tt) p).
  split.
  - intros [[same | same] observed]; [subst p; discriminate | exact same].
  - intro same. subst p. split; [right |]; reflexivity.
Qed.

Lemma positive_polar_world (w : bool * bool) :
  orb (fst w) (snd w) = true ->
  forall p, answer polar w p <-> p = positive_either.
Proof.
  intros disjunction p. unfold answer.
  rewrite (karttunen_translation_preservation M sigma polar (w, tt) p).
  split.
  - intros [[same | same] observed]; [exact same | subst p].
    change (negb (orb (fst w) (snd w)) = true) in observed.
    rewrite disjunction in observed. discriminate.
  - intro same. subst p. split; [left; reflexivity | exact disjunction].
Qed.

Example polar_exact_all_four (w : bool * bool) p :
  answer polar w p <->
  if orb (fst w) (snd w) then p = positive_either else p = negative_either.
Proof.
  destruct w as [[] []]; cbn [fst snd orb].
  - apply positive_polar_world. reflexivity.
  - apply positive_polar_world. reflexivity.
  - apply positive_polar_world. reflexivity.
  - apply neither_polar_negative.
Qed.

Example translated_readings_separate :
  ~ answer alternative (false, false) negative_either /\
  answer polar (false, false) negative_either.
Proof.
  split; [apply neither_alternative_none | apply neither_polar_negative; reflexivity].
Qed.
End Cases.
End FourWorldIL.
