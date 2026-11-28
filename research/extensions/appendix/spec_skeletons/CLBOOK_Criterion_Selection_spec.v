(* Statement checkpoint. Chatzikyriakidis & Luo, Formal Semantics in
   Modern Type Theories (2020), sections 5.3.3-4, pp. 113-118, especially
   (5.45) and (5.49)-(5.56). Which words determine how books are counted?
   The small lexicon and the compositional domain selector are ours.
   The numeral, joint relation, and separating shelf come from Numerals_IC.
   Coordinates are physical and informational labels. A pair counts as
   distinct for the joint reading only if it differs on both coordinates. *)
From Coq Require Import List Bool Arith.
Require mtt_ranta.Numerals_IC.
Module C := mtt_ranta.Numerals_IC.
Import ListNotations.
Inductive facet := Physical | Informational.
Inductive adj := Heavy | Informative.
Inductive vp := PickUp | Master | Both (p q : vp).

Definition adj_domain a :=
  match a with Heavy => Physical | Informative => Informational end.
Definition mask (f : facet) :=
  match f with Physical => (true, false) | Informational => (false, true) end.
Definition union_mask (p q : bool * bool) := (fst p || fst q, snd p || snd q).
Fixpoint verb_domains v :=
  match v with
  | PickUp => mask Physical
  | Master => mask Informational
  | Both p q => union_mask (verb_domains p) (verb_domains q)
  end.
Definition select (modifiers : list adj) v :=
  fold_right (fun a m => union_mask (mask (adj_domain a)) m)
    (verb_domains v) modifiers.

Definition coordinate := (nat * nat)%type.
Definition criterion (m : bool * bool) (x y : coordinate) : Prop :=
  match m with
  | (true, true) => C.dot_kappa (@eq nat) (@eq nat) x y
  | (true, false) => fst x = fst y
  | (false, true) => snd x = snd y
  | (false, false) => True (* No verb in this fragment produces this case. *)
  end.

Record lexicon := lex {
  heavy : nat -> Prop;
  informative : nat -> Prop;
  picked : nat -> Prop;
  mastered : nat -> Prop
}.
Definition adj_holds l a (x : coordinate) :=
  match a with
  | Heavy => heavy l (fst x)
  | Informative => informative l (snd x)
  end.
Fixpoint restricted l (xs : list adj) (x : coordinate) : Prop :=
  match xs with
  | [] => True
  | a :: rest => adj_holds l a x /\ restricted l rest x
  end.
Fixpoint verb_holds l v (x : coordinate) : Prop :=
  match v with
  | PickUp => picked l (fst x)
  | Master => mastered l (snd x)
  | Both p q => verb_holds l p x /\ verb_holds l q x
  end.
Definition noun_instance {Book : Type} (view : Book -> coordinate) l xs :=
  {b : Book | restricted l xs (view b)}.
Definition sentence {Book : Type} (view : Book -> coordinate) n l xs v :=
  C.at_least n (fun h : noun_instance view l xs => view (proj1_sig h))
    (criterion (select xs v)) (verb_holds l v).

(* Our two candidate claims about lexical selection (5.45, 5.49-5.56).
   With an additional intersective modifier, the sentence may require
   one more facet for counting and one more property of each witness. *)
Definition modifier_weakening_statement : Prop :=
  forall (Book : Type) (view : Book -> coordinate) n l a xs v,
    sentence view n l (a :: xs) v -> sentence view n l xs v.

(* If all adjective extensions agree on the shelf, their lexical
   domains can still yield opposite predictions for the same numeral. *)
Definition same_extension_different_count_statement : Prop :=
  exists (Book : Type) (view : Book -> coordinate) l,
    (forall b, adj_holds l Heavy (view b) <-> adj_holds l Informative (view b)) /\
    sentence view 3 l [Informative] Master /\ ~ sentence view 3 l [Heavy] Master.

Definition all_apply:=lex (fun _=>True) (fun _=>True) (fun _=>True) (fun _=>True).
Example domains_are_selected_from_the_words :
 select [] PickUp=(true,false) /\ select [] Master=(false,true) /\
 select [Heavy] Master=(true,true) /\ select [Informative] Master=(false,true) /\
 select [] (Both PickUp Master)=(true,true) /\ select [Heavy;Informative] Master=(true,true).
Proof. repeat split; reflexivity. Qed.
Example changing_only_the_modifier_changes_the_count :
 sentence C.sb 3 all_apply [Informative] Master /\ ~sentence C.sb 3 all_apply [Heavy] Master.
Proof.
 destruct C.I3_split_model as [_ [info nojoint]]. split.
 - unfold sentence. apply (proj2 (C.S12_sigma_absorbs_adjective 3 C.SB coordinate
    (fun b=>restricted all_apply [Informative] (C.sb b)) C.sb _ _)).
   destruct info as [xs [len [dist ok]]]. exists xs. split; [exact len|].
   split; [exact dist|]. eapply Forall_impl; [|exact ok]. cbn. intuition.
 - intro h. apply nojoint.
   apply (proj1 (C.S12_sigma_absorbs_adjective 3 C.SB coordinate
      (fun b=>restricted all_apply [Heavy] (C.sb b)) C.sb _ _)) in h.
   destruct h as [xs [len [dist ok]]]. exists xs; split; [exact len|].
   split; [exact dist|]. eapply Forall_impl; [|exact ok]. cbn. intuition.
Qed.
Definition diag (b:nat) : coordinate := (b,b).
Definition good_lex:=lex (fun n=>n<=2) (fun _=>True) (fun _=>True) (fun n=>n<=2).
Example three_heavy_mastered_aligned :
 sentence diag 3 good_lex [Heavy] Master.
Proof.
 apply (proj2 (C.S12_sigma_absorbs_adjective _ _ _ _ _ _ _)).
 exists [0;1;2]. split; [reflexivity|]. split.
 - unfold C.distinct. repeat first [apply FOP_cons | apply FOP_nil | apply Forall_cons | apply Forall_nil]. all: unfold criterion, C.dot_kappa; cbn; intuition discriminate.
 - repeat first [apply Forall_cons | apply Forall_nil]. all: cbn; intuition.
Qed.
Definition remove_heaviness:=lex (fun _=>False) (fun _=>True) (fun _=>True) (fun _=>True).
Example weight_is_required_of_the_selected_books : ~sentence diag 3 remove_heaviness [Heavy] Master.
Proof. intros [xs [len rest]]. destruct xs as [|x xs]; [discriminate|]. exact (proj1 (proj2_sig x)). Qed.
Example constant_truth_does_not_erase_lexical_domains :
 (forall x, adj_holds all_apply Heavy x <-> adj_holds all_apply Informative x) /\
 select [Heavy] Master<>select [Informative] Master.
Proof. split; [intros; reflexivity|discriminate]. Qed.
