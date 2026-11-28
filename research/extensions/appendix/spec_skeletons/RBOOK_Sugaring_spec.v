(* Ranta 1994, 1.7 pp. 7-9, 9.7 pp. 193-195, 9.9 pp. 198-200,
   ALF appendix pp. 203-204,208-209. An inverse for the existing
   finite Atlas grammar, and two separate source-based controls. *)
From Coq Require Import List Bool Arith.
Require mtt_ranta.Ranta.
Module R := mtt_ranta.Ranta.
Import ListNotations.
Definition ns := [R.n_man;R.n_farmer;R.n_donkey].
Definition vs := [R.v_walks;R.v_talks].
Definition ts := [R.v_owns;R.v_beats].
Definition each {A B:Type} (xs:list A) (f:A->list B) := flat_map f xs.
Definition trees : list R.tree := each ns (fun n=>
 each vs (fun v=>[R.t_every n v;R.t_some n v;R.t_a n v;R.t_no n v]) ++
 each vs (fun v=>map (R.t_every_rel n v) vs) ++
 each ts (fun v=>each ns (fun m=>map (R.t_if_a n v m) ts))).
Definition same_word : forall a b:R.word, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition same_tree : forall a b:R.tree, {a=b}+{a<>b}.
Proof. decide equality; decide equality. Defined.
Definition parse (s:list R.word) := filter (fun t=> if list_eq_dec same_word (R.linear t) s then true else false) trees.
Definition unique_result t := if list_eq_dec same_tree (parse (R.linear t)) [t] then true else false.
Definition inverse_statement : Prop := forall s t, In t (parse s) <-> R.linear t=s.
Definition all_trees_statement : Prop := forall t:R.tree, parse (R.linear t)=[t].
Example sizes_and_exhaustive_roundtrip : length trees=72 /\ forallb unique_result trees=true.
Proof. vm_compute. split; reflexivity. Qed.
Example donkey_roundtrip :
 parse [R.w_if;R.w_a;R.w_farmer;R.w_owns;R.w_a;R.w_donkey;R.w_comma;R.w_he;R.w_beats;R.w_it]
  =[R.t_if_a R.n_farmer R.v_owns R.n_donkey R.v_beats].
Proof. vm_compute. reflexivity. Qed.
Example missing_pronoun_is_rejected :
 parse [R.w_if;R.w_a;R.w_farmer;R.w_owns;R.w_a;R.w_donkey;R.w_comma;R.w_he;R.w_beats]=[].
Proof. vm_compute. reflexivity. Qed.

(* 9.9, p. 198. Naive substitution can erase or duplicate the phrase
   paired with a quantifier. Test the source's Mary and admire cases. *)
Inductive np := Mary | Bound (i:nat).
Inductive clause := Runs (x:np) | Admires (x y:np) | EveryMan (b:clause).
Definition mention i x := match x with Bound j=>if Nat.eqb i j then 1 else 0 | Mary=>0 end.
Fixpoint uses i b := match b with
 | Runs x=>mention i x | Admires x y=>mention i x+mention i y
 | EveryMan s=>uses (S i) s end.
Fixpoint quantifier_test b := match b with EveryMan s=>Nat.eqb (uses 0 s) 1 && quantifier_test s | _=>true end.
Definition applies_once_statement : Prop := forall b,
 quantifier_test (EveryMan b)=true <-> uses 0 b=1 /\ quantifier_test b=true.
Example absent_or_repeated_variable_violates_condition :
 quantifier_test (EveryMan (Runs Mary))=false /\ quantifier_test (EveryMan (Admires (Bound 0) (Bound 0)))=false.
Proof. split; reflexivity. Qed.
Example two_surface_quantifiers_use_distinct_binders :
 quantifier_test (EveryMan (EveryMan (Admires (Bound 1) (Bound 0))))=true.
Proof. reflexivity. Qed.
Example two_binders_do_not_explain_two_uses_of_only_the_inner_one :
 quantifier_test (EveryMan (EveryMan (Admires (Bound 0) (Bound 0))))=false.
Proof. reflexivity. Qed.

(* Executable transcription of selected ALF lexical equations, pp.
   208-209. Name, number and pronoun are separate arguments. *)
Inductive cn := Man | Woman | Donkey.
Inductive number := Sg | Pl.
Inductive word := man | men | woman | women | donkey | donkeys | he | she | it | some_word.
Definition sugcn n c := match n,c with
 | Sg,Man=>[man] | Pl,Man=>[men] | Sg,Woman=>[woman] | Pl,Woman=>[women]
 | Sg,Donkey=>[donkey] | Pl,Donkey=>[donkeys] end.
Definition pro c := match c with Man=>he | Woman=>she | Donkey=>it end.
Definition some_np c := some_word :: sugcn Sg c.
Example irregular_forms_and_anaphora :
 sugcn Pl Man=[men] /\ sugcn Pl Woman=[women] /\ pro Woman=she /\ pro Donkey=it /\ some_np Man=[some_word;man].
Proof. repeat split; reflexivity. Qed.
