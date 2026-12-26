(* Kubota & Levine 2016. Author ms pp.32-34 (56),(59)-(63),
   Appendix A.2.2-3 (75)-(77). Specialisation to example (5a).
   The typed vertical skeleton is ours. Each directional kernel below
   is an Atlas cut-free proof, not an assumed function application. *)
From Coq Require Import List Bool.
Require Import type_logical.Lambek type_logical.Lambek_Count ACG_Unicorn_spec.
Import ListNotations.
Module V := ACG_Unicorn.
Inductive sort := subj | loc | sent.
Definition np := at_ subj.
Definition pp := at_ loc.
Definition s := at_ sent.
Definition vp := bs np s.
Definition tv := sl vp pp.
Definition md := sl vp vp.
Definition clause : Deriv false [np;tv;pp] s :=
  d_slL [np] [] vp (d_ax pp) (d_bsL [] [] s (d_ax np) (d_ax s)).
Definition modal_clause : Deriv false [np;md;vp] s :=
  d_slL [np] [] vp (d_ax vp) (d_bsL [] [] s (d_ax np) (d_ax s)).
(* Appendix (75), composition discharges the complement hypothesis. *)
Definition raise_verb : Deriv false [md;tv] tv :=
  @d_slR sort false [md;tv] pp vp
    (d_slL [] [] vp (d_slL [] [] vp (d_ax pp) (d_ax vp)) (d_ax vp))
    (cons_not_nil _ _).
Definition sort_dec : forall x y:sort, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition linear_statement := ~ derivable [np;pp] s /\ ~ derivable [np;tv;tv;pp] s.

(* Vertical types over three opaque directional chunks. V.N codes TV,
   V.NP codes VP/VP, V.S codes S. N and NP here are metalanguage tags. *)
Definition gap := V.Lolli V.N V.S.
Definition shared := V.Lolli V.NP V.S.
Definition high := V.Lolli shared V.S.
Inductive entry : V.category -> Type :=
| Frame (left:bool) : entry gap
| Coordinate : entry (V.Lolli gap (V.Lolli gap gap))
| Raise : entry (V.Lolli V.NP V.N)
| Auxiliary : entry high.
(* No lexical entry of type VP/VP. Lowering is an added rule with a checked interpretation.
   Context splitting and the vertical interpretation extend ACG_Unicorn. *)
Inductive tree : list V.category -> V.category -> Type :=
| var (t:V.category) : tree [t] t
| lex {a} : entry a -> tree [] a
| introV {g a b} : tree (a::g) b -> tree g (V.Lolli a b)
| elimV {g d a b} : tree g (V.Lolli a b) -> tree d a -> tree (g++d) b
| lower : tree [] high -> tree [] V.NP.
Definition remnants := elimV (elimV (lex Coordinate) (lex (Frame false))) (lex (Frame true)).
Definition lowered_verb := elimV (lex Raise) (var V.NP).
Definition shared_gap : tree [] shared := introV (elimV remnants lowered_verb).
Definition wide : tree [] V.S := elimV (lex Auxiliary) shared_gap.
Definition distributed : tree [] V.S := elimV shared_gap (lower (lex Auxiliary)).

Section Evaluation.
Variable o:V.objects.
Variable L:forall a, entry a -> V.value o a.
Variable down: V.value o high -> V.value o V.NP.
Fixpoint evaluate {g a} (t:tree g a) : V.environment o g -> V.value o a :=
  match t in tree g' a' return V.environment o g' -> V.value o a' with
  | var _ => fun r => fst r
  | @lex b sym => fun _ => L b sym
  | @introV _ _ _ body => fun r x => evaluate body (x,r)
  | @elimV g1 g2 _ _ f x => fun r =>
      let '(r1,r2) := V.split_environment o g1 g2 r in evaluate f r1 (evaluate x r2)
  | lower t' => fun _ => down (evaluate t' tt)
  end.
End Evaluation.

Inductive token := MrsJ | Cant | Live | InBoston | And | MrJ | InLA.
Definition words := list token.
Definition sounds : V.objects := V.Build_objects words words words.
Definition pronounce a (e:entry a) : V.value sounds a :=
  match e in entry a' return V.value sounds a' with
  | Frame leftSide => if leftSide then fun u => [MrsJ] ++ u ++ [InBoston]
                     else fun u => [MrJ] ++ u ++ [InLA]
  | Coordinate => fun rightSide leftSide x => leftSide x ++ [And] ++ rightSide []
  | Raise => fun u => u ++ [Live]
  | Auxiliary => fun k => k [Cant]
  end.
Definition spoken (t:tree [] V.S) :=
  evaluate sounds pronounce (fun h => h (fun u=>u)) t tt.
Definition target := [MrsJ;Cant;Live;InBoston;And;MrJ;InLA].
Example shared_string : spoken wide = target /\ spoken distributed = target.
Proof. split; reflexivity. Qed.

Section Interpretation.
Context {W E L:Type}.
Variables (who : bool -> E) (where_at:bool -> L) (live:L -> E -> W -> Prop).
Definition interp (a:sort) : Type :=
  match a with subj => E | loc => L | sent => W -> Prop end.
Definition meanings := V.Build_objects (sem interp tv) (sem interp md) (sem interp s).
Variable mu:(W->Prop)-> W -> Prop.
Definition interpret_entry a (e:entry a) : V.value meanings a :=
  match e in entry b return V.value meanings b with
  | Frame side => fun v => denote interp clause (who side,(v,(where_at side,tt)))
  | Coordinate => fun rightSide leftSide v w => leftSide v w /\ rightSide v w
  | Raise => fun m => denote interp raise_verb (m,(live,tt))
  | Auxiliary => fun k => mu (k (fun v=>v))
  end.
(* Derived (76): introduce a VP and NP, abstract the medial modifier,
   feed the resulting scope to the higher auxiliary, discharge NP and VP. *)
Definition derive_low (h:V.value meanings high) : V.value meanings V.NP :=
  fun v x => h (fun m => denote interp modal_clause (x,(m,(v,tt)))).
Definition read_tree (t:tree [] V.S) := evaluate meanings interpret_entry derive_low t tt.
Definition side b := live (where_at b) (who b).
Definition reductions_statement :=
  (forall v x w, derive_low (interpret_entry _ Auxiliary) v x w <-> mu (v x) w) /\
  (forall w, read_tree wide w <-> mu (fun u=>side true u /\ side false u) w) /\
  (forall w, read_tree distributed w <-> mu (side true) w /\ mu (side false) w).
End Interpretation.

Definition cannot {W:Type} (R:W->W->Prop) (p:W->Prop) w :=
  ~ exists u, R w u /\ p u.
Definition entails_statement :=
 forall (W E L:Type) who where_at (live:L->E->W->Prop) R w,
 read_tree who where_at live (cannot R) distributed w ->
 read_tree who where_at live (cannot R) wide w.
Definition separate (l e w:bool) := l = e /\ e = w.
Definition see_all (_ _:bool) := True.
Definition test_read := read_tree (fun x=>x) (fun x=>x) separate (cannot see_all).
Definition separation_statement := test_read wide true /\ ~test_read distributed true.

(* Our additional accessibility test. The converse is required for
   every interpretation of the two subjects and locations at this point. *)
Definition unrestricted_converse {W} (R:W->W->Prop) w :=
  forall live:bool->bool->W->Prop,
    let d := read_tree (fun x=>x) (fun x=>x) live (cannot R) in
    d wide w -> d distributed w.
Definition converse_statement := forall W (R:W->W->Prop) w,
  unrestricted_converse R w <-> forall u, ~R w u.
