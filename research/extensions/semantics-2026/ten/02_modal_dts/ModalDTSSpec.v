(* Statement file. Can the hypothetical wolf supply the nonhuman slot?
   IMB = Iimura, Mizuno & Bekki 2025, Modal Subordination in Dependent
   Type Semantics, pp. 15-18. Appendix = github.com/iimuraaoi/modal_dts,
   rules.pdf p. 1. All coding and comparison statements are ours. *)
Require Import List Arith.
Require Import mtt_ranta.DTS mtt_ranta.DTS_Resolution.
Import ListNotations.

(* IMB section 4, pp. 17-18, Fig. 2 dotted conversion. *)
Section Lexical.
Variable E : Type.
Variable wolf human enter : E -> Prop.
Definition arrival := {u : {x : E | wolf x} | enter (proj1_sig u)}.
Definition nonhuman := {x : E | ~ human x}.
Definition it_of_wolf (f : forall x, wolf x -> ~ human x) :
  DTS.resolution arrival nonhuman :=
  fun d => exist _ (proj1_sig (proj1_sig d))
             (f _ (proj2_sig (proj1_sig d))).
End Lexical.

(* Appendix A.2 and A.4, IMB Figs. 2-3. A single fixed v : diamond
   Psi arrival is implicit. Each letdia v binds one Psi variable and
   one arrival, with separate de Bruijn indices, zero nearest.
   We keep the possibility index even if its binder is discharged,
   as in Fig. 3. Only external Psi names may escape via poss E. *)
Inductive package :=
| pair_poss (sigma payload : nat)
| let_dia (body : package).

Inductive forms (external : list nat) : nat -> package -> Prop :=
| poss_I : forall depth s x,
    (s < depth \/ exists k, s = depth + k /\ In k external) ->
    x < depth ->
    forms external depth (pair_poss s x)
| dia_E : forall depth m,
    forms external (S depth) m ->
    forms external depth (let_dia m).

(* Free Psi occurrences only. The payload occupies a different namespace. *)
Fixpoint free_psi (k : nat) (m : package) : Prop :=
  match m with
  | pair_poss s _ => s = k
  | let_dia body => free_psi (S k) body
  end.

(* IMB p. 18 poss E, Appendix A.4. *)
Inductive extracts (ext : list nat) : package -> nat -> Prop :=
| poss_E : forall m k, forms ext 0 m -> free_psi k m -> extracts ext m k.

(* Our prefiltered telescope G uses entity only for independently
   available nonhumans. The modal rule consumes the lexical premise,
   and the result records the actual dependent projection to apply
   to the arrival obtained by p2. IMB Fig. 2, p. 17. *)
Section Slot.
Variable E : Type.
Variable wolf human enter : E -> Prop.
Inductive answer_term :=
| ordinary (index : nat)
| hypothetical (m : package) (k : nat)
    (project : DTS.resolution (arrival E wolf enter) (nonhuman E human)).
Inductive fills (ext : list nat) (G : list sort) : answer_term -> Prop :=
| ordinary_ref : forall n, nth_error G n = Some entity ->
    fills ext G (ordinary n)
| wolf_ref : forall m k (f : forall x, wolf x -> ~ human x),
    extracts ext m k ->
    fills ext G (hypothetical m k (it_of_wolf E wolf human enter f)).

Definition resolution_statement : Prop :=
  forall ext G, (exists t, fills ext G t) <->
    (exists n, In n (search G)) \/
    ((exists k, In k ext) /\ (forall x, wolf x -> ~ human x)).
Definition blocked_statement : Prop :=
  forall G, search G = [] -> forall t, ~ fills [] G t.
Definition positive_statement : Prop :=
  forall (f : forall x, wolf x -> ~ human x) k,
    fills [k] [] (hypothetical (let_dia (pair_poss (S k) 0)) k
       (it_of_wolf E wolf human enter f)) /\
    forall d, proj1_sig (it_of_wolf E wolf human enter f d) =
              proj1_sig (proj1_sig d).
End Slot.

Definition invariant_statement : Prop :=
  forall ext depth m, forms ext depth m ->
  forall k, free_psi (depth + k) m -> In k ext.
Definition extraction_statement : Prop :=
  forall ext k, (exists m, extracts ext m k) <-> In k ext.

(* IMB pp. 17-18 Figs. 2 and 3, external name 0 versus bound name 0. *)
Example fig2_free : free_psi 0 (let_dia (pair_poss 1 0)).
Proof. reflexivity. Qed.
Example fig3_package : forms [] 0 (let_dia (pair_poss 0 0)).
Proof. constructor. constructor. left; auto. auto. Qed.
Example fig3_no_escape : forall k, ~ free_psi k (let_dia (pair_poss 0 0)).
Proof. intros k; simpl; discriminate. Qed.
Example ordinary_search : search [evidence; entity] = [1].
Proof. reflexivity. Qed.
