(* Chatzikyriakidis and Luo (2015), Using Signatures in Type Theory to
   Represent Situations, author copy pp.5,7-8. Our test language and
   interpretation conditions are additional to Examples 1-2. *)
From Coq Require Import List.
Require mtt_ranta.MTT.
Import ListNotations.

(* p.8, (3). Explicit lifting replaces implicit coercion insertion. *)
Local Unset Automatic Proposition Inductives.
Inductive singleton {A:Type} (a:A) : Type := star.
Definition xi {A:Type} (a:A) (_:singleton a) := a.
Definition manifestation_statement :=
  forall (A B:Type) (a:A) (u:singleton a) (k:A -> B) (P:B -> Type),
    P (MTT.sub_comp (singleton a) A B (xi a) k u) = P (k a).

Section Language.
Context {N V:Type}.
Inductive term (X:Type) : Type :=
| nm (n:N) | vr (x:X).
Arguments nm {X}.
Arguments vr {X}.
Inductive formula : Type -> Type :=
| bot {X} : formula X
| atom {X} (v:V) (t:term X) : formula X
| eqt {X} (s t:term X) : formula X
| both {X} (p q:formula X) : formula X
| either {X} (p q:formula X) : formula X
| implies {X} (p q:formula X) : formula X
| all {X} (p:formula (option X)) : formula X
| exs {X} (p:formula (option X)) : formula X.
Definition sentence := formula Empty_set.
Definition extend {A X:Type} (rho:X->A) (a:A) (x:option X) :=
  match x with None => a | Some i => rho i end.
Definition empty_env {A:Type} (x:Empty_set) : A := match x with end.
Section Evaluation.
Context {A:Type} (den:N->A) (lex:V->A->Prop).
Definition value {X} (rho:X->A) (t:term X) :=
  match t with nm n => den n | vr i => rho i end.
Fixpoint holds {X} (p:formula X) : (X->A) -> Prop :=
  match p in formula Y return (Y->A) -> Prop with
  | bot => fun _ => False
  | atom v t => fun rho => lex v (value rho t)
  | eqt s t => fun rho => value rho s = value rho t
  | both q r => fun rho => holds q rho /\ holds r rho
  | either q r => fun rho => holds q rho \/ holds r rho
  | implies q r => fun rho => holds q rho -> holds r rho
  | all q => fun rho => MTT.every A (fun a => holds q (extend rho a))
  | exs q => fun rho => MTT.some A (fun a => holds q (extend rho a))
  end.
Definition true_in (p:sentence) := holds p empty_env.
End Evaluation.
Fixpoint named (ns:list N) : formula (option Empty_set) :=
 match ns with
 | [] => bot
 | n::rest => either (eqt (vr None) (nm n)) (named rest)
 end.
Definition closed_domain ns : sentence := all (named ns).
Context {A:Type} (base:V->N->Prop) (den:N->A) (lex:V->A->Prop).
Definition matches := forall v n, base v n <-> MTT.pred_lift N A den (lex v) n.
Definition distinct := forall i j, den i=den j -> i=j.
Definition exhaustive := forall a, MTT.in_prop N A den a.
Definition agrees := forall p:sentence, true_in (fun i=>i) base p <-> true_in den lex p.
Definition preservation_statement := matches -> distinct -> exhaustive ->
  forall X (p:formula X) (rho:X->N) (eta:X->A),
  (forall i, eta i = den (rho i)) ->
  (holds (fun i=>i) base p rho <-> holds den lex p eta).
Definition exact_statement := forall ns, (forall n:N, In n ns) ->
  (agrees <-> matches /\ distinct /\ exhaustive).
End Language.
Arguments nm {N X}.
Arguments vr {N X}.
Arguments eqt {N V X}.
Arguments atom {N V X}.
Arguments all {N V X}.
Arguments implies {N V X}.

Module Club.
(* Example 2 (4), p.8 *)
Inductive person := John | Paul | George | Ringo | Brian | Bob.
Inductive verb := Beatle | Guitar.
Definition names := [John; Paul; George; Ringo; Brian; Bob].
Definition table v n : Prop :=
 match n with
 | John | Paul | George => True
 | Ringo => match v with Beatle => True | Guitar => False end
 | Brian | Bob => False
 end.
Definition collapse n := match n with Paul=>John | _=>n end.
Definition plus (v:verb) (a:option person) : Prop :=
 match a with Some n=> table v n | None=> v=Beatle end.
Definition test : @sentence person verb := all (implies (atom Guitar (vr None)) (atom Beatle (vr None))).
Definition only_ringo : @sentence person verb := all (implies (atom Beatle (vr None))
   (either (atom Guitar (vr None)) (eqt (vr None) (nm Ringo)))).
Definition controls_statement :=
  matches table collapse table /\ ~ distinct collapse /\ ~ agrees table collapse table /\
  matches table (@Some person) plus /\ distinct (@Some person) /\
  true_in (fun n=>n) table only_ringo /\ ~ true_in Some plus only_ringo /\
  ~ agrees table (@Some person) plus.
Example john_guitar : table Guitar John.
Proof. exact I. Qed.
Example bob_not_beatle : ~ table Beatle Bob.
Proof. exact (fun h=>h). Qed.
End Club.

(* Our isolated failure of injectivity: unlike Club.collapse, this map
   reaches every target person. John and Paul share all printed unary
   facts, so identifying them preserves the entire lexical table. *)
Module FivePerson.
Inductive person := JohnPaul | George5 | Ringo5 | Brian5 | Bob5.
Definition quotient (n:Club.person) : person :=
 match n with
 | Club.John | Club.Paul => JohnPaul
 | Club.George => George5 | Club.Ringo => Ringo5
 | Club.Brian => Brian5 | Club.Bob => Bob5
 end.
Definition table (v:Club.verb) (n:person) : Prop :=
 match n with
 | JohnPaul | George5 => True
 | Ringo5 => match v with Club.Beatle => True | Club.Guitar => False end
 | Brian5 | Bob5 => False
 end.
Definition john_is_paul : @sentence Club.person Club.verb :=
 eqt (nm Club.John) (nm Club.Paul).
Definition injectivity_control_statement : Prop :=
 matches Club.table quotient table /\ exhaustive quotient /\
 ~ distinct quotient /\ ~ agrees Club.table quotient table /\
 ~ true_in (fun n=>n) Club.table john_is_paul /\
 true_in quotient table john_is_paul.
End FivePerson.
