(* Tomita, Matsubara, Daido & Bekki 2025, ACL 2025.brigap-1.1,
   sec.3.2-3.3 pp.2-3: forward Sigma elimination, bounded backward search,
   proof-carrying yes/no vs unknown. Our certified propositional fragment,
   NOT the authors' Wani implementation or an unrestricted DTT prover. *)
From Coq Require Import List Arith Bool.
Require Import mtt_ranta.DTS mtt_ranta.DTS_Resolution.
Import ListNotations.
Inductive formula := atom (n:nat) | bottom | both (a b:formula) | arrow (a b:formula).
Definition formula_eq_dec : forall a b:formula, {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Inductive proofterm := hyp (n:nat) | pair (a b:proofterm)
 | first (a:proofterm) | second (a:proofterm) | lam (body:proofterm)
 | app (f a:proofterm).
Inductive derives (G:list formula) : proofterm -> formula -> Prop :=
 | d_hyp : forall n A, nth_error G n=Some A -> derives G (hyp n) A
 | d_pair : forall t u A B, derives G t A -> derives G u B -> derives G (pair t u) (both A B)
 | d_first : forall t A B, derives G t (both A B) -> derives G (first t) A
 | d_second : forall t A B, derives G t (both A B) -> derives G (second t) B
 | d_lam : forall t A B, derives (A::G) t B -> derives G (lam t) (arrow A B)
 | d_app : forall t u A B, derives G t (arrow A B) -> derives G u A -> derives G (app t u) B.

(* Forward saturation of product hypotheses with actual projection terms. *)
Fixpoint decompose (A:formula) (t:proofterm) : list (formula*proofterm) :=
 (A,t) :: match A with both B C => decompose B (first t) ++ decompose C (second t) | _ => [] end.
Fixpoint facts_from (G:list formula) (n:nat) :=
 match G with []=>[] | A::rest => decompose A (hyp n) ++ facts_from rest (S n) end.
Definition facts G := facts_from G 0.
Fixpoint find_fact (A:formula) (fs:list (formula*proofterm)) : option proofterm :=
 match fs with []=>None | (B,t)::rest => if formula_eq_dec A B then Some t else find_fact A rest end.
Fixpoint try_arrows (query:formula->option proofterm) (A:formula)
 (fs:list (formula*proofterm)) : option proofterm :=
 match fs with []=>None | (arrow B C,t)::rest =>
   if formula_eq_dec A C then match query B with Some u=>Some (app t u) | None=>try_arrows query A rest end
   else try_arrows query A rest
 | _::rest => try_arrows query A rest end.
Fixpoint search (fuel:nat) (G:list formula) (A:formula) : option proofterm :=
 match fuel with 0=>None | S k =>
 match find_fact A (facts G) with Some t=>Some t | None=>
 match A with
 | both B C => match search k G B, search k G C with Some t,Some u=>Some(pair t u)|_,_=>None end
 | arrow B C => option_map lam (search k (B::G) C)
 | _ => try_arrows (search k G) A (facts G)
 end end end.
Inductive verdict := Yes (certificate:proofterm) | No (certificate:proofterm) | Unknown.
Definition judge fuel G H := match search fuel G H with
 | Some t=>Yes t | None => match search fuel G (arrow H bottom) with Some t=>No t | None=>Unknown end end.
Definition consistent G := forall t, ~ derives G t bottom.
Definition search_sound_statement : Prop := forall fuel G A t,
 search fuel G A=Some t -> derives G t A.
Definition labels_sound_statement : Prop := forall fuel G A t,
 (judge fuel G A=Yes t -> derives G t A) /\
 (judge fuel G A=No t -> derives G t (arrow A bottom)).
Definition exclusivity_statement : Prop := forall G A,
 consistent G -> ~ ((exists t, derives G t A) /\ (exists t, derives G t (arrow A bottom))).

Section Meaning.
Variable lexical : nat -> Type.
(* Sigma conjunction uses the existing DTS context-passing constructor.
   The second component is proof-independent in this restricted fragment. *)
Fixpoint meaning (A:formula) : Type := match A with
 | atom n=>lexical n | bottom=>Empty_set
 | both B C => DTS.PredicateDTS.dynamic_and unit (fun _=>meaning B) (fun _=>meaning C) tt
 | arrow B C => meaning B -> meaning C end.
Fixpoint environment (G:list formula) : Type := match G with
 | []=>unit | A::rest=>(meaning A * environment rest)%type end.
Definition realization_statement : Prop := forall G A t,
 derives G t A -> inhabited (DTS.resolution (environment G) (meaning A)).
Definition model_consistency_statement : Prop := forall G,
 inhabited (environment G) -> consistent G.
End Meaning.

(* Our mini-discourses: propositions p,q,r stand for fully resolved clauses.
   Lexical implication is an explicit premise; no world knowledge is hidden. *)
Definition P := atom 0.
Definition Q := atom 1.
Definition R := atom 2.
Definition chain := [arrow P Q; arrow Q R; P].
Example shallow_unknown : judge 1 chain R=Unknown.
Proof. reflexivity. Qed.
Example deeper_yes : judge 3 chain R=Yes (app (hyp 1) (app (hyp 0) (hyp 2))).
Proof. reflexivity. Qed.
Example sigma_forward : judge 1 [both P (both Q R)] R=Yes (second (second (hyp 0))).
Proof. reflexivity. Qed.
Example certified_no : judge 1 [arrow P bottom] P=No (hyp 0).
Proof. reflexivity. Qed.
Example implication_intro : search 2 [] (arrow P P)=Some (lam (hyp 0)).
Proof. reflexivity. Qed.
Example both_intro : search 2 [P;Q] (both P Q)=Some(pair(hyp 0)(hyp 1)).
Proof. reflexivity. Qed.
Example unrelated_unknown : judge 4 [P] Q=Unknown.
Proof. reflexivity. Qed.
Definition timeout_not_refutation_statement : Prop :=
 judge 1 chain R=Unknown /\ exists t, derives chain t R.
Definition inconsistent_both_statement : Prop :=
 exists t u, derives [P;arrow P bottom] t P /\ derives [P;arrow P bottom] u (arrow P bottom).
(* JSeM ID703 Table 1 p.4 abstracts to independent resolved propositions:
   Taro scolded Hanako does not supply proof that Taro was scolded. We do
   not reconstruct the Japanese parse or lexical argument structure. *)
Definition forward_complete_statement : Prop := forall G A t k,
 In (A,t) (facts G) -> exists u, search (S k) G A=Some u.
Definition independent_control_statement : Prop :=
 (forall t, ~ derives [P] t Q) /\
 (forall t, ~ derives [P] t (arrow Q bottom)).
Definition without_Q (n:nat) : Type := if Nat.eqb n 1 then Empty_set else unit.
Definition all_true (_:nat) : Type := unit.
