Require Import GapsSpec type_logical.Lambek_Count.
From Coq Require Import List Bool.
Import ListNotations.
(* The directional clause requires the verb resource precisely once.
   Counting the complement atom loc already detects these two invalid forms. *)
Theorem verb_balance : linear_statement.
Proof.
 split; intros [d]; pose proof (count_invariant sort_dec _ _ _ d loc) as h;
   vm_compute in h; discriminate.
Qed.

(* The same syntax drives both interpretations. Entry meanings do not
   stipulate either sentence reading. The typed derivations compute them. *)
Theorem lexical_reductions : forall W E L who wh live mu,
  @reductions_statement W E L who wh live mu.
Proof. intros. split; [|split]; intros; reflexivity. Qed.
Theorem scope_entailment : entails_statement.
Proof.
  intros W E L who wh live R w h.
  destruct (lexical_reductions W E L who wh live (cannot R)) as [_ [hi lo]].
  apply (proj2 (hi w)). apply (proj1 (lo w)) in h.
  intros [u [acc [p q]]]. apply (proj1 h). exists u. auto.
Qed.
Theorem different : separation_statement.
Proof.
  change ((~ exists v, True /\ (separate true true v /\ separate false false v)) /\
        ~ ((~ exists v, True /\ separate true true v) /\
           (~ exists v, True /\ separate false false v))).
  split.
  - intros [v [_ [[_ ht] [_ hf]]]]. congruence.
  - intros [h _]. apply h. exists true. repeat split.
Qed.
Example agreement_with_access :
 let live := fun (_ _ _:bool) => False in
 let eval := read_tree (fun b=>b) (fun b=>b) live (cannot see_all) in
 eval wide true /\ eval distributed true.
Proof.
  change ((~ exists v:bool, True /\ (False /\ False)) /\
    ((~ exists v:bool, True /\ False) /\ (~ exists v:bool, True /\ False))).
  firstorder.
Qed.

Theorem converse_exact : converse_statement.
Proof.
  intros W R w. split.
  - intros hyp u h.
    specialize (hyp (fun _ x _ => x = true)).
    change ((~ exists v, R w v /\ true = true /\ false = true) ->
         (~ exists v, R w v /\ true = true) /\
         (~ exists v, R w v /\ false = true)) in hyp.
    assert (wideH : ~ exists v, R w v /\ true = true /\ false = true).
    { intros [v [_ [_ e]]]. discriminate. }
    apply (proj1 (hyp wideH)). exists u. auto.
  - intros none l. cbv zeta. intros _.
    change ((~ exists v, R w v /\ l true true v) /\
            (~ exists v, R w v /\ l false false v)).
    split; intros [v [h _]]; exact (none v h).
Qed.
