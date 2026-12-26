(* Scratch probes for the statements and source fragments in ModalDTSSpec. *)
Require Import List Arith Lia.
Require Import mtt_ranta.DTS_Resolution ModalDTSSpec.
Import ListNotations.

Theorem free_is_available : invariant_statement.
Proof.
  intros ext depth m H. induction H as [depth s x Hs Hx|depth m H IH].
  - intros k Hfree. simpl in Hfree.
    destruct Hs as [Hlt|[j [Heq Hin]]].
    + lia.
    + replace k with j by lia. exact Hin.
  - intros k Hfree. apply IH. exact Hfree.
Qed.

(* IMB Fig. 2, letting the external variable cross the binder. *)
Lemma figure_two : forall ext k, In k ext ->
  extracts ext (let_dia (pair_poss (S k) 0)) k.
Proof.
  intros ext k Hin. constructor.
  - constructor. constructor.
    + right. exists k. split; auto.
    + auto.
  - reflexivity.
Qed.

Theorem extraction_exact : extraction_statement.
Proof.
  intros ext k. split.
  - intros [m H]. destruct H as [m k Hform Hfree].
    exact (free_is_available ext 0 m Hform k Hfree).
  - intro H. eexists. apply figure_two. exact H.
Qed.

Section Proofs.
Variable E : Type.
Variable wolf human enter : E -> Prop.

Theorem resolution_exact : resolution_statement E wolf human enter.
Proof.
  intros ext G. split.
  - intros [t H]. induction H as [n Hn|m k f Hm].
    + left. exists n. apply search_exact. exact Hn.
    + right. split.
      * exists k. apply extraction_exact. exists m. exact Hm.
      * exact f.
  - intros [[n Hn]|[[k Hk] f]].
    + eexists. apply ordinary_ref. apply search_exact. exact Hn.
    + eexists. apply wolf_ref with (f:=f). apply figure_two. exact Hk.
Qed.

Theorem no_unmodalised_resolution : blocked_statement E wolf human enter.
Proof.
  intros G Hempty t H.
  destruct (proj1 (resolution_exact [] G) (ex_intro _ t H))
    as [[n Hn]|[[k Hk] _]].
  - rewrite Hempty in Hn. exact Hn.
  - exact Hk.
Qed.

Theorem shared_resolution : positive_statement E wolf human enter.
Proof.
  intros f k. split.
  - apply wolf_ref. apply figure_two. simpl. auto.
  - intros d. reflexivity.
Qed.
End Proofs.

(* Our finite interpretation. true is an entering wolf, false a human. *)
Definition is_wolf (x : bool) := x = true.
Definition is_human (x : bool) := x = false.
Definition enters (_ : bool) := True.
Lemma wolf_nonhuman : forall x, is_wolf x -> ~ is_human x.
Proof. unfold is_wolf, is_human. intros x ->. discriminate. Qed.
Definition witness : arrival bool is_wolf enters :=
  exist _ (exist is_wolf true eq_refl) I.
Example positive_test :
  fills bool is_wolf is_human enters [0] []
    (hypothetical _ _ _ _ (let_dia (pair_poss 1 0)) 0
       (it_of_wolf _ _ _ _ wolf_nonhuman)) /\
  proj1_sig (it_of_wolf _ _ _ _ wolf_nonhuman witness) = true.
Proof. split. apply wolf_ref. apply figure_two. simpl; auto. reflexivity. Qed.
Example evidence_test : forall t,
  ~ fills bool is_wolf is_human enters [] [evidence] t.
Proof. apply no_unmodalised_resolution. reflexivity. Qed.
Example independent_test :
  fills bool is_wolf is_human enters [] [evidence; entity]
    (ordinary _ _ _ _ 1).
Proof. constructor. reflexivity. Qed.
Example wrong_name_test : forall m, ~ extracts [1] m 0.
Proof.
  intros m H. pose proof (proj1 (extraction_exact [1] 0) (ex_intro _ m H))
    as [Heq|Hfalse]. discriminate. contradiction.
Qed.
Check fig2_free. Print Assumptions fig2_free.
Check fig3_package. Print Assumptions fig3_package.
Check fig3_no_escape. Print Assumptions fig3_no_escape.
Check ordinary_search. Print Assumptions ordinary_search.
Check free_is_available. Print Assumptions free_is_available.
Check figure_two. Print Assumptions figure_two.
Check extraction_exact. Print Assumptions extraction_exact.
Check resolution_exact. Print Assumptions resolution_exact.
Check no_unmodalised_resolution. Print Assumptions no_unmodalised_resolution.
Check shared_resolution. Print Assumptions shared_resolution.
Check wolf_nonhuman. Print Assumptions wolf_nonhuman.
Check positive_test. Print Assumptions positive_test.
Check evidence_test. Print Assumptions evidence_test.
Check independent_test. Print Assumptions independent_test.
Check wrong_name_test. Print Assumptions wrong_name_test.

(* Removing the free-variable guard would admit the bound-only package.
   This separates possibility formation from successful slot resolution. *)
Example figure_three :
  (exists p, forms [] 0 p) /\
  ~ (exists t, fills bool is_wolf is_human enters [] [] t).
Proof.
  split.
  - eexists. exact fig3_package.
  - intros [t H]. exact (no_unmodalised_resolution _ _ _ _ [] eq_refl t H).
Qed.
Check figure_three. Print Assumptions figure_three.
