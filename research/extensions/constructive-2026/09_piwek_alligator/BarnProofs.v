(* Scratch proofs for BarnSpec. *)
Require Import List BarnSpec.
Require mtt_ranta.Ranta.
Import ListNotations.
Set Implicit Arguments.

(* Figure 1b p.5. Its dn_pr is here instantiated just at u. *)
Definition prefix (p q u : Prop) (a1 : p -> u) (a2 : q -> u)
    (a3 : encoded p q) : ~ ~ u :=
  fun X => X (a2 (a3 (fun Y => X (a1 Y)))).
Definition figure_one (p q u : Prop) (dn_u : stable u)
    (a1 : p -> u) (a2 : q -> u) (a3 : encoded p q) : u :=
  dn_u (prefix a1 a2 a3).

Theorem stability_exact : stability_statement.
Proof.
  intro u. split.
  - intros H NN. apply (H u False (fun x => x) (fun e => False_rect u e)).
    exact NN.
  - intros H p q a1 a2 a3. exact (figure_one H a1 a2 a3).
Qed.

Theorem decidable_route : decidable_statement.
Proof.
  intros p q u [yes|no] a1 a2 a3.
  - exact (a1 yes).
  - exact (a2 (a3 no)).
Qed.

(* Our semantic argument for the calculus defined in BarnSpec. *)
Section Sound.
Variables P Q U : bool -> Prop.
Local Notation F := (forces P Q U).
Lemma persistence : increasing P -> increasing Q -> increasing U ->
  forall a w v, future w v -> F w a -> F v a.
Proof.
  intros Hp Hq Hu a w v E H. destruct a; simpl in *.
  - exact (Hp w v E H).
  - exact (Hq w v E H).
  - exact (Hu w v E H).
  - exact H.
  - intros z J. apply H. intro Hw. apply J. apply E. exact Hw.
Qed.

Theorem sound : soundness_statement P Q U.
Proof.
  intros Hp Hq Hu G a D. induction D as
    [G a Hin|G a b D IH|G a b D1 IH1 D2 IH2|G a D IH].
  - intros w H. apply H. exact Hin.
  - intros w H v E A. apply IH. intros c [<-|Hin].
    + exact A.
    + exact (@persistence Hp Hq Hu c w v E (H c Hin)).
  - intros w H. exact (IH1 w H w (fun e => e) (IH2 w H)).
  - intros w H. exfalso. exact (IH w H).
Qed.
End Sound.

(* Both saw and thing become forced at the successor. No world
   forces drill, and no world forces neg saw, including the root. *)
Definition later (w : bool) := w = true.
Definition never (_ : bool) := False.
Lemma context_at_root :
  forall b, In b background -> forces later never later false b.
Proof.
  intros b [<-|[<-|[<-|[]]]]; simpl.
  - intros v _ H. exact H.
  - intros v _ H. exfalso. exact H.
  - intros v _ H. exact (H true (fun _ => eq_refl) eq_refl).
Qed.

Theorem no_plain_proof : ~ derives background thing.
Proof.
  intro H.
  assert (L : increasing later) by (intros w v E; exact E).
  assert (N : increasing never) by (intros w v _ Hn; exact Hn).
  pose proof (@sound later never later L N L background thing H false context_at_root)
    as K. discriminate K.
Qed.

(* Formal derivation of the prefix, allowing other assumptions. *)
Lemma derive_prefix : forall G, incl background G ->
  derives G (neg (neg thing)).
Proof.
  intros G H. apply intro_arrow.
  eapply apply_arrow with (a:=thing).
  - apply given. left. reflexivity.
  - eapply apply_arrow with (a:=drill).
    + apply given. right. apply H. simpl. auto.
    + eapply apply_arrow with (a:=neg saw).
      * apply given. right. apply H. simpl. auto.
      * apply intro_arrow. eapply apply_arrow with (a:=thing).
        -- apply given. right. left. reflexivity.
        -- eapply apply_arrow with (a:=saw).
           ++ apply given. right. right. apply H. simpl. auto.
           ++ apply given. left. reflexivity.
Qed.

Theorem boundary : boundary_statement.
Proof.
  split. apply derive_prefix. apply incl_refl.
  split. exact no_plain_proof.
  eapply apply_arrow with (a:=neg (neg thing)).
  - apply given. left. reflexivity.
  - apply derive_prefix. intros a H. right. exact H.
Qed.

(* The witness comparison uses Ranta's proof-relevant sums. *)
Section Identity.
Context {E : Type}.
Variables S D : E -> Type.
Definition pack (t : tools S D) : identified S D :=
  match t with
  | inl z => existT _ (projT1 z) (inl (projT2 z))
  | inr z => existT _ (projT1 z) (inr (projT2 z))
  end.
Definition unpack (z : identified S D) : tools S D :=
  match projT2 z with
  | inl p => inl (existT S (projT1 z) p)
  | inr q => inr (existT D (projT1 z) q)
  end.

Theorem refinement : refinement_statement S D.
Proof.
  exists pack, unpack. split.
  - intros [[x p]|[x q]]; reflexivity.
  - split.
    + intros [x [p|q]]; reflexivity.
    + split; intros [x e]; reflexivity.
Defined.
End Identity.

Example recover_entities :
  projT1 (pack red) = red_saw /\ projT1 (pack green) = green_drill.
Proof. split; reflexivity. Qed.
Example branch_insufficient :
  ~ exists resolve : bool -> tool,
    forall t : tools IsSaw IsDrill, resolve (branch t) = projT1 (pack t).
Proof.
  intros [resolve H].
  pose proof (H red) as R. pose proof (H blue) as B.
  change (resolve true = red_saw) in R.
  change (resolve true = blue_saw) in B. congruence.
Qed.
Check same_branch. Print Assumptions same_branch.
Check distinct_branch. Print Assumptions distinct_branch.
Check prefix. Print Assumptions prefix.
Check figure_one. Print Assumptions figure_one.
Check stability_exact. Print Assumptions stability_exact.
Check decidable_route. Print Assumptions decidable_route.
Check persistence. Print Assumptions persistence.
Check sound. Print Assumptions sound.
Check context_at_root. Print Assumptions context_at_root.
Check no_plain_proof. Print Assumptions no_plain_proof.
Check derive_prefix. Print Assumptions derive_prefix.
Check boundary. Print Assumptions boundary.
Check pack. Print Assumptions pack.
Check unpack. Print Assumptions unpack.
Check refinement. Print Assumptions refinement.
Check recover_entities. Print Assumptions recover_entities.
Check branch_insufficient. Print Assumptions branch_insufficient.
