From Coq Require Import QArith List.
Require Import TopoiSpec.
Require ttr.TTR ttr.TTR_Model.
Section Factorisation.
Context {D B P H O : Type} (m:TTR_Model.model D B P).
Theorem factor : @factor_statement D B P H O m.
Proof.
  intro L. split.
  - intro h.
    exists (fun i e o => exists a, eqext (den m a) e /\ L i a o).
    split.
    + intros i e f ef o. split; intros [a [ha hl]]; exists a;
        split; [intros r v|assumption|intros r v|assumption].
      * rewrite <- (ef r v). exact (ha r v).
      * rewrite (ef r v). exact (ha r v).
    + intros i a o. split.
      * intro hl. exists a. split; [intros r v; reflexivity|exact hl].
      * intros [b [hb hl]]. exact (proj1 (h i b a hb o) hl).
  - intros [G [ge gl]] i a b ab o.
    rewrite (gl i a o), (gl i b o). apply ge. exact ab.
Qed.
End Factorisation.

Theorem paths {D B P H} (m:TTR_Model.model D B P) (L:H->TTR.ty B P->TTR.ty B P->Prop) :
  closure_statement L m.
Proof.
  intro stableL. apply (proj1 (factor m (infer L))).
  intros h a b same z. split; intro hz; destruct hz as [u hu|u v hu hv].
  - apply once. apply (stableL h a b same). assumption.
  - eapply more; [apply (proj1 (stableL h a b same u)); exact hu|exact hv].
  - apply once. apply (stableL h a b same). assumption.
  - eapply more; [apply (proj2 (stableL h a b same u)); exact hu|exact hv].
Qed.

Theorem exactly_triggered h a b :
  infer trigger h a b <-> a = source /\ b = msg (goal h).
Proof.
  split.
  - intro h0. induction h0 as [a z Hz|a u v Hu Hv ih].
    + exact Hz.
    + destruct Hu as [-> ->]. destruct ih as [H _]. discriminate.
  - intro e. apply once. exact e.
Qed.
Theorem different_hearers : divide_statement.
Proof.
  unfold divide_statement. repeat rewrite exactly_triggered.
  cbv [msg goal]. intuition discriminate.
Qed.
Theorem coextensive_substitution_fails : failure_statement.
Proof.
  intro h. pose proof (proj2 (factor M (infer trigger)) h) as inv.
  destruct TTR_Model.Countermodels.coextension_does_not_identify_types as [e ne].
  pose proof (proj1 (inv Bhear source alternate e (msg true))
                   (proj1 different_hearers)) as t.
  apply exactly_triggered in t. destruct t as [contra _]. discriminate.
Qed.
Theorem extension_only_control : control_statement.
Proof.
  apply paths. intros h a b e z. unfold control,TTR_Model.inhabited_at.
  split; intros [[v hv] hz]; split; try assumption; exists v; apply e; assumption.
Qed.
Theorem control_used : infer control Bhear source (msg true) /\
                        infer control Bhear alternate (msg true).
Proof.
  split; apply once; split; try reflexivity; exists (TTR.VBase true); exact I.
Qed.
Theorem intended_only : optimal_statement.
Proof. intros [] []; vm_compute; intuition discriminate. Qed.
Theorem common_bound : common_statement.
Proof. intros []; vm_compute; discriminate. Qed.
