(* Education hook (handover section 9, RSA): the controlled edit, evaluated.
   Scratch file compiled in the A4 clone only.  The unedited RSA.v is imported;
   the edited prior and the edited cost table are instantiated side by side. *)
From Coq Require Import QArith Qreduction Lqa Lia List Bool.
Require Import probabilistic.RSA.
Import QSum Dist ListNotations.
Import ScalarImplicature.
Open Scope Q_scope.

(* Baseline, as proved in RSA.v. *)
Check scalar_L1_values.
Check scalar_alpha4.
Check scalar_L0_values.
Check scalar_implicature_any_alpha.

(* EDIT 1: the prior.  prior3 = 1/3 everywhere  becomes  1/10, 1/10, 8/10. *)
Definition prior3' (w : W3) : Q := match w with w0 => 1 # 10 | w1 => 1 # 10 | w2 => 8 # 10 end.
Definition L0e' := L0 W3 U3 ws3 meaning3 prior3'.
Definition S1a' (a : nat) := S1 W3 U3 ws3 us3 meaning3 prior3' costw3 a.
Definition L1a' (a : nat) := L1 W3 U3 ws3 us3 meaning3 prior3' costw3 a.

Example edit1_L0 : L0e' usome w1 == 1 # 9 /\ L0e' usome w2 == 8 # 9.
Proof. split; vm_compute; reflexivity. Qed.
Example edit1_L1_alpha1 :
  L1a' 1 usome w1 == 17 # 81 /\ L1a' 1 usome w2 == 64 # 81 /\ L1a' 1 usome w0 == 0.
Proof. repeat split; vm_compute; reflexivity. Qed.
Eval vm_compute in (Qred (L1a' 4 usome w1), Qred (L1a' 4 usome w2)).
Example edit1_L1_alpha4 :
  L1a' 4 usome w1 == 10657 # 43425 /\ L1a' 4 usome w2 == 32768 # 43425.
Proof. split; vm_compute; reflexivity. Qed.

(* The conclusion of scalar_implicature_any_alpha is now false at alpha 1 and 4,
   and at every alpha up to 16; it returns at alpha 17. *)
Example edit1_implicature_reversed :
  L1a' 1 usome w1 < L1a' 1 usome w2 /\ L1a' 4 usome w1 < L1a' 4 usome w2
  /\ L1a' 16 usome w1 < L1a' 16 usome w2 /\ L1a' 17 usome w2 < L1a' 17 usome w1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The hypothesis that fails: the lifting lemma L1_order_from_S1 asks for equal
   priors on the two worlds compared; size_principle and L0_uniform_card ask
   for a uniform prior. *)
Example edit1_hypotheses_fail :
  ~ prior3' w1 == prior3' w2 /\ ~ uniform_prior W3 ws3 prior3'.
Proof.
  split.
  - vm_compute. discriminate.
  - intros H. assert (H12 := H w1 w2 (or_intror (or_introl eq_refl))
                               (or_intror (or_intror (or_introl eq_refl)))).
    vm_compute in H12. discriminate H12.
Qed.

(* What survives the edit: the speaker side (its hypotheses mention no prior
   equality), the distribution and support theorems (the prior is still
   positive and sums to 1), and the shift relative to the literal listener. *)
Example edit1_what_survives :
  S1a' 1 w2 usome < S1a' 1 w2 uall                      (* speaker still prefers "all" at w2 *)
  /\ S1a' 1 w1 usome == 1
  /\ L1a' 1 usome w1 + L1a' 1 usome w2 + L1a' 1 usome w0 == 1
  /\ L0e' usome w1 < L1a' 1 usome w1                    (* 1/9 < 17/81: still a shift toward w1 *)
  /\ qsum (map prior3' ws3) == 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* EDIT 2 (alternative): an utterance weight.  costw3 = 1 everywhere becomes
   weight 1/100 for "all" (an expensive "all"). *)
Definition costw3' (u : U3) : Q := match u with uall => 1 # 100 | _ => 1 end.
Definition S1c (a : nat) := S1 W3 U3 ws3 us3 meaning3 prior3 costw3' a.
Definition L1c (a : nat) := L1 W3 U3 ws3 us3 meaning3 prior3 costw3' a.
Eval vm_compute in (Qred (L1c 1 usome w1), Qred (L1c 1 usome w2), Qred (S1c 1 w2 usome), Qred (S1c 1 w2 uall),
                    Qred (L1c 4 usome w1), Qred (L1c 4 usome w2)).
Example edit2_values :
  L1c 1 usome w1 == 51 # 101 /\ L1c 1 usome w2 == 50 # 101
  /\ S1c 1 w2 uall < S1c 1 w2 usome                     (* speaker now prefers "some" at w2 *)
  /\ costw3' uall < costw3' usome                       (* so the hypothesis costw usome <= costw uall
                                                           of S1_strictly_more_specific fails *)
  /\ L1c 4 usome w1 == 29 # 54 /\ L1c 4 usome w2 == 25 # 54.
Proof. repeat split; vm_compute; reflexivity. Qed.
