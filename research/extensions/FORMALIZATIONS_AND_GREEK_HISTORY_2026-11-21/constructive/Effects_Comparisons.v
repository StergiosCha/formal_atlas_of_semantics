(* Two comparisons between existing interfaces. Charlow 2014,
   definitions 2.29, 2.31 and 2.34 (pp. 45-47); de Groote 2006, section 2,
   eq. (3), and section 3, pp. 3-4; Giorgolo and Asudeh's lexical table
   as implemented in Semantic_Monads. The maps and comparisons are ours. *)
From Coq Require Import List Bool.
Require model_theoretic.Exceptional_Scope model_theoretic.Semantic_Monads.
Require DeGroote_Discourse_spec Attitudes_Proofs.
Import ListNotations.
Module C := Exceptional_Scope.
Module D := DeGroote_Discourse_spec.DeGroote_Discourse.
Module G := Semantic_Monads.OpacityModel.

(* Observe the resulting stack and forget the returned value. *)
Definition observe {E A} (m : C.M E A) : D.discourse (list E) :=
  fun input k => exists x output, m input (x, output) /\ k output.

Theorem value_independent_sequencing : forall E A B (m : C.M E A)
    (n : C.M E B) s k,
  observe (C.bind m (fun _ => n)) s k <->
  D.follow (observe m) (observe n) s k.
Proof.
  intros E A B m n s k. split.
  - intros [y [v [[x [u [hm hn]]] hk]]].
    exists x,u. split; [exact hm|]. exists y,v. split; assumption.
  - intros [x [u [hm [y [v [hn hk]]]]]].
    exists y,v. split; [| exact hk]. exists x,u. split; assumption.
Qed.

(* Two pure values have identical stack observations until the next
   computation makes use of the returned value. *)
Definition require_true (b : bool) : C.M bool unit :=
  fun s r => b = true /\ r = (tt, s).

Example returning_a_value_can_matter :
  (forall s k, observe (@C.eta bool bool true) s k <->
               observe (@C.eta bool bool false) s k) /\
  observe (C.bind (C.eta true) require_true) [] (fun _ => True) /\
  ~ observe (C.bind (C.eta false) require_true) [] (fun _ => True).
Proof.
  split.
  - intros s k. split; intros [x [u [eq hk]]]; inversion eq; subst.
    + exists false,s. split; [reflexivity|assumption].
    + exists true,s. split; [reflexivity|assumption].
  - split.
    + exists tt,[]. split; [|exact I]. exists true,[]. repeat split.
    + intros [y [v [[x [u [hp [is_true _]]]] _]]].
      inversion hp; subst. discriminate.
Qed.

Example stack_order_matters_for_the_pronoun :
  (forall b, In b [true;false] <-> In b [false;true]) /\
  C.pro bool [true;false] (true, [true;false]) /\
  ~ C.pro bool [false;true] (true, [false;true]).
Proof.
  split; [intros []; cbn; tauto |]. split.
  - exists true. split; reflexivity.
  - intros [x [hd pair]]. inversion hd; subst. discriminate.
Qed.

(* Factor the report that Mary Jane loves the bearer of a name, first
   through the subject's evaluation of the name, then try projecting it
   to its value at the speaker's index. *)
Definition name := Semantic_Monads.M G.GA G.Ent.
Definition loved (n : name) := G.love G.L0 n G.mj G.sigma = true.

Theorem perspective_preserved :
  exists H : G.Ent -> Prop, forall n : name,
    loved n <-> H (n (G.kappa G.mj)).
Proof. exists (fun x => G.L0 G.mj x = true). intro n. apply iff_refl. Qed.

Theorem speaker_reference_loses_the_report :
  ~ exists H : G.Ent -> Prop, forall n : name, loved n <-> H (n G.sigma).
Proof.
  intro factors. pose proof
    (Attitudes_Proofs.factorization_respects_identified_contents name G.Ent
     (fun n => n G.sigma) loved factors
     (Semantic_Monads.unit G.GA G.pp) G.spiderman
     (eq_sym G.coreferring_at_sigma)) as same.
  pose proof (proj1 same eq_refl) as impossible. discriminate.
Qed.

Print Assumptions value_independent_sequencing.
Print Assumptions returning_a_value_can_matter.
Print Assumptions stack_order_matters_for_the_pronoun.
Print Assumptions perspective_preserved.
Print Assumptions speaker_reference_loses_the_report.
