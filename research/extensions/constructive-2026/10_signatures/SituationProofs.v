From Coq Require Import List.
Require Import SituationSpec.
Require mtt_ranta.MTT.
Import ListNotations.
Theorem manifestation : manifestation_statement.
Proof. unfold manifestation_statement; intros; reflexivity. Qed.

Section General.
Context {N V A:Type} (base:V->N->Prop) (den:N->A) (lex:V->A->Prop).

Lemma lifted_term {X} (rho:X->N) (eta:X->A) (t:@term N X)
    (env:forall i, eta i = den (rho i)) :
    value den eta t = den (value (fun n=>n) rho t).
Proof. destruct t; simpl; auto. Qed.

Lemma under_binder {X} (rho:X->N) (eta:X->A) n
    (env:forall i, eta i = den (rho i)) :
   forall i, extend eta (den n) i = den (extend rho n i).
Proof. intros [i|]; simpl; auto. Qed.

Theorem preservation : preservation_statement base den lex.
Proof.
  intros facts inj onto X p. induction p as
     [X|X v t|X s t|X p ip q iq|X p ip q iq|X p ip q iq|X p ih|X p ih];
     intros rho eta env; simpl.
  - tauto.
  - rewrite (lifted_term rho eta t env). apply facts.
  - rewrite (lifted_term rho eta s env), (lifted_term rho eta t env).
    split; [intro e; now rewrite e |apply inj].
  - rewrite (ip rho eta env), (iq rho eta env). tauto.
  - rewrite (ip rho eta env), (iq rho eta env). tauto.
  - rewrite (ip rho eta env), (iq rho eta env). tauto.
  - split.
    + intros h a. destruct (onto a) as [n <-].
      exact (proj1 (ih _ _ (under_binder rho eta n env)) (h n)).
    + intros h n. exact (proj2 (ih _ _ (under_binder rho eta n env)) (h (den n))).
  - unfold MTT.some. split.
    + intros [n h]. exists (den n). exact (proj1 (ih _ _ (under_binder rho eta n env)) h).
    + intros [a h]. destruct (onto a) as [n <-]. exists n.
      exact (proj2 (ih _ _ (under_binder rho eta n env)) h).
Qed.

Lemma name_test (ns:list N) (a:A) :
  holds den lex (named ns) (extend empty_env a) <->
  exists n, In n ns /\ den n = a.
Proof.
  induction ns as [|n ns ih]; simpl.
  - split; [contradiction|intros [i [h _]]; contradiction].
  - rewrite ih. split.
    + intros [eq | [i [mem hit]]].
      * exists n. split; [left|symmetry]; auto.
      * exists i. auto.
    + intros [i [[<-|mem] e]].
      * left; symmetry; assumption.
      * right; exists i; auto.
Qed.
End General.

Theorem exact_criterion {N V A:Type} (base:V->N->Prop) (den:N->A) (lex:V->A->Prop) :
  exact_statement base den lex.
Proof.
  intros ns listed. split.
  - intro agree. split.
    + intros v n. exact (agree (atom v (nm n))).
    + split.
      * intros i j. exact (proj2 (agree (eqt (nm i) (nm j)))).
      * assert (h:true_in (fun n=>n) base (closed_domain ns)).
        { intro n. apply name_test. exists n. auto. }
        pose proof (proj1 (agree (closed_domain ns)) h) as k.
        intro a. destruct (proj1 (name_test den lex ns a) (k a)) as [n [mem e]].
        exists n. exact e.
  - intros [facts [inj onto]] p.
    apply (preservation base den lex facts inj onto Empty_set p empty_env empty_env).
    intros [].
Qed.

Module Cases.
Import Club.
Lemma full_list : forall n, In n names.
Proof. intros []; simpl; auto 8. Qed.
Theorem controls : controls_statement.
Proof.
  assert (collision : ~ distinct collapse).
  { intro h. specialize (h Paul John eq_refl); discriminate. }
  assert (missing : ~ true_in (@Some person) plus only_ringo).
  { intro h. specialize (h None eq_refl). destruct h; discriminate. }
  assert (normal : true_in (fun n=>n) table only_ringo).
  { intros []; simpl; tauto. }
  split; [intros [] []; reflexivity|].
  split; [assumption|]. split.
  - intro h. apply collision. apply (proj1 (exact_criterion table collapse table names full_list)) in h.
    tauto.
  - split; [intros [] []; reflexivity|].
    split; [intros x y e; congruence|].
    split; [assumption|]. split; [assumption|].
    intro h. exact (missing (proj1 (h only_ringo) normal)).
Qed.

Definition exchange (x:person) :=
  match x with John=>Paul | Paul=>John | _=>x end.
Lemma undo : forall x, exchange (exchange x)=x.
Proof. intros []; reflexivity. Qed.
Theorem renamed : agrees table exchange table.
Proof.
  apply (proj2 (exact_criterion table exchange table names full_list)).
  split; [intros [] []; reflexivity|]. split.
  - intros i j e. rewrite <- (undo i), <- (undo j), e; reflexivity.
  - intro x. exists (exchange x); apply undo.
Qed.
Example all_guitarists : true_in exchange table test.
Proof. intros []; simpl; tauto. Qed.
End Cases.

Module FivePersonCases.
Import FivePerson.
Theorem isolated_injectivity : injectivity_control_statement.
Proof.
 assert (facts: matches Club.table quotient table).
 { intros [] []; reflexivity. }
 assert (onto: exhaustive quotient).
 { intros [| | | |].
   - exists Club.John; reflexivity.
   - exists Club.George; reflexivity.
   - exists Club.Ringo; reflexivity.
   - exists Club.Brian; reflexivity.
   - exists Club.Bob; reflexivity. }
 assert (collision: ~ distinct quotient).
 { intro H. specialize (H Club.John Club.Paul eq_refl). discriminate. }
 assert (source_false: ~ true_in (fun n=>n) Club.table john_is_paul).
 { intro H. discriminate H. }
 assert (target_true: true_in quotient table john_is_paul).
 { reflexivity. }
 split; [exact facts|]. split; [exact onto|]. split; [exact collision|].
 split.
 - intro H. apply source_false. apply (proj2 (H john_is_paul)). exact target_true.
 - split; assumption.
Qed.
End FivePersonCases.

Check FivePersonCases.isolated_injectivity.
Print Assumptions FivePersonCases.isolated_injectivity.
Print FivePerson.injectivity_control_statement.
