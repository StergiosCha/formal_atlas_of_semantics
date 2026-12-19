Require Import Mereology Link_spec Krifka_spec KrifkaExamples Rival_spec.
Lemma forced_themes P : Qua in3 P -> nested P -> P ab /\ P c.
Proof.
 intros q [e [f [[x [px xe]] [[y [py yf]] [fe ne]]]]].
 destruct xe;destruct yf;unfold sub in fe;try solve [intuition congruence];auto;
 solve [exfalso;apply (q _ _ px py);split;[reflexivity|discriminate]].
Qed.
Theorem unique_failure : only_failure_statement.
Proof.
 intro P. split.
 - intros [q n]. destruct (forced_themes _ q n) as [pab pc]. intro x. split.
   + intro px. destruct x;unfold noun;auto;exfalso;
     solve [apply (q _ _ pab px);split;[reflexivity|discriminate]
           |apply (q _ _ px pc);split;[reflexivity|discriminate]].
   + intros [->| ->];auto.
 - intro eq. split.
   + intros x y px py. apply (proj1 loses_quantization);now apply eq.
   + exists Both,Left. split.
     * exists ab. split;[apply eq;now left|constructor].
     * split;[exists c;split;[apply eq;now right|constructor]|split;[now right|discriminate]].
Qed.
