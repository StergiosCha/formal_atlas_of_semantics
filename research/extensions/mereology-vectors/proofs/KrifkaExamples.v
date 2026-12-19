(* Nonempty subsets of three theme atoms and two event atoms.
   The relation below deliberately drops (44) and global (43).
   It satisfies every clause of (51), on domains satisfying (1). *)
Require Import Mereology Link_spec SumExamples Krifka_spec Krifka.
Inductive Fruit := a | b | ab | c | ac | bc | abc.
Definition union3 x y := match x with
 | a => match y with | a => a | b => ab | ab => ab | c => ac | ac => ac | bc => abc | abc => abc end
 | b => match y with | a => ab | b => b | ab => ab | c => bc | ac => abc | bc => bc | abc => abc end
 | ab => match y with | a => ab | b => ab | ab => ab | c => abc | ac => abc | bc => abc | abc => abc end
 | c => match y with | a => ac | b => bc | ab => abc | c => c | ac => ac | bc => bc | abc => abc end
 | ac => match y with | a => ac | b => abc | ab => abc | c => ac | ac => ac | bc => abc | abc => abc end
 | bc => match y with | a => abc | b => bc | ab => abc | c => bc | ac => abc | bc => bc | abc => abc end
 | abc => match y with | a => abc | b => abc | ab => abc | c => abc | ac => abc | bc => abc | abc => abc end
 end.
Definition rest3 x y := match x with
 | a => match y with | a => a | b => b | ab => b | c => c | ac => c | bc => bc | abc => bc end
 | b => match y with | a => a | b => b | ab => a | c => c | ac => ac | bc => c | abc => ac end
 | ab => match y with | a => ab | b => ab | ab => ab | c => c | ac => c | bc => c | abc => c end
 | c => match y with | a => a | b => b | ab => ab | c => c | ac => a | bc => b | abc => ab end
 | ac => match y with | a => ac | b => b | ab => b | c => ac | ac => ac | bc => b | abc => b end
 | bc => match y with | a => a | b => bc | ab => a | c => bc | ac => a | bc => bc | abc => a end
 | abc => match y with | a => abc | b => abc | ab => abc | c => abc | ac => abc | bc => abc | abc => abc end
 end.
Definition in3 x y := union3 x y=y.
Definition rest2 x (_:PairSum) := match x with Left=>Right | _=>Left end.

Lemma fruit_parts : Parts in3 union3.
Proof.
 split;[intros [];reflexivity|]. split;[intros [] [];reflexivity|].
 split;[intros [] [] [];reflexivity|]. split;[intros;reflexivity|].
 intros x y lt. exists (rest3 x y). split.
 - split.
   + intros [z [u v]]. destruct x,y;destruct lt as [h n];unfold in3 in *;
     try discriminate;try congruence;destruct z;discriminate.
   + destruct x,y;destruct lt as [h n];unfold in3 in h;try discriminate;try congruence;reflexivity.
 - intros z [no sum]. destruct x,y;destruct lt as [h n];unfold in3 in h;
   try discriminate;try congruence;destruct z;try discriminate;try reflexivity;exfalso;apply no;
   first [exists a;split;reflexivity|exists b;split;reflexivity|exists c;split;reflexivity].
Qed.
Lemma event_parts : Parts sub combine.
Proof.
 split;[intros [];reflexivity|]. split;[intros [] [];reflexivity|].
 split;[intros [] [] [];reflexivity|]. split;[intros [] [];unfold sub;simpl;intuition congruence|].
 intros x y lt. exists (rest2 x y). split.
 - split.
   + intros [z [u v]]. destruct x,y,z;unfold Proper,sub in *;simpl in *;intuition congruence.
   + destruct x,y;unfold Proper,sub in *;simpl in *;intuition congruence.
 - intros z [no sum]. destruct x,y,z;try reflexivity;try discriminate;
   try solve [unfold Proper,sub in *;intuition congruence];exfalso;apply no;
   solve [exists Left;unfold sub;auto|exists Right;unfold sub;auto].
Qed.

Inductive rival : Fruit->PairSum->Prop :=
| from_a : rival a Left
| from_b : rival b Right
| from_ab : rival ab Both
| from_c : rival c Left.
Definition noun (x:Fruit) := x=ab \/ x=c.
Lemma strictly_incremental : SINC in3 sub rival.
Proof.
 split.
 - intros x e f t [fe ne]. destruct t;destruct f;unfold sub in fe;try solve [intuition congruence].
   + exists a. split;[split;[reflexivity|discriminate]|constructor].
   + exists b. split;[split;[reflexivity|discriminate]|constructor].
 - split.
   + intros x e f t fe. destruct t;destruct f;unfold sub in fe;try solve [intuition congruence];
     solve [exists a;split;[split;[reflexivity|constructor]|intros z [sub' r];inversion r;subst;try reflexivity;discriminate]
           |exists b;split;[split;[reflexivity|constructor]|intros z [sub' r];inversion r;subst;try reflexivity;discriminate]
           |exists c;split;[split;[reflexivity|constructor]|intros z [sub' r];inversion r;subst;try reflexivity;discriminate]
           |exists ab;split;[split;[reflexivity|constructor]|intros z [sub' r];inversion r;subst;try reflexivity;discriminate]].
   + split.
     * intros x y e t [yx ne]. destruct t;destruct y;unfold in3 in yx;try discriminate;try congruence.
       -- exists Left. split;[split;[now right|discriminate]|constructor].
       -- exists Right. split;[split;[now right|discriminate]|constructor].
     * split.
       -- intros x y e t yx. destruct t;destruct y;unfold in3 in yx;try discriminate;
          solve [exists Left;split;[split;[unfold sub;auto|constructor]|intros f [_ r];now inversion r]
                |exists Right;split;[split;[unfold sub;auto|constructor]|intros f [_ r];now inversion r]
                |exists Both;split;[split;[unfold sub;auto|constructor]|intros f [_ r];now inversion r]].
       -- exists ab,a,Both,Left. split;[split;[reflexivity|discriminate]|].
          split;[split;[now right|discriminate]|split;constructor].
Qed.
Example no_global : ~UP rival /\ ~CUM union3 combine rival.
Proof.
 split;intro h.
 - pose proof (h _ _ _ from_a from_c);discriminate.
 - pose proof (h _ _ _ _ from_a from_c) as k. inversion k.
Qed.
Example loses_quantization : Qua in3 noun /\ ~Qua sub (projects rival noun).
Proof.
 split.
 - intros x y [->| ->] [->| ->] [h ne];try discriminate;congruence.
 - intro q. apply (q Both Left).
   + exists ab. split;[now left|constructor].
   + exists c. split;[now right|constructor].
   + split;[now right|discriminate].
Qed.
Theorem strict_alone_fails : alone_statement.
Proof.
 exists Fruit,PairSum,in3,sub,union3,combine,rival.
 split;[exact fruit_parts|]. split;[exact event_parts|]. split;[exact strictly_incremental|].
 split;[exact (proj2 no_global)|]. intro tr. apply (proj2 loses_quantization).
 apply tr. exact (proj1 loses_quantization).
Qed.
Example eating : SINC sub sub (@eq PairSum) /\ CUM combine combine (@eq PairSum).
Proof.
 split;[|intros x y e f -> ->;auto].
 split;[intros x e f -> h;exists f;auto|]. split.
 - intros x e f -> h. exists f. split;[auto|intros z [_ eq];auto].
 - split;[intros x y e -> h;exists y;auto|]. split.
   + intros x y e -> h. exists y. split;[auto|intros z [_ eq];auto].
   + exists Both,Left,Both,Left. assert (h:Proper sub Left Both) by (split;[now right|discriminate]). auto.
Qed.
Example one_available :
 Cum combine (fun _=>True) /\ CUM combine combine (fun x e=>x=Left /\ e=Left) /\
 ~Cum combine (projects (fun x e=>x=Left /\ e=Left) (fun _=>True)).
Proof.
 split;[split;[exists Left,Right;repeat split;discriminate|unfold ClosedSum;auto]|].
 split;[intros x y e f [-> ->] [-> ->];split;auto|].
 intros [[e [f [[x [_ [_ ->]]] [[y [_ [_ ->]]] ne]]]] _]. contradiction.
Qed.
