Require Import Mereology Hovda Infinite_spec Infinite CLM_spec Link_spec SumExamples.
Lemma weak_to_strong A (R:A->A->Prop) :
 @Stable A -> CLM R -> Strong R.
Proof.
 intros stable [[rf [tr anti]] [weak ex]] x y hyp.
 destruct (ex (Pair x y) (ex_intro _ x (or_introl eq_refl))) as [u [up fill]].
 assert (yu:y=u).
 { apply stable. intro ne. destruct (weak y u (conj (up _ (or_intror eq_refl)) ne)) as [z [zu dis]].
   destruct (fill z zu) as [w [[->| ->] [b [bz bw]]]].
   - destruct (hyp b bw) as [a [ab ay]]. apply dis. exists a. split;[auto|exact (tr a b z ab bz)].
   - apply dis. exists b;auto. }
 rewrite yu. apply up. now left.
Qed.
Lemma strong_to_weak (em:forall p:Prop,p \/ ~p) A (R:A->A->Prop) :
 Order R -> Strong R -> Weak R.
Proof.
 intros [_ [_ anti]] strong x y [xy ne].
 destruct (em (exists z,R z y /\ ~Over R x z)) as [w|no];auto.
 exfalso;apply ne;apply anti;auto. apply strong. intros z zy.
 destruct (em (Over R x z)) as [[u [ux uz]]|bad];[exists u;auto|].
 exfalso. apply no. exists z;auto.
Qed.
Theorem clm_equivalence : clm_statement.
Proof.
 split.
 - intros A R st h. apply build_tarski;[exact (proj1 h)|exact (weak_to_strong _ _ st h)|exact (proj2 (proj2 h))].
 - intros em A R t. pose proof (tarski_order _ t) as ord.
   split;auto. split;[exact (strong_to_weak em _ _ ord (tarski_strong _ t))|].
   intros P ne. destruct (proj2 t P ne) as [z [f _]]. exists z;auto.
Qed.
Theorem infinite_part_structure (em:forall p:Prop,p \/ ~p) :
 Order inc /\ Weak inc /\ HasSums (LUB inc) /\ dist /\ ~CLM inc.
Proof.
 split;[exact order_inc|]. split;[exact (strong_to_weak em _ _ order_inc strong_inc)|].
 split;[now apply complete_if_classical|]. split;[exact binary_dist|].
 intros [o [_ ex]]. pose proof (build_tarski _ o strong_inc ex) as t.
 destruct (proj1 (proj2 (hovda_equivalences _ _)) t) as [_ [_ [f _]]]. exact (missed f).
Qed.
(* The positive two-atom model for arbitrary inhabited predicates.
   The membership test on the three objects is explicitly classical. *)
Example two_atom_model (em:forall p:Prop,p \/ ~p) : Tarski sub.
Proof.
 apply build_tarski;[exact pair_order|exact pair_strong|].
 intros P [x px].
 destruct (em (P Both)) as [b|nb].
 - exists Both. split;[intros u _;now right|].
   intros y yb;exists Both;split;[auto|exists y;split;[now left|auto]].
 - destruct (em (P Left)) as [l|nl],(em (P Right)) as [r|nr].
   + exists Both. destruct (pair_binary Left Right) as [up full].
     split;[intros a _;now right|]. intros y yy. destruct (full y yy) as [z [[->| ->] o]];
       [exists Left|exists Right];auto.
   + exists Left. split;[intros [] h;try contradiction;now left|].
     intros a h;exists Left;split;[auto|exists a;split;[now left|auto]].
   + exists Right. split;[intros [] h;try contradiction;now left|].
     intros a h;exists Right;split;[auto|exists a;split;[now left|auto]].
   + destruct x;contradiction.
Qed.
