(* Derivations from Krifka (1), (3)-(4), (35)-(37), (43)-(54).
   Factor out the global uniqueness step used in the prose on p.15. *)
Require Import Mereology Krifka_spec.
Section Semi.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Lemma part_laws : Parts R j -> Order R /\ Joins R j.
Proof.
 intros [idem [comm [assoc [eq _]]]].
 assert (tr:Trans R).
 { intros x y z a b. apply eq in a,b. apply eq. rewrite <- b,assoc,a,b. reflexivity. }
 split.
 - split;[intro x;apply eq;auto|]. split;auto.
   intros x y a b. apply eq in a,b. rewrite comm in a. congruence.
 - intros x y. split.
   + intros z [->| ->];apply eq.
     * now rewrite assoc,idem.
     * now rewrite assoc,(comm y x),<-assoc,idem.
   + intros z up. pose proof (up x (or_introl eq_refl)) as a.
     pose proof (up y (or_intror eq_refl)) as b. apply eq in a,b. apply eq.
     now rewrite <-assoc,b,a.
Qed.
Lemma bounds : Joins R j -> forall x y,R x (j x y) /\ R y (j x y).
Proof. intros joins x y. split;apply (proj1 (joins x y));unfold Pair;auto. Qed.
Lemma idempotent : Order R -> Joins R j -> forall x,j x x=x.
Proof.
 intros [rf [_ anti]] joins x. apply anti.
 - apply (proj2 (joins x x)). intros a [->| ->];auto.
 - apply (proj1 (bounds joins x x)).
Qed.
End Semi.

Section Roles.
Context {A E:Type} (R:A->A->Prop) (S:E->E->Prop)
 (j:A->A->A) (k:E->E->E) (t:A->E->Prop).
Lemma participant_unique : Order S -> Joins R j -> Joins S k ->
 UO R S t -> CUM j k t -> UP t.
Proof.
 intros os jr ks uo cum x y e a b. pose proof (cum _ _ _ _ a b) as h.
 rewrite (idempotent _ _ os ks) in h.
 destruct (uo _ _ _ h (proj1 os e)) as [w [_ unique]].
 destruct (bounds _ _ jr x y) as [l r].
 transitivity w;[symmetry|];apply unique;auto.
Qed.
Lemma event_unique : Order R -> Joins R j -> Joins S k ->
 UE R S t -> CUM j k t -> GUE t.
Proof.
 intros ord jr ks ue cum x e f a b. pose proof (cum _ _ _ _ a b) as h.
 rewrite (idempotent _ _ ord jr) in h.
 destruct (ue _ _ _ h (proj1 ord x)) as [w [_ unique]].
 destruct (bounds _ _ ks e f) as [l r].
 transitivity w;[symmetry|];apply unique;auto.
Qed.
Lemma transfer_from_UP : MSO R S t -> UP t -> Transfers R S t.
Proof.
 intros mso up P q e f [x [px xe]] [y [py yf]] fe.
 destruct (mso _ _ _ xe fe) as [z [zx zf]].
 rewrite (up z y f zf yf) in zx. exact (q x y px py zx).
Qed.
Lemma closure : forall P, ClosedSum j P -> CUM j k t -> ClosedSum k (projects t P).
Proof.
 intros P cl cum e f [x [px xe]] [y [py yf]]. exists (j x y). split;eauto.
Qed.
Lemma cumulative_projection : forall P, Cum j P -> CUM j k t ->
 (Cum k (projects t P) <-> Two (projects t P)).
Proof.
 intros P [_ cl] cum. split;[apply (@proj1 _ _)|intro two;split;auto].
 exact (closure P cl cum).
Qed.
Lemma two_from_realization : forall P, Two P -> UP t ->
 (forall x,P x -> exists e,t x e) -> Two (projects t P).
Proof.
 intros P [x [y [px [py ne]]]] up real. destruct (real x px) as [e a],(real y py) as [f b].
 exists e,f. split;[exists x;auto|]. split;[exists y;auto|]. intro eq. subst. apply ne;eauto.
Qed.
End Roles.
Theorem krifka_54 : krifka_statement.
Proof.
 intros A E R S j k t ord os jr ks [mso [uo [mse [ue nt]]]] cum.
 pose proof (participant_unique _ _ _ _ _ os jr ks uo cum) as up.
 split;[auto|]. split;[exact (event_unique _ _ _ _ _ ord jr ks ue cum)|now apply transfer_from_UP].
Qed.
Theorem all_quantized : transfer_statement.
Proof.
 intros A E R S t. split.
 - intros tr x y e f a b fe [ny nx].
   assert (q:Qua R (Pair x y)).
   { intros u v [->| ->] [->| ->];auto;intros [_ ne];apply ne;auto. }
   apply (tr _ q e f);[exists x;split;[now left|auto]|exists y;split;[now right|auto]|auto].
 - intros test P q e f [x [px xe]] [y [py yf]] fe.
   apply (test x y e f xe yf fe). split;auto.
Qed.
Theorem quantized_telic : telic_statement.
Proof.
 intros E S b [rf _] exclusive P q e f pe pf fe.
 assert (same:~f<>e) by (intro ne;apply (q e f pe pf);auto;split;auto).
 split;split;try assumption;intros [u [ue h]];apply same;intros ->.
 - exact (exclusive _ _ (ex_intro _ u (conj (rf u) ue)) h).
 - exact (exclusive _ _ (ex_intro _ u (conj ue (rf u))) h).
Qed.
