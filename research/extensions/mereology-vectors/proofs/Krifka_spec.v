(* Krifka, The Origins of Telicity, author PDF pp.2-3 (1)-(4),
   pp.8-9 (35)-(37), pp.12-15 (43)-(54). Subject fixed throughout.
   Atlas tests at end. Proper and Over are from Mereology. *)
Require Import Mereology Link_spec.
Section Parts.
Context {A:Type} (R:A->A->Prop) (j:A->A->A).
Definition Remainder := forall x y, Proper R x y ->
 exists! z, ~Over R z x /\ j x z=y.
Definition Parts := (forall x, j x x=x) /\ (forall x y,j x y=j y x) /\
 (forall x y z,j x (j y z)=j (j x y) z) /\ (forall x y,R x y <-> j x y=y) /\ Remainder.
Definition Two (P:A->Prop) := exists x y,P x /\ P y /\ x<>y.
Definition ClosedSum (P:A->Prop) := forall x y,P x -> P y -> P (j x y).
Definition Cum (P:A->Prop) := Two P /\ ClosedSum P.
Definition Qua (P:A->Prop) := forall x y,P x -> P y -> ~Proper R y x.
(* In (36) take the first relation to be event parthood, as in prose. *)
Variable before:A->A->Prop.
Definition Initial f e := R f e /\ ~exists u,R u e /\ before u f.
Definition Final f e := R f e /\ ~exists u,R u e /\ before f u.
Definition Telic (P:A->Prop) := forall e f,P e -> P f -> R f e -> Initial f e /\ Final f e.
End Parts.
Section Roles.
Context {A E:Type} (R:A->A->Prop) (S:E->E->Prop) (j:A->A->A) (k:E->E->E)
 (t:A->E->Prop).
Definition UP := forall x y e,t x e -> t y e -> x=y.
Definition CUM := forall x y e f,t x e -> t y f -> t (j x y) (k e f).
Definition MSE := forall x y e,t x e -> Proper R y x -> exists f,Proper S f e /\ t y f.
Definition UE := forall x y e,t x e -> R y x -> exists! f,S f e /\ t y f.
Definition MSO := forall x e f,t x e -> Proper S f e -> exists y,Proper R y x /\ t y f.
Definition UO := forall x e f,t x e -> S f e -> exists! y,R y x /\ t y f.
Definition SINC := MSO /\ UO /\ MSE /\ UE /\
 exists x y e f,Proper R y x /\ Proper S f e /\ t x e /\ t y f.
Definition GUE := forall x e f,t x e -> t x f -> e=f.
Definition projects (P:A->Prop) e := exists x,P x /\ t x e.
Definition Transfers := forall P, Qua R P -> Qua S (projects P).
(* Constructive characterization. The negative form avoids a choice of direction. *)
Definition NoAntichain := forall x y e f,t x e -> t y f -> Proper S f e ->
 ~ (~Proper R y x /\ ~Proper R x y).
End Roles.
Definition krifka_statement :=
 forall A E (R:A->A->Prop) (S:E->E->Prop) j k t,
 Order R -> Order S -> Joins R j -> Joins S k -> SINC R S t -> CUM j k t ->
 UP t /\ GUE t /\ Transfers R S t.
Definition transfer_statement :=
 forall A E (R:A->A->Prop) (S:E->E->Prop) t,
 Transfers R S t <-> NoAntichain R S t.
Definition telic_statement :=
 forall E (S:E->E->Prop) before, Order S -> (forall x y, Over S x y -> ~before x y) ->
 forall P, Qua S P -> Telic S before P.
Definition alone_statement := exists A E (R:A->A->Prop) (S:E->E->Prop) j k t,
 Parts R j /\ Parts S k /\ SINC R S t /\ ~ CUM j k t /\ ~ Transfers R S t.

Example simultaneous :
 Telic sub (fun _ _=>False) (fun _=>True) /\ ~Qua sub (fun _=>True).
Proof.
 split.
 - intros e f _ _ fe. unfold Initial,Final. firstorder.
 - intro q. apply (q Both Left I I). split;[now right|discriminate].
Qed.
Definition push (x:PairSum) (_:PairSum) := x=Both.
Example same_cart : UO sub sub push /\ ~ MSO sub sub push /\
 ~ Qua sub (projects push (fun x=>x=Both)).
Proof.
 split.
 - intros x e f h s. exists Both. unfold push in *. repeat split;auto;try now right.
   intros z [_ eq];congruence.
 - split.
   + intro m. assert (lt:Proper sub Left Both) by (split;[now right|discriminate]). destruct (m Both Both Left eq_refl lt) as [z [[_ ne] eq]]. exact (ne eq).
   + intro q. apply (q Both Left);try (exists Both;split;reflexivity). split;[now right|discriminate].
Qed.
