(* Kubota, Mineshima, Levine & Bekki 2019, ACL W19-1001, pp.3-7,
   (10)-(12), (20a-b), (21)-(26). Pronominal fragment only.
   Syntax traversal, coordination trees and finite models below are ours.
   We reuse the Atlas bounded projection calculus, rather than postulate a
   complete DTS term language or Hybrid TLCG derivations. *)
From Coq Require Import List Arith Bool.
Require Import mtt_ranta.DTS mtt_ranta.DTS_Resolution.
Import ListNotations.
Module R := DTS_Resolution.

Definition term_slots (t : R.term) : list nat :=
  match t with R.ref _ => [] | R.hole i => [i] end.
Fixpoint slots (s : R.sentence) : list nat :=
  match s with R.atom _ t => term_slots t
  | R.neg a => slots a | R.conj a b => slots a ++ slots b end.
Definition unique (s : R.sentence) := NoDup (slots s).
Definition duplicate (s : R.sentence) := R.conj s s.
Fixpoint fill (sigma : R.substitution) (s : R.sentence) : option R.sentence :=
  match s with
  | R.atom p t => option_map (R.atom p) (R.instantiate sigma t)
  | R.neg a => option_map R.neg (fill sigma a)
  | R.conj a b => match fill sigma a, fill sigma b with
                   | Some a', Some b' => Some (R.conj a' b') | _, _ => None end
  end.
Definition no_unresolved_copy_statement : Prop := forall s,
  unique (duplicate s) <-> slots s = [].
Definition fill_sound_statement : Prop := forall G hs sigma s out,
  R.sound_substitution G sigma -> R.well_formed G hs s -> fill sigma s = Some out ->
  R.well_formed G [] out /\ slots out = [] /\ unique (duplicate out).
Definition resolve_before_copy_statement : Prop := forall sigma s out,
  fill sigma s = Some out -> fill sigma (duplicate s) = Some (duplicate out).

(* (23)-(24): a lifted clause contains the lambda-bound subject and a
   global entity. No arbitrary context-dependent resolution functions are
   admitted in this projection-only instance. *)
Definition local_shape := [R.entity; R.entity].
Definition candidate n := In n (R.search local_shape).
Definition argument {E : Type} n (local global : E) :=
  if Nat.eqb n 0 then local else global.
Definition lifted {E : Type} n (global : E) : DTS.resolution E E :=
  fun local => argument n local global.
Definition candidates_statement : Prop := forall n, candidate n <-> n = 0 \/ n = 1.
Inductive ctree := leaf (which : nat) | fork (left right : ctree).
Fixpoint leaves (t : ctree) : list nat :=
  match t with leaf i => [i] | fork l r => leaves l ++ leaves r end.
(* A shared lifted constituent supplies one resolution strategy to all
   leaves; ordinary coordination may choose a separate strategy per leaf. *)
Definition shared_choices (t : ctree) (n : nat) := map (fun _ => n) (leaves t).
Definition independent_choices (t : ctree) (ns : list nat) :=
  length ns = length (leaves t) /\ Forall candidate ns.
Definition sharing_sound_statement : Prop := forall t n,
  candidate n -> independent_choices t (shared_choices t n).
Definition sharing_uniform_statement : Prop := forall t n m,
  In m (shared_choices t n) -> m = n.
Definition pair_exact_statement : Prop := forall a b,
  (exists n, candidate n /\ shared_choices (fork (leaf 0) (leaf 1)) n = [a;b])
  <-> (a = 0 /\ b = 0) \/ (a = 1 /\ b = 1).

Section Readings.
Variable E : Type.
Variable global : E.
Variables English American : E -> Type.
Variables think believe : E -> E -> Type.
(* Predicate noun evidence is retained, using the actual DTS noun type. *)
Definition clause (N : E -> Type) (V : E -> E -> Type) n : Type :=
  forall u : DTS.PredicateDTS.farmer_type E N,
    V (projT1 u) (lifted n global (projT1 u)).
Definition reading a b : Type :=
  (clause English think a * clause American believe b)%type.
Definition shared_reading : Type := {n : nat & (candidate n * reading n n)%type}.
Definition independent_reading : Type :=
  {a : nat & {b : nat & (candidate a * (candidate b * reading a b))%type}}.
Definition forget_shared (s : shared_reading) : independent_reading :=
  match s with existT _ n (hn, r) => existT _ n (existT _ n (hn,(hn,r))) end.
Definition fixed_reading_bridge_statement : Prop := forall a b,
  inhabited (Ranta.tequiv (reading a b)
    ((forall x, English x -> think x (argument a x global)) *
     (forall x, American x -> believe x (argument b x global)))%type).
End Readings.

Inductive person := englishman | american | antecedent.
Definition eng (x : person) : Type := x = englishman.
Definition amer (x : person) : Type := x = american.
Definition thinks (x y : person) : Type := (x = englishman /\ y = englishman).
Definition believes (x y : person) : Type := (x = american /\ y = antecedent).
Definition mixed := reading person antecedent eng amer thinks believes 0 1.
Definition bound := reading person antecedent eng amer thinks believes 0 0.
Definition free := reading person antecedent eng amer thinks believes 1 1.
Example mixed_inhabited : mixed.
Proof. split; intros [x Hx]; unfold eng, amer in Hx; subst; split; reflexivity. Qed.
Example no_bound : bound -> False.
Proof. intros [_ H]; specialize (H (existT _ american eq_refl)); simpl in H; destruct H; discriminate. Qed.
Example no_free : free -> False.
Proof. intros [H _]; specialize (H (existT _ englishman eq_refl)); simpl in H; destruct H; discriminate. Qed.
Example distinct_bound_referents : lifted 0 antecedent englishman <> lifted 0 antecedent american.
Proof. discriminate. Qed.
Example unresolved_copy_fails : ~ unique (duplicate (R.atom 0 (R.hole 7))).
Proof. intros H; inversion H; subst; apply H2; simpl; auto. Qed.
Example resolved_copy_passes : unique (duplicate (R.atom 0 (R.ref 0))).
Proof. constructor. Qed.
Definition genuine_separation_statement : Prop :=
  inhabited (independent_reading person antecedent eng amer thinks believes) /\
  ~ inhabited (shared_reading person antecedent eng amer thinks believes).
Definition self_attitude (x y : person) : Type := y=x.
Definition global_attitude (_ y : person) : Type := y=antecedent.
Example positive_shared_bound :
 shared_reading person antecedent eng amer self_attitude self_attitude.
Proof. exists 0; split; [unfold candidate, local_shape; simpl; auto|split; intros [x Hx]; reflexivity]. Qed.
Example positive_shared_free :
 shared_reading person antecedent eng amer global_attitude global_attitude.
Proof. exists 1; split; [unfold candidate, local_shape; simpl; auto|split; intros [x Hx]; reflexivity]. Qed.
