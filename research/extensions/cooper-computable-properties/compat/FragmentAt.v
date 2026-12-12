From Coq Require Import List Arith.
From Programmable Require Import CooperJoint CooperExistence.
Import ListNotations.
Set Implicit Arguments.
Module Signature.
Record FragmentAt (ap:fn->obj->option obj) (aps:obj->list obj->option obj) (F:ty->nat->bool) (J:nat->world->ty->obj->Prop) : Prop := {
  recognized : forall n w t a, J n w t a -> F t n=true;
  basic_types : forall n w b, F (basic b) n=true /\ forall a,
    J n w (basic b) a <-> match b with Ind=>exists i,a=ind i
      | FunctionNames=>exists f,a=named f | Nothing=>False end;
  basic_disjoint : forall n w b u, ~ J n w (basic b) (code u);
  predicate_arity : forall n w p args, (exists t,atom p args=Some t) <->
                    Forall2 (J n w) (predicate_args p) args;
  predicate_extension : forall n w p xs t, atom p xs=Some t ->
       F t n=true /\ forall a,J n w t a <-> assignment n p w xs a;
  predicate_disjoint : forall n p w xs t, ~ assignment n p w xs (code t);
  functions : forall n w s t, F s n=true -> F t n=true ->
    F (arr s t) n=true /\ forall a,J n w (arr s t) a <->
     exists f,a=named f /\ (forall x,J n w s x <-> ap f x<>None) /\
                            (forall x y,ap f x=Some y -> J n w t y);
  singletons : forall n w t a, F t n=true -> (exists u,J n w u a) ->
    F (single t a) n=true /\ forall x,J n w (single t a) x <-> J n w t x /\ x=a;
  joins_and_meets : forall n w s u, F s n=true -> F u n=true ->
    F (join s u) n=true /\ F (meet s u) n=true /\
    (forall a,J n w (join s u) a <-> J n w s a \/ J n w u a) /\
    (forall a,J n w (meet s u) a <-> J n w s a /\ J n w u a);
  orders : forall n w,
    (forall t,F t n=true -> F t (S n)=true) /\ F (univ n) (S n)=true /\
    (forall t,J (S n) w (univ n) (code t) <-> F t n=true) /\
    ~ J (S n) w (univ n) (code (univ n));
  universe_objects : forall n w a, J (S n) w (univ n) a <->
                       exists t,a=code t /\ F t n=true;
  predicate_cumulative : forall p xs t n w a, atom p xs=Some t ->
       (J n w t a -> J (S n) w t a);
  dependent_functions : forall k w s f, F s (S k)=true ->
    J (S k) w (arr s (univ k)) (named f) ->
    F (pi s f) (S k)=true /\ forall a,J (S k) w (pi s f) a <->
    exists h,a=named h /\ (forall x,J (S k) w s x <-> ap h x<>None) /\
      forall x y,ap h x=Some y ->
        exists u,ap f x=Some (code u) /\ J (S k) w u y;
  records : forall n w r, J n w Rec r <->
    exists fs,r=record fs /\ forall l a,lookup fs l=Some a -> exists t,J n w t a;
  record_basics : forall n, F Rec n=true /\ F empty_rec n=true /\ F (rec_univ n) (S n)=true;
  empty_records : forall n w r, J n w empty_rec r <-> r=record no_fields;
  record_universes : forall n w a, J (S n) w (rec_univ n) a <->
       exists t,a=code t /\ F t n=true /\ rectype t;
  paths : forall n w p a x,resolve n a p=Some x <-> record_path J n w a p x;
  record_field : forall n w l s t, fresh l s -> F (schema s) n=true -> F t n=true ->
    F (schema (extend l (fixed t) s)) n=true /\ forall r,
      J n w (schema (extend l (fixed t) s)) r <->
      J n w (schema s) r /\ exists x,projection n r l=Some x /\ J n w t x;
  dependent_fields : forall k w l f ps ts s, fresh l s -> F (schema s) (S k)=true ->
    Forall (fun u=>F u (S k)=true) ts -> length ps=length ts ->
    (forall r p,J (S k) w (schema s) r -> In p ps -> resolve (S k) r p <> None) ->
    J (S k) w (arrows ts (univ k)) (named f) ->
    F (schema (extend l (by_paths f ps) s)) (S k)=true /\ forall r,
      J (S k) w (schema (extend l (by_paths f ps) s)) r <->
      J (S k) w (schema s) r /\ exists x xs c,
        projection (S k) r l=Some x /\ arguments (S k) r ps=Some xs /\
        Forall2 (J (S k) w) ts xs /\ aps (named f) xs=Some (code c) /\ J (S k) w c x;
  nullary_fields : forall k w l s u, fresh l s -> F (schema s) (S k)=true ->
    J (S k) w (univ k) (code u) ->
    F (schema (extend l (fixed u) s)) (S k)=true /\ forall r,
      J (S k) w (schema (extend l (fixed u) s)) r <->
      J (S k) w (schema s) r /\ exists x,projection (S k) r l=Some x /\ J (S k) w u x;
  manifest_fields : forall n w l s t x, fresh l s -> F (schema s) n=true -> J n w t x ->
    F (schema (extend l (fixed (single t x)) s)) n=true /\ forall r,
      J n w (schema (extend l (fixed (single t x)) s)) r <->
      J n w (schema s) r /\ projection n r l=Some x;
  negation_69 : forall n w t, F t n=true -> F (neg t) n=true /\ forall a,
    J n w (neg t) a <->
      exists u,F u n=true /\ (forall v x,~(J n v t x /\ J n v u x)) /\ J n w u a
}.


Theorem recovers_november F J :
  CooperExistence.Fragment F J <-> FragmentAt apply_name apply_many F J.
Proof. split; intro H; destruct H; constructor; assumption. Qed.
End Signature.
