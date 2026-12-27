(* Bourdeau and Boldini (2004), printed p.10 n.13, via the existing
   Donkey_Relative study, which credits Sundholm. Choice policies,
   simultaneous observations and completion tests below are ours. *)
From Coq Require Import List Bool.
Require Donkey_Relative mtt_ranta.DTS mtt_ranta.Ranta.
Import ListNotations.

Section Choices.
Context {M D : Type}.
Variable own : M -> D -> Prop.
Definition choice := DTS.resolution M (option D).
Definition valid (f : choice) :=
  (forall x d, f x = Some d -> own x d) /\
  (forall x d, own x d -> exists y, f x = Some y).
Variable policy : choice -> Prop.
Definition allowed f := valid f /\ policy f.
Definition strong (p : M -> D -> Prop) : Prop :=
  inhabited (Donkey_Relative.relative_reading M D (fun x y => own x y)
    (fun x y => p x y)).
Definition selected (p : M -> D -> Prop) : Prop :=
  forall f, allowed f -> forall x d, f x = Some d -> p x d.
Definition reaches := forall x d, own x d -> exists f, allowed f /\ f x = Some d.
Definition unary_statement : Prop :=
  (forall p, strong p <-> selected p) <-> reaches.

Definition all_pairs (x y:M) (q:D -> D -> Prop) :=
  forall a b, own x a -> own y b -> q a b.
Definition joint (x y:M) (q:D -> D -> Prop) :=
  forall f, allowed f -> forall a b, f x = Some a -> f y = Some b -> q a b.
Definition together (x y:M) := forall a b, own x a -> own y b ->
  exists f, allowed f /\ f x = Some a /\ f y = Some b.
Definition binary_statement : Prop := forall x y,
  (forall q, all_pairs x y q <-> joint x y q) <-> together x y.
Definition diagonal_statement : Prop := forall x, reaches ->
  (together x x <-> forall a b, own x a -> own x b -> a = b).
End Choices.

Section Build.
Context {M D:Type}.
Variable dec : forall x y:M, {x=y}+{x<>y}.
Definition patch (f:@choice M D) (x:M) (a:D) : @choice M D :=
  fun y => if dec y x then Some a else f y.
Variable own : M -> D -> Prop.
Definition unrestricted (_:@choice M D) := True.
Definition completion_statement : Prop :=
  (forall f x a, valid own f -> own x a -> valid own (patch f x a)) /\
  ((exists f, valid own f) ->
    reaches own unrestricted /\ forall x y, x <> y -> together own unrestricted x y).
End Build.

Section Enumeration.
Context {M D:Type}.
Variable own : M -> D -> Prop.
Variable test : M -> D -> bool.
Definition pick (ds:list D) : @choice M D := fun x => find (test x) ds.
Definition enumeration_statement : Prop := forall ds,
  (forall d, In d ds) -> (forall x d, test x d = true <-> own x d) ->
  valid own (pick ds).
End Enumeration.

Module Control.
Definition owns (_ _:bool) := True.
Definition constant (f:@choice bool bool) := f false = f true.
Definition fixed (f:@choice bool bool) := forall x, f x = Some true.
Definition same (a b:bool) := a=b.
Definition contrast_statement :=
  reaches owns constant /\ joint owns constant false true same /\
  ~ all_pairs owns false true same /\
  ~ together owns constant false true /\
  selected owns fixed (fun _ d => d = true) /\ ~ strong owns (fun _ d => d = true).
Example both_own : valid owns (fun _ => Some true).
Proof. split; [intros; exact I | intros; exists true; reflexivity]. Qed.
Example first_pick : pick (fun _ _:bool => true) [false;true] true = Some false.
Proof. reflexivity. Qed.
End Control.
