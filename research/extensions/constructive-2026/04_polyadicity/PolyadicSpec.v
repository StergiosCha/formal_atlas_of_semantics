(* Luo & Shi 2026 sec.2.2.2 (11)-(21), pp.6-8 and App.B.1 pp.19-20.
   The dependent family and delayed conjunction follow their implementation.
   Our list interface compares truth conditions, including two extensions. *)
From Coq Require Export List Sorting.Permutation.
Require Export mtt_ranta.MTT.
Import ListNotations.
Section TV.
Context {E:Type}.
Definition Modifier := (E->Prop)->E->Prop.
Definition Verb := E->E->Prop.
Fixpoint Arity (n:nat) : Type :=
 match n with 0 => Verb | S k => Modifier -> Arity k end.
Fixpoint extend (n:nat) : Arity n -> Verb -> Arity n :=
 match n return Arity n -> Verb -> Arity n with
 | 0 => fun v b x y => v x y /\ b x y
 | S k => fun v b m => extend k (v m) b
 end.
Fixpoint modified (b:Verb) (n:nat) : Arity n :=
 match n return Arity n with
 | 0 => b
 | S k => fun m => extend k (modified b k) (fun x y=>m (b x) y)
 end.
Fixpoint supply (l:list Modifier) : Arity (length l) -> Verb :=
 match l as a return Arity (length a) -> Verb with
 | [] => fun v=>v
 | m::t => fun v=>supply t (v m)
 end.
Definition vp (b:Verb) l := supply l (modified b (length l)).
Definition normal_statement : Prop :=
 forall b l x y, vp b l x y <-> b x y /\ forall m, In m l -> m (b x) y.

(* Atlas comparison. Extensionality is a pointwise premise on an operator. *)
Definition extensional (m:Modifier) :=
 forall P Q:E->Prop,(forall z,P z <-> Q z) -> forall z,m P z <-> m Q z.
Definition nesting (m:Modifier) :=
 forall (P G:E->Prop) y, m (fun z=>P z /\ G z) y <-> P y /\ G y /\ m P y.
Definition fixed_guard (m:Modifier) :=
 exists G:E->Prop,forall (P:E->Prop) y,m P y <-> P y /\ G y.
Definition guard_statement : Prop :=
 forall v:MTT.VAdv E, extensional (proj1_sig v) ->
 (nesting (proj1_sig v) <-> fixed_guard (proj1_sig v)).
End TV.

(* Universal comparison at a one-object base. Labels need no equality test. *)
Definition lit {L:Type} (rho:L->MTT.VAdv unit) (xs:list L) :=
 vp (fun _ _:unit=>True) (map (fun a=>proj1_sig (rho a)) xs) tt tt.
Definition support_statement : Prop :=
 forall (L:Type) (xs ys:list L),
 (forall rho,lit rho xs -> lit rho ys) <-> incl ys xs.

Definition everywhere : MTT.VAdv bool.
Proof.
 exists (fun P x=>P x /\ forall z,P z). intros P x h. exact (proj1 h).
Defined.
Definition local_guard := MTT.quickly bool (fun x=>x=true).
Example kitchen_knife (E:Type) (b:@Verb E) k h x y :
 vp b [k;h] x y <-> (b x y /\ h (b x) y) /\ k (b x) y.
Proof. reflexivity. Qed.
Check normal_statement.
Check guard_statement.
Check support_statement.
Check kitchen_knife.
Print Assumptions kitchen_knife.
