(* Additional applicative sorts at a fixed positive order. The original
   joint semantics remains directly available through Old. A program
   certificate is a statement about machine halting and output syntax.
   No constructor of derives takes the semantic interpretation as a premise. *)
From Coq Require Import List Arith Bool.
From General Require Import JointCodec RepresentationStatements EnlargedArrow.
From Programmable Require CooperCalculus.
Import ListNotations.
Module L := CooperCalculus.
Inductive sort := Old (t:J.ty) | Property | Has (field:nat) (ty:sort) | Both (s t:sort).
Fixpoint denotes k w (s:sort) (a:J.obj) := match s with
 | Old t=>J.W (S k) w t a | Property=>admitted k w a
 | Has l u=>J.W (S k) w J.Rec a /\ exists v, J.projection (S k) a l=Some v /\ denotes k w u v
 | Both x y=>denotes k w x a /\ denotes k w y a end.
Definition env k w := Forall2 (denotes k w).
Inductive term := Var (ix:nat) | Individual (i:nat) | Program (p:TM.program) | Dog
 | Legacy (e:L.term) | Pair (l:nat) (a:term) (j:nat) (b:term) | Get (l:nat) (r:term)
 | Apply (f r:term) | LetIn (a body:term) | Absurd (e:term).
Inductive evaluates (k:nat) : list J.obj->term->J.obj->Prop :=
 | E_var rho i a : nth_error rho i=Some a -> evaluates k rho (Var i) a
 | E_ind rho i : evaluates k rho (Individual i) (J.ind i)
 | E_prog rho p : evaluates k rho (Program p) (program_value k p)
 | E_dog rho : evaluates k rho Dog (J.named (J.record_dog (S k)))
 | E_legacy rho e a : L.eval k rho e=Some a -> evaluates k rho (Legacy e) a
 | E_pair rho l j a b x y : evaluates k rho a x -> evaluates k rho b y ->
     evaluates k rho (Pair l a j b) (J.record (J.put_value j y (J.slot l x J.no_fields)))
 | E_get rho l r x v : evaluates k rho r x -> J.projection (S k) x l=Some v -> evaluates k rho (Get l r) v
 | E_apply rho f r f' x y : evaluates k rho f f' -> evaluates k rho r x -> raw_call k f' x y ->
     evaluates k rho (Apply f r) y
 | E_let rho a body x y : evaluates k rho a x -> evaluates k (x::rho) body y ->
     evaluates k rho (LetIn a body) y.
Inductive derives (k:nat) : list sort -> term -> sort -> Prop :=
 | D_var G i t : nth_error G i=Some t -> derives k G (Var i) t
 | D_ind G i : derives k G (Individual i) (Old (J.basic J.Ind))
 | D_program G p : domain_total k p -> output_safe k p -> derives k G (Program p) Property
 | D_dog G : derives k G Dog (Old (J.PropTy k))
 | D_legacy G e t : L.derives k G e t -> derives k (map Old G) (Legacy e) (Old t)
 | D_widen G e : derives k G e (Old (J.PropTy k)) -> derives k G e Property
 | D_pair G l j a b u v : l<>j -> derives k G a u -> derives k G b v ->
      derives k G (Pair l a j b) (Both (Has l u) (Has j v))
 | D_left G e u v : derives k G e (Both u v) -> derives k G e u
 | D_right G e u v : derives k G e (Both u v) -> derives k G e v
 | D_get G e l t : derives k G e (Has l t) -> derives k G (Get l e) t
 | D_arg G e : derives k G e (Has 0 (Old (J.basic J.Ind))) -> derives k G e (Old J.Arg)
 | D_apply G f a : derives k G f Property -> derives k G a (Old J.Arg) ->
     derives k G (Apply f a) (Old (J.rec_univ k))
 | D_let G a b u v : derives k G a u -> derives k (u::G) b v -> derives k G (LetIn a b) v
 | D_absurd G e t : derives k G e (Old J.void) -> derives k G (Absurd e) t.
Definition self_term p i :=
 LetIn (Pair 0 (Individual i) 2 (Program p)) (Apply (Get 2 (Var 0)) (Var 0)).
Definition total_soundness_statement := forall k G e t, derives k G e t ->
 forall w rho, env k w G rho -> exists a, evaluates k rho e a /\ denotes k w t a.
Definition all_runs_sound_statement := C.X.classical_cases -> forall k G e t, derives k G e t ->
 forall w rho a, env k w G rho -> evaluates k rho e a -> denotes k w t a.
Definition closed_consistency_statement := forall k e, ~derives k [] e (Old J.void).
Definition semantic_consistency_statement :=
 CooperExistence.Fragment J.formed J.W /\
 (forall k w i, J.W (S k) w (J.basic J.Ind) (J.ind i) /\ forall a,~J.W (S k) w J.void a) /\
 total_soundness_statement /\ closed_consistency_statement.
Definition self_term_statement := forall k w p i,
 domain_total k p -> output_safe k p ->
 derives k [] (self_term p i) (Old (J.rec_univ k)) /\
 (forall t, typed_result k p (bearing k i p) t ->
    evaluates k [] (self_term p i) (J.code t)) /\
 exists y, evaluates k [] (self_term p i) y /\ J.W (S k) w (J.rec_univ k) y.

Example public_literal : evaluates 0 [] (Program []) (program_value 0 []).
Proof. constructor. Qed.
