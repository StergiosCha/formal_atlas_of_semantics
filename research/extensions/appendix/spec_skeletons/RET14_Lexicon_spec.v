(* Retore, The Montagovian Generative Lexicon (2014), 2.3, pp. 210-212,
   Term 1; 2.4, Fig. 3, pp. 212-213; 3.1, (6)-(8), p. 214.
   Our explicitly typed, de Bruijn representation and finite lexical
   compatibility decision are checkpoint choices. *)
From Coq Require Import List Bool Arith.
Import ListNotations.
Inductive sort := Truth | Town | Place | People | Club | Book | Material | Content.
Inductive ty := base (s:sort) | var (i:nat) | arr (a b:ty) | all (body:ty).
Definition eqty : forall a b:ty, {a=b}+{a<>b}.
Proof. decide equality; decide equality. Defined.
Fixpoint shift (c:nat) (a:ty) : ty :=
  match a with base s => base s | var i => var (if c <=? i then S i else i)
  | arr b d => arr (shift c b) (shift c d) | all b => all (shift (S c) b) end.
Fixpoint subst (c:nat) (u a:ty) : ty :=
  match a with base s => base s
  | var i => match Nat.compare i c with Eq=>u | Lt=>var i | Gt=>var (pred i) end
  | arr b d=>arr (subst c u b) (subst c u d)
  | all b=>all (subst (S c) (shift 0 u) b) end.
Fixpoint scoped (n:nat) (a:ty) : bool :=
  match a with base _=>true | var i=>i <? n | arr b c=>scoped n b && scoped n c
  | all b=>scoped (S n) b end.
Definition truth:=base Truth.
Definition property a:=arr a truth.
Inductive transfer := AsTown | AsPlace | AsPeople | AsClub | AsMaterial | AsContent.
Definition source f := match f with AsMaterial | AsContent=>Book | _=>Town end.
Definition target f := match f with AsTown=>Town | AsPlace=>Place | AsPeople=>People
  | AsClub=>Club | AsMaterial=>Material | AsContent=>Content end.
Inductive symbol := ForallF | AndTruth | Liverpool | PrintedBook | Spread | Voted | Won
  | Heavy | Interesting | Cast (f:transfer).
Definition signature k :=
 match k with ForallF=>all (arr (property (var 0)) truth)
 | AndTruth=>arr truth (arr truth truth) | Liverpool=>base Town | PrintedBook=>base Book
 | Spread=>property (base Place) | Voted=>property (base People) | Won=>property (base Club)
 | Heavy=>property (base Material) | Interesting=>property (base Content)
 | Cast f=>arr (base (source f)) (base (target f)) end.
Inductive term := v (i:nat) | cst (k:symbol) | lam (a:ty) (m:term) | app (f x:term)
 | tlam (m:term) | tapp (m:term) (a:ty).
(* Type abstraction lifts the types of free term variables. *)
Fixpoint infer (n:nat) (env:list ty) (m:term) : option ty :=
 match m with v i=>nth_error env i | cst k=>Some (signature k)
 | lam a b=>if scoped n a then option_map (arr a) (infer n (a::env) b) else None
 | app f x=>match infer n env f,infer n env x with
     | Some (arr a b),Some d=>if eqty a d then Some b else None | _,_=>None end
 | tlam b=>option_map all (infer (S n) (map (shift 0) env) b)
 | tapp b a=>if scoped n a then match infer n env b with
      | Some (all d)=>Some (subst 0 a d) | _=>None end else None end.
Definition typeof:=infer 0 [].
Definition idF:=tlam (lam (var 0) (v 0)).
(* pp. 211-212, Term 1. At the conjunction body, g,f,x,Q,P have
   indices 0,1,2,3,4. Under the third type binder, xi,beta,alpha are 0,1,2. *)
Definition andF :=
  tlam (tlam (lam (property (var 1)) (lam (property (var 0))
    (tlam (lam (var 0) (lam (arr (var 0) (var 2)) (lam (arr (var 0) (var 1))
      (app (app (cst AndTruth) (app (v 4) (app (v 1) (v 2))))
                               (app (v 3) (app (v 0) (v 2))))))))))).
Definition and_type := all (all (arr (property (var 1)) (arr (property (var 0))
  (all (arr (var 0) (arr (arr (var 0) (var 2)) (arr (arr (var 0) (var 1)) truth))))))).
Definition combine noun p q f g :=
 let pq:=app (app (tapp (tapp andF (base (target f))) (base (target g))) (cst p)) (cst q) in
 app (app (app (tapp pq (base (source f))) (cst noun)) (cst (Cast f))) (cst (Cast g)).
Definition unary noun p f:=app (cst p) (app (cst (Cast f)) (cst noun)).
(* A term in the core first-order normal form has a primitive head and
   a list of arguments. Closed type/term applications are evaluated by
   closures. Type arguments are erased only after explicit type checking. *)
Inductive value := atom (k:symbol) | applied (f x:value) | clos (body:term) (env:list value)
  | typeclos (body:term) (env:list value).
Fixpoint evaluate (fuel:nat) (env:list value) (m:term) : option value :=
 match fuel with 0=>None | S k=>match m with
 | v i=>nth_error env i | cst s=>Some (atom s) | lam _ b=>Some (clos b env)
 | tlam b=>Some (typeclos b env)
 | tapp f _=>match evaluate k env f with Some (typeclos b e)=>evaluate k e b
      | Some x=>Some x | None=>None end
 | app f x=>match evaluate k env f,evaluate k env x with
     | Some (clos b e),Some a=>evaluate k (a::e) b
     | Some h,Some a=>Some (applied h a) | _,_=>None end end end.
Definition normal m:= match typeof m with Some _=>evaluate 32 [] m | None=>None end.
Definition transfer_eq : forall f g:transfer, {f=g}+{f<>g}.
Proof. decide equality. Defined.
Definition rigid f := match f with AsClub=>true | _=>false end.
(* Section 2.4: a rigid use excludes every other sense including the
   identity. Repeating the very same transfer does not mix senses. *)
Definition compatible (is_rigid:transfer->bool) f g :=
 if transfer_eq f g then true else negb (is_rigid f || is_rigid g).
Definition license r noun p q f g :=
 if compatible r f g then normal (combine noun p q f g) else None.
Definition meaning noun p q f g :=
 let arg h := applied (atom (Cast h)) (atom noun) in
 applied (applied (atom AndTruth) (applied (atom p) (arg f))) (applied (atom q) (arg g)).
Definition inhabitants_quantifier_statement : Prop := forall a, scoped 0 a=true ->
 typeof (tapp (cst ForallF) a)=Some (arr (property a) truth).
Definition assembly_statement : Prop := forall noun p q f g,
 typeof (combine noun p q f g)=Some truth -> normal (combine noun p q f g)=Some (meaning noun p q f g).
Definition rigidity_statement : Prop := forall r noun p q f g,
 typeof (combine noun p q f g)=Some truth ->
 (license r noun p q f g=Some (meaning noun p q f g) <-> compatible r f g=true).

Example quantifies_over_towns_and_over_town_properties :
 typeof (tapp (cst ForallF) (base Town))=Some (arr (property (base Town)) truth) /\
 typeof (tapp (cst ForallF) (property (base Town)))=Some (arr (property (property (base Town))) truth).
Proof. split; reflexivity. Qed.
Example predicate_is_wrong_level : typeof (app (tapp (cst ForallF) (property (base Place))) (cst Spread))=None.
Proof. reflexivity. Qed.
Example specialization_reduces_identity : normal (app (tapp idF (property (base Place))) (cst Spread))=Some (atom Spread).
Proof. reflexivity. Qed.
Example substitution_under_a_type_binder_avoids_capture :
 subst 0 (var 0) (all (arr (var 1) (var 0)))=all (arr (var 1) (var 0)).
Proof. reflexivity. Qed.
Example a_free_type_cannot_enter_a_closed_term : typeof (tapp (cst ForallF) (var 0))=None.
Proof. reflexivity. Qed.
Example term_one_as_printed : typeof andF=Some and_type.
Proof. reflexivity. Qed.
Example each_liverpool_predication_works :
 typeof (unary Liverpool Spread AsPlace)=Some truth /\ typeof (unary Liverpool Voted AsPeople)=Some truth /\
 typeof (unary Liverpool Won AsClub)=Some truth.
Proof. repeat split; reflexivity. Qed.
Example both_combinations_well_typed :
 typeof (combine Liverpool Spread Voted AsPlace AsPeople)=Some truth /\
 typeof (combine Liverpool Voted Won AsPeople AsClub)=Some truth.
Proof. split; reflexivity. Qed.
Example flexible_pair_licensed : license rigid Liverpool Spread Voted AsPlace AsPeople=
 Some (meaning Liverpool Spread Voted AsPlace AsPeople).
Proof. reflexivity. Qed.
Example rigid_club_excludes_people_and_identity :
 license rigid Liverpool Voted Won AsPeople AsClub=None /\ compatible rigid AsClub AsTown=false.
Proof. split; reflexivity. Qed.
Example change_only_rigidity : license (fun _=>false) Liverpool Voted Won AsPeople AsClub=
 Some (meaning Liverpool Voted Won AsPeople AsClub).
Proof. reflexivity. Qed.
Example wrong_transfer_still_fails_when_every_transfer_is_flexible :
 license (fun _=>false) Liverpool Voted Won AsPeople AsPlace=None.
Proof. reflexivity. Qed.
Example book_has_two_flexible_aspects :
 license rigid PrintedBook Heavy Interesting AsMaterial AsContent=
 Some (meaning PrintedBook Heavy Interesting AsMaterial AsContent).
Proof. reflexivity. Qed.

(* 3.3, p. 215, (11c-d). Both concern the duration of signing and
   legibility of the signature. Test the expressive limit of one fixed
   compatibility value for that pair. The paper gives judgments, but
   supplies no lexical entries distinguishing the two durations here. *)
Inductive duration := OneMinute | ThreeMonths.
Definition signature_judgment d := match d with OneMinute=>true | ThreeMonths=>false end.
Definition fits_both (license_at:duration->bool) :=
 forall d, license_at d=signature_judgment d.
Definition duration_blind_statement : Prop :=
 forall pair_license:bool, ~fits_both (fun _=>pair_license).
Example always_licensed_misses_months : (fun _:duration=>true) ThreeMonths<>signature_judgment ThreeMonths.
Proof. discriminate. Qed.
Example always_blocked_misses_minute : (fun _:duration=>false) OneMinute<>signature_judgment OneMinute.
Proof. discriminate. Qed.
(* Proposed reading of the GR3 paraphrase, section 3.2, p. 215, (9).
   A finite relation models who follows the path and who descends for
   two hours. The source does not require an actual traveller. *)
Definition path_condition {Walker:Type} (follows during_two_hours:Walker->Prop) :=
 forall w, follows w -> during_two_hours w.
Example no_actual_walker_required :
 path_condition (fun _:unit=>False) (fun _=>False) /\ ~exists w:unit, False.
Proof. split; [intros w h; exact h|intros [w h]; exact h]. Qed.
Example one_fast_walker_separates_universal_from_existential :
 (exists w:bool, (fun _=>True) w /\ w=true) /\
 ~ path_condition (fun _:bool=>True) (fun w=>w=true).
Proof. split; [exists true; auto|intros h; discriminate (h false I)]. Qed.
