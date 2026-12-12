(* Cooper (2023), p.104, pp.401-403, 407-409; Robin's dog-owner example.
   Our extension: an exact symbolic evaluator, table entries and a fixed
   situation's ownership witnesses. No new primitives in the imported core. *)
From Coq Require Import List Bool Arith Lia.
From ttr Require TTR TTR_Model.
From Checkpoint Require CooperLambdaStructures.
Import ListNotations.
Module L := CooperLambdaStructures.
Module T := TTR.
Module M := TTR_Model.

(* An old structure can be used as a complete function, with exactly its
   original (possibly undefined) application. Lookup uses the first hit. *)
Inductive body (A : Type) :=
| Legacy (f : L.st A)
| Input
| Project (field : L.label) (source : body A)
| Lookup (entries : list (A * L.st A)) (key : body A).
Arguments Legacy {A} _.
Arguments Input {A}.
Arguments Project {A} _ _.
Arguments Lookup {A} _ _.

Fixpoint first_hit {A B} (eqb : A -> A -> bool) (k : A) (rows : list (A*B)) :=
  match rows with
  | [] => None
  | (d,v)::rs => if eqb d k then Some v else first_hit eqb k rs
  end.

Fixpoint execute {A} (eqb : A -> A -> bool) (b : body A) (arg : L.st A) :=
  match b with
  | Legacy f => L.apply A f arg
  | Input => Some arg
  | Project l e =>
      match execute eqb e arg with Some v => L.get A v l | None => None end
  | Lookup rows e =>
      match execute eqb e arg with
      | Some (L.Atom _ k) => first_hit eqb k rows
      | _ => None
      end
  end.

Inductive atom := Person (id : nat) | Evidence (id : nat).
Definition atom_eqb a b := match a,b with
  | Person x,Person y | Evidence x,Evidence y => Nat.eqb x y | _,_ => false end.
Inductive sort := Individual | EvidenceObject.
Inductive pred := Dog | OwnerOf (dog : nat).
Record situation := {
  dog_evidence : nat -> nat -> Prop;
  owns_evidence : nat -> nat -> nat -> Prop (* owner, dog, token *)
}.
Definition kind a := match a with Person _ => Individual | Evidence _ => EvidenceObject end.
Definition model (w : situation) : M.model atom sort pred :=
  {| M.basic_extension := fun a s => kind a = s;
     M.ptype_extension := fun p args v =>
       match args, v with
       | [Person k], T.VBase (Evidence e) =>
           match p with Dog => dog_evidence w k e | OwnerOf d => owns_evidence w k d e end
       | _,_ => False end |}.

Definition x := 0. Definition y := 1. Definition ev := 2.
Definition dog_type : T.rty sort pred := [(x,T.TBase Individual);(ev,T.TPty Dog [[x]])].
(* Specialise the binary ownership ptype to the already projected input dog. *)
Definition owner_type d : T.rty sort pred :=
  [(y,T.TBase Individual);(ev,T.TPty (OwnerOf d) [[y]])].
Definition dog_record d e : T.rec atom :=
  [(x,T.VBase (Person d));(ev,T.VBase (Evidence e))].
Definition owner_record o e : T.rec atom :=
  [(y,T.VBase (Person o));(ev,T.VBase (Evidence e))].
Definition dog_input w r := T.wf_rec atom r /\ M.record_typing (model w) r dog_type.

Fixpoint encode (v : T.val atom) : L.st atom :=
  match v with
  | T.VBase a => L.Atom atom a
  | T.VRec r =>
    (fix fields (ls : T.rec atom) := match ls with
       | [] => L.Empty atom
       | (l,v')::tl => L.Field atom (L.Arg l) (encode v') (fields tl)
     end) r
  end.

Definition answers := list (nat * (nat*nat)). (* dog, (owner, evidence token) *)
Definition entry (r : nat*(nat*nat)) :=
  (Person (fst r), encode (T.VRec (owner_record (fst (snd r)) (snd (snd r))))).
Definition owner_body (rows : answers) : body atom :=
  Lookup (map entry rows) (Project (L.Arg x) Input).
Definition read_dog (r : T.rec atom) := match T.rlookup r x with
  | Some (T.VBase (Person d)) => Some d | _ => None end.
Definition run_owner rows r := execute atom_eqb (owner_body rows) (encode (T.VRec r)).

Definition witnesses_every_dog (w : situation) (b : body atom) : Prop :=
  forall r, dog_input w r -> exists d o e, read_dog r = Some d /\
    execute atom_eqb b (encode (T.VRec r)) = Some (encode (T.VRec (owner_record o e))) /\
    M.record_typing (model w) (owner_record o e) (owner_type d).
Definition sound_cover w rows := forall d de, dog_evidence w d de ->
  exists o e, first_hit Nat.eqb d rows = Some (o,e) /\ owns_evidence w o d e.

Definition model_admissible_statement : Prop := forall w,
  M.admissible atom sort pred (fun _ => [Individual]) (model w).
Definition projection_bridge_statement : Prop := forall r l,
  L.get atom (encode (T.VRec r)) (L.Arg l) = option_map encode (T.rlookup r l).
Definition owner_characterization_statement : Prop := forall w rows,
  witnesses_every_dog w (owner_body rows) <-> sound_cover w rows.
Definition richer_records_agree_statement : Prop := forall rows r1 r2,
  read_dog r1 = read_dog r2 -> run_owner rows r1 = run_owner rows r2.
Definition legacy_conservative_statement : Prop := forall A eqb (f a : L.st A),
  execute eqb (Legacy f) a = L.apply A f a.
Definition swap_body : body bool :=
  Lookup [(false,L.Atom bool true);(true,L.Atom bool false)] Input.
Definition strictly_more_expressive_statement : Prop :=
  (forall a, execute Bool.eqb swap_body (L.Atom bool a) = Some (L.Atom bool (negb a))) /\
  ~ exists f, forall a, L.apply bool f (L.Atom bool a) = Some (L.Atom bool (negb a)).

Definition village : situation :=
 {| dog_evidence := fun d e => d < 2 /\ e=10+d;
    owns_evidence := fun o d e => o=2+d /\ e=20+d |}.
Definition table : answers := [(0,(2,20));(1,(3,21))].
Definition expanded : situation :=
 {| dog_evidence := fun d e => d < 3 /\ e=10+d; owns_evidence := owns_evidence village |}.
Definition all_dogs : situation :=
 {| dog_evidence := fun _ e => e=0; owns_evidence := fun o d e => o=d /\ e=0 |}.
Definition infinite_table_limit_statement : Prop :=
  ~ exists rows, witnesses_every_dog all_dogs (owner_body rows).
Definition proposed_witness_examples_statement : Prop :=
  witnesses_every_dog village (owner_body table) /\
  ~ witnesses_every_dog expanded (owner_body table) /\
  ~ witnesses_every_dog village (owner_body ((0,(2,99))::table)).

Example Fido_with_extra_field :
  let r := dog_record 0 10 in let s := (8,T.VRec [] )::r in
  run_owner table r = Some (encode (T.VRec (owner_record 2 20))) /\
  run_owner table s = run_owner table r.
Proof. repeat split. Qed.
Example evidence_sensitive :
 M.record_typing (model village) (owner_record 2 20) (owner_type 0) /\
 ~ M.record_typing (model village) (owner_record 2 99) (owner_type 0).
Proof. cbv; intuition congruence. Qed.
Example uncovered_dog : run_owner table (dog_record 2 12) = None.
Proof. reflexivity. Qed.

(* IWCS (2025), p.122, (8)-(15). Exact symbolic one-slot interpretation.
   'empty' is an abstract placeholder for I; there is no vector decoder. *)
Fixpoint replace_field {A} (key : L.label) (value tree : L.st A) : option (L.st A) :=
  match tree with
  | L.Field _ k v rest =>
    if L.label_eqb k key then Some (L.Field A k value rest)
    else option_map (L.Field A k v) (replace_field key value rest)
  | _ => None
  end.
Record single_slot A := { target_field : L.label; slot_body : L.st A }.
Definition insert_slot {A} (q : single_slot A) (a : L.st A) :=
  replace_field (target_field A q) a (slot_body A q).
Definition iwcs_agreement_statement : Prop := forall A (ind chase : A) dog answer,
  let old := L.lam A ind (L.pt2 A chase dog (L.Quote A [L.Body; L.Arg 2])) in
  let new := {|target_field := L.Arg 2; slot_body := L.pt2 A chase dog (L.Empty A)|} in
  L.closed A dog -> L.apply A old answer = insert_slot new answer /\
  insert_slot new answer = Some (L.pt2 A chase dog answer).
Example iwcs_dog52_cat43 : insert_slot
  {|target_field := L.Arg 2; slot_body := L.pt2 nat 7 (L.Atom nat 52) (L.Empty nat)|}
  (L.Atom nat 43) = Some (L.pt2 nat 7 (L.Atom nat 52) (L.Atom nat 43)).
Proof. reflexivity. Qed.
