From Coq Require Import List Bool Arith.
From Checkpoint Require Import OwnerStatements.
Import ListNotations.

Definition exact_roster w ds :=
  forall d, In d ds <-> exists e, dog_evidence w d e.
Definition every_dog_has_some_owner w := forall d de, dog_evidence w d de ->
  exists o e, owns_evidence w o d e.
Definition finite_witness_statement : Prop := forall w ds, exact_roster w ds ->
  (every_dog_has_some_owner w <-> exists rows, witnesses_every_dog w (owner_body rows)).
Definition infinite_rule_statement : Prop := forall r, dog_input all_dogs r ->
  exists d, read_dog r = Some d /\
    M.record_typing (model all_dogs) (owner_record d 0) (owner_type d).

(* Store the lookup body by its variable data: projection of x, first-hit
   lookup, and the output layout are fixed by the interpreter [owner_body].
   The outer cons fields are head and tail; the row fields are dog, owner
   and evidence. The stored code uses ordinary finite Atlas TTR records. *)
Definition row_value d o e : T.val atom := T.VRec
  [(0,T.VBase (Person d));(1,T.VBase (Person o));(2,T.VBase (Evidence e))].
Fixpoint table_value (rows : answers) : T.val atom := match rows with
  | [] => T.VRec []
  | (d,(o,e))::rest => T.VRec [(0,row_value d o e);(1,table_value rest)]
  end.
Fixpoint decode_table (v : T.val atom) : option answers := match v with
  | T.VRec [] => Some []
  | T.VRec [(0,T.VRec [(0,T.VBase (Person d)); (1,T.VBase (Person o));
                        (2,T.VBase (Evidence e))]); (1,tail)] =>
    option_map (cons (d,(o,e))) (decode_table tail)
  | _ => None
  end.
Definition cont := 3.
Definition carry rows r := (cont,table_value rows)::r.
Definition apply_stored_owner r :=
  match T.rlookup r cont with
  | Some v => match decode_table v with
    | Some rows => run_owner rows r | None => None end
  | None => None end.
Definition storage_round_trip_statement : Prop :=
  (forall rows, decode_table (table_value rows) = Some rows) /\
  (forall rows r, apply_stored_owner (carry rows r) = run_owner rows r) /\
  (forall rows w d de, dog_evidence w d de -> dog_input w (carry rows (dog_record d de))).
Definition owner_field v := L.get atom v (L.Arg y).

(* Only the y field of the two successful answers is prescribed. The
   old function is free to return any further fields, in any layout. *)
Definition old_dog_owner_impossible_statement : Prop :=
  ~ exists f a b,
    L.apply atom f (encode (T.VRec (dog_record 0 10))) = Some a /\
    L.apply atom f (encode (T.VRec (dog_record 1 11))) = Some b /\
    owner_field a = Some (L.Atom atom (Person 2)) /\
    owner_field b = Some (L.Atom atom (Person 3)).
Example self_stored_Fido :
  apply_stored_owner (carry table (dog_record 0 10)) =
  Some (encode (T.VRec (owner_record 2 20))).
Proof. reflexivity. Qed.
Example no_forged_table : decode_table (T.VBase (Evidence 20)) = None.
Proof. reflexivity. Qed.
