(* A finite presentation of the actual preceding joint syntax. Every ordinary
   field, nested value and syntactic constructor is preserved. A classifier's
   certificate is represented by its canonical program number. *)
From Coq Require Import List Arith Bool.
From Programmable Require CooperJoint Classifiers.
From General Require Export Trees.
Module J := CooperJoint.
Module C := Classifiers.
Definition tag n t := node (leaf n) t.
Definition numeral_tag n k := tag n (leaf k).
Fixpoint encode_list {A} (f:A->tree) (xs:list A) :=
 match xs with nil=>leaf 0 | cons a tail=>node (f a) (encode_list f tail) end.
Definition encode_paths := encode_list (encode_list leaf).
Definition encode_fn f := match f with
 | J.empty_fn => leaf 0 | J.id_ind => leaf 1 | J.dog_family => leaf 2
 | J.no_dog_family => leaf 3 | J.pair_family => leaf 4
 | J.pair_at i => numeral_tag 0 i | J.id_records n=>numeral_tag 1 n
 | J.record_dog n=>numeral_tag 2 n
 | J.record_test n c=>tag 3 (node (leaf n) (leaf (C.number_of c))) end.
Definition encode_base b := match b with J.Ind=>leaf 0 | J.FunctionNames=>leaf 1 | J.Nothing=>leaf 2 end.
Definition encode_world w := match w with J.open_case=>leaf 0 | J.settled=>leaf 1 end.
Fixpoint encode_ty t : tree := match t with
 | J.basic b => tag 0 (encode_base b) | J.dog i=>numeral_tag 1 i | J.contrary i=>numeral_tag 2 i
 | J.pair_atom i j=>tag 3 (node (leaf i) (leaf j))
 | J.arr s u=>tag 4 (node (encode_ty s) (encode_ty u))
 | J.pi s f=>tag 5 (node (encode_ty s) (encode_fn f))
 | J.single s a=>tag 6 (node (encode_ty s) (encode_obj a))
 | J.join s u=>tag 7 (node (encode_ty s) (encode_ty u))
 | J.meet s u=>tag 8 (node (encode_ty s) (encode_ty u))
 | J.neg s=>tag 9 (encode_ty s) | J.univ k=>numeral_tag 10 k | J.rec_univ k=>numeral_tag 11 k
 | J.empty_rec=>leaf 12 | J.schema ss=>tag 13 (encode_specs ss)
 | J.signal w=>tag 14 (encode_world w) end
with encode_obj a : tree := match a with
 | J.ind i=>numeral_tag 0 i | J.named f=>tag 1 (encode_fn f)
 | J.record fs=>tag 2 (encode_fields fs) | J.code t=>tag 3 (encode_ty t) | J.junk=>leaf 4 end
with encode_fields fs : tree := match fs with
 | J.no_fields=>leaf 0
 | J.slot d a tail=>node (leaf d) (node (encode_obj a) (encode_fields tail)) end
with encode_specs ss : tree := match ss with
 | J.no_specs=>leaf 0
 | J.plain d t tail=>tag 0 (node (leaf d) (node (encode_ty t) (encode_specs tail)))
 | J.dependent d f ps tail=>tag 1 (node (leaf d) (node (encode_fn f)
                                  (node (encode_paths ps) (encode_specs tail)))) end.

Definition codec_faithful_statement := C.X.classical_cases ->
 (forall t u, encode_ty t=encode_ty u -> t=u) /\
 (forall a b, encode_obj a=encode_obj b -> a=b) /\
 (forall fs gs, encode_fields fs=encode_fields gs -> fs=gs) /\
 (forall ss zs, encode_specs ss=encode_specs zs -> ss=zs).
Example different_field_layouts :
 encode_obj (J.record (J.slot 0 (J.ind 1) J.no_fields)) <>
 encode_obj (J.record (J.slot 1 (J.ind 1) J.no_fields)).
Proof. discriminate. Qed.
