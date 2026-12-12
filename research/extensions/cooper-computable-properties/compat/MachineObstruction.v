From Coq Require Import List Arith Bool.
From General Require Import Trees JointCodec TreeMachine RepresentationStatements.
From TreeCompat Require Import FragmentAt PayloadObstruction.
Import ListNotations.
Set Implicit Arguments.
Module TM := TreeMachine.
Module R := RepresentationStatements.
Module O := PayloadObstruction.
Module J := JointCodec.J.

Inductive template := literal (t:tree) | captured | both (a b:template).
Fixpoint same_tree (s t:tree) : bool := match s,t with
 | leaf i,leaf j => Nat.eqb i j
 | node a b,node c d => same_tree a c && same_tree b d
 | _,_ => false end.
(* In the two samples only the captured function's encoded tree changes.
   The checked expansion theorems below establish this for every name. *)
Fixpoint compare_samples a b : template :=
 if same_tree a b then literal a else match a,b with
 | node l r,node l' r' => both (compare_samples l l') (compare_samples r r')
 | _,_ => captured end.
Fixpoint fill (e:template) v := match e with
 | literal t => t | captured => v | both a b => node (fill a v) (fill b v) end.
Definition output_template mode := compare_samples
 (encode_ty (O.answer_type mode J.empty_fn)) (encode_ty (O.answer_type mode J.id_ind)).
Lemma direct_template f : fill (output_template Direct) (encode_fn f) = encode_ty (O.answer_type Direct f).
Proof. reflexivity. Qed.
Lemma type_template f : fill (output_template ViaType) (encode_fn f) = encode_ty (O.answer_type ViaType f).
Proof. reflexivity. Qed.

(* The input parser preserves the captured name's subtree in register 7.
   To copy a tree a Pair and a Split suffice, without inspecting its contents.
   Locals start at 10, scratch register 8 is reserved for this copy. *)
Definition op := nat -> TM.instruction.
Fixpoint emit (c:template) (dst:nat) : list op := match c with
 | literal t => [fun next => TM.SetTree dst t next]
 | captured => [fun next => TM.Pair 8 7 7 next;
                 fun next => TM.Split 8 dst 8 next next]
 | both l r => emit l dst ++ emit r (S dst) ++
               [fun next => TM.Pair dst dst (S dst) next]
 end.
Fixpoint link pc (ops:list op) := match ops with
 | [] => [] | i::rest => i (S pc) :: link (S pc) rest end.

(* A legal input is a record. The machine follows its first two slots,
   ignoring their gaps and the first field's contents. Using the second
   slot is enough to catch all the self inputs. Every failed match returns
   the ordinary unrestricted record schema, independently of other fields. *)
Definition fallback := TM.Return (encode_ty J.Rec).
Definition field_prefix := [
 TM.Split 0 1 2 1 2; fallback;
 TM.Split 2 1 2 1 3; TM.Split 2 1 2 1 4;
 TM.Split 2 1 2 1 5; TM.Split 2 2 1 1 6; TM.Split 2 3 7 1 7
].
Definition direct_prefix := field_prefix ++ [TM.Dec 3 1 8; TM.Dec 3 9 1].
Definition type_prefix := field_prefix ++ [
 (* Code object tag 3. *)
 TM.Dec 3 1 8; TM.Dec 3 1 9; TM.Dec 3 1 10; TM.Dec 3 11 1;
 TM.Split 7 3 7 1 12;
 (* Singleton type tag 6. *)
 TM.Dec 3 1 13; TM.Dec 3 1 14; TM.Dec 3 1 15; TM.Dec 3 1 16;
 TM.Dec 3 1 17; TM.Dec 3 1 18; TM.Dec 3 19 1;
 TM.Split 7 1 2 1 20; TM.Split 2 3 7 1 21;
 (* Named object tag 1. *)
 TM.Dec 3 1 22; TM.Dec 3 23 1].
Definition build_program prefix mode :=
 prefix ++ link (length prefix) (emit (output_template mode) 10) ++ [TM.Stop 10].
Definition direct_machine := build_program direct_prefix Direct.
Definition type_machine := build_program type_prefix ViaType.

Definition direct_output a := match a with J.named f=>O.answer_type Direct f | _=>J.Rec end.
Definition type_output a := match a with
 | J.code (J.single _ (J.named f)) => O.answer_type ViaType f | _ => J.Rec end.
Definition output_on (select:J.obj->J.ty) fs :=
 match fs with J.slot _ _ (J.slot _ a _) => select a | _=>J.Rec end.

Lemma direct_record_run fs :
 TM.execute (length direct_machine) direct_machine (encode_obj (J.record fs)) =
 Some (encode_ty (output_on direct_output fs)).
Proof.
 destruct fs as [|g x tail]; [reflexivity|]. destruct tail as [|d a tail]; [reflexivity|].
 destruct a; reflexivity.
Qed.

Lemma type_record_run fs :
 TM.execute (length type_machine) type_machine (encode_obj (J.record fs)) =
 Some (encode_ty (output_on type_output fs)).
Proof.
 destruct fs as [|g x tail]; [reflexivity|]. destruct tail as [|d a tail]; [reflexivity|].
 destruct a as [i|h|s|t|]; try reflexivity.
 destruct t; try reflexivity. destruct a; reflexivity.
Qed.

Lemma direct_output_formed a : R.available 1 (direct_output a).
Proof. destruct a; try apply target_formed; repeat split. Qed.
Lemma type_output_formed a : R.available 1 (type_output a).
Proof.
 destruct a as [| | |t|]; try solve [repeat split].
 destruct t; try solve [repeat split]. destruct a; try apply target_formed; repeat split.
Qed.
Lemma on_record_formed select : (forall a, R.available 1 (select a)) ->
 forall fs, R.available 1 (output_on select fs).
Proof. intros A [|g x [|d a tail]]; [repeat split|repeat split|apply A]. Qed.

Lemma sound_from_record_run machine select :
 (forall a, R.available 1 (select a)) ->
 (forall fs, TM.execute (length machine) machine (encode_obj (J.record fs))=
   Some (encode_ty (output_on select fs))) ->
 R.sound_program 1 machine.
Proof.
 intros Safe Run r [i P]. destruct r as [j|h|fs|t|]; try discriminate.
 exists (output_on select fs); split; [now apply on_record_formed|].
 exists (length machine). apply Run.
Qed.

Theorem direct_machine_sound : R.sound_program 1 direct_machine.
Proof. exact (@sound_from_record_run direct_machine direct_output direct_output_formed direct_record_run). Qed.
Theorem type_machine_sound : R.sound_program 1 type_machine.
Proof. exact (@sound_from_record_run type_machine type_output type_output_formed type_record_run). Qed.

Theorem direct_self_result f : R.typed_result 1 direct_machine (O.self_input Direct f) (O.answer_type Direct f).
Proof.
 split; [exists 0; reflexivity|]. split; [apply target_formed|].
 exists (length direct_machine). apply direct_record_run.
Qed.
Theorem type_self_result f : R.typed_result 1 type_machine (O.self_input ViaType f) (O.answer_type ViaType f).
Proof.
 split; [exists 0; reflexivity|]. split; [apply target_formed|].
 exists (length type_machine). apply type_record_run.
Qed.

(* Same graph on the common record domain. The claim demands exactly the
   graph of the fixed-order machine within the internal family mechanism. *)
Definition graph_represents ap (f:J.fn) (p:TM.program) :=
 (forall r, R.input_at 1 r <-> ap f r <> None) /\
 forall r t, R.typed_result 1 p r t -> ap f r = Some (J.code t).

Section Internalization.
Variables (ap:J.fn->J.obj->option J.obj) (aps:J.obj->list J.obj->option J.obj).
Variable judge:nat->J.world->J.ty->J.obj->Prop.
Variable M : Signature.FragmentAt ap aps J.formed judge.
Hypothesis Unary : forall h x, aps (J.named h) [x]=ap h x.
Hypothesis Empty : forall x, ap J.empty_fn x=None.

Lemma represented_machine_typed p f : R.sound_program 1 p -> graph_represents ap f p ->
 judge 2 J.open_case (J.arr J.Arg (J.univ 1)) (J.named f).
Proof.
 intros S [Domain Run]. apply (proj2 (@Signature.functions ap aps J.formed judge M
   2 J.open_case J.Arg (J.univ 1) eq_refl eq_refl)).
 exists f. split; [reflexivity|]. split.
 - intro r. rewrite (@O.argument_exact ap aps judge M r). apply Domain.
 - intros r y E. assert (X : R.input_at 1 r) by (apply Domain; congruence).
   destruct (S r X) as [t [[Form Rec] Halt]].
   assert (T : R.typed_result 1 p r t) by (repeat split; assumption).
   specialize (Run r t T). rewrite E in Run; injection Run as ->.
   apply (proj1 (proj2 (proj2 (Signature.orders M 1 J.open_case)))). exact Form.
Qed.

Theorem represented_diagonal_machine_impossible mode p :
 R.sound_program 1 p ->
 (forall f, R.typed_result 1 p (O.self_input mode f) (O.answer_type mode f)) ->
 ~ exists f, graph_represents ap f p.
Proof.
 intros S Self [f G]. eapply (@O.diagonal_impossible mode ap aps judge M Unary Empty f).
 - exact (represented_machine_typed S G).
 - exact (proj2 G _ _ (Self f)).
Qed.

Theorem no_internal_direct_machine : ~exists f, graph_represents ap f direct_machine.
Proof. eapply represented_diagonal_machine_impossible; [exact direct_machine_sound|exact direct_self_result]. Qed.
Theorem no_internal_type_code_machine : ~exists f, graph_represents ap f type_machine.
Proof. eapply represented_diagonal_machine_impossible; [exact type_machine_sound|exact type_self_result]. Qed.
End Internalization.

Print Assumptions direct_machine_sound.
Print Assumptions type_machine_sound.
Print Assumptions no_internal_direct_machine.
Print Assumptions no_internal_type_code_machine.
Eval compute in (length direct_machine,length type_machine).

From General Require Import RepresentationProofs.
Theorem machines_are_fixed_order_properties :
 R.property 1 (R.program_value 1 direct_machine) /\
 R.property 1 (R.program_value 1 type_machine).
Proof. split; apply stored_property; [exact direct_machine_sound|exact type_machine_sound]. Qed.

(* Genuine self-application as a numerically tagged program is licensed.
   It follows the fallback branch. This is distinct from the internal
   self equation that would follow if the very same graph had a by_paths
   family name. *)
Theorem numeric_self_uses_fallback :
 R.application 1 (R.program_value 1 direct_machine) (R.bearing 1 0 direct_machine) (J.code J.Rec) /\
 R.application 1 (R.program_value 1 type_machine) (R.bearing 1 0 type_machine) (J.code J.Rec).
Proof.
 split; apply stored_application; exists J.Rec; split; [reflexivity| |reflexivity|].
 all: split; [exists 0; reflexivity|]; split; [split; [reflexivity|exact I]|].
 - exists (length direct_machine). apply direct_record_run.
 - exists (length type_machine). apply type_record_run.
Qed.

Print Assumptions machines_are_fixed_order_properties.
Print Assumptions numeric_self_uses_fallback.
