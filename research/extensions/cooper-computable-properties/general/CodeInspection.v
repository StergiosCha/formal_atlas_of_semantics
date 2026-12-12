(* A single finite program can inspect a stored source. Programs that agree
   extensionally can consequently be distinguished by an admissible context. *)
From Coq Require Import List Bool Arith.
From General Require Import JointCodec TreeMachine TreeNumbering RepresentationStatements RepresentationProofs
 WitnessPrograms IntensionalIdentity.
Import ListNotations.
Definition number_for_probe (p:program) := source_number p.

(* Two countdown registers compare natural leaves. All failures return Rec. *)
Definition read_source_probe : program := [
 Split 0 9 1 20 1; Split 1 9 2 20 2; Split 2 9 1 20 3;
 Split 1 9 2 20 4; Split 2 3 9 20 5; Split 3 9 1 20 6;
 Split 1 9 2 20 7; Split 2 9 1 20 8; Split 1 9 2 20 9;
 Split 2 3 9 20 10; Split 3 9 4 20 11; Split 4 8 9 12 20;
 SetTree 5 (leaf (number_for_probe first_constant)) 13;
 Dec 4 15 14; Dec 5 20 13; Dec 5 16 20;
 Return (encode_ty J.Arg); Return (encode_ty J.Rec); Return (encode_ty J.Rec);
 Return (encode_ty J.Rec); Return (encode_ty J.Rec)].
Definition compare_number a b := if Nat.eqb a b then encode_ty J.Arg else encode_ty J.Rec.
Definition probe_statement := forall k,
 property k (program_value k read_source_probe) /\
 (forall i, application k (program_value k read_source_probe) (bearing k i first_constant) (J.code J.Arg)) /\
 (forall i, application k (program_value k read_source_probe) (bearing k i second_constant) (J.code J.Rec)).

Example different_probe_outputs : J.Arg<>J.Rec.
Proof. discriminate. Qed.
Lemma compare_run : forall a b s, s 4=leaf a -> s 5=leaf b ->
 exists fuel,run fuel read_source_probe 13 s=Some (compare_number a b).
Proof.
 induction a as [|a IH]; intros [|b] s A B.
 - exists 3; cbn; rewrite A; cbn; rewrite B; reflexivity.
 - exists 3; cbn; rewrite A; cbn; rewrite B; reflexivity.
 - exists 3; cbn; rewrite A; cbn; rewrite B; reflexivity.
 - set (s' := update (update s 4 (leaf a)) 5 (leaf b)).
   destruct (IH b s' eq_refl eq_refl) as [f H]. exists (S (S f)).
   assert (S1:step read_source_probe 13 s=next 14 (update s 4 (leaf a))) by (cbn;now rewrite A).
   assert (S2:step read_source_probe 14 (update s 4 (leaf a))=next 13 s') by (cbn;now rewrite B).
   cbn [run];rewrite S1,S2; exact H.
Qed.

(* A verified case analysis on symbolic input avoids expanding program
   numbers. Each successful split continues to the next node on this path. *)
Fixpoint descend (path:list bool) t := match path,t with
 | [],_=>Some t | bit::rest,node a b=>descend rest (if bit then b else a) | _,_=>None end.
Definition probe_path := [true;true;true;true;false;true;true;true;true;false;true].
Definition observed_number t := match descend probe_path t with Some (leaf n)=>Some n | _=>None end.
Definition probe_answer t := match observed_number t with
 | Some n=>compare_number n (number_for_probe first_constant) | None=>encode_ty J.Rec end.
Lemma probe_runs x : exists fuel, execute fuel read_source_probe x=Some (probe_answer x).
Proof.
 unfold probe_answer, observed_number, probe_path. unfold execute.
 Ltac fallback := exists 14; reflexivity.
 let rec walk rem t := lazymatch rem with
 | nil => let n:=fresh "payload" in destruct t as [n|la lb]; [idtac|fallback]
 | true :: ?rest => let n:=fresh in let a:=fresh in let b:=fresh in
     destruct t as [n|a b]; [fallback|walk rest b]
 | false :: ?rest => let n:=fresh in let a:=fresh in let b:=fresh in
     destruct t as [n|a b]; [fallback|walk rest a]
 end in let path:=eval unfold probe_path in probe_path in walk path x.
 match goal with |- exists f,run f ?p 0 ?s=Some ?y =>
    enough (K:exists f,run (13+f) p 0 s=Some y) by (destruct K as [f K];eauto) end.
 cbn [Nat.add run step nth_error read_source_probe initial update Nat.eqb].
 match goal with |- exists f, run f _ 13 ?regs = _ =>
     apply (compare_run _ _ regs);reflexivity end.
Qed.
Lemma probe_total k : sound_program k read_source_probe.
Proof.
 intros r R. destruct (probe_runs (encode_obj r)) as [f F].
 unfold probe_answer in F. destruct (observed_number (encode_obj r)) as [v|].
 - unfold compare_number in F. destruct (v =? number_for_probe first_constant);
   [exists J.Arg|exists J.Rec]; split; [split;[reflexivity|exact I]|exists f;exact F|
                                       split;[reflexivity|exact I]|exists f;exact F].
 - exists J.Rec. split; [split;[reflexivity|exact I]|exists f;exact F].
Qed.
Lemma probe_bearing k i p : probe_answer (encode_obj (bearing k i p)) =
 compare_number (number_for_probe p) (number_for_probe first_constant).
Proof. reflexivity. Qed.
Lemma program_numbers_differ : (number_for_probe second_constant =? number_for_probe first_constant)=false.
Proof.
 apply Nat.eqb_neq. intro E. unfold number_for_probe in E. apply (f_equal read_source) in E.
 rewrite !source_number_round_trip in E; discriminate.
Qed.
Local Opaque source_number number_for_probe.
Theorem program_text_observable : probe_statement.
Proof.
 intro k. split; [apply stored_property,probe_total|].
 pose proof program_numbers_differ as Diff.
 split; intro i; apply stored_application;
 [exists J.Arg|exists J.Rec]; split; try reflexivity; split; [exists i;reflexivity| |exists i;reflexivity|];
 split; try (split; [reflexivity|exact I]).
 - destruct (probe_runs (encode_obj (bearing k i first_constant))) as [f F]. exists f.
   rewrite probe_bearing in F. unfold compare_number in F. now rewrite Nat.eqb_refl in F.
 - destruct (probe_runs (encode_obj (bearing k i second_constant))) as [f F]. exists f.
   rewrite probe_bearing in F. unfold compare_number in F. now rewrite Diff in F.
Qed.
