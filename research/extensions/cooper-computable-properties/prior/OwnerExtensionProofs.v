From Coq Require Import List Bool Arith Lia.
From Checkpoint Require Import OwnerStatements OwnerProofs OwnerExtensionStatements.
Import ListNotations.

Lemma build_table w ds :
  (forall d, In d ds -> exists o e, owns_evidence w o d e) ->
  exists rows, forall d, In d ds -> exists o e,
    first_hit Nat.eqb d rows = Some (o,e) /\ owns_evidence w o d e.
Proof.
  induction ds as [|i ds IH]; intro H.
  - exists []; intros d [].
  - destruct (H i (or_introl eq_refl)) as [o [e Own]].
    destruct (IH (fun d K => H d (or_intror K))) as [rows Good].
    exists ((i,(o,e))::rows). intros d Hin. cbn [first_hit].
    destruct (Nat.eqb_spec i d) as [->|Ne].
    + exists o,e; auto.
    + apply Good. cbn in Hin; tauto.
Qed.

Theorem finite_witness : finite_witness_statement.
Proof.
  intros w ds roster. split.
  - intro H. destruct (build_table w ds) as [rows Good].
    + intros d Hin. apply roster in Hin as [de Dog]. exact (H d de Dog).
    + exists rows. apply owner_characterization. intros d de Hd.
      apply Good, roster. now exists de.
  - intros [rows H] d de D. apply owner_characterization in H.
    destruct (H d de D) as [o [e [_ Own]]]. now exists o,e.
Qed.

Theorem infinite_rule : infinite_rule_statement.
Proof.
  intros r R. destruct (typed_dog_fields _ _ R) as [d [de [Hd _]]].
  exists d. split; [exact Hd|]. apply typed_owner. split; reflexivity.
Qed.

Theorem storage_round_trip : storage_round_trip_statement.
Proof.
  assert (D : forall rows, decode_table (table_value rows) = Some rows).
  { induction rows as [|[d [o e]] rest IH]; [reflexivity|].
    cbn [table_value row_value decode_table]. now rewrite IH. }
  split; [exact D|]. split.
  - intros rows r. unfold apply_stored_owner. change
      (match decode_table (table_value rows) with
       | Some rs => run_owner rs (carry rows r) | None => None end = run_owner rows r).
    rewrite D. apply richer_records_agree. reflexivity.
  - intros rows w d de E. split.
    + unfold T.wf_rec,carry,dog_record. cbn. repeat constructor; simpl; intuition discriminate.
    + cbn. tauto.
Qed.

(* Application and projection commute with arbitrary pointwise renaming of
   atoms, including a renaming that identifies Fido with Rex. A template
   can copy an input into a larger structure but cannot inspect an atom. *)
Fixpoint rename {A B} (h : A->B) (v : L.st A) : L.st B :=
  match v with
  | L.Atom _ a => L.Atom B (h a)
  | L.Quote _ p => L.Quote B p
  | L.Empty _ => L.Empty B
  | L.Field _ l a rest => L.Field B l (rename h a) (rename h rest)
  end.
Lemma get_rename {A B} (h:A->B) t l :
  L.get B (rename h t) l = option_map (rename h) (L.get A t l).
Proof.
  induction t as [a|p| |k a Ha tail IH]; try reflexivity.
  cbn. destruct (L.label_eqb k l); auto.
Qed.
Lemma fill_rename {A B} (h:A->B) t p a :
  rename h (L.fill A a p t) = L.fill B (rename h a) p (rename h t).
Proof.
  revert p; induction t as [v|q| |k v Hv tail IH]; intro p; try reflexivity; cbn.
  - destruct (L.path_eqb q p); reflexivity.
  - now rewrite Hv,IH.
Qed.
Lemma apply_rename {A B} (h:A->B) f a :
  L.apply B (rename h f) (rename h a) = option_map (rename h) (L.apply A f a).
Proof.
  unfold L.apply. rewrite !get_rename. destruct (L.get A f L.Lambda),
    (L.get A f L.Body); cbn; try reflexivity; now rewrite fill_rename.
Qed.

Theorem old_dog_owner_impossible : old_dog_owner_impossible_statement.
Proof.
  intros [f [a [b [F [R [A B]]]]]].
  (* Keep only the distinction between John and everyone else. *)
  set (isJohn := fun v => match v with Person n => n =? 3 | Evidence _ => false end).
  pose proof (apply_rename isJohn f (encode (T.VRec (dog_record 0 10)))) as F'.
  pose proof (apply_rename isJohn f (encode (T.VRec (dog_record 1 11)))) as R'.
  rewrite F in F'. rewrite R in R'. cbn [option_map] in F',R'.
  assert (E : rename isJohn a = rename isJohn b).
  { assert (K : rename isJohn (encode (T.VRec (dog_record 0 10))) =
                rename isJohn (encode (T.VRec (dog_record 1 11)))) by reflexivity.
    rewrite K in F'. congruence. }
  unfold owner_field in A,B.
  pose proof (get_rename isJohn a (L.Arg y)) as X.
  pose proof (get_rename isJohn b (L.Arg y)) as Y.
  rewrite A in X; rewrite B in Y. rewrite E in X. rewrite X in Y. discriminate.
Qed.
