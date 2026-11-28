(* The five original statement targets, without changes to their premises.
   Ranta 1994, sections 7.4-7.6. Chatzikyriakidis and Luo 2017,
   pp. 74-75, and 2020, section 4.5.4, pp. 96-97. *)
Require Import Attitudes_Oedipus_spec.

Theorem consequence_in_a_context : context_consequence_statement.
Proof.
  unfold context_consequence_statement.
  intros G P Q step.
  induction G as [|premise rest ih].
  - exact step.
  - cbn. intros under_G witness.
    exact (ih witness (under_G witness)).
Qed.

Theorem collection_induced_by_context : context_as_collection_statement.
Proof.
  intros E D s P.
  exact (iff_refl _).
Qed.

Theorem substitute_subject : forall E married oedipus son bride G D H,
  subject_substitution_statement E married oedipus son bride G D H.
Proof.
  intros E married oedipus son bride G D H same. destruct same.
  split; apply iff_refl.
Qed.

Theorem substitute_object : forall E married oedipus bride mother G D H,
  object_substitution_statement E married oedipus bride mother G D H.
Proof.
  intros E married oedipus bride mother G D H same. destruct same.
  split; apply iff_refl.
Qed.

Theorem collect_equivalents_with_propext : forall E s H,
  equivalence_under_propext_statement E s H.
Proof.
  intros E s H ext P Q equiv.
  destruct (ext P Q equiv). apply iff_refl.
Qed.

(* The observable used for a fulfilled intention can depend on the
   description. This factorization test is ours. If two descriptions are
   identified by the map into action content, every report that factors
   through that map agrees on the two descriptions. No extensionality
   principle is needed for this ordinary equality of inputs. *)
Theorem factorization_respects_identified_contents :
  forall (Description Content : Type) (content : Description -> Content)
         (report : Description -> Prop),
    (exists H : Content -> Prop, forall d, report d <-> H (content d)) ->
    forall d e, content d = content e -> (report d <-> report e).
Proof.
  intros Description Content content report [H represents] d e same.
  split.
  - intro hd. apply (proj2 (represents e)). rewrite <- same.
    exact (proj1 (represents d) hd).
  - intro he. apply (proj2 (represents d)). rewrite same.
    exact (proj1 (represents e) he).
Qed.

(* If a report is constant on each fiber, a predicate on contents can
   be constructed with Prop-level existence, without choosing a name
   for each content. This characterizes the loss in the Oedipus example. *)
Theorem extensional_report_factors :
  forall (Description Content : Type) (content : Description -> Content)
         (report : Description -> Prop),
    (forall d e, content d = content e -> (report d <-> report e)) ->
    exists H : Content -> Prop, forall d, report d <-> H (content d).
Proof.
  intros Description Content content report respects.
  exists (fun c => exists e, content e = c /\ report e). intro d. split.
  - intro reported. exists d. split; [reflexivity | exact reported].
  - intros [e [same reported]]. exact (proj1 (respects e d same) reported).
Qed.
