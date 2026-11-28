(* Interface to the pinned Atlas source, extras/PolydefiniteSemantics.v
   lines 47-64 and 100-106. Main text: Chatzikyriakidis and Spathas,
   second submission, section 4, pp. 23-24, equation (64).
   Statement checkpoint. These definitions are propositions, not proofs.
   The assumptions about the older primitive operations are local to the
   propositions that mention them. *)
From Coq Require Import List Sorting.Permutation.
Require MontagueFragment PolydefiniteSemantics POLY_Prominence_spec.
Module Legacy := PolydefiniteSemantics.
Module Prom := POLY_Prominence_spec.
Module M := MontagueFragment.MontagueFragment.MontagueExtensional.

Section Atlas.
  Variable eq_dec : forall a b : M.Entity, {a = b} + {a <> b}.
  (* Already resolved and relevant referents only. No entry step here:
     the legacy interface itself supplies a target and prepared context. *)
  Definition concrete_atlas (p : M.Entity -> Prop) (ctx : Legacy.Context) (x : M.Entity)
      : Legacy.Context * Prop :=
    (Legacy.update_context ctx (Prom.mark eq_dec x (Legacy.prominence_list ctx)), p x).

  Definition atlas_reading_statement : Prop :=
    forall p ctx x, NoDup (Legacy.prominence_list ctx) -> In x (Legacy.prominence_list ctx) ->
      let out := concrete_atlas p ctx x in
      (snd out <-> p x) /\
      hd_error (Legacy.prominence_list (fst out)) = Some x /\
      Permutation (Legacy.prominence_list ctx) (Legacy.prominence_list (fst out)) /\
      Legacy.discourse_entities (fst out) = Legacy.discourse_entities ctx /\
      Legacy.contextual_info (fst out) = Legacy.contextual_info ctx.

  (* Head alone does not specify the tail. Agreement of full ranked
     outputs follows on established, duplicate-free inputs if the
     abstract operation fronts x, keeps its output duplicate-free, and
     leaves the relative order of other referents unchanged. *)
  Definition legacy_agreement_statement : Prop :=
    forall p ctx x,
      let before := Legacy.prominence_list ctx in
      let old := Legacy.make_first x before in
      NoDup before ->
      hd_error old = Some x -> NoDup old ->
      remove eq_dec x old = remove eq_dec x before ->
      Legacy.polydefinite_interpretation p ctx x = concrete_atlas p ctx x.

  (* An independent assumption is needed to observe the head using the
     old first symbol. The concrete operation uses the list's actual head. *)
  Definition legacy_first_statement : Prop :=
    (forall rank, Legacy.first rank = hd_error rank) ->
    forall p ctx x,
      Legacy.first (Legacy.prominence_list (fst (concrete_atlas p ctx x))) = Some x.
End Atlas.
