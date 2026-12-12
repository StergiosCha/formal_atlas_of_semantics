From Coq Require Import List Arith Bool.
From Programmable Require Import CooperJoint CooperExistence CooperProperty.
From TreeCompat Require Import FragmentAt.
Import ListNotations.
Set Implicit Arguments.

(* Only the payload and readback vary. The tagged payload is described by a
   program-order tag and a code number; no number/name inverse is assumed here. *)
Inductive presentation :=
| Direct | ViaType
| ViaNumber (tag:nat) (index:fn->nat) (read:nat->option fn).
Definition payload mode h := match mode with
| Direct => named h
| ViaType => code (single (basic FunctionNames) (named h))
| ViaNumber tag ix _ => record (slot 0 (ind tag) (slot 0 (ind (ix h)) no_fields))
end.
Definition read_payload mode o : option fn := match mode,o with
| Direct,named h => Some h
| ViaType,code (single (basic FunctionNames) (named h)) => Some h
| ViaNumber tag _ read,record fs =>
  match lookup fs 0, lookup fs 1 with
  | Some (ind k), Some (ind i) => if Nat.eqb k tag then read i else None
  | _,_ => None end
| _,_ => None end.

Section Payload.
Variable mode:presentation.

(* No cycles in any syntax tree. Every occurrence of h below is just a name. *)
Definition self_input h := record (slot 0 (ind 0) (slot 1 (payload mode h) no_fields)).
Definition anchor h := single Arg (self_input h).
Definition base_fields h := extend 0 (fixed (anchor h)) no_specs.
Definition test_type h := schema (extend 1 (by_paths h [[0]]) (base_fields h)).
Definition answer_type h := schema (extend 0 (fixed (arr (test_type h) void)) no_specs).
Definition boxed a := record (slot 0 a no_fields).
Definition outer h a := record (slot 0 (self_input h) (slot 0 a no_fields)).

(* Three finite payload shapes. This discharges only closed checks on
   rank, projection and the finite record representation. *)
Local Ltac by_payload :=
  try unfold answer_type, test_type, base_fields, anchor, outer, self_input;
  destruct mode; reflexivity.

(* The result is an ordinary first-order computation on the syntax of the
   input. The primitive never consults membership, emptiness, or its own
   interpreter. All other legal inputs return Rec. *)
Definition inspect_program n (r:obj) : option obj :=
 match projection n r 0 with
 | Some (ind _) =>
     Some (code (match projection n r 2 with
                 | Some obj => match read_payload mode obj with Some h => answer_type h | _ => Rec end
                 | _ => Rec end))
 | _ => None end.

Lemma fires_on_own_input h : read_payload mode (payload mode h) = Some h ->
 inspect_program 2 (self_input h) = Some (code (answer_type h)).
Proof.
 intro R. unfold inspect_program.
 assert (P : projection 2 (self_input h) 0 = Some (ind 0)) by (by_payload).
 assert (Q : projection 2 (self_input h) 2 = Some (payload mode h)) by (by_payload).
 now rewrite P,Q,R.
Qed.

Lemma target_formed h : formed (answer_type h) 1 = true /\ rectype (answer_type h).
Proof. split; [by_payload|exact I]. Qed.

Lemma target_not_rank_zero h : formed (answer_type h) 0 = false.
Proof. by_payload. Qed.

Lemma inspect_returns_rank_one r z : inspect_program 2 r = Some z ->
 exists t, z=code t /\ formed t 1=true /\ rectype t.
Proof.
 unfold inspect_program. destruct (projection 2 r 0) as [[i|g|rs|s|]|]; try discriminate.
 destruct (projection 2 r 2) as [obj|]; [destruct (read_payload mode obj) as [h|]|]; intros [= <-].
 all: eexists; split; [reflexivity|]; try apply target_formed; repeat split.
Qed.

Section Incompatibility.
Variable ap : fn -> obj -> option obj.
Variable aps : obj -> list obj -> option obj.
Variable J : nat -> world -> ty -> obj -> Prop.
Variable M : Signature.FragmentAt ap aps formed J.
Hypothesis unary : forall h x, aps (named h) [x] = ap h x.
Hypothesis empty_graph : forall x, ap empty_fn x = None.

Let n := 2.
Let w := open_case.
Notation atw := (J n w).
Definition occupied t := exists a, atw t a.

Lemma bad_void a : ~atw void a.
Proof. exact (proj1 (proj2 (Signature.basic_types M n w Nothing) a)). Qed.

Lemma known_name h : atw (basic FunctionNames) (named h).
Proof. apply (proj2 (Signature.basic_types M n w FunctionNames)). eauto. Qed.

Lemma known_ind i : atw (basic Ind) (ind i).
Proof. apply (proj2 (Signature.basic_types M n w Ind)). eauto. Qed.

Lemma record_one l x t : atw t x -> atw Rec (record (slot l x no_fields)).
Proof.
 intro X. apply (Signature.records M). exists (slot l x no_fields).
 split; [reflexivity|]. intros j a L. cbn [lookup] in L.
 destruct (j <? l), (j =? l); try discriminate. injection L as <-. eauto.
Qed.

Lemma record_two g x t d y u : atw t x -> atw u y ->
 atw Rec (record (slot g x (slot d y no_fields))).
Proof.
 intros X Y. apply (Signature.records M). exists (slot g x (slot d y no_fields)).
 split; [reflexivity|]. intros j a L. cbn [lookup] in L.
 destruct (j <? g), (j =? g); try discriminate; try (injection L as <-; eauto; fail).
 destruct (j - S g <? d), (j-S g =? d); try discriminate. injection L as <-. eauto.
Qed.

Lemma simple_schema l t r : formed t n=true ->
 atw (schema (extend l (fixed t) no_specs)) r <->
 atw Rec r /\ exists x, projection n r l=Some x /\ atw t x.
Proof.
 intro F. apply (proj2 (@Signature.record_field ap aps formed J M n w l no_specs t
  ltac:(intro H;exact H) eq_refl F) r).
Qed.

Lemma self_is_arg h : atw Arg (self_input h).
Proof.
 change (atw (schema (extend 0 (fixed (basic Ind)) no_specs)) (self_input h)).
 apply simple_schema; [reflexivity|]. split.
 - unfold self_input; destruct mode as [| |tag ix rd]; eapply record_two; try apply known_ind; cbn [payload].
   + apply known_name.
   + apply (proj1 (proj2 (proj2 (Signature.orders M 1 w)))). reflexivity.
   + eapply record_two; apply known_ind.
 - exists (ind 0); split; [by_payload|apply known_ind].
Qed.

Lemma base_has h r : atw (schema (base_fields h)) r <->
 atw Rec r /\ projection n r 0=Some (self_input h).
Proof.
 unfold base_fields. rewrite simple_schema by (by_payload).
 assert (H : forall x, atw (anchor h) x <-> atw Arg x /\ x=self_input h).
 { apply (proj2 (@Signature.singletons ap aps formed J M n w Arg (self_input h)
      eq_refl (ex_intro _ _ (self_is_arg h)))). }
 split; intros [R A]; split; [exact R| |exact R|].
 - destruct A as [x [P K]]. apply H in K as [_ ->]. exact P.
 - exists (self_input h). split; [exact A|]. apply H; split; [apply self_is_arg|reflexivity].
Qed.

Lemma arrow_bottom t : formed t n = true ->
 occupied (arr t void) <-> ~ occupied t.
Proof.
 intro form. destruct (@Signature.functions ap aps formed J M n w t void form eq_refl) as [_ A].
 split.
 - intros [g H] [x X]. apply A in H as [f [_ [D R]]]. apply D in X.
   destruct (ap f x) as [y|] eqn:E; [exact (bad_void (R x y E))|tauto].
 - intro N. exists (named empty_fn). apply A. exists empty_fn; split; [reflexivity|]. split.
   + intro x. rewrite empty_graph. split; [intros X _;apply N; now exists x|tauto].
   + intros x y. rewrite empty_graph; discriminate.
Qed.

Variable f : fn.
Hypothesis typed_family : atw (arr Arg (univ 1)) (named f).
Hypothesis diagonal_answer : ap f (self_input f) = Some (code (answer_type f)).

Lemma dependent_iff r : atw (test_type f) r <->
 atw (schema (base_fields f)) r /\ exists y,
 projection n r 1=Some y /\ atw (answer_type f) y.
Proof.
 assert (Path : forall r p, atw (schema (base_fields f)) r ->
     In p [[0]] -> resolve n r p <> None).
 { intros a p H [<-|[]]. apply base_has in H as [_ P]. cbn [resolve]. rewrite P. discriminate. }
 destruct (@Signature.dependent_fields ap aps formed J M 1 w 1 f [[0]] [Arg] (base_fields f)
   ltac:(cbv;intuition discriminate) ltac:(by_payload) ltac:(repeat constructor) eq_refl Path typed_family) as [_ B].
 unfold test_type. fold n in B. rewrite B. split; intros [Base E]; split; try exact Base.
 - apply base_has in Base as [_ P]. destruct E as [y [xs [c [Y [A [_ [Call T]]]]]]].
   cbn [arguments resolve] in A. rewrite P in A. injection A as <-.
   rewrite unary,diagonal_answer in Call. injection Call as <-. eauto.
 - destruct E as [y [Y T]]. apply base_has in Base as [_ P].
   exists y,[self_input f],(answer_type f). split; [exact Y|].
   split; [cbn [arguments resolve]; now rewrite P|]. split.
   + constructor; [apply self_is_arg|constructor].
   + split; [now rewrite unary|exact T].
Qed.

Theorem diagonal_impossible : False.
Proof.
 assert (N : ~ occupied (test_type f)).
 { intros [r H]. apply dependent_iff in H as Decomp. destruct Decomp as [_ [y [_ A]]].
   apply (proj1 (@simple_schema 0 (arr (test_type f) void) y ltac:(by_payload))) in A as [_ [g [_ G]]].
   apply (proj1 (@arrow_bottom (test_type f) ltac:(by_payload)) (ex_intro _ g G)).
   now exists r. }
 apply N. exists (outer f (boxed (named empty_fn))).
 apply dependent_iff. split.
 - apply base_has. split; [|by_payload].
   eapply record_two; [apply self_is_arg|]. apply (record_one 0 (known_name empty_fn)).
 - exists (boxed (named empty_fn)); split; [by_payload|].
   apply simple_schema; [by_payload|]. split; [apply (record_one 0 (known_name empty_fn))|].
   exists (named empty_fn); split; [reflexivity|].
   apply (proj2 (@Signature.functions ap aps formed J M n w (test_type f) void ltac:(by_payload) eq_refl)).
   exists empty_fn; split; [reflexivity|]. split.
   + intro x. rewrite empty_graph. split; [intros X _; apply N; now exists x|tauto].
   + intros x y. rewrite empty_graph; discriminate.
Qed.
End Incompatibility.

Section Representation.
Variable ap : fn -> obj -> option obj.
Variable aps : obj -> list obj -> option obj.
Variable J : nat -> world -> ty -> obj -> Prop.
Variable M : Signature.FragmentAt ap aps formed J.
Let w := open_case.
Notation atw := (J 2 w).

Lemma checked_fields_have_types : forall a, eligible a 2=true -> exists t, atw t a.
Proof.
 apply (obj_mut (fun _=>True) (fun a=>eligible a 2=true -> exists t,atw t a)
   (fun fs=> fields_ok fs 2=true -> forall l a,lookup fs l=Some a -> exists t,atw t a)
   (fun _=>True)); try solve [intros;exact I].
 - intros i _. exists (basic Ind). apply (proj2 (Signature.basic_types M 2 w Ind)); eauto.
 - intros h _. exists (basic FunctionNames). apply (proj2 (Signature.basic_types M 2 w FunctionNames)); eauto.
 - intros fs IH F. exists Rec. apply (Signature.records M). exists fs; split; [reflexivity|now apply IH].
 - intros t _ F. exists (univ 1). apply (proj1 (proj2 (proj2 (Signature.orders M 1 w)))). exact F.
 - discriminate.
 - intros _ l a;discriminate.
 - intros g x X fs T F l a. apply andb_true_iff in F as [A B].
   cbn [lookup]. destruct (l <? g); [discriminate|].
   destruct (l =? g); [intros [= <-]; now apply X|now apply T].
Qed.

Lemma argument_exact r : atw Arg r <-> exists i, projection 2 r 0 = Some (ind i).
Proof.
 change (atw (schema (extend 0 (fixed (basic Ind)) no_specs)) r <-> exists i,projection 2 r 0=Some (ind i)).
 unfold w. rewrite (@simple_schema ap aps J M 0 (basic Ind) r eq_refl).
 split.
 - intros [_ [x [P H]]]. apply (proj2 (Signature.basic_types M 2 w Ind)) in H as [i ->]. eauto.
 - intros [i P]. split.
   + apply (proj1 (@projection_iff 2 w r 0 (ind i))) in P as [fs [-> [R _]]].
     apply (Signature.records M). exists fs. split; [reflexivity|].
     destruct R as [_ [ok _]]. intros l a L. apply checked_fields_have_types.
     exact (proj1 (lookup_ok 2 fs) ok l a L).
   + exists (ind i). split; [exact P|apply (known_ind M)].
Qed.

Theorem inspecting_family_typed f : (forall r, ap f r=inspect_program 2 r) ->
 atw (arr Arg (univ 1)) (named f).
Proof.
 intro Implements. apply (proj2 (@Signature.functions ap aps formed J M 2 w Arg (univ 1)
    eq_refl eq_refl)). exists f; split; [reflexivity|]. split.
 - intro r. rewrite Implements,argument_exact. unfold inspect_program.
   destruct (projection 2 r 0) as [[i|h|other|s|]|]; split; intros H;
     try (destruct H as [i E]; discriminate); try (exfalso; apply H; reflexivity).
   + discriminate.
   + now exists i.
 - intros r y P. rewrite Implements in P.
   destruct (inspect_returns_rank_one r P) as [s [-> [F _]]].
   now apply (proj1 (proj2 (proj2 (Signature.orders M 1 w)))).
Qed.

Theorem no_inspecting_name :
 (forall h x, aps (named h) [x] = ap h x) ->
 (forall x, ap empty_fn x=None) ->
 ~exists f, read_payload mode (payload mode f)=Some f /\ forall r,ap f r=inspect_program 2 r.
Proof.
 intros Unary Empty [f [Read Implements]].
 eapply (@diagonal_impossible ap aps J M Unary Empty f).
 - exact (inspecting_family_typed Implements).
 - rewrite Implements. now apply fires_on_own_input.
Qed.
End Representation.
End Payload.

(* Concrete reason a decoder cannot simply shift its returned witnesses down
   one order to obtain structural recursion. *)
Example lower_order_readback_fails w :
 formed Rec 0 = true /\ W 1 w Rec type_valued /\ ~W 0 w Rec type_valued.
Proof. repeat split; try reflexivity; intros [_ [F _]]; discriminate. Qed.

Print Assumptions Signature.recovers_november.
Print Assumptions diagonal_impossible.
Print Assumptions no_inspecting_name.

Definition tag_record tag i := record (slot 0 (ind tag) (slot 0 (ind i) no_fields)).

Lemma direct_reads h : read_payload Direct (payload Direct h)=Some h.
Proof. reflexivity. Qed.
Lemma type_reads h : read_payload ViaType (payload ViaType h)=Some h.
Proof. reflexivity. Qed.
Lemma numeric_reads tag index read h :
 read_payload (ViaNumber tag index read) (payload (ViaNumber tag index read) h) = read (index h).
Proof. cbn. now rewrite Nat.eqb_refl. Qed.

Theorem no_direct_graph ap aps J (M:Signature.FragmentAt ap aps formed J) :
 (forall h x, aps (named h) [x] = ap h x) -> (forall x,ap empty_fn x=None) ->
 ~exists f,forall r,ap f r=inspect_program Direct 2 r.
Proof.
 intros U E [f Eq]. apply (@no_inspecting_name Direct ap aps J M U E).
 exists f. split; [reflexivity|exact Eq].
Qed.

Theorem no_type_code_graph ap aps J (M:Signature.FragmentAt ap aps formed J) :
 (forall h x, aps (named h) [x] = ap h x) -> (forall x,ap empty_fn x=None) ->
 ~exists f,forall r,ap f r=inspect_program ViaType 2 r.
Proof.
 intros U E [f Eq]. apply (@no_inspecting_name ViaType ap aps J M U E).
 exists f. split; [reflexivity|exact Eq].
Qed.

(* The raw tag and numeric index are not definitionally internal names.
   Exactly one name/number agreement is needed, for a proposed implementer. *)
Theorem no_numeric_graph tag index read ap aps J (M:Signature.FragmentAt ap aps formed J) :
 (forall h x, aps (named h) [x] = ap h x) -> (forall x,ap empty_fn x=None) ->
 ~exists f, read (index f)=Some f /\
      forall r,ap f r=inspect_program (ViaNumber tag index read) 2 r.
Proof.
 intros U E [f [Link Eq]]. apply (@no_inspecting_name (ViaNumber tag index read) ap aps J M U E).
 exists f; split; [now rewrite numeric_reads|exact Eq].
Qed.

Definition higher_only_record := record (slot 0 (ind 0) (slot 0 (code (univ 0)) no_fields)).

Section License.
Variables (ap:fn->obj->option obj) (aps:obj->list obj->option obj) (J:nat->world->ty->obj->Prop).
Variable M : Signature.FragmentAt ap aps formed J.

Theorem higher_order_domain_differs mode f : (forall r,ap f r=inspect_program mode 2 r) ->
 forall w t, formed t 1=true -> ~J 1 w (arr Arg t) (named f).
Proof.
 intros G w t F H. apply (proj2 (@Signature.functions ap aps formed J M 1 w Arg t eq_refl F)) in H.
 destruct H as [h [E [Dom _]]]. injection E as <-.
 assert (Live : ap f higher_only_record <> None) by (rewrite G;discriminate).
 apply Dom in Live. change (J 1 w (schema (extend 0 (fixed (basic Ind)) no_specs)) higher_only_record) in Live.
 apply (proj2 (@Signature.record_field ap aps formed J M 1 w 0 no_specs (basic Ind)
    ltac:(intro X;exact X) eq_refl eq_refl)) in Live.
 destruct Live as [_ [b [P _]]]. discriminate.
Qed.

Theorem own_return_fails_unary_introduction mode f :
 ap f (self_input mode f) = Some (code (answer_type mode f)) ->
 forall w s, formed s 1=true -> ~J 1 w (arr s (univ 0)) (named f).
Proof.
 intros H w s F A.
 apply (proj2 (@Signature.functions ap aps formed J M 1 w s (univ 0) F eq_refl)) in A.
 destruct A as [h [E [_ R]]]. injection E as <-.
 specialize (R _ _ H). apply (proj1 (proj2 (proj2 (Signature.orders M 0 w)))) in R.
 now rewrite target_not_rank_zero in R.
Qed.

(* Literal introduction premises from the Atlas, parameterized only in J,
   in the same way as the operation-parameterized Fragment signature. *)
Definition licensed k w l s f ps ts :=
 fresh l s /\ formed (schema s) (S k)=true /\
 Forall (fun u=>formed u (S k)=true) ts /\ length ps=length ts /\
 (forall r p,J (S k) w (schema s) r -> In p ps -> resolve (S k) r p<>None) /\
 J (S k) w (arrows ts (univ k)) (named f).

Theorem own_dependent_field_unlicensed mode f : ap f (self_input mode f)=Some (code (answer_type mode f)) ->
 forall w ts, ~licensed 0 w 1 (base_fields mode f) f [[0]] ts.
Proof.
 intros G w ts [_ [_ [Form [Len [_ Family]]]]].
 destruct ts as [|s [|x xs]]; try discriminate. inversion Form; subst.
 eapply (@own_return_fails_unary_introduction mode f G w s); eassumption.
Qed.
End License.

Theorem licensed_specializes k w l s f ps ts :
 licensed W k w l s f ps ts <-> introduction k w l s f ps ts.
Proof. reflexivity. Qed.

Print Assumptions no_direct_graph.
Print Assumptions no_type_code_graph.
Print Assumptions no_numeric_graph.
Print Assumptions own_dependent_field_unlicensed.

(* Negation flips for the same, always eligible object and for a closed
   rank-zero type, even with identity-only accessibility for named objects. *)
Theorem lower_order_negation_disagrees w :
 formed (neg (arr Rec Rec)) 0=true /\
 ~W 1 w (neg (arr Rec Rec)) (named (id_records 1)) /\
 W 2 w (neg (arr Rec Rec)) (named (id_records 1)).
Proof.
 split; [reflexivity|]. split.
 - apply same_witness_excluded. apply record_identity.
 - split; [reflexivity|]. split; [reflexivity|].
   intros v _ [D _]. assert (R:holds Rec 2 v higher_only_record) by (split; [reflexivity|exact I]).
   apply D in R. apply R. reflexivity.
Qed.

Print Assumptions lower_order_negation_disagrees.
