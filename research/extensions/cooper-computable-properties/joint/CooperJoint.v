(* Cooper 2023, Appendix A (named clauses) and p. 312 (69).
   All data and proofs below belong to a single concrete interpretation.
   See CONNECTION_SPEC.md and README.md for representational decisions. *)
From Coq Require Import List Arith Lia Bool.
From Programmable Require Classifiers.
Module C := Classifiers.
Import ListNotations.
Set Implicit Arguments.

Inductive world := open_case | settled.
Inductive fn := empty_fn | id_ind | dog_family | no_dog_family | pair_family | pair_at (i:nat) | id_records (order:nat) | record_dog (order:nat) | record_test (order:nat) (test:C.classifier).
Inductive base := Ind | FunctionNames | Nothing.
Inductive ty :=
| basic (b:base) | dog (i:nat) | contrary (i:nat) | pair_atom (i j:nat)
| arr (s t:ty) | pi (s:ty) (f:fn) | single (s:ty) (a:obj)
| join (s t:ty) | meet (s t:ty) | neg (t:ty)
| univ (prev:nat) | rec_univ (prev:nat) | empty_rec | schema (s:specs)
| signal (at_world:world)
with obj :=
| ind (i:nat) | named (f:fn) | record (fs:fields) | code (t:ty) | junk
with fields := no_fields | slot (gap:nat) (a:obj) (tail:fields)
with specs := no_specs | plain (gap:nat) (t:ty) (tail:specs)
            | dependent (gap:nat) (f:fn) (paths:list (list nat)) (tail:specs).
(* The first absolute label is gap; the next starts at previous label + 1.
   Tags for type constructors are disjoint from ordinary record labels. *)
Fixpoint lookup (fs:fields) (l:nat) : option obj :=
  match fs with
  | no_fields => None
  | slot k a tail =>
      if l <? k then None else if l =? k then Some a else lookup tail (l - S k)
  end.

(* Boolean admissibility is independent of the possibility. n indexes the
   order. The mutually recursive calls all descend in the finite syntax.
   Universe [univ k] means Cooper's Type^(k+1). *)
Fixpoint formed (t:ty) (n:nat) : bool :=
  match t with
  | basic _ | dog _ | contrary _ | pair_atom _ _ | empty_rec => true
  | arr s u | join s u | meet s u => formed s n && formed u n
  | pi s _ => (0 <? n) && formed s n
  | single s a => formed s n && eligible a n
  | neg s => formed s n
  | univ k | rec_univ k => k <? n
  | signal _ => true
  | schema fs => spec_ok fs n
  end
with eligible (a:obj) (n:nat) : bool :=
  match a with
  | ind _ | named _ => true | junk => false
  | record fs => fields_ok fs n
  | code t => match n with 0 => false | S k => formed t k end
  end
with fields_ok (fs:fields) (n:nat) : bool :=
  match fs with no_fields => true | slot k a tail => eligible a n && fields_ok tail n end
with spec_ok (fs:specs) (n:nat) : bool :=
  match fs with no_specs => true
  | plain _ t tail => formed t n && spec_ok tail n
  | dependent _ _ ps tail => (0 <? n) && spec_ok tail n
  end.

Definition record_ok n a :=
  match a with record fs => fields_ok fs n = true | _ => False end.
Definition projection n a l :=
  match a with record fs => if fields_ok fs n then lookup fs l else None | _ => None end.
Fixpoint resolve n a (p:list nat) : option obj :=
  match p with [] => None | l::tail =>
    match projection n a l with
    | None => None | Some v => match tail with [] => Some v | _ => resolve n v tail end
    end end.
Fixpoint arguments n a (ps:list (list nat)) : option (list obj) :=
  match ps with [] => Some [] | p::rest =>
    match resolve n a p, arguments n a rest with
    | Some v, Some vs => Some (v::vs) | _,_ => None end end.

Definition Arg := schema (plain 0 (basic Ind) no_specs).
Definition Res i := schema (plain 1 (dog i) no_specs).
Definition PropTy k := arr Arg (rec_univ k).
Definition Store k := schema (plain 2 (PropTy k) no_specs).

(* The register input observes x and optionally the numerical content at
   ordinary label 2. A stored classifier is observed by its program number.
   Other fields remain available in the underlying typed record. *)
Definition observe n r i : C.K.input :=
  {| C.K.individual := i;
     C.K.content := match projection n r 2 with
       | Some (ind v) => Some v
       | Some (named (record_test _ c)) => Some (C.number_of c)
       | _ => None end |}.
Definition choice_type (b:bool) := if b then schema no_specs else empty_rec.
Definition choice_result (b:bool) := code (choice_type b).
Definition apply_name f a :=
  match f,a with
  | record_test k c, record fs =>
      match projection k (record fs) 0 with
      | Some (ind i) => Some (choice_result (C.answer c (observe k (record fs) i)))
      | _ => None end
  | record_dog k, record fs =>
      match projection k (record fs) 0 with
      | Some (ind i) => Some (code (Res i)) | _ => None end
  | id_records k, record fs => if fields_ok fs k then Some (record fs) else None
  | id_ind, ind i => Some (ind i)
  | dog_family, ind i => Some (code (dog i))
  | no_dog_family, ind i => Some (code (neg (dog i)))
  | pair_family, ind i => Some (named (pair_at i))
  | pair_at i, ind j => Some (code (pair_atom i j))
  | _,_ => None end.
Definition apply_obj f a :=
  match f with named g => apply_name g a | _ => None end.
Fixpoint apply_many f (xs:list obj) :=
  match xs with [] => Some f | a::tail =>
    match apply_obj f a with None => None | Some g => apply_many g tail end end.

(* A dog classification can be established on refinement. At either world
   individual 0 supplies evidence concerning dog(0). Individual 1 can
   supply it only after settlement. Individual 2 is contrary evidence. *)
Definition dog_ev w i a := match a with ind x =>
  i = 0 /\ (x = 0 \/ (x = 1 /\ w = settled)) | _ => False end.
Definition contra_ev i a := match a with ind x => i = 0 /\ x = 2 | _ => False end.
Definition pair_ev i j a := a = ind (i+j).
(* The persistence order below is part of our construction, not Cooper's
   definition of preclusion. For other objects equality of worlds suffices. *)
Definition accessible (a:obj) (w v:world) :=
  match a with
  | ind _ => w=v \/ (w=open_case /\ v=settled)
  | code _ => True
  | _ => w=v end.
(* Two nullary ptypes represent the two observation contexts. Their assigned
   witnesses are eligible non-type objects. These assignments, and the
   persistence order above, are concrete model choices. *)
Definition signal_ev n u w a := match a with
 | code _ => False | _ => eligible a n=true /\ accessible a u w end.

Definition atomic_result n w c a := match c with
 | code (schema no_specs) => record_ok n a
 | code empty_rec => a = record no_fields
 | code (schema (plain 1 (dog i) no_specs)) =>
      record_ok n a /\ exists e, projection n a 1 = Some e /\ dog_ev w i e
 | code (dog i) => dog_ev w i a | code (pair_atom i j) => pair_ev i j a
 | code (neg (dog i)) => eligible a n=true /\ forall v,accessible a w v -> ~ dog_ev v i a
 | _ => False end.

Definition graph (P:obj->Prop) (a:obj) (output:obj->obj->Prop) : Prop :=
  match a with named f =>
    (forall x, P x <-> apply_name f x <> None) /\
    (forall x y, apply_name f x = Some y -> output x y)
  | _ => False end.

Fixpoint holds (t:ty) (n:nat) (w:world) (a:obj) {struct t} : Prop :=
  match t with
  | basic Ind => match a with ind _ => True | _ => False end
  | basic FunctionNames => match a with named _ => True | _ => False end
  | basic Nothing => False
  | dog i => dog_ev w i a | contrary i => contra_ev i a | pair_atom i j => pair_ev i j a
  | arr s u => graph (holds s n w) a (fun _ y => holds u n w y)
  | pi s f => graph (holds s n w) a (fun x y =>
        exists c, apply_name f x = Some c /\ atomic_result n w c y)
  | single s x => holds s n w a /\ a = x
  | join s u => holds s n w a \/ holds u n w a
  | meet s u => holds s n w a /\ holds u n w a
  | neg s => eligible a n = true /\ forall v, accessible a w v -> ~ holds s n v a
  | univ k => match a with code u => formed u k = true | _ => False end
  | rec_univ k => match a with code (schema fs) => spec_ok fs k = true
                | code empty_rec => True | _ => False end
  | empty_rec => a = record no_fields
  | signal u => signal_ev n u w a
  | schema fs => record_ok n a /\ satisfies fs n w a 0
  end
with satisfies (fs:specs) (n:nat) (w:world) (a:obj) (offset:nat) {struct fs} : Prop :=
  match fs with no_specs => True
  | plain k t tail => (exists x, projection n a (offset+k) = Some x /\ holds t n w x)
                        /\ satisfies tail n w a (S (offset+k))
  | dependent k f ps tail =>
      (exists x xs c, projection n a (offset+k) = Some x /\ arguments n a ps = Some xs /\
         apply_many (named f) xs = Some c /\ atomic_result n w c x)
                        /\ satisfies tail n w a (S (offset+k))
  end.

Definition W n w t a := formed t n = true /\ holds t n w a.
Definition Rec := schema no_specs.

Scheme ty_mut := Induction for ty Sort Prop
with obj_mut := Induction for obj Sort Prop
with fields_mut := Induction for fields Sort Prop
with specs_mut := Induction for specs Sort Prop.
Combined Scheme all_mut from ty_mut, obj_mut, fields_mut, specs_mut.

Lemma rank_rises :
 (forall t n, formed t n = true -> formed t (S n) = true) /\
 (forall a n, eligible a n = true -> eligible a (S n) = true) /\
 (forall fs n, fields_ok fs n = true -> fields_ok fs (S n) = true) /\
 (forall s n, spec_ok s n = true -> spec_ok s (S n) = true).
Proof.
  apply all_mut; simpl; intros;
  repeat match goal with H: _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
  repeat rewrite andb_true_iff;
  try solve [auto | now apply Nat.ltb_lt; apply Nat.ltb_lt in H; lia].
  - destruct n; simpl in *; auto; discriminate.
Qed.
Lemma formed_le : forall t n m, n <= m -> formed t n = true -> formed t m = true.
Proof.
 intros t n m le H. induction le; [exact H |apply (proj1 rank_rises); exact IHle].
Qed.

Lemma lookup_ok n fs : fields_ok fs n = true <-> forall l x, lookup fs l = Some x -> eligible x n = true.
Proof.
 induction fs as [|k a tail IH].
 - simpl. split; [discriminate|reflexivity].
 - simpl. rewrite andb_true_iff, IH. split.
   + intros [head rest] l x. destruct (l <? k); [discriminate|].
     destruct (l =? k); [intros E; injection E as E; subst x; exact head|apply rest].
   + intros all. split.
     * specialize (all k a). rewrite Nat.ltb_irrefl, Nat.eqb_refl in all. now apply all.
     * intros l x E. specialize (all (S k + l) x).
       assert (A: (S k+l <? k)=false) by (apply Nat.ltb_ge; lia).
       assert (B: (S k+l =? k)=false) by (apply Nat.eqb_neq; lia).
       rewrite A,B in all. replace (S k+l-S k) with l in all by lia. auto.
Qed.

Lemma witness_is_eligible : forall t n w a, W n w t a -> eligible a n = true.
Proof.
 apply (ty_mut (fun t => forall n w a, W n w t a -> eligible a n = true)
       (fun _ => True) (fun _ => True) (fun _ => True)); try solve [intros; exact I].
 - intros b n w a [_ H]. destruct b, a; simpl in *; tauto.
 - intros i n w a [_ H]. destruct a; simpl in *; tauto.
 - intros i n w a [_ H]. destruct a; simpl in *; tauto.
 - intros i j n w a [_ H]. change (a = ind (i+j)) in H; subst; reflexivity.
 - intros s IH u J n w a [_ H]. destruct a; try contradiction; reflexivity.
 - intros s IH f n w a [_ H]. destruct a; try contradiction; reflexivity.
 - intros s IH x J n w a [ok [H E]]. apply (IH n w a). split; [apply andb_true_iff in ok; tauto|exact H].
 - intros s IH u J n w a [ok H]. apply andb_true_iff in ok. destruct H; [apply (IH n w a)|apply (J n w a)]; split; tauto.
 - intros s IH u J n w a [ok [H _]]. apply (IH n w a); split; [apply andb_true_iff in ok; tauto|exact H].
 - intros t IH n w a [_ [H _]]. exact H.
 - intros k n w a [ok H]. destruct a as [| | |t|]; try contradiction. destruct n; [discriminate|].
   apply (formed_le t (n:=k)); [change ((k <? S n) = true) in ok; apply Nat.ltb_lt in ok; lia|exact H].
 - intros k n w a [ok H]. destruct a as [| | |t|]; try contradiction.
   destruct n; [discriminate|]. destruct t; try contradiction; simpl; try reflexivity.
   apply (formed_le (schema s) (n:=k)); [change ((k <? S n) = true) in ok; apply Nat.ltb_lt in ok; lia |exact H].
 - intros n w a [_ H]. change (a = record no_fields) in H; subst; reflexivity.
 - intros s IH n w a [_ [H _]]. destruct a; try contradiction. exact H.
 - intros u n w a [_ H]. destruct a; simpl in *; tauto.
Qed.

Lemma eligible_is_typed : forall a n w, eligible a n = true -> exists t, W n w t a.
Proof.
 intros a n w ok. destruct a as [i|f|fs|t|].
 - exists (basic Ind); split; [reflexivity|exact I].
 - exists (basic FunctionNames); split; [reflexivity|exact I].
 - exists Rec. split; [reflexivity|]. split; [exact ok|exact I].
 - destruct n as [|k]; [discriminate|]. exists (univ k). split;
     [simpl; apply Nat.ltb_lt; lia|exact ok].
 - discriminate.
Qed.

Theorem record_A11_1 : forall n w fs, W n w Rec (record fs) <->
 forall l a, lookup fs l = Some a -> exists t, W n w t a.
Proof.
 intros n w fs. change ((true=true /\ fields_ok fs n=true /\ True) <-> forall l a, lookup fs l = Some a -> exists t, W n w t a).
 rewrite lookup_ok. split.
 - intros [_ [H _]] l a at_l. now apply eligible_is_typed, (H l).
 - intros H. repeat split. intros l a E. destruct (H l a E) as [t witness].
   exact (witness_is_eligible witness).
Qed.

Lemma projection_valid : forall n a l x, projection n a l = Some x ->
  record_ok n a /\ eligible x n = true.
Proof.
 intros n a l x. destruct a as [i|f|fs|t|]; try discriminate. simpl.
 destruct (fields_ok fs n) eqn:E; [|discriminate]. intro H. split; [reflexivity|].
 exact (proj1 (lookup_ok n fs) E l x H).
Qed.

Theorem path_step_checked : forall n a l rest x, resolve n a (l::rest) = Some x ->
 record_ok n a /\ exists v, projection n a l = Some v /\
 match rest with [] => v=x | _::_ => record_ok n v /\ resolve n v rest = Some x end.
Proof.
 intros n a l rest x H. simpl in H. destruct (projection n a l) as [v|] eqn:E; try discriminate.
 destruct (projection_valid n a l E) as [R _]. split; [exact R|].
 exists v. split; [reflexivity|]. destruct rest as [|j tail]; [now inversion H|].
 split; [|exact H]. simpl in H. destruct (projection n v j) eqn:F; try discriminate.
 exact (proj1 (projection_valid n v j F)).
Qed.

Lemma accessible_refl : forall a w, accessible a w w.
Proof. intros a w; destruct a; simpl; auto. Qed.
Lemma accessible_trans : forall a x y z,
 accessible a x y -> accessible a y z -> accessible a x z.
Proof. intros [] x y z; simpl; intuition congruence. Qed.
Lemma persists : forall t n a w v, accessible a w v -> holds t n w a -> holds t n v a.
Proof.
 apply (ty_mut (fun t => forall n a w v, accessible a w v -> holds t n w a -> holds t n v a)
  (fun _ =>True) (fun _=>True) (fun _=>True)); try solve [intros;exact I].
 - intros; assumption.
 - intros i n a w v access H. destruct a; simpl in *; intuition congruence.
 - intros; assumption.
 - intros; assumption.
 - intros s IH t J n a w v access H. destruct a; simpl in *; try contradiction; subst v; exact H.
 - intros s IH f n a w v access H. destruct a; simpl in *; try contradiction; subst v; exact H.
 - intros s IH x J n a w v access [P E]. split; [eapply IH; eassumption|exact E].
 - intros s IH t J n a w v access [P|P]; [left;eapply IH|right;eapply J]; eassumption.
 - intros s IH t J n a w v access [P Q]; split; [eapply IH|eapply J]; eassumption.
 - intros t IH n a w v access [ok exclude]. split; [exact ok|].
   intros u after. apply exclude. eapply accessible_trans; eassumption.
 - intros; assumption.
 - intros; assumption.
 - intros; assumption.
 - intros s IH n a w v access H. destruct a; simpl in *; try tauto; subst v; exact H.
 - intros u n a w v access H. change (signal_ev n u v a).
   change (signal_ev n u w a) in H.
   assert (closed : accessible a u w -> accessible a u v) by (intro B; eapply accessible_trans; eassumption).
   destruct a; simpl in *; tauto.
Qed.
Definition precludes n T U := forall w x, ~ (W n w T x /\ W n w U x).
(* A source-language singleton supplies the rival type without invoking
   negation. Codes are rigid and are classified by the preceding universe. *)
Definition evidence_at n w a :=
 match a with code _ => single (univ (Nat.pred n)) a
            | _ => single (signal w) a end.
Lemma evidence_profile : forall n w a, eligible a n=true ->
 formed (evidence_at n w a) n=true /\
 forall v x, W n v (evidence_at n w a) x <-> x=a /\ accessible a w v.
Proof.
 intros n w a ok.
 assert (ordinary : forall a, eligible a n=true -> (forall t,a<>code t) ->
   formed (single (signal w) a) n=true /\
   forall v x,W n v (single (signal w) a) x <-> x=a /\ accessible a w v).
 { intros z admitted noncode. assert (K:formed (single (signal w) z) n=true) by exact admitted.
   split; [exact K|]. intros v x. unfold W; rewrite K. simpl.
   split.
   - intros [_ [H ->]]. split; [reflexivity|]. destruct z; simpl in *; tauto.
   - intros [-> H]. split; [reflexivity|]. split; [|reflexivity].
     destruct z; simpl in *; try tauto. exfalso; apply (noncode t); reflexivity. }
 destruct a as [i|f|fs|t|]; try (apply ordinary; [exact ok|discriminate]).
 destruct n as [|k]; [discriminate|]. cbn in ok.
 assert (K:formed (single (univ k) (code t)) (S k)=true).
 { simpl; rewrite ok. apply andb_true_iff. split; [apply Nat.ltb_lt; lia|reflexivity]. }
 split; [exact K|]. intros v x. change (W (S k) v (single (univ k) (code t)) x <-> x=code t /\ True).
 unfold W. rewrite K. split; [intros [_ [_ E]];auto|]. intros [-> _]. simpl. auto.
Qed.

Theorem cooper_69 : forall n w T, formed T n = true ->
  formed (neg T) n = true /\ forall a,
    W n w (neg T) a <-> exists U, formed U n = true /\ precludes n T U /\ W n w U a.
Proof.
 intros n w T formedT. split; [exact formedT|]. intro a. split.
 - intros [_ [ok exclude]]. destruct (evidence_profile n w a ok) as [form profile].
   exists (evidence_at n w a). split; [exact form|]. split.
   + intros v x [[_ positive] H]. apply profile in H as [-> seen]. exact (exclude v seen positive).
   + apply profile; split; [reflexivity|apply accessible_refl].
 - intros [U [formedU [apart [ok pos]]]]. split; [exact formedT|]. split.
   + exact (@witness_is_eligible U n w a (conj ok pos)).
   + intros v later positive. apply (apart v a). split; split; auto.
     exact (@persists U n a w v later pos).
Qed.
Theorem same_witness_excluded : forall n w T a,
  W n w T a -> ~ W n w (neg T) a.
Proof.
 intros n w T a [form pos] [_ [_ excl]]. exact (excl w (accessible_refl a w) pos).
Qed.

Theorem order_universes : forall n w,
  (forall t, formed t n = true -> formed t (S n) = true) /\
  formed (univ n) (S n) = true /\
  (forall t, W (S n) w (univ n) (code t) <-> formed t n = true) /\
  ~ W (S n) w (univ n) (code (univ n)).
Proof.
 intros n w. assert (ok : formed (univ n) (S n) = true) by (simpl; apply Nat.ltb_lt; lia).
 split; [intros; apply (proj1 rank_rises); assumption|]. split; [exact ok|]. split.
 - intros t. change ((formed (univ n) (S n)=true /\ formed t n=true) <-> formed t n = true).
   tauto.
 - intros [_ self]. change ((n <? n) = true) in self. now rewrite Nat.ltb_irrefl in self.
Qed.
Definition rectype t := match t with schema _ | empty_rec => True | _ => False end.
Theorem record_universe : forall n w t,
 W (S n) w (rec_univ n) (code t) <-> formed t n = true /\ rectype t.
Proof.
 intros n w t. assert (ok: formed (rec_univ n) (S n) = true) by (simpl; apply Nat.ltb_lt; lia).
 unfold W. rewrite ok. destruct t; simpl; tauto.
Qed.

Theorem arrow_clause : forall n w s t, formed s n=true -> formed t n=true ->
 formed (arr s t) n=true /\ forall a, W n w (arr s t) a <->
   exists f, a=named f /\
   (forall x, W n w s x <-> apply_name f x <> None) /\
   (forall x y, apply_name f x = Some y -> W n w t y).
Proof.
 intros n w s t S T. assert (ok:formed (arr s t) n=true) by (simpl; now rewrite S,T).
 split; [exact ok|]. intros a. unfold W. rewrite ok,S,T.
 destruct a as [i|f|r|c|]; simpl; try solve [split; [tauto|intros [g [E _]]; discriminate]].
 split.
 - intros [_ [dom rng]]. exists f. split; [reflexivity|]. split.
   + intros x; specialize (dom x); tauto.
   + intros x y E; split; [reflexivity|exact (rng x y E)].
 - intros [g [E [dom rng]]]. injection E as E. subst g. split; [reflexivity|]. split.
   + intros x; specialize (dom x); tauto.
   + intros x y H. apply (rng x y H).
Qed.

Definition void := basic Nothing.
Theorem empty_function_exactly : forall n w t, formed t n=true ->
 (exists a, W n w (arr t void) a) <-> forall x, ~ W n w t x.
Proof.
 intros n w t form. destruct (arrow_clause n w t void form eq_refl) as [_ A].
 split.
 - intros [a H] x Hx. apply A in H. destruct H as [f [_ [dom rng]]].
   apply dom in Hx. destruct (apply_name f x) as [y|] eqn:E; [|contradiction].
   exact (proj2 (rng x y E)).
 - intros none. exists (named empty_fn). apply A. exists empty_fn. split; [reflexivity|]. split.
   + intro x. specialize (none x). cbn. tauto.
   + intros x y E. discriminate.
Qed.

Definition arrows ts u := fold_right arr u ts.
Lemma arrow_elim : forall n w s u g x y,
 W n w (arr s u) g -> apply_obj g x = Some y -> W n w s x /\ W n w u y.
Proof.
 intros n w s u g x y H E. pose proof (proj1 H) as form.
 apply andb_true_iff in form as [S U].
 apply (proj2 (arrow_clause n w s u S U) g) in H. destruct H as [f [-> [dom rng]]].
 split; [apply dom; simpl in E; congruence | exact (rng x y E)].
Qed.
Lemma arguments_length : forall n a ps xs, arguments n a ps = Some xs -> length xs=length ps.
Proof.
 intros n a ps. induction ps as [|p ps IH]; simpl; intros xs E.
 - now inversion E.
 - destruct (resolve n a p), (arguments n a ps) eqn:R; try discriminate.
   inversion E; simpl. f_equal. now apply IH.
Qed.
Lemma curried_elim : forall n w ts xs u g z, length ts = length xs ->
 W n w (arrows ts u) g -> apply_many g xs = Some z ->
 Forall2 (W n w) ts xs /\ W n w u z.
Proof.
 intros n w ts. induction ts as [|s ts IH]; destruct xs as [|x xs]; simpl;
   intros u g z len H E; try discriminate.
 - injection E as E; subst. split; [constructor|exact H].
 - destruct (apply_obj g x) as [v|] eqn:G; try discriminate.
   destruct (@arrow_elim n w s (arrows ts u) g x v H G) as [X V].
   destruct (IH xs u v z ltac:(lia) V E) as [rest out]. split; [now constructor|exact out].
Qed.

Definition atomic_code t := match t with schema no_specs | empty_rec | schema (plain 1 (dog _) no_specs) | dog _ | pair_atom _ _ | neg (dog _) => True | _ => False end.
Lemma one_result : forall f x t, apply_obj f x=Some (code t) -> atomic_code t.
Proof.
 intros f x t. destruct f as [i|g|fs|u|]; try discriminate.
 destruct x, g; simpl; intros E; try discriminate;
 try match type of E with (if ?b then _ else _) = _ => destruct b; discriminate end;
 try solve [inversion E; exact I].
 all: match type of E with context [match ?p with Some _ => _ | None => _ end] =>
   destruct p as [v|] eqn:P; [destruct v|]; try discriminate end.
 - inversion E; exact I.
 - unfold choice_result, choice_type in E.
   match type of E with context [if ?test then _ else _] => destruct test end;
    inversion E; exact I.
Qed.
Lemma many_result : forall xs f t, xs<>[] -> apply_many f xs=Some (code t) -> atomic_code t.
Proof.
 induction xs as [|x xs IH]; intros f t NE E; [contradiction|].
 destruct xs as [|y ys].
 - simpl in E. destruct (apply_obj f x) as [v|] eqn:G; try discriminate.
   injection E as E; subst. exact (@one_result f x t G).
 - simpl apply_many in E. destruct (apply_obj f x) as [v|] eqn:G; try discriminate.
   exact (IH v t ltac:(discriminate) E).
Qed.
Lemma atomic_agreement n w t y : atomic_code t -> (atomic_result n w (code t) y <-> W n w t y).
Proof. destruct t; simpl; try contradiction; unfold W; simpl; try tauto.
 - destruct t; simpl; tauto.
 - destruct s as [|l u ss|]; simpl; try contradiction; try tauto.
   destruct l as [|[|l]]; simpl; try contradiction.
   destruct u; simpl; try contradiction. destruct ss; simpl; try contradiction.
   unfold W; simpl; tauto.
Qed.
Lemma one_typed_output : forall n w f x y,
 (exists z, apply_name f x = Some z /\ atomic_result n w z y) <->
 (exists u, apply_name f x = Some (code u) /\ W n w u y).
Proof.
 intros. split.
 - intros [z [E A]]. destruct z as [i|g|fs|u|]; try contradiction.
   exists u. split; [exact E |]. apply atomic_agreement; [exact (@one_result (named f) x u E)|exact A].
 - intros [u [E U]]. exists (code u). split; [exact E|].
   apply (proj2 (atomic_agreement n w u y (@one_result (named f) x u E))). exact U.
Qed.

Theorem dependent_functions_A10 : forall k w s f,
 formed s (S k)=true -> W (S k) w (arr s (univ k)) (named f) ->
 formed (pi s f) (S k)=true /\ forall g,
 W (S k) w (pi s f) g <->
 exists h, g=named h /\
 (forall x, W (S k) w s x <-> apply_name h x<>None) /\
 (forall x y, apply_name h x=Some y -> exists u, apply_name f x=Some (code u) /\ W (S k) w u y).
Proof.
 intros k w s f S F. assert (ok:formed (pi s f) (Datatypes.S k)=true) by exact S.
 split; [exact ok|]. intro g. unfold W at 1. rewrite ok.
 destruct g as [i|h|fs|u|]; simpl; try solve [split; [tauto|intros [j [E _]]; discriminate]].
 split.
 - intros [_ [dom out]]. exists h. split; [reflexivity|]. split.
   + intros x. unfold W. specialize (dom x). tauto.
   + intros x y E. now apply one_typed_output, out.
 - intros [j [E [dom out]]]. injection E as E. subst j. split; [reflexivity|]. split.
   + intros x. specialize (dom x). unfold W in dom. tauto.
   + intros x y E. apply (proj2 (one_typed_output (Datatypes.S k) w f x y)). now apply out.
Qed.

(* A2, A3, A6-8. Predicate applications in this signature take individual
   arguments. A malformed argument tuple has no predicate code. *)
Inductive pred := Dog | Contrary | Pair | Signal (origin:world).
Definition predicate_args p := match p with Pair => [basic Ind; basic Ind] | Signal _ => [] | _ => [basic Ind] end.
Definition atom p args := match p,args with
 | Signal u,[] => Some (signal u) | Dog,[ind i] => Some (dog i) | Contrary,[ind i] => Some (contrary i)
 | Pair,[ind i;ind j] => Some (pair_atom i j) | _,_ => None end.
Definition assignment n p w args a := match p,args with
 | Signal u,[] => signal_ev n u w a | Dog,[ind i] => dog_ev w i a | Contrary,[ind i] => contra_ev i a
 | Pair,[ind i;ind j] => pair_ev i j a | _,_ => False end.
Lemma ind_shape n w a : W n w (basic Ind) a <-> exists i, a = ind i.
Proof. destruct a; simpl; unfold W; simpl; split; try tauto; try (intros [? E]; discriminate); eauto. Qed.
Theorem predicate_formation : forall n w p args,
 (exists t, atom p args=Some t) <-> Forall2 (W n w) (predicate_args p) args.
Proof.
 intros n w p args. split.
 - intros [result E]. destruct args as [|a [|b [|c tail]]]; destruct p; try discriminate;
   try destruct a; try destruct b; try discriminate; repeat constructor.
 - intros H. destruct p; simpl in H;
   repeat match goal with K:Forall2 _ (_::_) _ |- _ => inversion K; subst; clear K end;
   repeat match goal with K:Forall2 _ [] _ |- _ => inversion K; subst; clear K end;
   repeat match goal with K:W _ _ (basic Ind) _ |- _ => apply ind_shape in K as [? ->] end;
   eexists; reflexivity.
Qed.
Theorem predicate_witness : forall n w p xs t, atom p xs=Some t ->
 formed t n=true /\ forall a, W n w t a <-> assignment n p w xs a.
Proof.
 intros n w p xs t E. destruct xs as [|a [|b [|c tl]]]; destruct p; try discriminate;
 try destruct a; try destruct b; try discriminate; inversion E; subst.
 all: split; [reflexivity|]; intro v; unfold W; simpl; tauto.
Qed.
Theorem basic_clause : forall n w b, formed (basic b) n=true /\
 (forall a, W n w (basic b) a <-> match b with
 | Ind => exists i,a=ind i | FunctionNames => exists f,a=named f | Nothing => False end).
Proof.
 intros n w b. split; [reflexivity|]. destruct b; intro a.
 - apply ind_shape.
 - destruct a; unfold W; simpl; split; try tauto; try (intros [? E]; discriminate); eauto.
 - unfold W; simpl; tauto.
Qed.
Theorem single_clause : forall n w s a, formed s n=true -> (exists t,W n w t a) ->
 formed (single s a) n=true /\ forall x,W n w (single s a) x <-> W n w s x /\ x=a.
Proof.
 intros n w s a S [t H]. pose proof (witness_is_eligible H) as ok.
 assert (K:formed (single s a) n=true) by (simpl; now rewrite S,ok).
 split; [exact K|]. intro x. unfold W; rewrite K,S; simpl; tauto.
Qed.
Theorem binary_lattice : forall n w s u, formed s n=true -> formed u n=true ->
 formed (join s u) n=true /\ formed (meet s u) n=true /\
 (forall a,W n w (join s u) a <-> W n w s a \/ W n w u a) /\
 (forall a,W n w (meet s u) a <-> W n w s a /\ W n w u a).
Proof.
 intros n w s u S U. unfold W. simpl. rewrite S,U. simpl. repeat split; tauto.
Qed.

(* Canonical field sets admit extension at any fresh absolute label. *)
Inductive rule := fixed (t:ty) | by_paths (f:fn) (ps:list (list nat)).
Definition pack k d tail := match d with
 | fixed t => plain k t tail | by_paths f ps => dependent k f ps tail end.
Fixpoint gaps s : list (nat * rule) := match s with
 | no_specs => [] | plain k t tail => (k,fixed t)::gaps tail
 | dependent k f ps tail => (k,by_paths f ps)::gaps tail end.
Fixpoint unpack (xs:list (nat*rule)) := match xs with
 | [] => no_specs | (k,d)::rest => pack k d (unpack rest) end.
Lemma gaps_unpack xs : gaps (unpack xs)=xs.
Proof. induction xs as [|[k [t|f ps]] xs IH]; simpl; congruence. Qed.
Fixpoint absolute offset (xs:list (nat*rule)) :=
 match xs with [] => [] | (k,d)::tail =>
   (offset+k,d)::absolute (S (offset+k)) tail end.
Fixpoint put (l:nat) (d:rule) (xs:list (nat*rule)) : list (nat*rule) :=
 match xs with [] => [(l,d)] | (k,old)::tail =>
   if l <? k then (l,d)::(k-S l,old)::tail else
   if l =? k then (k,d)::tail else (k,old)::put (l-S k) d tail end.
Definition extend l d s := unpack (put l d (gaps s)).
Definition fresh l s := ~In l (map fst (absolute 0 (gaps s))).
From Coq Require Import Permutation.
Lemma put_fresh : forall xs offset l d,
 ~ In (offset+l) (map fst (absolute offset xs)) ->
 Permutation (absolute offset (put l d xs)) ((offset+l,d)::absolute offset xs).
Proof.
 induction xs as [|[k old] tail IH]; intros off l d free.
 - simpl. apply Permutation_refl.
 - simpl in free. cbn [put]. destruct (Nat.ltb_spec l k).
   + cbn [absolute]. replace (S (off+l)+(k-S l)) with (off+k) by lia.
     apply Permutation_refl.
   + destruct (Nat.eqb_spec l k).
     * subst. exfalso. apply free. now left.
     * cbn [absolute]. eapply Permutation_trans; [apply perm_skip|apply perm_swap].
       replace (off+l) with (S (off+k)+(l-S k)) by lia. apply IH.
       replace (S (off+k)+(l-S k)) with (off+l) by lia. tauto.
Qed.
Definition rule_typed n d := match d with
 | fixed t => formed t n=true | by_paths f ps => 0<n end.
Definition field_holds n w a l d := match d with
 | fixed t => exists x, projection n a l=Some x /\ holds t n w x
 | by_paths f ps => exists x xs c, projection n a l=Some x /\ arguments n a ps=Some xs /\
                            apply_many (named f) xs=Some c /\ atomic_result n w c x end.
Lemma schema_table : forall s off n w a,
 (spec_ok s n=true <-> Forall (fun e=>rule_typed n (snd e)) (absolute off (gaps s))) /\
 (satisfies s n w a off <-> Forall (fun e=>field_holds n w a (fst e) (snd e)) (absolute off (gaps s))).
Proof.
 induction s as [|k t tail IH|k f ps tail IH]; intros off n w a; simpl.
 - split; split; intros; try constructor; reflexivity.
 - destruct (IH (S (off+k)) n w a) as [A B].
   rewrite andb_true_iff,A,B. split; rewrite Forall_cons_iff; reflexivity.
 - destruct (IH (S (off+k)) n w a) as [A B].
   rewrite andb_true_iff,Nat.ltb_lt,A,B. split; rewrite Forall_cons_iff; reflexivity.
Qed.
Theorem record_extension : forall n w l d s, fresh l s -> formed (schema s) n=true ->
 rule_typed n d -> formed (schema (extend l d s)) n=true /\
 forall a, W n w (schema (extend l d s)) a <-> W n w (schema s) a /\ field_holds n w a l d.
Proof.
 intros n w l d s free typed typed_d.
 pose proof (put_fresh (gaps s) 0 l d free) as perm. cbn [Nat.add] in perm.
 assert (ok:formed (schema (extend l d s)) n=true).
 { apply (proj1 (schema_table (extend l d s) 0 n w junk)).
   unfold extend. rewrite gaps_unpack. eapply Permutation_Forall; [apply Permutation_sym; exact perm|].
   constructor; [exact typed_d|]. now apply (proj1 (schema_table s 0 n w junk)). }
 split; [exact ok|]. intro a. unfold W. rewrite ok,typed. cbn [holds].
 rewrite (proj2 (schema_table (extend l d s) 0 n w a)),(proj2 (schema_table s 0 n w a)).
 unfold extend. rewrite gaps_unpack.
 assert (same:forall P:nat*rule -> Prop,
    Forall P (absolute 0 (put l d (gaps s))) <-> Forall P ((l,d)::absolute 0 (gaps s))).
 { intros P. split; intro H; eapply Permutation_Forall;
    [exact perm|exact H|apply Permutation_sym;exact perm|exact H]. }
 rewrite same,Forall_cons_iff. simpl. tauto.
Qed.

Theorem plain_record_A11 : forall n w l s t, fresh l s -> formed (schema s) n=true ->
 formed t n=true -> formed (schema (extend l (fixed t) s)) n=true /\
 forall r, W n w (schema (extend l (fixed t) s)) r <->
 W n w (schema s) r /\ exists x, projection n r l=Some x /\ W n w t x.
Proof.
 intros n w l s t F S T. destruct (@record_extension n w l (fixed t) s F S T) as [ok clause].
 split; [exact ok|]. intro r. rewrite clause. unfold field_holds,W. rewrite T.
 split; intros [R [x [E H]]]; split; [exact R| |exact R|]; exists x; tauto.
Qed.
Lemma result_from_named : forall f xs t, apply_many (named f) xs=Some (code t) -> atomic_code t.
Proof. intros f [|x xs] t E; [discriminate| exact (@many_result (x::xs) (named f) t ltac:(discriminate) E)]. Qed.
Lemma dependent_evidence : forall n w f ps ts r x,
 length ps=length ts -> W n w (arrows ts (univ (Nat.pred n))) (named f) ->
 (exists xs c, arguments n r ps=Some xs /\ apply_many (named f) xs=Some c /\ atomic_result n w c x)
 <-> (exists xs t, arguments n r ps=Some xs /\ Forall2 (W n w) ts xs /\
             apply_many (named f) xs=Some (code t) /\ W n w t x).
Proof.
 intros n w f ps ts r x len fam. split.
 - intros [xs [c [R [A H]]]]. destruct c as [i|g|fs|t|]; try contradiction.
   exists xs,t. pose proof (@curried_elim n w ts xs (univ (Nat.pred n)) (named f) (code t)
          ltac:(rewrite (arguments_length n r ps R); lia) fam A) as [types _].
   repeat split; auto; try (apply (proj1 (atomic_agreement n w t x (result_from_named f xs A))); exact H).
 - intros [xs [t [R [_ [A H]]]]]. exists xs,(code t). split; [exact R|]. split; [exact A|].
   exact (proj2 (atomic_agreement n w t x (result_from_named f xs A)) H).
Qed.

Theorem dependent_record_A11 : forall k w l f ps ts s,
 fresh l s -> formed (schema s) (S k)=true ->
 Forall (fun u=>formed u (S k)=true) ts -> length ps=length ts ->
 (forall r p, W (S k) w (schema s) r -> In p ps -> resolve (S k) r p <> None) ->
 W (S k) w (arrows ts (univ k)) (named f) ->
 formed (schema (extend l (by_paths f ps) s)) (S k)=true /\ forall r,
 W (S k) w (schema (extend l (by_paths f ps) s)) r <->
 W (S k) w (schema s) r /\
 exists x xs c, projection (S k) r l=Some x /\ arguments (S k) r ps=Some xs /\
 Forall2 (W (S k) w) ts xs /\ apply_many (named f) xs=Some (code c) /\ W (S k) w c x.
Proof.
 intros k w l f ps ts s free base types len paths family.
 destruct (@record_extension (S k) w l (by_paths f ps) s free base ltac:(simpl;lia)) as [ok claim].
 split; [exact ok|]. intro r. rewrite claim. cbn [field_holds].
 split.
 - intros [B [x [xs [c [V [A [applyC member]]]]]]]. split; [exact B|].
   assert (H:exists xs c, arguments (S k) r ps=Some xs /\ apply_many (named f) xs=Some c /\ atomic_result (S k) w c x)
     by (exists xs,c; auto).
   apply (@dependent_evidence (S k) w f ps ts r x len family) in H.
   destruct H as [args [t [R [T [E H]]]]]. exists x,args,t. auto.
 - intros [B [x [args [t [V [R [T [E H]]]]]]]]. split; [exact B|].
   exists x,args,(code t). repeat split; auto.
   exact (proj2 (atomic_agreement (S k) w t x (result_from_named f args E)) H).
Qed.

(* Zero paths in A11.2 mean a family with zero arguments, namely a type
   in the universe. The corresponding field is a plain field of that type. *)
Theorem nullary_dependent_field : forall k w l s u,
 fresh l s -> formed (schema s) (S k)=true -> W (S k) w (univ k) (code u) ->
 formed (schema (extend l (fixed u) s)) (S k)=true /\ forall r,
 W (S k) w (schema (extend l (fixed u) s)) r <->
 W (S k) w (schema s) r /\ exists x, projection (S k) r l=Some x /\ W (S k) w u x.
Proof.
 intros k w l s u F B [_ H]. apply (@plain_record_A11 (S k) w l s u F B).
 apply (proj1 rank_rises); exact H.
Qed.
Theorem manifest_A11 : forall n w l s t x, fresh l s -> formed (schema s) n=true ->
 W n w t x -> formed (schema (extend l (fixed (single t x)) s)) n=true /\
 forall r, W n w (schema (extend l (fixed (single t x)) s)) r <->
           W n w (schema s) r /\ projection n r l=Some x.
Proof.
 intros n w l s t x F S X. destruct (@single_clause n w t x (proj1 X) (ex_intro _ t X)) as [ST members].
 destruct (@plain_record_A11 n w l s (single t x) F S ST) as [ok clause].
 split; [exact ok|]. intros r. rewrite clause. split.
 - intros [B [y [E H]]]. apply members in H as [_ ->]. auto.
 - intros [B E]. split; [exact B|]. exists x. split; [exact E|]. apply members; auto.
Qed.
Theorem rec_characterization : forall n w r, W n w Rec r <->
  exists fs, r=record fs /\ forall l a, lookup fs l=Some a -> exists t, W n w t a.
Proof.
 intros n w r. split.
 - destruct r; intros [_ [R _]]; try contradiction. exists fs. split; [reflexivity|].
   intros l a E. apply eligible_is_typed. exact (proj1 (lookup_ok n fs) R l a E).
 - intros [fs [-> H]]. now apply record_A11_1.
Qed.
Theorem empty_record_clause : forall n w r, W n w empty_rec r <-> r=record no_fields.
Proof. intros; unfold W; simpl; tauto. Qed.

Inductive record_path (judge:nat->world->ty->obj->Prop) (n:nat) (w:world) :
 obj -> list nat -> obj -> Prop :=
| one_label fs l v : judge n w Rec (record fs) -> lookup fs l=Some v ->
                    record_path judge n w (record fs) [l] v
| through fs l v next tail x : judge n w Rec (record fs) -> lookup fs l=Some v ->
              record_path judge n w v (next::tail) x ->
              record_path judge n w (record fs) (l::next::tail) x.
Lemma projection_iff : forall n w a l x, projection n a l=Some x <->
 exists fs, a=record fs /\ W n w Rec a /\ lookup fs l=Some x.
Proof.
 intros n w a l x. split.
 - intros P. destruct a; try discriminate. exists fs. split; [reflexivity|].
   simpl in P. destruct (fields_ok fs n) eqn:E; try discriminate. split; [|exact P].
   split; [reflexivity|]; split; [exact E|exact I].
 - intros [fs [-> [[_ [ok _]] L]]]. cbn in ok. simpl; now rewrite ok.
Qed.
Theorem paths_A11 : forall n w p a x, resolve n a p=Some x <-> record_path W n w a p x.
Proof.
 intros n w p a x. split.
 - revert a x. induction p as [|l tail IH]; intros a x H; [discriminate|].
   simpl in H. destruct (projection n a l) as [v|] eqn:E; try discriminate.
   apply (@projection_iff n w a l v) in E as [fs [-> [rec lookupV]]].
   destruct tail as [|j tail].
   + inversion H; subst. now constructor.
   + econstructor 2; [exact rec|exact lookupV|now apply IH].
 - intros P. induction P as [fs l v rec look|fs l v j tail x rec look path IH].
   + simpl. destruct rec as [_ [ok _]]. cbn in ok. cbn [projection]. now rewrite ok,look.
   + change (match projection n (record fs) l with None=>None|Some v=>resolve n v (j::tail) end=Some x).
     destruct rec as [_ [ok _]]. cbn in ok. cbn [projection]. now rewrite ok,look.
Qed.

Theorem basic_assignment_disjoint : forall n w b u, ~ W n w (basic b) (code u).
Proof. intros n w [] u [_ H]; exact H. Qed.
Theorem predicate_assignment_disjoint : forall n p w xs t, ~ assignment n p w xs (code t).
Proof. intros n p w xs t. destruct xs as [|a [|b [|c rest]]]; destruct p;
  try destruct a; try destruct b; simpl; try tauto; discriminate. Qed.
Theorem predicate_witnesses_cumulative : forall p xs t n w a, atom p xs=Some t ->
  W n w t a -> W (S n) w t a.
Proof.
 intros p xs t n w a H. rewrite (proj2 (@predicate_witness n w p xs t H)).
 rewrite (proj2 (@predicate_witness (S n) w p xs t H)).
 destruct p; try exact (fun H=>H). destruct xs; [|destruct o; simpl; tauto].
 cbn [assignment]. assert (up:eligible a n=true -> eligible a (S n)=true) by apply (proj1 (proj2 rank_rises)).
 destruct a; simpl in *; tauto.
Qed.

(* Extensional identity of record values. The gap encoding has no alternate
   ordering, duplicate label or trailing empty slot. A finite set of such
   fields is observable by lookup. *)
Lemma lookup_first k a tail : lookup (slot k a tail) k=Some a.
Proof. simpl. now rewrite Nat.ltb_irrefl,Nat.eqb_refl. Qed.
Lemma lookup_before k a tail l : l<k -> lookup (slot k a tail) l=None.
Proof. intro less. simpl. apply Nat.ltb_lt in less. now rewrite less. Qed.
Lemma lookup_after k a tail l : lookup (slot k a tail) (S k+l)=lookup tail l.
Proof.
 change ((if (S k+l <? k) then None else if (S k+l =? k) then Some a else lookup tail (S k+l-S k))=lookup tail l).
 assert (A:(S k+l <? k)=false) by (apply Nat.ltb_ge;lia).
 assert (B:(S k+l =? k)=false) by (apply Nat.eqb_neq;lia).
 rewrite A,B. replace (S k+l-S k) with l by lia. reflexivity.
Qed.
Theorem extensional_records : forall f g,
  (forall l, lookup f l=lookup g l) -> f=g.
Proof.
 induction f as [|k a f IH]; intros [|j b g] equal.
 - reflexivity.
 - specialize (equal j); rewrite lookup_first in equal; discriminate.
 - specialize (equal k); rewrite lookup_first in equal; discriminate.
 - destruct (Nat.lt_trichotomy k j) as [lt|[eq|gt]].
   + specialize (equal k). rewrite lookup_first,lookup_before in equal; [discriminate|exact lt].
   + subst j. pose proof (equal k) as head. rewrite !lookup_first in head. injection head as ->.
     f_equal. apply IH. intros l. specialize (equal (S k+l)). now rewrite !lookup_after in equal.
   + specialize (equal j). rewrite lookup_before,lookup_first in equal; [discriminate|exact gt].
Qed.

Theorem extension_independent_of_order : forall n w r s s',
 Permutation (absolute 0 (gaps s)) (absolute 0 (gaps s')) ->
 (W n w (schema s) r <-> W n w (schema s') r).
Proof.
 intros n w r s s' P. unfold W. cbn [formed holds].
 destruct (schema_table s 0 n w r) as [T H]. destruct (schema_table s' 0 n w r) as [T' H'].
 rewrite T,T',H,H'. split; intros [ok [R fields]]; split;
 try (eapply Permutation_Forall; [first [exact P|apply Permutation_sym;exact P]|exact ok]).
 all: split; [exact R|]; eapply Permutation_Forall; [first [exact P|apply Permutation_sym;exact P]|exact fields].
Qed.

Definition unary_schema := extend 1 (by_paths dog_family [[0]]) (extend 0 (fixed (basic Ind)) no_specs).
Definition dog_record i e := record (slot 0 (ind i) (slot 0 (ind e) no_fields)).
Lemma record_prediction : forall n w i e, W (S n) w (schema unary_schema) (dog_record i e) <->
                                          dog_ev w i (ind e).
Proof.
 intros n w i e. cbn [W] (* keep the small literal record transparent below *).
 change ((true=true /\ (true=true /\
     (exists x, Some (ind i)=Some x /\ holds (basic Ind) (S n) w x) /\
     (exists x xs z, Some (ind e)=Some x /\ Some [ind i]=Some xs /\
                       apply_many (named dog_family) xs=Some z /\ atomic_result (S n) w z x) /\ True)) <-> dog_ev w i (ind e)).
 split.
 - intros [_ [_ [_ [[x [xs [z [X [A [Z M]]]]]] _]]]].
   injection X as <-. injection A as <-. simpl in Z. injection Z as <-. exact M.
 - intro H. split; [reflexivity|]. split; [reflexivity|]. split.
   + exists (ind i). split; [reflexivity|exact I].
   + split; [|exact I]. exists (ind e),[ind i],(code (dog i)).
     split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact H].
Qed.
Definition negative_record := schema (extend 1 (fixed (neg (dog 0))) (extend 0 (fixed (basic Ind)) no_specs)).
Theorem record_uses_negation : forall n w i e,
 W n w negative_record (dog_record i e) <-> W n w (neg (dog 0)) (ind e).
Proof.
 intros n w i e.
 destruct (@plain_record_A11 n w 1 (extend 0 (fixed (basic Ind)) no_specs) (neg (dog 0))
    ltac:(unfold fresh; simpl; intuition discriminate) eq_refl eq_refl) as [_ C].
 unfold negative_record. rewrite C. split.
 - intros [_ [x [E H]]]. change (Some (ind e)=Some x) in E. injection E as <-; exact H.
 - intro H. split.
   + split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
     exists (ind i). split; [reflexivity|exact I].
   + exists (ind e). auto.
Qed.
Example dependent_record_comparison :
 W 1 open_case (schema unary_schema) (dog_record 0 0) /\
 ~ W 1 open_case (schema unary_schema) (dog_record 1 0) /\
 ~ W 1 open_case (schema unary_schema) (dog_record 0 1) /\
 W 1 settled (schema unary_schema) (dog_record 0 1).
Proof. rewrite !record_prediction. simpl. intuition congruence. Qed.

Lemma contrary_precludes : forall n, precludes n (dog 0) (contrary 0).
Proof. intros n w a [[_ H] [_ K]]. destruct a; cbn in *; intuition congruence. Qed.
Theorem positive_and_negative_evidence : forall n w,
 W n w (dog 0) (ind 0) /\ W n w (contrary 0) (ind 2) /\
 W n w (neg (dog 0)) (ind 2) /\ W n w negative_record (dog_record 0 2).
Proof.
 intros n w. assert (K:W n w (contrary 0) (ind 2)) by (repeat split).
 assert (N:W n w (neg (dog 0)) (ind 2)).
 { apply (proj2 (proj2 (@cooper_69 n w (dog 0) eq_refl) (ind 2))).
   exists (contrary 0). split; [reflexivity|]. split; [apply contrary_precludes|exact K]. }
 split; [split; [reflexivity|]; simpl; auto|]. split; [exact K|].
 split; [exact N|]. now apply record_uses_negation.
Qed.
Theorem open_evidence_gap : forall n,
 ~ W n open_case (dog 0) (ind 1) /\ ~ W n open_case (neg (dog 0)) (ind 1) /\
 W n settled (dog 0) (ind 1).
Proof.
 intros n. assert (P:W n settled (dog 0) (ind 1)) by (unfold W; simpl; auto).
 split; [unfold W; simpl; intuition congruence|]. split; [|exact P].
 intros [_ [_ excludes]]. apply (excludes settled); [simpl; auto|exact (proj2 P)].
Qed.
Example negation_and_arrow_differ : forall n w,
 (exists a,W n w (neg (dog 0)) a) /\ ~ exists f,W n w (arr (dog 0) void) f.
Proof.
 intros n w. destruct (positive_and_negative_evidence n w) as [yes [_ [no _]]].
 split; [exists (ind 2); exact no|]. intros arrow.
 exact (proj1 (@empty_function_exactly n w (dog 0) eq_refl) arrow (ind 0) yes).
Qed.

Definition type_valued := record (slot 0 (code (basic Ind)) no_fields).
Definition bad_inner := record (slot 0 junk no_fields).
Definition nested_good := record (slot 0 (record (slot 1 (ind 3) no_fields)) no_fields).
Example record_admission_changes :
 forall w, ~ W 0 w Rec type_valued /\ W 1 w Rec type_valued.
Proof. intros; split; [intros [_ [bad _]]; discriminate|repeat split]. Qed.
Example controls_for_paths n :
 resolve n nested_good [0;1]=Some (ind 3) /\
 resolve n (record (slot 0 bad_inner no_fields)) [0;0]=None /\
 resolve n (record (slot 0 (ind 3) no_fields)) [0;0]=None /\
 resolve 0 type_valued [0]=None /\ resolve 1 type_valued [0]=Some (code (basic Ind)).
Proof. repeat split. Qed.

Theorem nontrivial_functions : forall n w,
 W n w (arr (basic Ind) (basic Ind)) (named id_ind) /\
 W n w (arr void void) (named empty_fn) /\
 W (S n) w (arr (basic Ind) (univ n)) (named (pair_at 0)) /\
 W (S n) w (pi (basic Ind) (pair_at 0)) (named id_ind).
Proof.
 intros n w. assert (Iid:forall x, holds (basic Ind) n w x <-> apply_name id_ind x <> None).
 { destruct x; simpl; intuition discriminate. }
 split.
 - split; [reflexivity|]. split; [exact Iid|]. intros x y E. destruct x; try discriminate.
   injection E as <-. exact I.
 - split; [repeat split; try discriminate; tauto|].
   split.
   + split; [simpl; rewrite Nat.ltb_lt; lia|]. split.
     * destruct x; simpl; intuition discriminate.
     * intros x y E. destruct x; try discriminate. injection E as <-. reflexivity.
   + split; [reflexivity|]. split.
     * destruct x; simpl; intuition discriminate.
     * intros x y E. destruct x; try discriminate. injection E as <-.
       eexists; split; reflexivity.
Qed.

Definition nested_args := [[1];[0;1]].
Definition nested_type := schema (extend 2 (by_paths pair_family nested_args)
  (extend 1 (fixed (basic Ind)) (extend 0 (fixed (schema (plain 1 (basic Ind) no_specs))) no_specs))).
Definition nested_record x y answer := record (slot 0 (record (slot 1 (ind y) no_fields))
                                   (slot 0 (ind x) (slot 0 (ind answer) no_fields))).
Theorem nested_dependent_prediction : forall n w x y answer,
 W (S n) w nested_type (nested_record x y answer) <-> answer=x+y.
Proof.
 intros n w x y answer.
 change ((true=true /\ (true=true /\
   (exists v, Some (record (slot 1 (ind y) no_fields))=Some v /\
      holds (schema (plain 1 (basic Ind) no_specs)) (S n) w v) /\
   (exists v, Some (ind x)=Some v /\ holds (basic Ind) (S n) w v) /\
   (exists v xs c, Some (ind answer)=Some v /\ Some [ind x;ind y]=Some xs /\
        apply_many (named pair_family) xs=Some c /\ atomic_result (S n) w c v) /\ True)) <-> answer=x+y).
 split.
 - intros [_ [_ [_ [_ [[v [args [c [V [A [C H]]]]]] _]]]]].
   injection V as <-. injection A as <-. simpl in C. injection C as <-.
   change (ind answer=ind (x+y)) in H. now injection H.
 - intros ->. split; [reflexivity|]. split; [reflexivity|].
   split.
   + eexists; split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
     exists (ind y). split; [reflexivity|exact I].
   + split; [exists (ind x); split; [reflexivity|exact I]|]. split; [|exact I].
     exists (ind (x+y)),[ind x;ind y],(code (pair_atom x y)).
     split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.
Example local_disjointness_is_insufficient : forall n,
 (forall a, ~ (W n open_case (dog 0) a /\ W n open_case (single (basic Ind) (ind 1)) a)) /\
 ~ precludes n (dog 0) (single (basic Ind) (ind 1)).
Proof.
 intro n. split.
 - intros a [[_ H] [_ [_ ->]]]. simpl in H. intuition congruence.
 - intro P. apply (P settled (ind 1)). split; [apply open_evidence_gap|repeat split].
Qed.
(* No positive constituent of this evidence type is defined using the
   negation of the claim under consideration. *)
Theorem observational_witness : forall n w t a, W n w (neg t) a ->
 W n w (evidence_at n w a) a /\ precludes n t (evidence_at n w a).
Proof.
 intros n w t a [_ [ok excl]]. destruct (evidence_profile n w a ok) as [_ profile]. split.
 - apply profile; split; [reflexivity|apply accessible_refl].
 - intros v x [[_ pos] H]. apply profile in H as [-> seen]. exact (excl v seen pos).
Qed.

(* Encoding an externally supplied, unordered finite label map. For
   distinct labels, insertion order produces literally equal record values. *)
Fixpoint put_value l x fs := match fs with
 | no_fields => slot l x no_fields
 | slot k y rest =>
     if l <? k then slot l x (slot (k-S l) y rest)
     else if l =? k then slot k x rest
     else slot k y (put_value (l-S k) x rest) end.
Lemma lookup_put : forall fs n x l,lookup (put_value n x fs) l=
  if l =? n then Some x else lookup fs l.
Proof.
 induction fs as [|k y tail IH]; intros n x l.
 - cbn [put_value lookup]. destruct (Nat.ltb_spec l n), (Nat.eqb_spec l n); try lia; auto.
 - cbn [put_value]. destruct (Nat.ltb_spec n k); [|destruct (Nat.eqb_spec n k)].
   + cbn [lookup].
     repeat match goal with
     | |- context[?u <? ?v] => destruct (Nat.ltb_spec u v)
     | |- context[?u =? ?v] => destruct (Nat.eqb_spec u v)
     end; try lia; try reflexivity. f_equal; lia.
   + subst. cbn [lookup]. destruct (Nat.ltb_spec l k), (Nat.eqb_spec l k); try lia; auto.
   + cbn [lookup]. destruct (Nat.ltb_spec l k), (Nat.eqb_spec l k), (Nat.eqb_spec l n);
       try lia; try reflexivity. all: rewrite IH; destruct (Nat.eqb_spec (l-S k) (n-S k)); try lia; reflexivity.
Qed.
Theorem insertions_commute : forall fs i j a b, i<>j ->
 put_value i a (put_value j b fs)=put_value j b (put_value i a fs).
Proof.
 intros. apply extensional_records. intros l. rewrite !lookup_put.
 destruct (Nat.eqb_spec l i), (Nat.eqb_spec l j); try congruence; reflexivity.
Qed.
Theorem add_typed_value : forall n w fs l x,
 W n w Rec (record fs) -> (exists t, W n w t x) ->
 W n w Rec (record (put_value l x fs)).
Proof.
 intros n w fs l x rec ok. apply record_A11_1. intros j a E. rewrite lookup_put in E.
 destruct (Nat.eqb_spec j l); [now injection E as <-|].
 exact (proj1 (record_A11_1 n w fs) rec j a E).
Qed.

(* The named function space identifies functions by their graphs. *)
Definition level_mark k := match k with 0=>basic Ind | S i=>univ i end.
Lemma rank_mark : forall k n,formed (level_mark k) n=true <-> k<=n.
Proof. intros [|i] n; simpl; [intuition lia|rewrite Nat.ltb_lt;lia]. Qed.
Definition boundary_record k := slot 0 (code (level_mark k)) no_fields.
Lemma boundary_admission : forall k n,fields_ok (boundary_record k) n=true <-> k<n.
Proof.
 intros k [|n]; [split; [discriminate|lia]|].
 change ((formed (level_mark k) n && true)=true <-> k<S n).
 rewrite andb_true_r,rank_mark; lia.
Qed.
Theorem record_id_indices : forall i j,
 (forall x,apply_name (id_records i) x=apply_name (id_records j) x) -> i=j.
Proof.
 assert (separate:forall k l,k<l -> exists x,apply_name (id_records k) x<>apply_name (id_records l) x).
 { intros k l lt. exists (record (boundary_record k)). cbn [apply_name].
   destruct (fields_ok (boundary_record k) k) eqn:A;
   [apply boundary_admission in A;lia|].
   rewrite (proj2 (boundary_admission k l) lt). discriminate. }
 intros i j all. destruct (Nat.lt_trichotomy i j) as [lt|[eq|gt]]; [|exact eq|];
   exfalso; [destruct (separate _ _ lt) as [x N]|destruct (separate _ _ gt) as [x N]];
   apply N; [apply all|symmetry;apply all].
Qed.
Lemma property_indices : forall i j,
 (forall x,apply_name (record_dog i) x=apply_name (record_dog j) x) -> i=j.
Proof.
 assert (separate:forall k l,k<l -> exists x,apply_name (record_dog k) x<>apply_name (record_dog l) x).
 { intros k l lt. exists (record (slot 0 (ind 0) (boundary_record k))).
   change ((match (if fields_ok (boundary_record k) k then Some (ind 0) else None) with
              | Some (ind i) => Some (code (Res i)) | _ => None end) <>
           (match (if fields_ok (boundary_record k) l then Some (ind 0) else None) with
              | Some (ind i) => Some (code (Res i)) | _ => None end)).
   destruct (fields_ok (boundary_record k) k) eqn:A;
   [apply boundary_admission in A;lia|].
   rewrite (proj2 (boundary_admission k l) lt). discriminate. }
 intros i j all. destruct (Nat.lt_trichotomy i j) as [lt|[eq|gt]]; [|exact eq|];
   exfalso; [destruct (separate _ _ lt) as [x N]|destruct (separate _ _ gt) as [x N]];
   apply N; [apply all|symmetry;apply all].
Qed.
(* A difference in admitted record orders changes the exact domain.
   Sampling all raw numeric contents recovers every machine input. *)
Definition sample_input (r:C.K.input) := record (slot 0 (ind (C.K.individual r))
 (match C.K.content r with Some j => slot 1 (ind j) no_fields | None => no_fields end)).
Lemma apply_sample n c r :
 apply_name (record_test n c) (sample_input r) = Some (choice_result (C.answer c r)).
Proof. destruct r as [i [j|]]; reflexivity. Qed.

Lemma choice_result_inj a b : choice_result a=choice_result b -> a=b.
Proof. destruct a,b; intro E; try reflexivity; discriminate. Qed.

Lemma test_defined n c r :
 apply_name (record_test n c) r <> None <->
 apply_name (record_dog n) r <> None.
Proof.
 destruct r as [i|f|fs|t|]; try tauto. cbn [apply_name].
 destruct (projection n (record fs) 0) as [[i|f|fields|u|]|]; intuition discriminate.
Qed.

Lemma dog_domain_determines_order n m :
 (forall r, apply_name (record_dog n) r <> None <-> apply_name (record_dog m) r <> None) -> n=m.
Proof.
 intro D. apply property_indices. intros [i|f|fs|t|]; try reflexivity.
 specialize (D (record fs)). cbn [apply_name] in *.
 unfold projection in *. destruct (fields_ok fs n),(fields_ok fs m);
   destruct (lookup fs 0) as [[i|f|fields|t|]|]; try reflexivity; intuition discriminate.
Qed.

Lemma classifier_indices (em:C.X.classical_cases) n m c d :
 (forall x, apply_name (record_test n c) x=apply_name (record_test m d) x) -> n=m /\ c=d.
Proof.
 intro H. split.
 - apply dog_domain_determines_order. intro r.
   rewrite <-(test_defined n c), <-(test_defined m d),H. tauto.
 - apply (C.same_answers_same_code em). intro r.
   specialize (H (sample_input r)). rewrite !apply_sample in H.
   apply choice_result_inj. congruence.
Qed.

Theorem function_names_extensional : C.X.classical_cases -> forall f g,
 (forall x, apply_name f x=apply_name g x) -> f=g.
Proof.
 intros em f g H. pose proof (H (ind 0)) as A. pose proof (H (record no_fields)) as B.
 pose proof (H (record (slot 0 (ind 0) no_fields))) as Z.
 destruct f,g; cbn [apply_name] in A,B,Z; try discriminate; try reflexivity.
 all: try solve [cbn [projection fields_ok eligible lookup] in Z;
   unfold choice_result,choice_type in Z;
   match type of Z with context [if ?b then _ else _] => destruct b; discriminate end].
 - now injection A as ->.
 - f_equal. now apply record_id_indices.
 - f_equal. now apply property_indices.
 - change (Some (code (Res 0)) = Some (choice_result (C.answer test (C.K.bare 0)))) in Z.
   destruct (C.answer test (C.K.bare 0)); discriminate.
 - change (Some (choice_result (C.answer test (C.K.bare 0))) = Some (code (Res 0))) in Z.
   destruct (C.answer test (C.K.bare 0)); discriminate.
 - destruct (@classifier_indices em _ _ _ _ H) as [-> ->]. reflexivity.
Qed.


(* Explicitly distinguish the source's introduction premises from mere
   membership of the ambient code language. The two-path example satisfies
   them on ALL witnesses of the base, independently of the added field. *)
Definition introduction k w l s f ps ts :=
 fresh l s /\ formed (schema s) (S k)=true /\
 Forall (fun u=>formed u (S k)=true) ts /\ length ps=length ts /\
 (forall r p,W (S k) w (schema s) r -> In p ps -> resolve (S k) r p<>None) /\
 W (S k) w (arrows ts (univ k)) (named f).
Definition nested_base := extend 1 (fixed (basic Ind))
   (extend 0 (fixed (schema (plain 1 (basic Ind) no_specs))) no_specs).
Lemma curried_pair_family : forall n w,
 W (S n) w (arrows [basic Ind;basic Ind] (univ n)) (named pair_family).
Proof.
 intros n w. split.
 - simpl. apply Nat.ltb_lt; lia.
 - split; [destruct x; simpl; intuition discriminate|].
   intros x y E. destruct x; try discriminate. injection E as <-. simpl.
   split; [destruct x; simpl; intuition discriminate|].
   intros x y E. destruct x; try discriminate. injection E as <-. reflexivity.
Qed.
Lemma paths_on_nested_base : forall n w r p, W n w (schema nested_base) r ->
 In p nested_args -> resolve n r p<>None.
Proof.
 intros n w r p R P.
 assert (inside:forall v,W n w (schema (plain 1 (basic Ind) no_specs)) v ->
                     exists y,projection n v 1=Some y).
 { intros v [_ [_ [[y [look Y]] _]]]. exists y. exact look. }
 destruct (proj2 R) as [_ H].
 change ((exists x,projection n r 0=Some x /\ holds (schema (plain 1 (basic Ind) no_specs)) n w x) /\
         (exists x,projection n r 1=Some x /\ holds (basic Ind) n w x) /\ True) in H.
 destruct H as [[x [L H]] [[z [K _]] _]]. destruct (inside x (conj eq_refl H)) as [y J].
 destruct P as [<-|[<-|[]]]; cbn [resolve]; [rewrite K|rewrite L,J]; discriminate.
Qed.
Example nested_introduction_licensed : forall k w,
 introduction k w 2 nested_base pair_family nested_args [basic Ind;basic Ind].
Proof.
 intros k w. unfold introduction. split; [unfold fresh; simpl; intuition discriminate|].
 split; [reflexivity|]. split; [repeat constructor|]. split; [reflexivity|]. split.
 - intros; eapply paths_on_nested_base; eassumption.
 - exact (curried_pair_family k w).
Qed.
Example missing_path_fails_introduction : forall k w,
 ~ introduction k w 2 no_specs dog_family [[9]] [basic Ind].
Proof.
 intros k w [_ [_ [_ [_ [all _]]]]].
 assert (E: W (S k) w Rec (record no_fields)) by repeat split.
 exact (all _ [9] E (or_introl eq_refl) eq_refl).
Qed.

(* [x : Ind, c : not dog(x)]. The type returned by the named family is
   exactly the object-language negation appearing in theorem cooper_69. *)
Definition negative_dog_schema :=
 extend 1 (by_paths no_dog_family [[0]]) (extend 0 (fixed (basic Ind)) no_specs).

Lemma negative_family_typed : forall n w,
 W (S n) w (arr (basic Ind) (univ n)) (named no_dog_family).
Proof.
 intros n w. split; [simpl;apply Nat.ltb_lt;lia|]. split.
 - destruct x; simpl; intuition discriminate.
 - intros x y E. destruct x; try discriminate. injection E as <-. reflexivity.
Qed.
Example negative_dependent_introduction : forall k w,
 introduction k w 1 (extend 0 (fixed (basic Ind)) no_specs) no_dog_family [[0]] [basic Ind].
Proof.
 intros k w. split; [unfold fresh; simpl; intuition discriminate|].
 split; [reflexivity|]. split; [repeat constructor|]. split; [reflexivity|]. split.
 - intros r p [_ [_ [[x [E _]] _]]] [<-|[]].
   cbn [resolve]. change (projection (S k) r 0=Some x) in E. rewrite E. discriminate.
 - apply negative_family_typed.
Qed.
Theorem dependent_negated_record : forall k w i e,
 W (S k) w (schema negative_dog_schema) (dog_record i e) <->
 W (S k) w (neg (dog i)) (ind e).
Proof.
 intros k w i e.
 destruct (negative_dependent_introduction k w) as [fr [base [types [len [paths fam]]]]].
 pose proof (proj2 (@dependent_record_A11 k w 1 no_dog_family [[0]] [basic Ind]
                  (extend 0 (fixed (basic Ind)) no_specs) fr base types len paths fam)
             (dog_record i e)) as clause.
 unfold negative_dog_schema. rewrite clause. split.
 - intros [_ [x [args [t [V [A [_ [C H]]]]]]]].
   change (Some (ind e) = Some x) in V. injection V as <-.
   change (Some [ind i] = Some args) in A. injection A as <-.
   change (Some (code (neg (dog i))) = Some (code t)) in C. now injection C as <-.
 - intro N. split.
   + split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
     exists (ind i). split; [reflexivity|exact I].
   + exists (ind e),[ind i],(neg (dog i)). split; [reflexivity|].
     split; [reflexivity|]. split; [repeat constructor|]. split; [reflexivity|exact N].
Qed.
Example changing_referent_changes_negative_record : forall k w,
 ~ W (S k) w (schema negative_dog_schema) (dog_record 0 0) /\
   W (S k) w (schema negative_dog_schema) (dog_record 1 0).
Proof.
 intros k w. rewrite !dependent_negated_record. split.
 - apply same_witness_excluded. split; [reflexivity|]; simpl; auto.
 - split; [reflexivity|]. split; [reflexivity|]. intros v _ H. simpl in H. intuition discriminate.
Qed.

(* The identity on records is represented at EVERY order, including when
   type-valued fields make its domain grow. Full set-function closure is
   stronger: the finite/parameterized signature omits the constant-zero
   function on individuals. *)
Theorem record_identity : forall n w,W n w (arr Rec Rec) (named (id_records n)).
Proof.
 intros n w. apply (proj2 (proj2 (@arrow_clause n w Rec Rec eq_refl eq_refl) _)).
 exists (id_records n). split; [reflexivity|]. split.
 - intros [i|f|fs|t|]; simpl; unfold W; simpl; try tauto; try congruence.
   destruct (fields_ok fs n); intuition discriminate.
 - intros x y E. destruct x; try discriminate. simpl in E.
   destruct (fields_ok fs n) eqn:ok; try discriminate. injection E as <-.
   split; [reflexivity|]. split; [exact ok|exact I].
Qed.
Theorem named_space_is_restricted : ~ exists f,forall i,apply_name f (ind i)=Some (ind 0).
Proof. intros [f H]. specialize (H 1). destruct f; discriminate. Qed.

(* The schematic code is available in the ambient rank discipline even
   though its proposed source introduction fails on the empty record. *)
Example ambient_code_with_missing_path k :
  formed (schema (extend 2 (by_paths dog_family [[9]]) no_specs)) (S k)=true.
Proof. reflexivity. Qed.

(* One object has positive dog evidence after settlement. From either
   possibility it is impossible for that object to have negative evidence. *)
Example double_negation_without_positive_evidence : forall n,
  W n open_case (neg (neg (dog 0))) (ind 1) /\ ~ W n open_case (dog 0) (ind 1).
Proof.
  intro n. destruct (open_evidence_gap n) as [absent [no_neg later]].
  split; [|exact absent]. split; [reflexivity|]. split; [reflexivity|].
  intros v _ contra. destruct v.
  - apply no_neg. split; [reflexivity|exact contra].
  - apply (same_witness_excluded later). split; [reflexivity|exact contra].
Qed.
