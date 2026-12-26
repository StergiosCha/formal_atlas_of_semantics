(* Grudzinska and Zawadowski, arXiv 1402.0033v2, sec 3.5 (5), pp.20-21.
   Presentation by ternary relations, erasure comparison and DPL test are ours. *)
From Coq Require Import List Bool.
Require mtt_ranta.Donkey_Sums mtt_ranta.Ranta_GQ dynamic.DPL.
Import ListNotations.

Section Families.
Context {S P F : Type}.
Definition triples := S -> P -> F -> Prop.
Definition reads (r k : triples) := forall s p f, r s p f -> k s p f.
Definition students (r : triples) s := exists p f, r s p f.
Definition professors (r : triples) p := exists s f, r s p f.
Definition flowers (r : triples) f := exists s p, r s p f.
Definition unlinked (r : triples) : triples := fun s p f =>
  students r s /\ professors r p /\ flowers r f.
Definition erasure_statement := forall r : triples,
  (forall k, reads r k <-> reads (unlinked r) k) <-> reads (unlinked r) r.
(* Section 3.6, sum over the earlier coordinates. *)
Definition escape_statement := forall (r : triples) (t : F -> Prop),
  reads r (fun _ _ f => t f) <-> forall f, flowers r f -> t f.

Definition update (r : triples) : DPL.Rel (S * P * F) :=
  fun _ z => r (fst (fst z)) (snd (fst z)) (snd z).
Definition after (k : triples) : DPL.Rel (S * P * F) :=
  DPL.rtest (fun z => k (fst (fst z)) (snd (fst z)) (snd z)).
Definition dynamic_statement := forall (r k : triples) g,
  DPL.sat (DPL.rimpl (update r) (after k)) g <-> reads r k.

Variable ps : list P.
Variable buy : triples.
Variable has : S -> P -> bool.
Definition served s := Ranta_GQ.most_c P ps (has s).
Definition first := forall s, served s.
Definition keep : triples := fun s p f => served s /\ buy s p f.
Definition students_ok := {s : S | served s}.
Definition profs_of (s : students_ok) :=
  Donkey_Sums.owned (fun x p => Donkey_Sums.owner (buy x) p) (proj1_sig s).
Definition flowers_of (s : students_ok) (p : profs_of s) :=
  Donkey_Sums.owned (buy (proj1_sig s)) (proj1_sig p).
Definition continuation (k : triples) :=
  forall (s : students_ok) (p : profs_of s) (f : flowers_of s p),
    k (proj1_sig s) (proj1_sig p) (proj1_sig f).
Definition nesting_statement := forall k, continuation k <-> reads keep k.
Definition truthful_statement := first -> forall k, continuation k <-> reads buy k.
Definition reflection_ok := forall s p, has s p = true <-> exists f, buy s p f.
Definition witnesses_statement := Donkey_Sums.listing ps -> reflection_ok ->
  forall s, served s -> exists p f, In p ps /\ buy s p f.
End Families.

(* true = professor A / rose, false = professor B / lily *)
Definition purchases (_ : unit) (p f : bool) := p = f.
Definition swapped (_ : unit) (p f : bool) := p <> f.
Definition both (_:unit) (_:bool) := true.
Example first_true : first [true;false] both.
Proof. intros []; unfold served, Ranta_GQ.most_c, Ranta_GQ.cnt. simpl. repeat constructor. Qed.
Example faithful : continuation [true;false] purchases both purchases.
Proof. intros s p f. exact (proj2_sig f). Qed.
Example wrong_recipient : ~ continuation [true;false] purchases both swapped.
Proof.
  intro h. pose (s := exist _ tt (first_true tt) : students_ok [true;false] both).
  assert (pr : Donkey_Sums.owner (purchases tt) true) by (exists true; reflexivity).
  pose (p := exist _ true pr : profs_of [true;false] purchases both s).
  exact (h s p (exist _ true eq_refl) eq_refl).
Qed.
