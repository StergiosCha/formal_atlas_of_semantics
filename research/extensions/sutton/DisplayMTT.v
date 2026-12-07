(* Chatzikyriakidis and Luo (2020), sections 2.1-2.2, example (2.10),
   and section 5.3, definitions 5.5-5.6. Retrieval of a named pile under
   a salient question is the proposed discourse extension. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require mtt_ranta.MTT mtt_ranta.Numerals_IC.
Import ListNotations.
Module IC := mtt_ranta.Numerals_IC.

Record Library := library {
  book : Type;
  stock : list book;
  copy_of : book -> nat;
  work_of : book -> nat;
  in_pile : nat -> nat -> bool;
  insightful : nat -> bool;
  damaged : nat -> bool;
  torn : nat -> Prop;
  memorised : nat -> Prop
}.
Inductive Scope := OpenStock | Named (p : nat).
Inductive Question := Individuation | Display (names : list nat).
Inductive Reading := Copies | Works | Double.
Inductive Action := Unmodified | TorePage | MemorisedPage.

Definition member d p b := In b (stock d) /\ in_pile d p (copy_of d b) = true.
Definition sorted d p :=
  (exists b, member d p b) /\ forall b, member d p b -> insightful d (work_of d b) = true.
Definition referent d q s :=
  match q,s with
  | Individuation,OpenStock => True
  | Display names,Named p => In p names /\ sorted d p
  | _,_ => False
  end.
Definition eligible d s b :=
  match s with
  | Named p => member d p b
  | OpenStock => In b (stock d) /\ insightful d (work_of d b) = true
  end.
Definition domain d s := MTT.inter_cn (book d) (eligible d s).
Definition forget d s (b : domain d s) := proj1_sig b.
Definition same d r (b c : book d) :=
  match r with
  | Copies => copy_of d b = copy_of d c
  | Works => work_of d b = work_of d c
  | Double => IC.dot_kappa (@eq nat) (@eq nat)
      (copy_of d b, work_of d b) (copy_of d c, work_of d c)
  end.
Definition permits s r a : Prop :=
  (match s,r with OpenStock,Double | Named _,Copies | Named _,Double => True | _,_ => False end) /\
  (match a,r with MemorisedPage,Copies | TorePage,Works => False | _,_ => True end).
Definition predicate d a b := damaged d (copy_of d b) = true /\
  match a with Unmodified => True | TorePage => torn d (copy_of d b)
              | MemorisedPage => memorised d (work_of d b) end.
Definition reading d s r a := permits s r a /\
  IC.three (forget d s) (same d r) (predicate d a).

Theorem insight_from_discourse d p (H : sorted d p) (b : domain d (Named p)) :
  insightful d (work_of d (forget d (Named p) b)) = true.
Proof. apply (proj2 H), (proj2_sig b). Qed.

(* This test holds the library fixed and changes the intended exhibition. The western pile has three damaged
   copies, the eastern pile one. Both contain only insightful books. *)
Module Exhibitions.
Definition shelf := library nat [0;1;2;3] (fun x => x) (fun _ => 0)
  (fun p x => if p =? 0 then x <? 3 else (p =? 1) && (x =? 3))
  (Nat.eqb 0) (fun _ => true) (fun _ => True) (fun _ => True).
Example both_piles_fit :
  referent shelf (Display [0;1]) (Named 0) /\ referent shelf (Display [0;1]) (Named 1).
Proof.
  split.
  - split; [left; reflexivity|]. split.
    + exists 0. split; [left; reflexivity|reflexivity].
    + intros b Hb. reflexivity.
  - split; [right; left; reflexivity|]. split.
    + exists 3. split; [right; right; right; left; reflexivity|reflexivity].
    + intros b Hb. reflexivity.
Qed.
Example pointing_changes_truth :
  reading shelf (Named 0) Copies Unmodified /\ ~ reading shelf (Named 1) Copies Unmodified.
Proof.
  split.
  - split; [split; exact I|].
    assert (Ha : eligible shelf (Named 0) 0) by (cbv; auto).
    assert (Hb : eligible shelf (Named 0) 1) by (cbv; auto).
    assert (Hc : eligible shelf (Named 0) 2) by (cbv; auto).
    exists (exist _ 0 Ha),(exist _ 1 Hb),(exist _ 2 Hc). cbv; intuition discriminate.
  - intros [Hp [[x Ex] [[y Ey] [z [Hxy Hrest]]]]].
    change (x <> y) in Hxy. destruct Ex as [Ix Hx], Ey as [Iy Hy].
    change ((x =? 3) = true) in Hx. change ((y =? 3) = true) in Hy.
    apply Hxy. exact (eq_trans (proj1 (Nat.eqb_eq x 3) Hx) (eq_sym (proj1 (Nat.eqb_eq y 3) Hy))).
Qed.
End Exhibitions.
