(* Does the semilattice interface by itself imply that only two atoms
   lie below the sum of two atoms? This is our finite countermodel for
   those algebraic premises. Link's intended Boolean algebra has more
   structure (2002 reprint, p. 130). *)
Require Import PL_Covers_spec.
From Coq Require Import List.
Require Import KE1_AdditiveKe_spec.
Import ListNotations.

(* Reuse the released file's actual inhabitants and its proof of
   parthood. Here the antecedent is the Part reading of sleep. The old
   file's separate lexical axiom sleep_dist is unnecessary. *)
Example atlas_john_sleeps_under_atomic_part :
  part L.part_of L.Atom L.sleep L.john_and_mary -> L.sleep L.john.
Proof. intro h. exact (h L.john L.john_atom L.john_in_plural). Qed.
Check atlas_john_sleeps_under_atomic_part.
Print Assumptions atlas_john_sleeps_under_atomic_part.

Inductive entity := john | mary | third | top.
Definition join x y :=
  match x,y with
  | john,john => john | mary,mary => mary | third,third => third
  | _,_ => top
  end.
Definition le x y := join x y = y.
Definition atom x := forall z, le z x -> z = x.
Definition left e := e <> third.

Example laws_and_atoms :
  (forall x y z, join x (join y z) = join (join x y) z) /\
  (forall x y, join x y = join y x) /\ (forall x, join x x = x) /\
  (forall x y, le x y <-> join x y = y) /\
  atom john /\ atom mary /\ atom third /\ john <> mary.
Proof.
  split; [intros [] [] []; reflexivity|].
  split; [intros [] []; reflexivity|]. split; [intros []; reflexivity|].
  split; [intros; apply iff_refl|]. unfold atom, le.
  repeat split; try discriminate; intros []; cbn; congruence.
Qed.

Example two_named_atoms_miss_a_third :
  le third (join john mary) /\ third <> john /\ third <> mary /\
  double_ke (fun g (_ : unit) => left g) [john;mary] tt /\
  ~ part le atom left (join john mary).
Proof.
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|].
  split.
  - intros z [same|[same|[]]]; subst z; discriminate.
  - intro h. destruct laws_and_atoms as [_ [_ [_ [_ [_ [_ [third_atom _]]]]]]].
    exact (h third third_atom eq_refl eq_refl).
Qed.

Check laws_and_atoms. Print Assumptions laws_and_atoms.
Check two_named_atoms_miss_a_third. Print Assumptions two_named_atoms_miss_a_third.
