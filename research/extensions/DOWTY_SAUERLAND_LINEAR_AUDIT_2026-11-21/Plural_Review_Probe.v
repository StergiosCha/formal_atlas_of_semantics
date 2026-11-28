(* Schwarzschild, Pluralities p.77 and (175). New control on the
   previously checked three-atom domain. Both cells cross the boundary
   of the subject; the universal has no eligible cell. *)
Require Import PL_Finite.
From Coq Require Import List.
Import ListNotations.
Example vacuous_cover_for_nonempty_subject :
  covers abc [ac;bc] = true /\ nonempty ab = true /\
  partb [ac;bc] (fun _ => false) ab = true /\
  partb singletons (fun _ => false) ab = false.
Proof. repeat split; reflexivity. Qed.
Print Assumptions vacuous_cover_for_nonempty_subject.

