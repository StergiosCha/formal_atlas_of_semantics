(* Statement checkpoint, Dowty 1979, sec. 3.4, pp. 146-149.
   Compare the actual Rocq constants at revision 7623636, not just a
   paraphrase. Each older file declares its own time, event and world
   types. No identification of these types is assumed here. *)
Require Aspect Imperfective2 ImperfectiveParadox MontagueFragment D79_Inertia_spec.
From Coq Require Import Arith.PeanoNat.
Module M := MontagueFragment.MontagueFragment.MontagueExtensional.
Module D := D79_Inertia_spec.
Module I2 := Imperfective2.
Module IP := ImperfectiveParadox.

(* Aspect.v, lines 47-53. A direct diagnostic of the omitted world
   coordinate, included to delimit the comparison. *)
Definition aspect_world_independence_statement : Prop :=
  forall vp (x : M.Entity) w v t, Aspect.PROG vp x (w, t) <-> Aspect.PROG vp x (v, t).

(* Imperfective2.v, lines 173-182. The consequent contains no occurrence
   of the accessible world. The hypothesis on the right exposes what
   happens also when there are zero accessible worlds. *)
Definition second_modal_factorization_statement : Prop :=
  forall vp (x : M.Entity) w t,
    I2.PROG_MODAL vp x (w, t) <->
      (exists e, I2.time_of e = t) /\
      ((exists v, I2.accessible w v) -> exists full, vp x full /\ I2.result_state full).

(* ImperfectiveParadox.v, lines 185-194. This sibling uses its own
   imported constants. Any two nonempty accessible sets must give the
   same answer at the same stage time for the same VP and subject. *)
Definition other_modal_blindness_statement : Prop :=
  forall vp (x : M.Entity) w u t,
    (exists v, IP.accessible w v) -> (exists v, IP.accessible u v) ->
    (IP.PROG_MODAL vp x (w,t) <-> IP.PROG_MODAL vp x (u,t)).

(* The other file also names an intended-event analysis PROG_DOWTY,
   lines 166-172. The negative result-state test applies to its chosen
   intended event. It does not exclude all completed events in general. *)
Definition intended_result_exclusion_statement : Prop :=
  forall vp (x : M.Entity) w t,
    (forall e, vp x e -> IP.result_state e) -> ~ IP.PROG_DOWTY vp x (w,t).

(* Our restricted correspondence. Read the unindexed lexical result
   as already attained by the end of an interval, identically in every
   world. The interpretation deliberately allows a completion before
   the timed stage, as does this old formula. It is not Dowty's analysis
   of the lexical meaning of "draw a circle". *)
Definition moment (t : nat) := D.span t t (Nat.le_refl t).
Definition older_result_by (stamp : I2.Time -> nat) (vp : M.Entity -> I2.Event -> Prop)
    (x : M.Entity) (j : D.interval) (_ : I2.World) :=
  exists e, vp x e /\ I2.result_state e /\ stamp (I2.time_of e) <= D.hi j.
Definition agreement_on_world_independent_results_statement : Prop :=
  forall stamp vp x w t,
    (exists stage, I2.time_of stage = t) -> (exists v, I2.accessible w v) ->
    (I2.PROG_MODAL vp x (w,t) <->
     D.prog25 (fun _ => I2.accessible) (older_result_by stamp vp x) (moment (stamp t)) w).
