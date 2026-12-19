(* Atlas test of the atomlessness question in Champollion (2017),
   pp.18-19. Basic observations are finite strings in reverse order.
   A region contains every node below which it is dense. Use extensional
   equality of regions, with no predicate extensionality axiom. *)
From Coq Require Import List.
Require Import Mereology.
Definition node := list bool.
Definition refines (v w:node) := exists l, v=l++w.
Definition dense (P:node->Prop) w := forall u,refines u w -> exists v,refines v u /\ P v.
Record Region := region {
 holds:node->Prop;
 inhabited:exists w,holds w;
 regular:forall w,holds w <-> dense holds w
}.
Definition inside x y := forall w,holds x w -> holds y w.
Definition equal_region x y := inside x y /\ inside y x.
Definition atomless_statement :=
 (exists r:Region,True) /\ (forall x,inside x x) /\ Trans inside /\ Strong inside /\
 (forall x,exists y z,inside y x /\ inside z x /\ ~Over inside y z /\ ~inside x y) /\
 (forall F:Region->Prop,(exists x,F x) -> exists z,Fu2 inside F z /\
    LUB inside F z /\ forall y,Fu2 inside F y -> equal_region y z).
Example branches_separate w u :
 refines u (true::w) -> ~refines u (false::w).
Proof.
 intros [a ->] [b h]. change (a ++ (true::nil) ++ w=b ++ (false::nil) ++ w) in h.
 rewrite !app_assoc in h. apply app_inv_tail in h. apply app_inj_tail in h. intuition discriminate.
Qed.
