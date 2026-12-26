(* Murray 2014, Varieties of update, S&P 7(2).
   Sec.2.1 pp.12-15 Fig.3 and (15); sec.2.2 pp.17-19 Fig.4-5;
   sec.4.2 p.36 (38). Our factorization over Heim files, not UComega. *)
From Coq Require Import Bool.
Require Import dynamic.Heim1982 inquisitive.Questions_Partitions.
Set Implicit Arguments.
Section Fragment.
Context {W D : Type}.
(* Our staged representation. Modal semantics remains parametric. *)
Record Stage := { information : @File W D;
                  at_issue : W -> Prop; proposal : W -> Prop }.
Definition restrict (F : @File W D) (p : W -> Prop) := update (closed_atom p) F.
Definition present F p r : Stage :=
  {| information := F; at_issue := p; proposal := r |}.
Definition accept (s : Stage) := restrict (information s) (proposal s).
Definition plain F p := present F p p.
Definition report F p e := present (restrict F e) p (fun _ => True).
Definition english F p e diamond := present (restrict F e) p (diamond p).
Definition direct F p e := present (restrict F e) p p.
Definition deny F p e := accept (direct F (fun w => ~ p w) e).
Definition retained (F : @File W D) (p : W -> Prop) w := world_content F w /\ p w.
Definition polar (p : W -> bool) := @whether W p.
Definition plain_intersection_statement : Prop := forall F p w,
  world_content (accept (plain F p)) w <-> retained F p w.
Definition report_commitment_statement : Prop := forall F p e w,
  world_content (accept (report F p e)) w <-> retained F e w.
Definition english_commitment_statement : Prop := forall F p e diamond w,
  world_content (accept (english F p e diamond)) w <->
  world_content F w /\ e w /\ diamond p w.
Definition report_denial_statement : Prop := forall F p e d w,
  world_content (deny (accept (report F p e)) p d) w <->
  world_content F w /\ e w /\ d w /\ ~ p w.
Definition direct_denial_impossible_statement : Prop := forall F p e d w,
  ~ world_content (deny (accept (direct F p e)) p d) w.
(* Exclusion of POSSIBILITY is needed, not merely falsity of p. *)
Definition english_exclusion_statement : Prop := forall F p e diamond d,
  (forall w, d w -> ~ diamond p w) -> forall w,
  ~ world_content (deny (accept (english F p e diamond)) p d) w.
Definition weakening_statement : Prop := forall F p e diamond,
  (forall w, p w -> diamond p w) -> forall w,
  world_content (accept (direct F p e)) w ->
  world_content (accept (english F p e diamond)) w.
(* Exact condition under which erasing the commitment distinction is safe. *)
Definition collapse_iff_statement : Prop := forall F p e,
  (forall w, world_content (accept (report F p e)) w <->
             world_content (accept (direct F p e)) w) <->
  (forall w, world_content F w -> e w -> p w).
Definition file_support_statement : Prop := forall F p,
  supported F -> supported (restrict F p).
Definition content_preserved_statement : Prop := forall F p e diamond w,
  (at_issue (report F p e) w <-> p w) /\
  (at_issue (english F p e diamond) w <-> p w).
Definition polar_control_statement : Prop := forall (p : W -> bool),
  is_question W (polar p).
End Fragment.
(* Our finite tests. Identity and universal accessibility are test choices,
   not modal analyses attributed to Murray, who leaves diamond open. *)
Definition win (w : bool) : Prop := w = true.
Definition heard (_ : bool) : Prop := True.
Definition loss (w : bool) : Prop := w = false.
Definition identity_possible (p : bool -> Prop) (w : bool) := p w.
Definition both_file : @File bool unit := empty_file.
Definition reported_loss := deny (accept (report both_file win heard)) win loss.
Definition parenthetical_loss :=
  deny (accept (english both_file win heard identity_possible)) win loss.
Definition declaration_loss := deny (accept (plain both_file win)) win loss.
Example loss_survives : world_content reported_loss false.
Proof. exists (fun _ => tt); repeat split; discriminate. Qed.
Example loss_fails_parenthetical : ~ world_content parenthetical_loss false.
Proof. intros [g [[[_ H] _] _]]; discriminate. Qed.
Example loss_fails_declaration : ~ world_content declaration_loss false.
Proof. intros [g [[[_ H] _] _]]; discriminate. Qed.
Definition universal_possible (p : bool -> Prop) (_ : bool) := exists v, p v.
Example english_without_win :
  world_content (accept (english both_file win heard universal_possible)) false /\
  ~ win false.
Proof. split; [exists (fun _ => tt); split; [split; exact I|exists true; reflexivity]|discriminate]. Qed.
Example win_positive : world_content (accept (direct both_file win heard)) true.
Proof. exists (fun _ => tt); repeat split; reflexivity. Qed.
Example polar_separates : ~ polar (fun w : bool => w) true false.
Proof. discriminate. Qed.
