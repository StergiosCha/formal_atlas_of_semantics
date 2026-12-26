(* Breitholtz & Cooper 2021, pp.42-44. Reusable relation on Cooper codes.
   Extension factorisation and finite paths are Atlas proposals. *)
From Coq Require Import List QArith.
Require ttr.TTR ttr.TTR_Model probabilistic.RSA.
Import ListNotations.
Section Extensions.
Context {D B P H O : Type}.
Variable M : TTR_Model.model D B P.
Definition ext := TTR.rec D -> TTR.val D -> Prop.
Definition den (a : TTR.ty B P) : ext := fun r v => TTR_Model.typing M r v a.
Definition eqext (e f : ext) := forall r v, e r v <-> f r v.
Definition stable (L : H -> TTR.ty B P -> O -> Prop) :=
  forall h a b, TTR_Model.coextensional_at M a b -> forall o, L h a o <-> L h b o.
Definition factors (L : H -> TTR.ty B P -> O -> Prop) :=
  exists G : H -> ext -> O -> Prop,
  (forall h e f, eqext e f -> forall o, G h e o <-> G h f o) /\
  (forall h a o, L h a o <-> G h (den a) o).
Definition factor_statement := forall L, stable L <-> factors L.
End Extensions.

Section Paths.
Context {B P H : Type}.
Variable rule : H -> TTR.ty B P -> TTR.ty B P -> Prop.
Inductive infer (h:H) (a:TTR.ty B P) : TTR.ty B P -> Prop :=
| once : forall b, rule h a b -> infer h a b
| more : forall b c, rule h a b -> infer h b c -> infer h a c.
Definition closure_statement {D} (M:TTR_Model.model D B P) :=
  stable M rule -> factors M infer.
End Paths.

(* The article's B and C, equations (17)-(19). Our trigger is the
   intensional code, not a claim about a particular expression. *)
Inductive hearer := Bhear | Chear.
Definition Code := TTR.ty bool bool.
Definition M := TTR_Model.Countermodels.assignment true.
Definition source : Code := TTR.TBase true.
Definition alternate : Code := TTR.TBase false.
Definition msg (x:bool) : Code := TTR.TPty x [].
Definition goal h := match h with Bhear => true | Chear => false end.
Definition trigger h (a b:Code) := a = source /\ b = msg (goal h).
Definition control (h:hearer) (a b:Code) :=
  TTR_Model.inhabited_at M a /\ b = msg (goal h).
Definition divide_statement :=
  infer trigger Bhear source (msg true) /\ infer trigger Chear source (msg false) /\
  ~ infer trigger Bhear source (msg false) /\ ~ infer trigger Chear source (msg true).
Definition failure_statement := ~ factors M (infer trigger).
Definition control_statement := factors M (infer control).

Open Scope Q_scope.
Definition reward h (o:bool) := match h,o with
  | Bhear,true | Chear,false => 1
  | Bhear,false => -1
  | Chear,true => -(1#2) end.
Definition mean (b c:bool) := RSA.QSum.qsum [reward Bhear b; reward Chear c] / 2.
Definition optimal_statement := forall b c, mean b c == 1 <-> b = true /\ c = false.
Definition common_statement := forall b, mean b b <= (1#4).
Example scenario_19 : mean true false == 1.
Proof. reflexivity. Qed.
Example both_B : mean true true == (1#4).
Proof. reflexivity. Qed.
Example both_C : mean false false == 0.
Proof. reflexivity. Qed.
Example reversed : mean false true == -(3#4).
Proof. reflexivity. Qed.
