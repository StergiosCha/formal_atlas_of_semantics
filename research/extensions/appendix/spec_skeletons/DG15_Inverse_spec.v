(* De Groote 2015, Abstract Categorial Parsing as Linear Logic
   Programming, pp. 16-19, figures 1-2 and terms (2)-(4).
   Our search is bounded resource splitting on normal long forms.
   S and barred S are distinct atomic types in the printed figure. *)
From Coq Require Import List Bool Arith ZArith.
Import ListNotations.
Inductive cat := N | Subj | Obj | Snt | Bar.
Inductive ty := at_ (a:cat) | ar (a b:ty).
Notation "a ~~> b" := (ar a b) (at level 60, right associativity).
Definition cat_dec : forall a b:cat,{a=b}+{a<>b}. Proof. decide equality. Defined.
Definition ty_dec : forall a b:ty,{a=b}+{a<>b}. Proof. decide equality;apply cat_dec. Defined.
Inductive lex := Man | Woman | Wise | AS | AO | Seek | Inj.
Inductive token := man | woman | wise | article | seeks.
Definition n:=at_ N. Definition s:=at_ Snt. Definition bar:=at_ Bar.
Definition subj:=at_ Subj. Definition obj:=at_ Obj.
Definition lex_ty l :=
 match l with Man|Woman=>n |Wise=>n~~>n |AS=>n~~>(subj~~>bar)~~>s
 |AO=>n~~>(obj~~>bar)~~>bar | Seek=>((obj~~>s)~~>bar)~~>subj~~>s |Inj=>s~~>bar end.
Inductive head := K (l:lex) | V (level:nat) (a:ty).
Definition htype h := match h with K l=>lex_ty l | V _ a=>a end.
Inductive tm := hd (h:head) | abs (level:nat) (a:ty) (body:tm) | ap (f x:tm).
Definition tm_dec : forall x y:tm,{x=y}+{x<>y}.
Proof. decide equality; try apply ty_dec; try apply Nat.eq_dec.
 decide equality; try apply ty_dec; decide equality. Defined.
Fixpoint args a := match a with at_ _=>[] | ar x b=>x::args b end.
Fixpoint result a := match a with at_ c=>c | ar _ b=>result b end.
Fixpoint picks {A:Type} (xs:list A) : list (A*list A) :=
 match xs with []=>[] | x::rest=>(x,rest)::map (fun p=>(fst p,x::snd p)) (picks rest) end.
Fixpoint partitions {A:Type} (xs:list A) : list (list A*list A) :=
 match xs with []=>[([],[])] | x::rest=>flat_map (fun p=>[(x::fst p,snd p);(fst p,x::snd p)]) (partitions rest) end.
(* Necessary signed atomic balance for a linear sequent. Only a search
   pruning test. Contexts are multisets, so exchange is available. *)
Fixpoint weight c a : Z := match a with at_ k=>if cat_dec c k then 1%Z else 0%Z
 | ar b d=>(weight c d-weight c b)%Z end.
Definition balanced res a := forallb (fun c=>
 Z.eqb (fold_right (fun h z=>(weight c (htype h)+z)%Z) 0%Z res) (weight c a)) [N;Subj;Obj;Snt;Bar].
Fixpoint search (fuel next:nat) (res:list head) (goal:ty) : list tm :=
 match fuel with 0=>[] | S k=>
 if balanced res goal then match goal with
 | ar a b=>map (abs next a) (search k (S next) (V next a :: res) b)
 | at_ wanted=>flat_map (fun pr=>
   let h:=fst pr in let available:=snd pr in
   if cat_dec (result (htype h)) wanted then
    let fix apply_args (ts:list ty) (left:list head) (f:tm) : list tm :=
     match ts with []=>match left with []=>[f] | _=>[] end
     | a::more=> match more with
       | []=>map (ap f) (search k next left a)
       | _=>flat_map (fun parts=>flat_map (fun x=>apply_args more (snd parts) (ap f x))
                                 (search k next (fst parts) a)) (partitions left)
       end end in apply_args (args (htype h)) available (hd h)
   else []) (picks res) end else [] end.
Definition choices w := match w with man=>[Man]|woman=>[Woman]|wise=>[Wise]|article=>[AS;AO]|seeks=>[Seek] end.
Fixpoint inventories ws : list (list head) :=
 match ws with []=>[[]] | w::rest=>flat_map (fun l=>map (cons (K l)) (inventories rest)) (choices w) end.

(* Figure 2 gives strings as difference functions. Lists implement the
   free monoid here. Lexical lambda terms operate on lists by concatenation.
   Each lexical term is closed, so its bound names are local. *)
Inductive expr := var_ (i:nat) | lam_ (i:nat)(b:expr) | app_ (f x:expr)
 | word_ (w:token) | cat_ (x y:expr).
Definition lexicon l :=
 match l with Man=>word_ man | Woman=>word_ woman | Wise=>lam_ 0 (cat_ (word_ wise) (var_ 0))
 |AS|AO=>lam_ 0 (lam_ 1 (app_ (var_ 1) (cat_ (word_ article) (var_ 0))))
 |Seek=>lam_ 0 (lam_ 1 (app_ (var_ 0) (lam_ 2 (cat_ (var_ 1) (cat_ (word_ seeks) (var_ 2))))))
 |Inj=>lam_ 0 (var_ 0) end.
Fixpoint realize t := match t with hd (K l)=>lexicon l | hd (V i _)=>var_ i
 |abs i _ b=>lam_ i (realize b) |ap f x=>app_ (realize f) (realize x) end.
Inductive value := words (ws:list token) | closure (i:nat) (body:expr) (env:list (nat*value)).
Fixpoint lookup {A:Type} i (env:list (nat*A)) :=
 match env with []=>None | (j,v)::r=>if Nat.eqb i j then Some v else lookup i r end.
Fixpoint eval fuel (env:list (nat*value)) e :=
 match fuel with 0=>None | S k=>match e with
 |word_ w=>Some (words [w]) |var_ i=>lookup i env |lam_ i b=>Some (closure i b env)
 |cat_ a b=>match eval k env a,eval k env b with Some (words x),Some (words y)=>Some (words (x++y))|_,_=>None end
 |app_ f x=>match eval k env f,eval k env x with Some (closure i b env'),Some v=>eval k ((i,v)::env') b|_,_=>None end end end.
Definition surface t := match eval 100 [] (realize t) with Some (words w)=>Some w|_=>None end.
Definition token_dec : forall x y:token,{x=y}+{x<>y}. Proof. decide equality. Defined.
Definition spells ws t := match surface t with Some v=>if list_eq_dec token_dec ws v then true else false |None=>false end.
Definition parse depth silent ws :=
 nodup tm_dec (filter (spells ws) (flat_map (fun r=>
 flat_map (fun k=> search depth 0 (repeat (K Inj) k ++ r) s) (seq 0 (S silent))) (inventories ws))).
Definition con l := hd (K l). Definition bound i a := hd (V i a).
Definition wise_cn l:=ap (con Wise) (con l).
Definition inject x:=ap (con Inj) x.
Definition apply2 f x y:=ap (ap f x) y.
Definition subject b:=apply2 (con AS) (wise_cn Woman) (abs 0 subj b).
Definition paper3 := subject (inject (apply2 (con Seek)
 (abs 1 (obj~~>s) (apply2 (con AO) (wise_cn Man)
    (abs 2 obj (inject (ap (bound 1 (obj~~>s)) (bound 2 obj)))))) (bound 0 subj))).
Definition paper4 := subject (apply2 (con AO) (wise_cn Man) (abs 1 obj
 (inject (apply2 (con Seek) (abs 2 (obj~~>s) (inject (ap (bound 2 (obj~~>s)) (bound 1 obj)))) (bound 0 subj))))).
Definition sentence := [article;wise;woman;seeks;article;wise;man].
Definition member t xs := if in_dec tm_dec t xs then true else false.

(* Independent typing check: each abstraction binds exactly one
   occurrence, each occurrence names its in-scope type. *)
Fixpoint occurrences i t :=
 match t with hd (V j _)=>if Nat.eqb i j then 1 else 0 | hd _=>0
 |abs j _ b=>if Nat.eqb i j then 0 else occurrences i b |ap f x=>occurrences i f+occurrences i x end.
Fixpoint check (env:list (nat*ty)) t : option ty :=
 match t with hd (K l)=>Some (lex_ty l)
 |hd (V i a)=>match lookup i env with Some b=>if ty_dec a b then Some a else None |None=>None end
 |abs i a b=>if Nat.eqb (occurrences i b) 1 then option_map (ar a) (check ((i,a)::env) b) else None
 |ap f x=>match check env f,check env x with Some (ar a b),Some d=>if ty_dec a d then Some b else None|_,_=>None end end.
Definition sound_statement : Prop := forall d k ws t,
 In t (parse d k ws) -> check [] t=Some s /\ surface t=Some ws.
(* An independent bounded class uses long canonical spines and the
   height convention of search; constants and lambda-bound names have
   explicit types. Premise inventories are verified by visible yields. *)
Fixpoint spine (t:tm) (xs:list tm) : tm*list tm :=
 match t with ap f x=>spine f (x::xs) | _=>(t,xs) end.
Fixpoint long_at (fuel next:nat) (a:ty) (t:tm) : bool :=
 match fuel with 0=>false | S k=> match a,t with
 |ar x y,abs i b body=>if ty_dec x b then Nat.eqb next i && long_at k (S next) y body else false
 |at_ goal,_=>match spine t [] with
  |(hd h,xs)=>if cat_dec (result (htype h)) goal then
     let fix pairs ts ys := match ts,ys with
      |[],[]=>true |u::us,v::vs=>long_at k next u v && pairs us vs |_,_=>false end in pairs (args (htype h)) xs
    else false | _=>false end |_,_=>false end end.
Fixpoint silent_count t := match t with hd (K Inj)=>1 |hd _=>0|abs _ _ b=>silent_count b|ap f x=>silent_count f+silent_count x end.
Definition bounded_complete_statement : Prop := forall d k ws t,
 long_at d 0 s t=true -> check [] t=Some s -> silent_count t<=k -> surface t=Some ws -> In t (parse d k ws).

Example both_abstract_analyses_are_linear : check [] paper3=Some s /\ check [] paper4=Some s.
Proof. split; reflexivity. Qed.
Example printed_terms_have_different_scope_and_identical_words :
 paper3<>paper4 /\ surface paper3=Some sentence /\ surface paper4=Some sentence.
Proof. split; [discriminate|split;reflexivity]. Qed.
Example printed_terms_are_in_the_bounded_class :
 long_at 12 0 s paper3=true /\ long_at 12 0 s paper4=true /\ silent_count paper3=2 /\ silent_count paper4=2.
Proof. repeat split; reflexivity. Qed.

Example inverse_recovers_both_printed_analyses :
 let xs:=parse 12 2 sentence in (length xs,member paper3 xs,member paper4 xs)=(2,true,true).
Proof. vm_compute. reflexivity. Qed.
Example type_and_yield_of_every_returned_tree :
 forallb (fun t=>spells sentence t &&
 match check [] t with Some a=>if ty_dec a s then true else false |None=>false end)
 (parse 12 2 sentence)=true.
Proof. vm_compute. reflexivity. Qed.
Example the_silent_coercion_is_essential_within_the_bound :
 map (fun k=>length (parse 12 k sentence)) [0;1;2;3]=[0;0;2;2].
Proof. vm_compute. reflexivity. Qed.
Example shallow_search_would_miss_the_source :
 length (parse 9 2 sentence)=0 /\ length (parse 10 2 sentence)=2.
Proof. vm_compute. split; reflexivity. Qed.
Example reversing_the_nouns_parses_a_different_input :
 let ws:=[article;wise;man;seeks;article;wise;woman] in
 let xs:=parse 12 2 ws in (length xs,member paper3 xs,member paper4 xs,forallb (spells ws) xs)=(2,false,false,true).
Proof. vm_compute. reflexivity. Qed.
Example changing_visible_resources :
 length (parse 12 2 [article;woman;seeks;article;man])=2 /\
 parse 12 2 [article;woman;seeks]=[] /\ parse 12 2 [article;wise;woman;article;seeks;wise;man]=[].
Proof. vm_compute. repeat split. Qed.
Example using_a_linear_variable_twice_fails_typing :
 let f:=bound 0 (s~~>s~~>s) in let x:=bound 1 s in
 check [] (abs 0 (s~~>s~~>s) (abs 1 s (apply2 f x x)))=None /\
 check [] (abs 0 (s~~>s~~>s) (abs 1 s (abs 2 s (apply2 f x (bound 2 s)))))=
 Some ((s~~>s~~>s)~~>s~~>s~~>s).
Proof. split; reflexivity. Qed.
