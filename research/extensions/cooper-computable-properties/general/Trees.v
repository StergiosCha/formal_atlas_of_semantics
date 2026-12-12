(* Finite, untyped first-order data shared by the machine and model codec. *)
Inductive tree : Type := leaf (n:nat) | node (l r:tree).
