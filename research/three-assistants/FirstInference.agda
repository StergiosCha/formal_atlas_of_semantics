{-# OPTIONS --safe --without-K #-}
module FirstInference where

eleni-left : {Entity : Set}
  (Student Left : Entity → Set) (eleni : Entity)
  (every : ∀ x → Student x → Left x)
  (student : Student eleni) → Left eleni
eleni-left Student Left eleni every student = every eleni student
