{-# OPTIONS --safe --without-K #-}

-- Chatzikyriakidis and Spathas, AMGL36 (2015), slides 6, 14 and 18–19.
-- The Atlas supplies the world argument, the two candidate sets, and the
-- observation that presupposition and assertion both hold at a world.
module DoubleAdditive where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

data ⊥ : Set where

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

_≠_ : {A : Set} → A → A → Set
x ≠ y = (x ≡ y) → ⊥

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

infix 4 _∈_
data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

record Meaning (World : Set) : Set₁ where
  constructor meaning
  field
    presupposition assertion : World → Set

definedTrue : {W : Set} → Meaning W → W → Set
definedTrue m w = Meaning.presupposition m w × Meaning.assertion m w

module Analysis {Entity World : Set} (P : Entity → World → Set) where

  antecedent : (Entity → Set) → Entity → World → Set
  antecedent C x w = Σ _ (λ y → C y × ((y ≠ x) × P y w))

  doubleAdditive : (Entity → Set) → (Entity → Set) → Entity → Entity → Meaning World
  doubleAdditive Cx Cy x y = meaning
    (λ w → antecedent Cx x w × antecedent Cy y w)
    (λ w → (P x w × antecedent Cx x w) × (P y w × antecedent Cy y w))

  distributesOver : List Entity → World → Set
  distributesOver atoms w = ∀ z → z ∈ atoms → P z w

  forward : ∀ {Cx Cy x y w} → definedTrue (doubleAdditive Cx Cy x y) w
          → distributesOver (x ∷ y ∷ []) w
  forward h _ here             = fst (fst (snd h))
  forward h _ (there here)     = fst (snd (snd h))
  forward h _ (there (there ()))

  backward : ∀ {Cx Cy x y w} → x ≠ y → Cx y → Cy x
           → distributesOver (x ∷ y ∷ []) w → definedTrue (doubleAdditive Cx Cy x y) w
  backward {Cx} {Cy} {x} {y} {w} different allowY allowX dist =
    (otherX , otherY) , ((px , otherX) , (py , otherY))
    where
    px = dist x here
    py = dist y (there here)
    otherX : antecedent Cx x w
    otherX = y , (allowY , ((λ eq → different (sym eq)) , py))
    otherY : antecedent Cy y w
    otherY = x , (allowX , (different , px))

module Example where
  data Person : Set where john george : Person

  -- There is one world and both people praised Mary there.
  praised : Person → ⊤ → Set
  praised _ _ = ⊤

  open Analysis praised

  everyone nobody : Person → Set
  everyone _ = ⊤
  nobody _ = ⊥

  bothPraised : distributesOver (john ∷ george ∷ []) tt
  bothPraised _ _ = tt

  withMutualWitnesses : definedTrue (doubleAdditive everyone everyone john george) tt
  withMutualWitnesses = backward (λ ()) tt tt bothPraised

  restrictedContext : distributesOver (john ∷ george ∷ []) tt ×
                      (definedTrue (doubleAdditive nobody everyone john george) tt → ⊥)
  restrictedContext = bothPraised , impossible
    where
    noWitness : antecedent nobody john tt → ⊥
    noWitness (_ , (allowed , _)) = allowed

    impossible : definedTrue (doubleAdditive nobody everyone john george) tt → ⊥
    impossible (pre , _) = noWitness (fst pre)
