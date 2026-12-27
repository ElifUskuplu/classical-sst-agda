{-# OPTIONS --without-K #-}

-- No particular class of bounded sets or source of the data is needed.
module Examples.BoundedCovers where

open import BoundedCovers

module Laws (i : Level) (C : Closed i) (one : BoundedCovers C) where
  open FromBoundedCovers i C one

  boundary : (n : ℕ) → F n → Set i
  boundary = M

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → Set i)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl

  compatible : SST ≡ (Σ ((n : ℕ) → F n) λ X → (n : ℕ) → fst (X (suc n)) ≡ X n)
  compatible = refl
