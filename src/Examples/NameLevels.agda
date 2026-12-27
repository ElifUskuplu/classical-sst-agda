{-# OPTIONS --without-K #-}

-- Exercise the large instance without assuming a particular definition
-- of boundedness. Only displayed sums are presented to the cover data.
module Examples.NameLevels where

open import Construction
open import Construction.Adequacy using (AdequateAt)
open import Construction.Fillers using (everything)
open import Faces.Finite using (Finite)
open import HoTT.Extensionality using (ext)
open import Supply.FromAxiom using (SingleCover; TagSums; module Lists)
import Examples.LowDimensions as Low

module Large (i : Level) (C : NameClass i (lsuc i) (lsuc (lsuc i)))
             (sums : TagSums C)
             (cover : (A : Set (lsuc i)) → NameClass.Member C A →
                      (E : A → Set i) → SingleCover C (Σ A E)) where
  operation : Operation C (everything i)
  operation A a E = Lists.result (cover A a E) sums

  module Request (A : Set (lsuc i)) (a : NameClass.Member C A) (E : A → Set i) where
    module L = Lists (cover A a E) sums
    open Supply L.supply

    parameter : Set (lsuc (lsuc i))
    parameter = L.K.parameter

    tags : parameter → Set i
    tags = K

    names : parameter → Set (lsuc i)
    names = N

    placement : (J : Set) → (J → Σ A E) → Set (lsuc (lsuc i))
    placement = AtSupply.Placed L.supply

    enough : (J : Set) → Finite J → (x : J → Σ A E) →
             AdequateAt i (placement J x)
    enough = snd L.result

  open Tower i C ext (everything i) operation
  module Boundaries = Low.Boundaries i C ext (everything i) operation

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → Set i)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl

  compatible : SST ≡ (Σ ((n : ℕ) → F n) λ X → (n : ℕ) → fst (X (suc n)) ≡ X n)
  compatible = refl
