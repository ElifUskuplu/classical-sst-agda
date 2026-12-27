{-# OPTIONS --without-K #-}

module Examples.Absorbing where

open import Absorbing

module Run (i : Level) (a : AAC i) = FromAAC i a

open import Examples.LowDimensions using (_×_; edge)
open import Faces.Finite using (first; next)

proposition : (i : Level) → IsProp (AAC i)
proposition = aac-prop

covers : (i : Level) → AAC i → BoundedCovers (least i)
covers = bounded-covers

module Laws (i : Level) (a : AAC i) where
  open Run i a

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → Set i)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl

  compatible : SST ≡ (Σ ((n : ℕ) → F n) λ X → (n : ℕ) → fst (X (suc n)) ≡ X n)
  compatible = refl

  edges : (X : Set i) → M zero X ≃ (X × X)
  edges X = Boundaries.endpoints-of-edge X

  module Triangle (X : Set i) (D : X → X → Set i) where
    open Boundaries.Triangle X D using (E)

    triangles : M 1 (X , E) ≃
      Σ (X × X × X) λ { (x , y , z) → D x y × D x z × D y z }
    triangles = Boundaries.Triangle.boundary X D

    order : (w : M 1 (X , E)) →
      snd (fst triangles w) ≡ (snd w (edge first) , snd w (edge (next first)) ,
                               snd w (edge (next (next first))))
    order w = refl
