{-# OPTIONS --without-K #-}

-- Semi-simplicial types from acyclic marked absorbing covers.
module Absorbing where

open import BoundedCovers public using (Level; lsuc; ℕ; zero; suc; Σ; _,_; fst; snd;
  _≡_; refl; _≃_; Closed; BoundedCovers; module FromBoundedCovers)
open import Bounded.Least public using (least)
open import HoTT.Truncation public using (IsProp)
open import HoTT.Truncation using (∣_∣)
open import HoTT.Equivalence using (iso)
open import Absorbing.Axiom using (module Covers)
open import Absorbing.Covers using (module Construct)

AAC : (i : Level) → Set (lsuc (lsuc i))
AAC i = Covers.AcyclicCovers (least i)

aac-prop : (i : Level) → IsProp (AAC i)
aac-prop i = Covers.axiom-prop (least i)

-- Each request of the tower already presents its own bounded type.
bounded-covers : (i : Level) → AAC i → BoundedCovers (least i)
bounded-covers i a A b E = Construct.set-cover (least i) a (Σ A E)
  ∣ presentation b E (iso (λ z → z) (λ z → z) (λ _ → refl) (λ _ → refl)) ∣
  where open Closed (least i) using (presentation)

module FromAAC (i : Level) (a : AAC i) =
  FromBoundedCovers i (least i) (bounded-covers i a)
