{-# OPTIONS --without-K #-}

-- Data for the requests made by the recursion, independently of absorption.
module BoundedCovers where

open import Construction public using (Level; lsuc; ℕ; zero; suc; Σ; _,_; fst; snd; _≡_; refl)
open import Construction using (Operation; module Tower)
open import Construction.Fillers using (everything)
open import Bounded public using (Closed)
open import Bounded using (Up; lower)
open import HoTT.Extensionality public using (_≃_)
open import HoTT.Extensionality using (ext)
open import HoTT.Reindex using (module Base)
open import Supply.FromAxiom public using (SingleCover)
open import Supply.FromAxiom using (TagSums; module Lists)
import Examples.LowDimensions as Low

-- A connected family of bounded sets of names, with acyclic marked fibres,
-- for each sum of small types over a bounded set.
BoundedCovers : {i : Level} → Closed i → Set (lsuc (lsuc (lsuc i)))
BoundedCovers {i} C = (A : Set (lsuc i)) → Closed.Bounded C A →
                      (E : A → Set i) → SingleCover (Closed.names C) (Σ A E)

module FromBoundedCovers (i : Level) (C : Closed i) (one : BoundedCovers C) where
  open Closed C using (names; respects; sum; small-sets)

  -- Lift the small set of tags to use closure under sums, then reindex.
  private
    tag-sums : TagSums names
    tag-sums {T} P s b = respects (Base.reindex (lower T) P)
      (sum (small-sets s) (λ t → b (Up.down t)))

  operation : Operation names (everything i)
  operation A a E = Lists.result (one A a E) tag-sums

  open Tower i names ext (everything i) operation public
  module Boundaries = Low.Boundaries i names ext (everything i) operation
