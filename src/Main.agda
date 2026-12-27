{-# OPTIONS --without-K #-}

-- Semi-simplicial types from acyclic set covers, at one fixed level.
--
--   FromAxiom           fillers in all small types, from the axiom;
--   FromTruncatedAxiom  fillers in m-truncated types for a variable m,
--                       from the axiom for m-truncated types only.
--
-- Both are instances of the same safe tower, including its conversion rules.
-- The axiom is stated in the module Axiom. It is data, not a proposition.
module Main where

open import Construction public using (Level; lsuc; ℕ; zero; suc; Σ; _,_; fst; snd;
                                       _≡_; refl; Fillers)
open import Construction using (module Tower; small)
open import Construction.Fillers public using (everything; truncated)
open import HoTT.Extensionality public using (ext; _≃_)
open import HoTT.Levels public using (Truncated)
open import HoTT.Levels using (set-level; sum-level)
open import Axiom public using (AcyclicSetCover; AcyclicSetCovers; TruncatedSetCovers)
open import Supply.FromAxiom using (named)
import Examples.LowDimensions as Low

-- Specialize the displayed-sum interface to all small sets of names.
Operation : {i : Level} → Fillers i → Set (lsuc (lsuc i))
Operation {i} = Construction.Operation (small i ext)

module Sequence (i : Level) (C : Fillers i) (operation : Operation C) where
  open Tower i (small i ext) ext C operation public
  module Boundaries = Low.Boundaries i (small i ext) ext C operation

module FromAxiom (i : Level) (one : AcyclicSetCovers i) where
  operation : Operation (everything i)
  operation A _ E = named (one (Σ A E))

  open Sequence i (everything i) operation public

module FromTruncatedAxiom (i : Level) (m : ℕ) (one : TruncatedSetCovers i m) where
  -- A sum of m-types over a set is again an m-type.
  operation : Operation (truncated i m)
  operation A s E = named (one (Σ A λ a → fst (E a))
    (sum-level m _ (set-level m s) (λ a → snd (E a))))

  open Sequence i (truncated i m) operation public
