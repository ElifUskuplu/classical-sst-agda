{-# OPTIONS --without-K --two-level #-}

-- Specialize the comparison to the small sets of names used by Main.
module AxiomComparison where

open import Main using (Level; AcyclicSetCovers; module FromAxiom; ext)
open import Construction.Supply using (small)
open import Comparison using (module Equivalences)

module Compared (i : Level) (one : AcyclicSetCovers i) where
  module Inner = FromAxiom i one
  open Equivalences i (small i ext) ext Inner.operation public
