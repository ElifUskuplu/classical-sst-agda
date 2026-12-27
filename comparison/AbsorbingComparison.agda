{-# OPTIONS --without-K --two-level #-}

-- Specialize the comparison to the least bounded class of names.
module AbsorbingComparison where

open import Absorbing using (Level; AAC; least)
open import Bounded using (Closed)
open import HoTT.Extensionality using (ext)
open import Comparison using (module Equivalences)

module FromAAC (i : Level) (a : AAC i) where
  module Inner = Absorbing.FromAAC i a
  open Equivalences i (Closed.names (least i)) ext Inner.operation public
