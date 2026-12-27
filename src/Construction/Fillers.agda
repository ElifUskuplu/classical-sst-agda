{-# OPTIONS --safe --without-K #-}

-- The two classes of fillers: all small types, and the m-truncated ones.
module Construction.Fillers where

open import HoTT.Paths
open import HoTT.Levels using (Truncated)
open import Construction.Supply public using (Fillers; Operation)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

everything : (i : Level) → Fillers i
everything i = record { U = Set i ; El = λ X → X }

truncated : (i : Level) → ℕ → Fillers i
truncated i m = record { U = Σ (Set i) (Truncated m) ; El = fst }
