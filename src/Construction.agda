{-# OPTIONS --safe --without-K #-}

-- The public tower, for any types of fillers and an operation naming them.
-- The indices of a row are the dimensions still visible after n extensions,
-- starting at n + 1.
module Construction where

open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)
open import HoTT.Paths public
open import Faces.Columns public using (Tag; _∘_)
open import Construction.Supply public using (NameClass; small; Supply; Fillers; Operation; module AtSupply)
open import Construction.Move using (module Rows)
open import Construction.Iteration using (module Iterate)

module Tower (i : Level) {j k : Level} (names : NameClass i j k)
             (ext : ∀ {a b} → FunExt a b) (C : Fillers i) (op : Operation names C) where
  open Fillers C
  open Iterate i names
  open Given ext C op public using (F; M; drop; extension)
  open Given ext C op using (run)

  SST : Set (lsuc i)
  SST = Σ ((n : ℕ) → F n) λ X → (n : ℕ) → drop n (X (suc n)) ≡ X n

  base : F zero ≡ U
  base = refl

  drop-law : (n : ℕ) → drop n ≡ fst
  drop-law n = refl

  grade : ℕ → ℕ → ℕ
  grade n = Stage.σ (run n)

  row : (n : ℕ) → F n → ℕ → Set i
  row n X = Rows.Bank.L (State.bank (Stage.at (run n) X))

  restrict : (n : ℕ) (X : F n) {d m : ℕ} →
             Tag (grade n d) (grade n m) → row n X m → row n X d
  restrict n X = Rows.Bank.F (State.bank (Stage.at (run n) X))

  matching : (n : ℕ) (X : F n) → M n X ≡ row n X zero
  matching n X = refl

  initial : (X : U) (m : ℕ) → row zero X m ≡ (Tag zero (suc m) → El X)
  initial X m = refl

  row-rule : (n : ℕ) (X : F n) (E : M n X → U) (m : ℕ) →
    row (suc n) (X , E) m ≡
    (Σ (row n X (suc m)) λ x →
      (t : Tag (grade n zero) (grade n (suc m))) → El (E (restrict n X t x)))
  row-rule n X E m = refl

  restriction-fst : (n : ℕ) (X : F n) (E : M n X → U) {d m : ℕ}
    (s : Tag (grade n (suc d)) (grade n (suc m))) (u : row (suc n) (X , E) m) →
    fst (restrict (suc n) (X , E) {d} {m} s u) ≡
    restrict n X {suc d} {suc m} s (fst u)
  restriction-fst n X E s u = refl
