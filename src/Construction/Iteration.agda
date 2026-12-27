{-# OPTIONS --safe --without-K #-}

-- Iterate large states while forming classifiers only from small matching rows.
module Construction.Iteration where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Construction.Move using (module Rows; module At)
open import Construction.Supply using (NameClass; Fillers; Operation; Supply; module AtSupply;
                                       forget; forget-enough)
open import HoTT.Sets using (One)
open import Construction.Adequacy using (AdequateAt)
open import Construction.Vertex using (module Vertex; module Initial)
open import Construction.Renewal using (module Renew)

module Iterate (i : Level) {j k : Level} (C : NameClass i j k) where
  open NameClass C using (Member; one)
  private
    n = i ⊔ j
    state-level = lsuc (lsuc n) ⊔ k

  record State (σ : Nat → Nat) : Set state-level where
    constructor state
    open At i j σ
    field
      bank : Bank
      system : Raw.System bank
    open Raw.System system using (Θ; A)
    field
      names : (θ : Θ) (m : Nat) → Member (A θ m)
      adequate : (m : Nat) (x : Bank.L bank m) → AdequateAt i (Raw.Fixed.Pl bank system m x)

  record Stage : Set state-level where
    constructor stage
    field
      σ : Nat → Nat
      classifier : Set (lsuc i)
      at : classifier → State σ

    matching : classifier → Set i
    matching x = Rows.Bank.L (State.bank (at x)) zero

  module Given (ext : ∀ {a b} → FunExt a b)
               (fillers : Fillers i) (supplies : Operation C fillers) where
    open Fillers fillers

    module Start (X : U) where
      supply = supplies (One n) one (λ _ → X)
      module I = Initial (forget (El X) (fst supply)) ext

      start : State suc
      start = state (Vertex.bank i (El X)) I.system I.names
        (I.adequate (forget-enough (El X) (fst supply) ext (snd supply)))

    module Update (σ : Nat → Nat) (s : State σ)
                  (D : Rows.Bank.L (State.bank s) zero → U) where
      open State s
      open At.Raw.System system using (Θ; A; α)
      open At.Raw.Fixed i j σ bank system
      open Construct ext ext adequate
      module R = Renew i C σ bank system ext (λ x → El (D x))

      -- Reuse the names at the current support as the base of the next request.
      fresh : (θ : Θ) → Σ (Supply C (R.S.Y θ)) AtSupply.Enough
      fresh θ = supplies (A θ zero) (names θ zero) (λ a → D (α θ a))

      module With (v : Move) where
        open R.Given names (λ θ → fst (fresh θ)) v
        open Preserve adequate (λ θ → snd (fresh θ))

        assembled : State (λ m → σ (suc m))
        assembled = state b⁺ next names⁺ adequate⁺

      advance : State (λ m → σ (suc m))
      advance = With.assembled (fst move-contr)

    -- Only the classifier and its small matching family enter the next classifier.
    extend : Stage → Stage
    extend q = stage (λ m → σ (suc m)) (Σ classifier λ x → matching x → U)
                     (λ p → Update.advance σ (at (fst p)) (snd p))
      where open Stage q

    run : Nat → Stage
    run zero = stage suc U Start.start
    run (suc n) = extend (run n)

    F : Nat → Set (lsuc i)
    F n = Stage.classifier (run n)

    M : (n : Nat) → F n → Set i
    M n = Stage.matching (run n)

    extension : (n : Nat) → F (suc n) ≡ (Σ (F n) λ x → M n x → U)
    extension n = refl

    drop : (n : Nat) → F (suc n) → F n
    drop n = fst
