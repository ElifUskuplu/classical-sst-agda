{-# OPTIONS --without-K --two-level #-}

-- Retain all the state data when returning from a strict move to the centre.
module Strict.Placed where

open import Agda.Primitive using (Level; lsuc; _⊔_; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; fst; snd; _≡_; refl; FunExt; _∙_; inv)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Adequacy using (AdequateAt)
open import Construction.Move using (module Rows; module At)
open import HoTT.Equivalence using (Fibre)
open import Construction.Supply using (NameClass; Supply; Operation)
open import Construction.Fillers using (everything)
open import Construction.Iteration using (module Iterate)
open import Strict.Replacement using (module Using)
open import Strict.Update using (Strict)
open import Strict.Lift using (module Lift)
open import Strict.Names using (module Kept; turn; along)
open import 2LTT_C.Primitive using (c)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_)

record Presentation (i : Level) {j ℓ : Level} (𝒩 : NameClass i j ℓ) (σ : Nat → Nat) :
                    SSet (lsuc (lsuc (i ⊔ j)) ⊔ ℓ) where
  -- The label bank stays small even when its strict name banks are larger.
  field
    b : Rows.Bank i σ
    raw : Strict σ b
    Θ : Set (lsuc (i ⊔ j))
    banks : Θ → Rows.Bank (i ⊔ j) σ
    named : (θ : Θ) → Strict σ (banks θ)
    α : (θ : Θ) {m : Nat} → Rows.Bank.L (banks θ) m → Rows.Bank.L b m
    comm : (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m)) (a : Rows.Bank.L (banks θ) m) →
           c (α θ (Rows.Bank.F (banks θ) {d} {m} s a)) =ᵉ c (Rows.Bank.F b {d} {m} s (α θ a))

  module Aux = Lift i j σ b raw Θ banks named α comm
  -- Whole.n is independent of the family supplied to Lift.
  module Base = Aux.Whole (λ _ → Rows.Bank.L b zero)
  field
    names : (θ : Θ) (m : Nat) → NameClass.Member 𝒩 (Rows.Bank.L (banks θ) m)
    adequate : (m : Nat) (x : Rows.Bank.L b m) → AdequateAt i (At.Raw.Fixed.Pl i j σ b Base.n m x)

  placed : Iterate.State i 𝒩 σ
  placed = Iterate.state b Base.n names adequate

module Renew (i : Level) {j ℓ : Level} (𝒩 : NameClass i j ℓ) (ext : ∀ {a b} → FunExt a b)
             (supplies : Operation 𝒩 (everything i)) (σ : Nat → Nat) (p : Presentation i 𝒩 σ)
             (E : Rows.Bank.L (Presentation.b p) zero → Set i) where
  open Presentation p
  module Run = Iterate.Given i 𝒩 ext (everything i) supplies
  module C = Using i 𝒩 ext supplies
  module U = Run.Update σ placed E
  open Aux.Whole E using (move; module Actual)
  module R = U.R.Given names (λ θ → fst (U.fresh θ)) move
  module T = C.AtStep.To σ placed E move

  -- Use the actual projection fibres and dependent labels from Construction.Step.
  module AtPair (θ : Θ) (w : Supply.Θ (fst (U.fresh θ))) where
    open R.Q.AtChoice θ w using (g; ε)
    module F = Aux.For E θ (Fibre g) ε
    module A = Actual θ (Fibre g) ε

  module S = Iterate.State (U.With.assembled move)
  module Z = At.Raw.System S.system

  kept : (z : Z.Θ) → Rows.Bank (i ⊔ j) (λ m → σ (suc m))
  kept z = record { L = Z.A z ; F = Z.f z }

  -- The proofs that the tags of the slots differ also restrict strictly.
  module Keep (z : Z.Θ) where
    open AtPair (fst z) (snd z) using (module F)
    open R.Q.AtChoice (fst z) (snd z) using (g)
    module K (k : Nat) = Kept ext ext ext (R.tag z {k})

    law : Strict (λ m → σ (suc m)) (kept z)
    law m d k s t (a , u) =
      let e = F.named⁺ m d k s t a
          b = Rows.Bank.F (banks (fst z)) {suc d} {suc m} s (fst a)
      in K.pair k e _ _ λ n l x y q → along (u n (s ∘ t ∘ l) x y)
        (turn g (Supply.τ (fst (U.fresh (fst z))) (snd z))
          (named (fst z) (suc m) (suc k) zero (s ∘ t) (l ∘ x) (fst a))
          (named (fst z) (suc m) (suc d) zero s (t ∘ l ∘ x) (fst a))
          (named (fst z) (suc d) (suc k) zero t (l ∘ x) b) (snd a (s ∘ t ∘ l ∘ x))
          (named (fst z) (suc m) (suc k) zero (s ∘ t) (l ∘ y) (fst a))
          (named (fst z) (suc m) (suc d) zero s (t ∘ l ∘ y) (fst a))
          (named (fst z) (suc d) (suc k) zero t (l ∘ y) b) (snd a (s ∘ t ∘ l ∘ y))
          (K.at k e (l ∘ x)) (K.at k e (l ∘ y)) q)

  next : Presentation i 𝒩 (λ m → σ (suc m))
  next .Presentation.b = S.bank
  next .Presentation.raw = Aux.raw⁺ E
  next .Presentation.Θ = Z.Θ
  next .Presentation.banks z = kept z
  next .Presentation.named z = Keep.law z
  next .Presentation.α = Z.α
  next .Presentation.comm z s a = AtPair.F.comm⁺ (fst z) (snd z) ext s (fst a)
  next .Presentation.names = S.names
  next .Presentation.adequate = S.adequate

  module N = At.Raw.System (Presentation.Base.n next)

  r : T.Comparison
  r = λ z d m → N.ρ z {d} {m}

  k : T.Composition
  k = λ z n d m → N.c z {n} {d} {m}

  t : T.Tetrahedron k
  t = λ z n j d m → N.tet z {n} {j} {d} {m}

  ρ-path : T.agrees r
  ρ-path = λ z d m s a → AtPair.A.ρ⁺-agrees (fst z) (snd z) ext {d} {m} s (fst a)

  retained : T.replace r k t ≡ Presentation.placed next
  retained = refl

  opaque
    compare : Presentation.placed next ≡ U.advance
    compare = inv retained ∙ inv (T.Result.compare-advance r k t ρ-path)
