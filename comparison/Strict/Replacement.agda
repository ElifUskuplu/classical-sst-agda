{-# OPTIONS --safe --without-K #-}

-- Compare entire inner states after replacing their three path fields.
module Strict.Replacement where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Move using (module Rows; module At)
open import HoTT.Sets using (IsSet; module Closure)
open import HoTT.Sections using (at-ext; module Sections)
open import Construction.Update using (over-slots)
open import Construction.Iteration using (module Iterate)
open import Construction.Supply using (NameClass; Operation)
open import Construction.Fillers using (everything)

private
  variable
    i : Level

-- Only the base path and the list endpoints compute by conversion.
-- A pointwise comparison of the slot proofs suffices.
over-slots-refl : {X Y : Set i} {I : Set} (ext : FunExt lzero i)
                  (E : Y → Set i) (G : I → X → Y)
                  {x : X} (u : (t : I) → E (G t x)) (h : (t : I) → u t ≡ u t) →
                  ((t : I) → h t ≡ refl) →
                  over-slots ext E G {x} refl u u h ≡ refl
over-slots-refl ext E G {x} u h r =
  ap (ap (λ z → x , z)) (Sections.reflect ext (funext ext h) refl (λ t → at-ext ext h t ∙ r t))

-- Use explicit dimension arguments while applying funext. Changing these
-- three fields leaves the placement type and the name types unchanged.
module Equations (i j : Level) (σ : Nat → Nat) (bank : Rows.Bank i σ)
                 (system : At.Raw.System i j σ bank) where
  open At i j σ using (module Raw)
  open Rows.Bank bank
  open Raw.System system

  Comparison : Set (lsuc (i ⊔ j))
  Comparison = (θ : Θ) (d m : Nat) (j : Tag (σ d) (σ m)) (a : A θ m) → α θ (f θ j a) ≡ F j (α θ a)

  Composition : Set (lsuc (i ⊔ j))
  Composition = (θ : Θ) (k d m : Nat) (j : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d))
                (a : A θ m) → f θ (j ∘ l) a ≡ f θ l (f θ j a)

  Tetrahedron : Composition → Set (lsuc (i ⊔ j))
  Tetrahedron k = (θ : Θ) (n r d m : Nat) (j : Tag (σ d) (σ m))
                  (l : Tag (σ r) (σ d)) (t : Tag (σ n) (σ r)) (a : A θ m) →
                  k θ n r m (j ∘ l) t a ∙ ap (f θ t) (k θ r d m j l a) ≡
                  k θ n d m j (l ∘ t) a ∙ k θ n r d l t (f θ j a)

  replace-system : Comparison → (k : Composition) → Tetrahedron k → Raw.System bank
  replace-system r k t = record system
    { ρ = λ θ {d} {m} → r θ d m
    ; c = λ θ {n} {d} {m} → k θ n d m
    ; tet = λ θ {n} {b} {d} {m} → t θ n b d m
    }

  -- A presentation can retain additional fields independent of ρ, c, tet.
  module Compare (ext : ∀ {a b} → FunExt a b)
                 (names : (θ : Θ) (m : Nat) → IsSet (A θ m))
                 {ℓ : Level} (Target : Set ℓ)
                 (replace : Comparison → (k : Composition) → Tetrahedron k → Target) where

    unique-tet : (k : Composition) (u v : Tetrahedron k) → u ≡ v
    unique-tet k u v =
      funext ext λ θ → funext ext λ n → funext ext λ r → funext ext λ d → funext ext λ m →
      funext ext λ j → funext ext λ l → funext ext λ t → funext ext λ a →
      Closure.prop-set (names θ n) (u θ n r d m j l t a) (v θ n r d m j l t a)

    change : (r r′ : Comparison) (k k′ : Composition)
             (u : Tetrahedron k) (v : Tetrahedron k′) →
             r ≡ r′ → k ≡ k′ → replace r k u ≡ replace r′ k′ v
    change r .r k .k u v refl refl = ap (replace r k) (unique-tet k u v)

    compare : (r : Comparison) (k : Composition) (v : Tetrahedron k) →
              ((θ : Θ) (d m : Nat) (j : Tag (σ d) (σ m)) (a : A θ m) →
                ρ θ j a ≡ r θ d m j a) →
              ((θ : Θ) (n d m : Nat) (j : Tag (σ d) (σ m)) (l : Tag (σ n) (σ d)) (a : A θ m) →
                c θ j l a ≡ k θ n d m j l a) →
              replace (λ θ d m → ρ θ {d} {m}) (λ θ n d m → c θ {n} {d} {m})
                      (λ θ n b d m → tet θ {n} {b} {d} {m}) ≡ replace r k v
    compare r k v p q =
      change (λ θ d m → ρ θ {d} {m}) r (λ θ n d m → c θ {n} {d} {m}) k
             (λ θ n b d m → tet θ {n} {b} {d} {m}) v
             (funext ext λ θ → funext ext λ d → funext ext λ m → funext ext λ j →
              funext ext (p θ d m j))
             (funext ext λ θ → funext ext λ n → funext ext λ d → funext ext λ m →
              funext ext λ j → funext ext λ l → funext ext (q θ n d m j l))

module Replace (i : Level) {j ℓ : Level} (𝒩 : NameClass i j ℓ) (ext : ∀ {a b} → FunExt a b)
               (σ : Nat → Nat) (s : Iterate.State i 𝒩 σ) where
  open Iterate i 𝒩
  open State s
  open At.Raw.System system
  open Equations i j σ bank system public

  replace : Comparison → (k : Composition) → Tetrahedron k → State σ
  replace r k t .Iterate.State.bank = bank
  replace r k t .Iterate.State.system = replace-system r k t
  replace r k t .Iterate.State.names = names
  replace r k t .Iterate.State.adequate = adequate

  -- Use sethood only for the path fields, leaving membership evidence intact.
  private
    sets : (θ : Θ) (m : Nat) → IsSet (A θ m)
    sets θ m = NameClass.is-set 𝒩 (names θ m)

  module C = Compare ext sets (State σ) replace

  -- Supply any named composition. Only the comparison in the raw bank
  -- needs a pointwise proof.
  agrees : Comparison → Set (lsuc (i ⊔ j))
  agrees r = (θ : Θ) (d m : Nat) (j : Tag (σ d) (σ m)) (a : A θ m) → ρ θ j a ≡ r θ d m j a

  compare : (r : Comparison) (k : Composition) (t : Tetrahedron k) →
            agrees r → s ≡ replace r k t
  compare r k t p = C.compare r k t p (λ θ n d m j l a → sets θ n (c θ j l a) (k θ n d m j l a))

module Using (i : Level) {j ℓ : Level} (𝒩 : NameClass i j ℓ) (ext : ∀ {a b} → FunExt a b)
             (supplies : Operation 𝒩 (everything i)) where
  open Iterate i 𝒩
  open Given ext (everything i) supplies

  module AtStep (σ : Nat → Nat) (s : State σ) (E : Rows.Bank.L (State.bank s) zero → Set i) where
    open State s
    open At.Raw.Fixed i j σ bank system
    open Construct ext ext adequate
    open Update σ s E

    change-move : (v : Move) → advance ≡ With.assembled v
    change-move v = ap With.assembled {x = fst move-contr} {y = v} (snd move-contr v)

    module To (v : Move) where
      open Replace i 𝒩 ext (λ m → σ (suc m)) (With.assembled v) public

      module Result (r : Comparison) (k : Composition) (t : Tetrahedron k) (p : agrees r) where
        compare-advance : advance ≡ replace r k t
        compare-advance = change-move v ∙ compare r k t p
