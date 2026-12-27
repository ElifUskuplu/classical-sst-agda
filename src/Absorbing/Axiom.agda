{-# OPTIONS --without-K #-}

-- The axiom of acyclic absorbing covers, for a class C of bounded sets.
--
-- A set over Y is given by its fibres D : Y → Set (lsuc i). It is a cover if
-- its total set is bounded and partial sections over small sets extend. It
-- absorbs if a cover of the total set of D is, as a set over Y, merely
-- equivalent to D. All these are propositions, and so is the axiom.
module Absorbing.Axiom where

open import Bounded public
open import HoTT.Acyclic using (Acyclic)

module Covers {i : Level} (C : Closed i) where
  open Closed C public

  V : Set (lsuc (lsuc i))
  V = Set (lsuc i)

  -- Each partial section of D over a small set B, defined on a part A of B,
  -- merely extends to B.
  Flabby : {Y : V} → (Y → V) → V
  Flabby {Y} D = (B : Set i) → IsSet B → (A : B → Set i) → ((x : B) → IsProp (A x)) →
    (b : B → Y) (f : (x : B) → A x → D (b x)) →
    ∥ Σ ((x : B) → D (b x)) (λ g → (x : B) (a : A x) → g x ≡ f x a) ∥

  Cover : {Y : V} → (Y → V) → Set (lsuc (lsuc i))
  Cover {Y} D = Σ (Bounded (Σ Y D)) λ _ → Flabby D

  -- A set over the total set of D, as a set over Y.
  compose : {Y : V} (D : Y → V) → (Σ Y D → V) → Y → V
  compose D E y = Σ (D y) λ d → E (y , d)

  Absorbs : {Y : V} → (Y → V) → Set (lsuc (lsuc i))
  Absorbs {Y} D = (E : Σ Y D → V) → Cover E → ∥ ((y : Y) → compose D E y ≃ D y) ∥

  -- The type of absorbing covers.
  T : V → Set (lsuc (lsuc i))
  T Y = Σ (Y → V) λ D → Σ (Cover D) λ _ → Absorbs D

  -- The axiom: absorbing covers with a point over y form an acyclic type.
  AcyclicCovers : Set (lsuc (lsuc i))
  AcyclicCovers = (Y : V) → BoundedType Y → (y : Y) → Acyclic (Σ (T Y) λ D → fst D y)

  flabby-prop : {Y : V} (D : Y → V) → IsProp (Flabby D)
  flabby-prop D u v = fe λ B → fe λ s → fe λ A → fe λ h → fe λ b → fe λ f → squash _ _

  absorbing-prop : {Y : V} (D : Y → V) → IsProp (Σ (Cover D) λ _ → Absorbs D)
  absorbing-prop D u v = subtype (λ _ a b → fe λ E → fe λ c → squash _ _)
    (subtype (λ _ → flabby-prop D) (is-prop _ _))

  axiom-prop : IsProp AcyclicCovers
  axiom-prop u v = fe λ Y → fe λ t → fe λ y → contr-prop (u Y t y) (v Y t y)
