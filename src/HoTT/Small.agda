{-# OPTIONS --without-K #-}

-- A type one level up is small if it is equivalent to a small type. This is
-- a proposition by univalence, so the small copy need not be chosen.
module HoTT.Small where

open import HoTT.Logic public
open import HoTT.Univalence public

record Up {i : Level} (A : Set i) : Set (lsuc i) where
  constructor up
  field down : A

module _ {i : Level} where
  lower : (A : Set i) → Iso (Up A) A
  lower A = iso Up.down up (λ _ → refl) (λ _ → refl)

equiv-prop : ∀ {i j} {A : Set i} {B : Set j} (f : A → B) → IsProp (isEquiv f)
equiv-prop f u v = fe λ y → contr-prop (u y) (v y)

Small : {i : Level} → Set (lsuc i) → Set (lsuc i)
Small {i} X = Σ (Set i) λ S → S ≃ X

module _ {i : Level} {X : Set (lsuc i)} where
  small : (S : Set i) → Iso S X → Small X
  small S e = S , equiv e

  small-prop : IsProp (Small X)
  small-prop (S , e) (R , d) = equiv-ind
    (λ R c → (d : R ≃ X) → (∀ s → fst e s ≡ fst d (fst c s)) → _≡_ {A = Small X} (S , e) (R , d))
    (λ d h → ap (λ z → S , z) (subtype equiv-prop (fe h)))
    (equiv (asIso e then reverse (asIso d))) d
    (λ s → inv (right (asIso d) (fst e s)))

  small-iso : {Y : Set (lsuc i)} → Iso X Y → Small X → Small Y
  small-iso e (S , d) = S , equiv (asIso d then e)

-- The small copy of a proposition.
module _ {i : Level} {X : Set (lsuc i)} (h : IsProp X) (s : Small X) where
  small-is-prop : IsProp (fst s)
  small-is-prop x y = reflect (asIso (snd s)) (h _ _)
