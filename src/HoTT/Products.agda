{-# OPTIONS --without-K #-}

-- Induction on the length of a finite product.
module HoTT.Products where

open import HoTT.Extensionality public
open import HoTT.Reindex using (module Base)
open import Faces.Finite public using (Fin; first; next; Finite)
open import Agda.Builtin.Nat using (zero; suc)

module Product {l k : Level} (P : Set l → Set k)
               (respects : {A B : Set l} → Iso A B → P A → P B)
               (point : {A : Set l} → isContr A → P A)
               (pair : {A B : Set l} → P A → P B → P (Σ A λ _ → B)) where
  private
    fins : ∀ n (A : Fin n → Set l) → (∀ j → P (A j)) → P (∀ j → A j)
    fins zero A a = point ((λ ()) , λ f → fe λ ())
    fins (suc n) A a = respects
      (iso (λ { (x , f) → λ { first → x ; (next j) → f j } }) (λ f → f first , λ j → f (next j))
           (λ _ → refl) (λ f → fe λ { first → refl ; (next j) → refl }))
      (pair (a first) (fins n (λ j → A (next j)) (λ j → a (next j))))

  product : {J : Set} → Finite J → (A : J → Set l) → (∀ j → P (A j)) → P (∀ j → A j)
  product (n , e) A a = respects (reverse (Base.sections e A ext ext))
    (fins n (λ j → A (to e j)) (λ j → a (to e j)))
