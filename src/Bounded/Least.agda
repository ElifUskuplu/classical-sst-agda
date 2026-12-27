{-# OPTIONS --without-K #-}

-- Intersect all V-valued admissible predicates. The intersection takes
-- values one level higher; it is contained in each class in the intersection.
--
-- A class of sets is closed if it contains the small sets and the set π₀ of
-- small sets, and is closed under sums and under images whose identity
-- types are small. These last two ingredients (π₀ and images) specify the
-- class used in the axiom. Neither is a field used by the tower recursion.
module Bounded.Least where

open import Bounded
open import HoTT.Components
open import HoTT.Reindex using (module Base)
open import HoTT.Fibres using (module Detect)

module _ (i : Level) where
  private V = Set (lsuc i)

  -- The set of isomorphism classes of small sets.
  Sizes : V
  Sizes = π₀ (Σ (Set i) IsSet)

  record Admissible (P : V → V) : Set (lsuc (lsuc i)) where
    field
      props : {A : V} → IsProp (P A)
      sets : {A : V} → P A → IsSet A
      small-sets : {S : Set i} → IsSet S → P (Up S)
      sizes : P Sizes
      sums : {A : V} {B : A → V} → P A → ((x : A) → P (B x)) → P (Σ A B)
      images : {A B : V} (f : A → B) → Surjective f → IsSet B →
               ((x y : B) → Small (x ≡ y)) → P A → P B

  Bounded : V → Set (lsuc (lsuc i))
  Bounded A = (P : V → V) → Admissible P → P A

  -- Sets with small identity types form an admissible class.
  Local : V → V
  Local A = Σ (IsSet A) λ _ → (x y : A) → Small (x ≡ y)

  private
    local-up : {S : Set i} → IsSet S → Local (Up S)
    local-up s = Closure.Retract.set Up.down up (λ _ → refl) s ,
      λ { (up x) (up y) → (x ≡ y) , equiv (iso (ap up) (ap Up.down)
        (λ { refl → refl }) (λ { refl → refl })) }

    -- Two small sets have the same size if they are merely equivalent.
    local-sizes : Local Sizes
    local-sizes = components-set , elim _ (λ X → setΠ′ λ Y → Closure.prop-set small-prop) λ X →
      elim _ (λ Y → Closure.prop-set small-prop) λ Y →
        ∥ fst X ≃ fst Y ∥ , equiv (iso
          (descend components-set (λ e → ap η (subtype (λ _ → set-prop) (fst (fst (univalence e))))))
          (λ p → map (λ q → id-to-equiv (ap fst q)) (Components.effective _ X Y p))
          (λ _ → squash _ _) (λ _ → components-set _ _))
      where
      setΠ′ : ∀ {j k} {A : Set j} {B : A → Set k} → (∀ x → IsSet (B x)) → IsSet ((x : A) → B x)
      setΠ′ s = Closure.setΠ ext _ s

    local-sum : {A : V} {B : A → V} → Local A → ((x : A) → Local (B x)) → Local (Σ A B)
    local-sum {A} {B} (s , a) b = Closure.setΣ B s (λ x → fst (b x)) , λ u v →
      let S , e = a (fst u) (fst v)
          T = λ (p : S) → snd (b (fst v)) (tr B (fst e p) (snd u)) (snd v)
      in Σ S (λ p → fst (T p)) , equiv
        (alongΣ (λ p → asIso (snd (T p))) then Base.reindex (asIso e) (λ p → tr B p (snd u) ≡ snd v) then
         iso (λ z → pack (fst z) (snd z)) (λ p → ap fst p , unpack p)
           (λ z → Σ-path (s _ _) (fst (b (fst v)) _ _)) section)
      where open Detect B

  local : Admissible Local
  local = record
    { props = λ { (s , a) (t , b) → pair (set-prop s t) (fe λ x → fe λ y → small-prop (a x y) (b x y)) }
    ; sets = fst ; small-sets = local-up ; sizes = local-sizes ; sums = local-sum
    ; images = λ f _ s a _ → s , a }
    where
    pair : ∀ {j k} {A : Set j} {B : Set k} {x y : A} {u v : B} →
           x ≡ y → u ≡ v → _≡_ {A = Σ A λ _ → B} (x , u) (y , v)
    pair refl refl = refl

  open Admissible

  -- The intersection of all admissible classes is itself closed.
  least : Closed i
  least = record
    { Bounded = Bounded
    ; is-prop = λ a b → fe λ P → fe λ c → props c _ _
    ; is-set = λ a → fst (a Local local)
    ; small-sets = λ s P c → small-sets c s
    ; sum = λ a b P c → sums c (a P c) (λ x → b x P c)
    ; small-paths = λ a → snd (a Local local) }

  bounded-sizes : Bounded Sizes
  bounded-sizes P c = sizes c

  bounded-image : {A B : V} (f : A → B) → Surjective f → IsSet B →
                  ((x y : B) → Small (x ≡ y)) → Bounded A → Bounded B
  bounded-image f h s b a P c = images c f h s b (a P c)
