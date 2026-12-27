{-# OPTIONS --without-K #-}

-- Bounded sets: a class of sets one level above the small types, which
-- contains the small sets, is closed under sums, and consists of sets with
-- small identity types. No other property is used.
module Bounded where

open import HoTT.Small public
open import HoTT.Products using (Finite; module Product)
open import Construction.Supply using (NameClass)

record Closed (i : Level) : Set (lsuc (lsuc (lsuc i))) where
  field
    Bounded : Set (lsuc i) → Set (lsuc (lsuc i))
    is-prop : {A : Set (lsuc i)} → IsProp (Bounded A)
    is-set : {A : Set (lsuc i)} → Bounded A → IsSet A
    small-sets : {S : Set i} → IsSet S → Bounded (Up S)
    sum : {A : Set (lsuc i)} {B : A → Set (lsuc i)} →
          Bounded A → ((x : A) → Bounded (B x)) → Bounded (Σ A B)
    small-paths : {A : Set (lsuc i)} → Bounded A → (x y : A) → Small (x ≡ y)

  private V = Set (lsuc i)

  respects : {A B : V} → Iso A B → Bounded A → Bounded B
  respects {A} e = equiv-ind (λ B _ → Bounded A → Bounded B) (λ a → a) (equiv e)

  one : Bounded (One (lsuc i))
  one = respects (iso (λ _ → ⋆) (λ _ → up ⋆) (λ _ → refl) (λ _ → refl)) (small-sets (one-set {i}))

  sum-small : {A : V} (P : A → Set i) → Bounded A → ((x : A) → IsSet (P x)) → Bounded (Σ A P)
  sum-small P a s = respects (alongΣ λ x → lower (P x)) (sum a (λ x → small-sets (s x)))

  part : {A : V} (P : A → Set i) → Bounded A → ((x : A) → IsProp (P x)) → Bounded (Σ A P)
  part P a h = sum-small P a (λ x → Closure.prop-set (h x))

  path : {A : V} → Bounded A → (x y : A) → Bounded (x ≡ y)
  path a x y = respects (lower _ then asIso (snd s))
    (small-sets (Closure.prop-set (small-is-prop (λ p q → is-set a p q) s)))
    where s = small-paths a x y

  fibre : {A B : V} (f : A → B) → Bounded A → Bounded B → (y : B) → Bounded (Fibre f y)
  fibre f a b y = sum a (λ x → path b (f x) y)

  contractible : {A : V} → isContr A → Bounded A
  contractible (x , h) = respects (iso (λ _ → x) (λ _ → ⋆) (λ _ → refl) h) one

  list : {J : Set} {B : J → V} → Finite J → ((t : J) → Bounded (B t)) → Bounded ((t : J) → B t)
  list {B = B} e = Product.product Bounded respects contractible (λ a b → sum a (λ _ → b)) e B

  -- A binary sum is a sum over a small set with two elements.
  private
    data Two : Set i where
      l r : Two

    two-set : IsSet Two
    two-set = discrete-set λ { l l → inl refl ; l r → inr (λ ()) ; r l → inr (λ ()) ; r r → inl refl }

  plus : {A B : V} → Bounded A → Bounded B → Bounded (A ⊎ B)
  plus {A} {B} a b = respects
    (iso (λ { (up l , x) → inl x ; (up r , y) → inr y })
         (λ { (inl x) → up l , x ; (inr y) → up r , y })
         (λ { (up l , x) → refl ; (up r , y) → refl })
         (λ { (inl x) → refl ; (inr y) → refl }))
    (sum {B = λ { (up l) → A ; (up r) → B }} (small-sets two-set) (λ { (up l) → a ; (up r) → b }))

  names : NameClass i (lsuc i) (lsuc (lsuc i))
  names = record
    { Member = Bounded ; is-set = is-set ; one = one ; sum = sum
    ; part = part ; path = path ; list = list }

  -- Bounded types: merely sums of small types over a bounded set.
  record Presentation (Y : V) : Set (lsuc (lsuc i)) where
    constructor presentation
    field
      {base} : V
      bounded : Bounded base
      over : base → Set i
      same : Iso Y (Σ base over)

  BoundedType : V → Set (lsuc (lsuc i))
  BoundedType Y = ∥ Presentation Y ∥
