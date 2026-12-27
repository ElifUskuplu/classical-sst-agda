{-# OPTIONS --safe --without-K #-}

-- One parameter must accommodate the entire finite list of labels.
module Construction.Supply where

open import HoTT.Paths hiding (lift; cancel)
open import HoTT.Sections using (path-iso)
open import HoTT.Sets using (IsSet; One; ⋆; one-set; module Closure)
open import HoTT.Equivalence using (Iso; iso; alongΣ; alongΠ)
open import Faces.Finite public using (Fin; Finite; _↪_; Injective)
open import Construction.Adequacy using (AdequateAt; alongIso)

-- Labels and tags are small (i). Names may be larger (i ⊔ j), and
-- membership in the class of names has its own level k.
record NameClass (i j k : Level) : Set (lsuc (i ⊔ j ⊔ k)) where
  private n = i ⊔ j
  field
    Member : Set n → Set k
    is-set : {A : Set n} → Member A → IsSet A
    one : Member (One n)
    sum : {A : Set n} {B : A → Set n} →
          Member A → ((x : A) → Member (B x)) → Member (Σ A B)
    part : {A : Set n} (P : A → Set i) →
           Member A → ((x : A) (u v : P x) → u ≡ v) → Member (Σ A P)
    path : {A : Set n} → Member A → (x y : A) → Member (x ≡ y)
    list : {J : Set} {B : J → Set n} → Finite J →
           ((t : J) → Member (B t)) → Member ((t : J) → B t)

small : (i : Level) → FunExt lzero i → NameClass i lzero i
small i ext = record
  { Member = IsSet ; is-set = λ s → s ; one = one-set
  ; sum = Closure.setΣ _
  ; part = λ P s h → Closure.setΣ P s (λ a → Closure.prop-set (h a))
  ; path = λ s x y → Closure.prop-set s
  ; list = λ _ → Closure.setΠ ext _ }

-- Every name has a tag. Different entries of a list must have names with
-- different tags, which is stronger than having different names.
record Supply {i j k l : Level} (C : NameClass i j k) (X : Set l) :
              Set (lsuc (lsuc (i ⊔ j)) ⊔ k ⊔ l) where
  field
    Θ : Set (lsuc (i ⊔ j))
    N : Θ → Set (i ⊔ j)
    member : (θ : Θ) → NameClass.Member C (N θ)
    h : (θ : Θ) → N θ → X
    K : Θ → Set i
    τ : (θ : Θ) → N θ → K θ

module AtSupply {i j k l : Level} {C : NameClass i j k} {X : Set l} (S : Supply C X) where
  open Supply S
  private p = lsuc (i ⊔ j) ⊔ l

  Distinct : (J : Set) (θ : Θ) → (J → N θ) → Set i
  Distinct J θ a = Injective {J = J} (λ t → τ θ (a t))

  Placed : (J : Set) → (J → X) → Set p
  Placed J x = Σ Θ λ θ → Σ (Σ (J → N θ) (Distinct J θ)) λ a → (t : J) → h θ (fst a t) ≡ x t

  -- An enumeration is an input; its length may be zero.
  Enough : Set p
  Enough = (J : Set) → Finite J → (x : J → X) → AdequateAt i (Placed J x)

  -- Retain the whole function path of a placement in the move.
  Pinned : (J : Set) → (J → X) → Set p
  Pinned J x = Σ Θ λ θ → Σ (Σ (J → N θ) (Distinct J θ)) λ a → (λ t → h θ (fst a t)) ≡ x

  pins : FunExt lzero l → (J : Set) (x : J → X) → Iso (Pinned J x) (Placed J x)
  pins ext J x = alongΣ λ θ → alongΣ λ a → path-iso ext

-- The fillers of the simplices range over El : U → Set i.
record Fillers (i : Level) : Set (lsuc (lsuc i)) where
  field
    U : Set (lsuc i)
    El : U → Set i

-- A request is always a displayed sum over admissible names.
Operation : {i j k : Level} → NameClass i j k → Fillers i → Set (lsuc (lsuc (i ⊔ j)) ⊔ k)
Operation {i} {j} C F = (A : Set (i ⊔ j)) → NameClass.Member C A → (E : A → U) →
                        Σ (Supply C (Σ A λ a → El (E a))) AtSupply.Enough
  where open Fillers F

-- The initial request uses the sum over one point. Forget its first
-- projection, including in the paths that pin a list of labels.
module _ {i j k : Level} {C : NameClass i j k} (X : Set i)
         (S : Supply C (Σ (One (i ⊔ j)) λ _ → X)) where
  open Supply S

  forget : Supply C X
  forget = record { Θ = Θ ; N = N ; member = member ; h = λ θ n → snd (h θ n) ; K = K ; τ = τ }

  private
    second : (u v : Σ (One (i ⊔ j)) λ _ → X) → Iso (snd u ≡ snd v) (u ≡ v)
    second u v = iso (ap (λ x → ⋆ , x)) (ap snd) (λ { refl → refl }) (λ { refl → refl })

  forget-enough : (∀ {a b} → FunExt a b) → AtSupply.Enough S → AtSupply.Enough forget
  forget-enough ext enough J e x = alongIso ext
    (alongΣ λ θ → alongΣ λ a → alongΠ ext ext λ t → second _ _)
    (enough J e (λ t → ⋆ , x t))
