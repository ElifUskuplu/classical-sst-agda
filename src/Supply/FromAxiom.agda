{-# OPTIONS --without-K #-}

-- From names of single points to names of finite lists.
--
-- Let F, N, h be an acyclic set cover of Y. First name the points of the
-- connected type F. A name of y then consists of a name k of a point f, and
-- a name of y in N f. Its tag is k. So a placement of a list y consists of
-- single names of its entries, in N f_t, and a placement of the list f.
module Supply.FromAxiom where

open import Axiom using (AcyclicSetCover; module AcyclicSetCover)
open import Supply.Marks
open import Supply.Adequacy using (adequate; acyclic-iso; acyclic-sum; acyclic-retract)
open import Supply.RepeatedCovers using (Cover)
open import Supply.RepeatedNames using (module Repeated)
open import Construction.Supply using (NameClass; small; Supply; module AtSupply)
open import HoTT.Acyclic using (Acyclic; acyclic-contr)
open import HoTT.Products using (module Product)

product : ∀ {l} {J : Set} → Finite J → (A : J → Set l) → (∀ j → Acyclic (A j)) → Acyclic (∀ j → A j)
product = Product.product Acyclic acyclic-iso acyclic-contr (λ a b → acyclic-sum a (λ _ → b))

-- A cover of one type. Only the names need to belong to the class.
record SingleCover {i j k : Level} (C : NameClass i j k) (Y : Set (i ⊔ j)) :
                   Set (lsuc (lsuc (i ⊔ j)) ⊔ k) where
  field
    F : Set (lsuc (i ⊔ j))
    inhabited : ∥ F ∥
    connected : (f g : F) → ∥ f ≡ g ∥
    N : F → Set (i ⊔ j)
    member : (f : F) → NameClass.Member C (N f)
    h : (f : F) → N f → Y
    acyclic : (y : Y) → Acyclic (Σ F λ f → Fibre (h f) y)

-- The tags form a small set, even when the names live one level higher.
TagSums : ∀ {i j k} → NameClass i j k → Set (lsuc (i ⊔ j) ⊔ k)
TagSums {i} {j} C = {T : Set i} (P : T → Set (i ⊔ j)) → IsSet T →
                    ((t : T) → NameClass.Member C (P t)) → NameClass.Member C (Σ T P)

module Lists {i j k : Level} {C : NameClass i j k} {Y : Set (i ⊔ j)}
             (o : SingleCover C Y) (sums : TagSums C) where
  open SingleCover o

  -- Each point of the connected type F covers F by one name.
  point : F → Cover i F
  point f = record
    { names = (One i , λ _ → f) , one-set
    ; decide = λ _ _ → inl refl
    ; onto = λ g → map (λ p → ⋆ , p) (connected f g) }

  module K = Repeated point inhabited connected
  open Labels i F using (carrier; label)
  open Marking i F using (Mark)

  supply : Supply C Y
  supply = record
    { Θ = K.parameter
    ; N = λ θ → Σ (carrier (K.names θ)) λ k → N (label (K.names θ) k)
    ; member = λ θ → sums _ (snd (K.names θ)) (λ k → member (label (K.names θ) k))
    ; h = λ θ n → h (label (K.names θ) (fst n)) (snd n)
    ; K = λ θ → carrier (K.names θ)
    ; τ = λ θ → fst }

  module _ {J : Set} (e : Finite J) (y : J → Y) where
    Single : Set (lsuc (i ⊔ j))
    Single = (t : J) → Σ F λ f → Fibre (h f) (y t)

    Split : Set (lsuc (i ⊔ j))
    Split = Σ Single λ u → Σ K.parameter λ θ → Mark (λ t → fst (u t)) (K.names θ)

    split : AtSupply.Placed supply J y → Split
    split (θ , (n , v) , p) =
      (λ t → label (K.names θ) (fst (n t)) , snd (n t) , p t) , θ , ((λ t → fst (n t)) , v) , λ t → refl

    join : Split → AtSupply.Placed supply J y
    join (u , θ , (k , v) , q) = θ , ((λ t → k t , fst (single t)) , v) , λ t → snd (single t)
      where
      single : (t : J) → Fibre (h (label (K.names θ) (k t))) (y t)
      single t = tr (λ f → Fibre (h f) (y t)) (inv (q t)) (snd (u t))

    placements : Acyclic (AtSupply.Placed supply J y)
    placements = acyclic-retract split join (λ _ → refl)
      (acyclic-sum (product e _ (λ t → acyclic (y t)))
        (λ u → K.Placements.acyclic e (λ t → fst (u t))))

  result : Σ (Supply C Y) AtSupply.Enough
  result = supply , λ J e y → adequate (placements e y)

named : ∀ {i} {Y : Set i} → AcyclicSetCover Y → Σ (Supply (small i ext) Y) AtSupply.Enough
named o = Lists.result
  (record { F = F ; inhabited = inhabited ; connected = connected
          ; N = N ; member = sets ; h = h ; acyclic = acyclic })
  Closure.setΣ
  where open AcyclicSetCover o
