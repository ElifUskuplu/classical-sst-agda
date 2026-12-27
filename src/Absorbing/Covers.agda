{-# OPTIONS --without-K #-}

-- From the axiom to acyclic set covers of all bounded types.
--
-- The absorbing covers of Y form a connected type T Y. Take them as the
-- parameters. For each cover D, the names are the points of its total set.
module Absorbing.Covers where

open import Absorbing.Axiom
open import Axiom using (acyclic-inhabited)
open import HoTT.Reindex using (module Base)
open import HoTT.Fibres using (module Detect)
open import Supply.Adequacy using (acyclic-iso)
open import Supply.FromAxiom using (SingleCover)

module Construct {i : Level} (C : Closed i) (axiom : Covers.AcyclicCovers C) where
  open Covers C

  -- Flabby families are closed under sums and (by conversion) base change.
  flabby-sum : {Y : V} {D : Y → V} {E : Σ Y D → V} → Flabby D → Flabby E → Flabby (compose D E)
  flabby-sum {Y} {D} {E} u v B s A p b f = descend squash
    (λ { (g , h) → map (λ { (k , q) → (λ x → g x , k x) , λ x a → glue (h x a) (q x a) })
      (v B s A p (λ x → b x , g x) (λ x a → tr (λ d → E (b x , d)) (inv (h x a)) (snd (f x a)))) })
    (u B s A p b (λ x a → fst (f x a)))
    where
    glue : {y : Y} {d d′ : D y} (p : d ≡ d′) {e : E (y , d)} {e′ : E (y , d′)} →
           e ≡ tr (λ d → E (y , d)) (inv p) e′ → _≡_ {A = compose D E y} (d , e) (d′ , e′)
    glue refl refl = refl

  private
    point : {Y : V} (D : Y → V) (y : Y) → Iso (D y) (Fibre (fst {B = D}) y)
    point D y = iso (λ d → (y , d) , refl) (λ { ((_ , d) , refl) → d })
                    (λ _ → refl) (λ { ((_ , d) , refl) → refl })

  -- 1. Even if Y is empty, apply the axiom at the new point of Y + 1.
  -- Restrict the resulting absorbing cover to get mere inhabitation of T Y.
  module Restrict {Y : V} (D : Y ⊎ One (lsuc i) → V) (cover : Cover D) (absorbs : Absorbs D) where
    D₀ : Y → V
    D₀ y = D (inl y)

    private
      Old : Σ _ D → Set i
      Old (inl y , d) = One i
      Old (inr _ , d) = Zero
        where data Zero : Set i where

      old-prop : ∀ z → IsProp (Old z)
      old-prop (inl y , d) _ _ = refl
      old-prop (inr _ , d) () _

    total : Bounded (Σ Y D₀)
    total = respects
      (iso (λ { ((inl y , d) , _) → y , d ; ((inr _ , d) , ()) }) (λ { (y , d) → (inl y , d) , ⋆ })
           (λ { ((inl y , d) , _) → refl ; ((inr _ , d) , ()) }) (λ _ → refl))
      (part Old (fst cover) old-prop)

    cover₀ : Cover D₀
    cover₀ = total , λ B s A p b → snd cover B s A p (λ x → inl (b x))

    -- Extend a cover E of the part over Y by one point over each new point.
    module Extend (E : Σ Y D₀ → V) (e : Cover E) where
      E⁺ : Σ _ D → V
      E⁺ (inl y , d) = E (y , d)
      E⁺ (inr _ , d) = One (lsuc i)

      private
        old : (z : Σ _ D) → Old z → Σ Y D₀
        old (inl y , d) _ = y , d
        old (inr _ , d) ()

        read : (z : Σ _ D) (o : Old z) → E⁺ z → E (old z o)
        read (inl y , d) _ x = x
        read (inr _ , d) () x

        write : (z : Σ _ D) → ((o : Old z) → E (old z o)) → E⁺ z
        write (inl y , d) h = h ⋆
        write (inr _ , d) h = ⋆

        written : (z : Σ _ D) (h : (o : Old z) → E (old z o)) (x : E⁺ z) →
                  ((o : Old z) → h o ≡ read z o x) → write z h ≡ x
        written (inl y , d) h x q = q ⋆
        written (inr _ , d) h x q = refl

      bounded⁺ : Bounded (Σ _ E⁺)
      bounded⁺ = sum (fst cover) λ
        { (inl y , d) → respects (reverse (point E (y , d))) (fibre fst (fst e) total (y , d))
        ; (inr _ , d) → one }

      flabby⁺ : Flabby E⁺
      flabby⁺ B s A p b f = map
        (λ { (g , h) → (λ x → write (b x) (λ o → g (x , o))) ,
                       λ x a → written (b x) _ (f x a) (λ o → h (x , o) a) })
        (snd e (Σ B λ x → Old (b x)) (Closure.setΣ _ s (λ x → Closure.prop-set (old-prop (b x))))
          (λ u → A (fst u)) (λ u → p (fst u))
          (λ u → old (b (fst u)) (snd u)) (λ u a → read (b (fst u)) (snd u) (f (fst u) a)))

      absorbed : ∥ ((y : Y) → compose D₀ E y ≃ D₀ y) ∥
      absorbed = map (λ h y → h (inl y)) (absorbs E⁺ (bounded⁺ , flabby⁺))

    restricted : T Y
    restricted = D₀ , cover₀ , Extend.absorbed

  add-point : {Y : V} → BoundedType Y → BoundedType (Y ⊎ One (lsuc i))
  add-point = map λ { (presentation {B} b E e) → presentation (plus b one) (either E (λ _ → One i))
    (iso (λ { (inl y) → inl (fst (to e y)) , snd (to e y) ; (inr _) → inr ⋆ , ⋆ })
         (λ { (inl x , u) → inl (back e (x , u)) ; (inr _ , _) → inr ⋆ })
         (λ { (inl y) → ap inl (left e y) ; (inr _) → refl })
         (λ { (inl x , u) → ap (λ z → inl (fst z) , snd z) (right e (x , u)) ; (inr _ , _) → refl })) }

  inhabited : {Y : V} → BoundedType Y → ∥ T Y ∥
  inhabited {Y} t = map (λ { ((D , c , a) , _) → Restrict.restricted D c a })
    (acyclic-inhabited (axiom (Y ⊎ One (lsuc i)) (add-point t) (inr ⋆)))

  -- 2. To connect two absorbing covers, first show their pullback over Y
  -- is bounded. The equality constraint is small by a presentation of Y.
  paths-small : {Y : V} → Presentation Y → (x y : Y) → Small (x ≡ y)
  paths-small {Y} (presentation {B} b E e) x y = small-iso (reverse (on-paths (equiv e) x y))
    (small-iso (split (to e x) (to e y)) (sum-of (small-paths b _ _) λ p → tr E p _ ≡ _))
    where
    open Detect E
    on-paths : {Z : V} (d : Y ≃ Z) (x y : Y) → Iso (x ≡ y) (fst d x ≡ fst d y)
    on-paths = equiv-ind (λ _ d → ∀ x y → Iso (x ≡ y) (fst d x ≡ fst d y))
      (λ x y → iso (ap (λ z → z)) (λ p → p) (λ { refl → refl }) (λ { refl → refl }))

    split : (u v : Σ B E) → Iso (Σ (fst u ≡ fst v) λ p → tr E p (snd u) ≡ snd v) (u ≡ v)
    split u v = iso (λ z → pack (fst z) (snd z)) (λ p → ap fst p , unpack p)
                    (λ { (refl , refl) → refl }) section

    sum-of : {X : V} → Small X → (Q : X → Set i) → Small (Σ X Q)
    sum-of (S , d) Q = _ , equiv (Base.reindex (asIso d) Q)

  Both : {Y : V} (D E : Y → V) → V
  Both {Y} D E = Σ Y λ y → Σ (D y) λ _ → E y

  product : {Y : V} (D E : Y → V) → Bounded (Σ Y D) → Bounded (Σ Y E) →
            BoundedType Y → BoundedType (Both D E)
  product {Y} D E d e = map λ t → presentation (sum d (λ _ → e))
    (λ { ((x , _) , (y , _)) → fst (paths-small t x y) })
    (iso (λ { (y , u , v) → ((y , u) , (y , v)) , refl }) (λ { (((y , u) , (_ , v)) , refl) → y , u , v })
         (λ _ → refl) (λ { (((y , u) , (_ , v)) , refl) → refl })
     then alongΣ λ { ((x , _) , (y , _)) → reverse (asIso (snd (paths-small t x y))) })

  -- A cover of the pullback covers both D and E. Each absorbs it,
  -- giving a mere fibrewise equivalence and hence a mere path by univalence.
  absorb : {Y : V} (D E : Y → V) (G : Both D E → V) → Bounded (Σ _ G) → Flabby G → Flabby E →
           Absorbs D → ∥ ((y : Y) → Σ (D y) (λ d → Σ (E y) λ e → G (y , d , e)) ≃ D y) ∥
  absorb {Y} D E G g f fE absorbs = absorbs (λ { (y , d) → Σ (E y) λ e → G (y , d , e) })
    ( respects (iso (λ { ((y , d , e) , x) → (y , d) , e , x }) (λ { ((y , d) , e , x) → (y , d , e) , x })
                    (λ _ → refl) (λ _ → refl)) g
    , flabby-sum {D = λ z → E (fst z)} {E = λ { ((y , d) , e) → G (y , d , e) }}
        (λ B s A p b → fE B s A p (λ x → fst (b x)))
        (λ B s A p b → f B s A p (λ x → fst (fst (b x)) , snd (fst (b x)) , snd (b x))))

  same : {Y : V} (x z : T Y) → ((y : Y) → Iso (fst x y) (fst z y)) → x ≡ z
  same x z e = subtype absorbing-prop (fe λ y → fst (fst (univalence (equiv (e y)))))

  connected : {Y : V} → BoundedType Y → (x z : T Y) → ∥ x ≡ z ∥
  connected {Y} t x@(D , (d , fD) , aD) z@(E , (e , fE) , aE) = descend squash
    (λ { (G , (g , fG) , _) → map₂
      (λ u v → same x z λ y → reverse (asIso (u y)) then exchange G y then asIso (v y))
      (absorb D E G g fG fE aD)
      (absorb E D (λ { (y , e , d) → G (y , d , e) }) (respects (turn G) g)
        (λ B s A p b → fG B s A p (λ x → fst (b x) , snd (snd (b x)) , fst (snd (b x)))) fD aE) })
    (inhabited (product D E d e t))
    where
    module _ (G : Both D E → V) where
      turn : Iso (Σ _ G) (Σ (Both E D) λ { (y , e , d) → G (y , d , e) })
      turn = iso (λ { ((y , d , e) , x) → (y , e , d) , x }) (λ { ((y , e , d) , x) → (y , d , e) , x })
                 (λ _ → refl) (λ _ → refl)

      exchange : ∀ y → Iso (Σ (D y) λ d → Σ (E y) λ e → G (y , d , e))
                           (Σ (E y) λ e → Σ (D y) λ d → G (y , d , e))
      exchange y = iso (λ { (d , e , x) → e , d , x }) (λ { (e , d , x) → d , e , x })
                       (λ _ → refl) (λ _ → refl)

  -- 3. Use all of T Y as parameters. Marking a name over y amounts to
  -- giving a point of D y, so the marked type is acyclic by the axiom.
  set-cover : (Y : V) → BoundedType Y → SingleCover (Closed.names C) Y
  set-cover Y t = record
    { F = T Y
    ; inhabited = inhabited t
    ; connected = connected t
    ; N = λ D → Σ Y (fst D)
    ; member = λ D → fst (fst (snd D))
    ; h = λ D → fst
    ; acyclic = λ y → acyclic-iso (alongΣ λ D → point (fst D) y) (axiom Y t y) }
