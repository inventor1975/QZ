{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Power — the operational power set, choice-free. Twin of ../VR/VRCycle/VR/SetsOp/Power.lean.
--
-- THE AGDA FINDING (predicativity, load-bearing). Lean indexes 𝒫x by ALL vertex-predicates s : x.V → Prop, and
-- (x.V → Prop) : Type u — the impredicative Prop keeps the power set in the universe of x. In Agda
-- (x.V → Set ℓ) : Set (lsuc ℓ): the power set of a set of level ℓ is a set of level ℓ+1 (powerset below), and
-- its law z ∈ 𝒫x ⇔ z ⊆ x holds ACROSS the levels (Mem is heterogeneous). The subsets themselves stay at ℓ
-- (subsetOf), and the selecting predicate of the ⇐ direction is small. What is lost is only "𝒫x has the level
-- of x". (Neighbour, from memory, to check: CZF has no full Power Set, only Subset Collection.)
module VR.Sets.Op.Power where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure
open import VR.Sets.Op.Extensionality

-- x ⊆ y: every member of x (of x's level) is a member of y.
Subset : {a b : Level} → OpSet a → OpSet b → Set (lsuc a ⊔ b)
Subset {a} x y = (z : OpSet a) → Mem z x → Mem z y

-- The same set one universe up (vertices and edges lifted), and it is ≈ to the original.
liftOp : {a : Level} (b : Level) → OpSet a → OpSet (a ⊔ b)
liftOp b x = opset (Liftℓ b (V x)) (λ u v → Liftℓ b (E x (lowerℓ u) (lowerℓ v))) (liftℓ (pt x))

lift-equiv : {a : Level} (b : Level) (x : OpSet a) → Equiv (liftOp b x) x
lift-equiv b x = bisim-of-rel {x = liftOp b x} {x} {R = λ u v → lowerℓ u ≡ v} hR refl
  where
  hR : IsBisim (liftOp b x) x (λ u v → lowerℓ u ≡ v)
  hR (liftℓ u) .u refl = (λ { (liftℓ u') (liftℓ e) → u' , e , refl }) , (λ v' e → liftℓ v' , liftℓ e , refl)

module _ {ℓ : Level} (x : OpSet ℓ) where
  -- The subset of x keeping exactly the member-vertices a with s a.
  PIdx : (V x → Set ℓ) → Set ℓ
  PIdx s = Σℓ (V x) (λ a → E x a (pt x) ×ℓ s a)

  subsetOf : (V x → Set ℓ) → OpSet ℓ
  subsetOf s = sup {I = PIdx s} (λ q → child x (fst q))

  mem-subsetOf : {b : Level} (s : V x → Set ℓ) (z : OpSet b) →
    Mem z (subsetOf s) ↔ℓ Σℓ (V x) (λ a → (E x a (pt x) ×ℓ s a) ×ℓ Equiv z (child x a))
  mem-subsetOf s z = ↔ℓ-trans (mem-sup {I = PIdx s} (λ q → child x (fst q)) z)
    (mk↔ℓ (λ { ((a , ha , hsa) , hz) → a , (ha , hsa) , hz }) (λ { (a , (ha , hsa) , hz) → (a , ha , hsa) , hz }))

  -- THE POWER SET, one universe up: indexed by all small vertex-predicates.
  powerset : OpSet (lsuc ℓ)
  powerset = sup {I = V x → Set ℓ} (λ s → liftOp (lsuc ℓ) (subsetOf s))

  -- z ∈ 𝒫x ⇔ z ⊆ x.
  mem-powerset : (z : OpSet ℓ) → Mem z powerset ↔ℓ Subset z x
  mem-powerset z = ↔ℓ-trans (mem-sup {I = V x → Set ℓ} (λ s → liftOp (lsuc ℓ) (subsetOf s)) z) (mk↔ℓ f g)
    where
    f : Σℓ (V x → Set ℓ) (λ s → Equiv z (liftOp (lsuc ℓ) (subsetOf s))) → Subset z x
    f (s , hz) w hw with to (mem-subsetOf s w) (mem-congr (lift-equiv (lsuc ℓ) (subsetOf s)) (mem-congr hz hw))
    ... | a , (ha , _) , hwa = a , ha , hwa
    sel : V x → Set ℓ
    sel a = E x a (pt x) ×ℓ Mem (child x a) z
    g : Subset z x → Σℓ (V x → Set ℓ) (λ s → Equiv z (liftOp (lsuc ℓ) (subsetOf s)))
    g hsub = sel , equiv-trans (ext {x = z} {subsetOf sel} same) (equiv-symm (lift-equiv (lsuc ℓ) (subsetOf sel)))
      where
      same : (w : OpSet ℓ) → Mem w z ↔ℓ Mem w (subsetOf sel)
      same w = mk↔ℓ to' from'
        where
        to' : Mem w z → Mem w (subsetOf sel)
        to' hw with hsub w hw
        ... | a , ha , hwa = from (mem-subsetOf sel w) (a , (ha , (ha , mem-congr-left hwa hw)) , hwa)
        from' : Mem w (subsetOf sel) → Mem w z
        from' hw with to (mem-subsetOf sel w) hw
        ... | a , (_ , (_ , hcaz)) , hwa = mem-congr-left (equiv-symm hwa) hcaz
