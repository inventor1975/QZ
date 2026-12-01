{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Closure — membership respects ≈; ⋃, a ∪ b, succ. Twin of ../VR/VRCycle/VR/SetsOp/Closure.lean.
module VR.Sets.Op.Closure where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder

mem-congr : {a b c : Level} {z : OpSet a} {y : OpSet b} {y' : OpSet c} → Equiv y y' → Mem z y → Mem z y'
mem-congr hy (u , hu , hzu) with fwd hy u hu
... | v , hv , huv = v , hv , equiv-trans hzu (repoint u v huv)

mem-congr-left : {a b c : Level} {z : OpSet a} {z' : OpSet b} {y : OpSet c} → Equiv z z' → Mem z y → Mem z' y
mem-congr-left hz (u , hu , hzu) = u , hu , equiv-trans (equiv-symm hz) hzu

-- ⋃ x: indexed by the reveal-paths pt ← a ← a' of x; the a'-component is the witnessed member.
module _ {ℓ : Level} (x : OpSet ℓ) where
  UIdx : Set ℓ
  UIdx = Σℓ (V x ×ℓ V x) (λ q → E x (fst q) (pt x) ×ℓ E x (snd q) (fst q))

  unionF : UIdx → OpSet ℓ
  unionF p = child x (snd (fst p))

  union : OpSet ℓ
  union = sup unionF

  -- z ∈ ⋃x ⇔ ∃ y, y ∈ x ∧ z ∈ y. (The ∃ ranges over OpSet ℓ: the right side lives one universe up.)
  mem-union : (z : OpSet ℓ) → Mem z union ↔ℓ Σℓ (OpSet ℓ) (λ y → Mem y x ×ℓ Mem z y)
  mem-union z = ↔ℓ-trans (mem-sup unionF z) (mk↔ℓ f g)
    where
    f : Σℓ UIdx (λ p → Equiv z (unionF p)) → Σℓ (OpSet ℓ) (λ y → Mem y x ×ℓ Mem z y)
    f (((a , a') , ha , ha') , hz) = child x a , (a , ha , equiv-refl (child x a)) , (a' , ha' , hz)
    g : Σℓ (OpSet ℓ) (λ y → Mem y x ×ℓ Mem z y) → Σℓ UIdx (λ p → Equiv z (unionF p))
    g (y , (a , ha , hya) , hzy) with mem-congr hya hzy
    ... | a' , ha' , hz = ((a , a') , ha , ha') , hz

binUnion : {ℓ : Level} → OpSet ℓ → OpSet ℓ → OpSet ℓ
binUnion a b = union (pair a b)

mem-binUnion : {ℓ : Level} (z a b : OpSet ℓ) → Mem z (binUnion a b) ↔ℓ (Mem z a ⊎ℓ Mem z b)
mem-binUnion z a b = ↔ℓ-trans (mem-union (pair a b) z) (mk↔ℓ f g)
  where
  f : Σℓ _ (λ y → Mem y (pair a b) ×ℓ Mem z y) → Mem z a ⊎ℓ Mem z b
  f (y , hy , hzy) with to (mem-pair y a b) hy
  ... | inl h = inl (mem-congr h hzy)
  ... | inr h = inr (mem-congr h hzy)
  g : Mem z a ⊎ℓ Mem z b → Σℓ _ (λ y → Mem y (pair a b) ×ℓ Mem z y)
  g (inl h) = a , from (mem-pair a a b) (inl (equiv-refl a)) , h
  g (inr h) = b , from (mem-pair b a b) (inr (equiv-refl b)) , h

-- The von Neumann successor succ a := a ∪ {a}.
succ : {ℓ : Level} → OpSet ℓ → OpSet ℓ
succ a = binUnion a (singleton a)

mem-succ : {ℓ : Level} (z a : OpSet ℓ) → Mem z (succ a) ↔ℓ (Mem z a ⊎ℓ Equiv z a)
mem-succ z a = ↔ℓ-trans (mem-binUnion z a (singleton a)) (mk↔ℓ f g)
  where
  f : Mem z a ⊎ℓ Mem z (singleton a) → Mem z a ⊎ℓ Equiv z a
  f (inl h) = inl h
  f (inr h) = inr (to (mem-singleton z a) h)
  g : Mem z a ⊎ℓ Equiv z a → Mem z a ⊎ℓ Mem z (singleton a)
  g (inl h) = inl h
  g (inr h) = inr (from (mem-singleton z a) h)
