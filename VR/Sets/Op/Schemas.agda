{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Schemas — operational Separation and Replacement, straight out of sup.
-- Twin of ../VR/VRCycle/VR/SetsOp/Schemas.lean.
-- AGDA NOTE: a species here is p : OpSet ℓ → Set ℓ — SMALL (it may use Mem, ≈, quantifiers over vertices, which
-- are all small). A species quantifying over ALL sets of level ℓ is in Set (lsuc ℓ) and its separation would land
-- one universe up; Lean's impredicative Prop hides that distinction. (Cf. CZF's restricted separation — from
-- memory, not checked against a source.) No such large species is used in the cycle, so none is built.
module VR.Sets.Op.Schemas where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure

module _ {ℓ : Level} (x : OpSet ℓ) where
  -- Separation {z ∈ x | p z}.
  SIdx : (OpSet ℓ → Set ℓ) → Set ℓ
  SIdx p = Σℓ (V x) (λ a → E x a (pt x) ×ℓ p (child x a))

  sep : (OpSet ℓ → Set ℓ) → OpSet ℓ
  sep p = sup {I = SIdx p} (λ q → child x (fst q))

  -- For a species respecting ≈: z ∈ {z ∈ x | p z} ⇔ z ∈ x ∧ p z.
  mem-sep : {p : OpSet ℓ → Set ℓ} → ({a b : OpSet ℓ} → Equiv a b → p a ↔ℓ p b) → (z : OpSet ℓ) →
    Mem z (sep p) ↔ℓ (Mem z x ×ℓ p z)
  mem-sep {p} hp z = ↔ℓ-trans (mem-sup {I = SIdx p} (λ q → child x (fst q)) z) (mk↔ℓ f g)
    where
    f : Σℓ (SIdx p) (λ q → Equiv z (child x (fst q))) → Mem z x ×ℓ p z
    f ((a , ha , hpa) , hz) = (a , ha , hz) , from (hp hz) hpa
    g : Mem z x ×ℓ p z → Σℓ (SIdx p) (λ q → Equiv z (child x (fst q)))
    g ((a , ha , hz) , hpz) = (a , ha , to (hp hz) hpz) , hz

  -- Replacement {F z | z ∈ x}.
  RIdx : Set ℓ
  RIdx = Σℓ (V x) (λ a → E x a (pt x))

  repl : (OpSet ℓ → OpSet ℓ) → OpSet ℓ
  repl F = sup {I = RIdx} (λ q → F (child x (fst q)))

  -- For a rule respecting ≈: w ∈ {F z | z ∈ x} ⇔ ∃ z ∈ x, w ≈ F z.
  mem-repl : {b : Level} {F : OpSet ℓ → OpSet ℓ} → ({a a' : OpSet ℓ} → Equiv a a' → Equiv (F a) (F a')) → (w : OpSet b) →
    Mem w (repl F) ↔ℓ Σℓ (OpSet ℓ) (λ z → Mem z x ×ℓ Equiv w (F z))
  mem-repl {F = F} hF w = ↔ℓ-trans (mem-sup {I = RIdx} (λ q → F (child x (fst q))) w) (mk↔ℓ f g)
    where
    f : Σℓ RIdx (λ q → Equiv w (F (child x (fst q)))) → Σℓ (OpSet ℓ) (λ z → Mem z x ×ℓ Equiv w (F z))
    f ((a , ha) , hw) = child x a , (a , ha , equiv-refl _) , hw
    g : Σℓ (OpSet ℓ) (λ z → Mem z x ×ℓ Equiv w (F z)) → Σℓ RIdx (λ q → Equiv w (F (child x (fst q))))
    g (z , (a , ha , hza) , hw) = (a , ha) , equiv-trans hw (hF hza)
