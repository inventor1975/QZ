{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Extensionality — strong extensionality: x ≈ y ⇔ x and y have the same members (up to ≈).
-- Twin of ../VR/VRCycle/VR/SetsOp/Extensionality.lean. Lean builds the bisimulation
--   R a b := (a = x.pt ∧ b = y.pt) ∨ x.child a ≈ y.child b,
-- which quotes ≈ itself — impossible at one level in Agda with an ∃-over-relations ≈. With ≈ the coinductive
-- greatest bisimulation (Pointed.agda) the proof is shorter: one unfolding at the root, and below the root the
-- hypothesis already hands over the bisimulation of the children. No corecursion needed.
module VR.Sets.Op.Extensionality where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Closure

ext : {ℓ : Level} {x y : OpSet ℓ} → ((z : OpSet ℓ) → Mem z x ↔ℓ Mem z y) → Equiv x y
fwd (ext {x = x} {y} h) a' ha' with to (h (child x a')) (a' , ha' , equiv-refl (child x a'))
... | b' , hb' , heq = b' , hb' , repoint (pt x) (pt y) heq
bwd (ext {x = x} {y} h) b' hb' with from (h (child y b')) (b' , hb' , equiv-refl (child y b'))
... | a' , ha' , heq = a' , ha' , repoint (pt x) (pt y) (equiv-symm heq)

-- Operational identity is exactly co-membership.
equiv-iff-same-mem : {ℓ : Level} {x y : OpSet ℓ} → Equiv x y ↔ℓ ((z : OpSet ℓ) → Mem z x ↔ℓ Mem z y)
equiv-iff-same-mem = mk↔ℓ (λ hxy z → mk↔ℓ (mem-congr hxy) (mem-congr (equiv-symm hxy))) ext
