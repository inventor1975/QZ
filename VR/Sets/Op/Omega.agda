{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Omega — the von Neumann naturals and the operational ω. Twin of ../VR/VRCycle/VR/SetsOp/Omega.lean.
module VR.Sets.Op.Omega where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure

vn : ℕ → OpSet lzero
vn zero = emptySup
vn (suc n) = succ (vn n)

omega : OpSet lzero
omega = sup vn

mem-omega : (z : OpSet lzero) → Mem z omega ↔ℓ Σℓ ℕ (λ n → Equiv z (vn n))
mem-omega z = mem-sup vn z

-- Infinity, part 1: ∅ ∈ ω.
empty-mem-omega : Mem (vn zero) omega
empty-mem-omega = from (mem-omega _) (zero , equiv-refl _)

-- Infinity, part 2: ω is closed under successor (on the naturals it generates).
succ-mem-omega : (n : ℕ) → Mem (succ (vn n)) omega
succ-mem-omega n = from (mem-omega _) (suc n , equiv-refl _)
