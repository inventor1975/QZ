{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Congruence — the set operations respect ≈ (via ext + the membership laws); Infinity, clean form.
-- Twin of ../VR/VRCycle/VR/SetsOp/Congruence.lean.
module VR.Sets.Op.Congruence where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure
open import VR.Sets.Op.Omega
open import VR.Sets.Op.Extensionality

singleton-congr : {ℓ : Level} {x y : OpSet ℓ} → Equiv x y → Equiv (singleton x) (singleton y)
singleton-congr {x = x} {y} h = ext (λ z → ↔ℓ-trans (mem-singleton z x)
  (↔ℓ-trans (mk↔ℓ (λ hz → equiv-trans hz h) (λ hz → equiv-trans hz (equiv-symm h))) (↔ℓ-sym (mem-singleton z y))))

pair-congr : {ℓ : Level} {a a' b b' : OpSet ℓ} → Equiv a a' → Equiv b b' → Equiv (pair a b) (pair a' b')
pair-congr {a = a} {a'} {b} {b'} ha hb = ext (λ z → ↔ℓ-trans (mem-pair z a b) (↔ℓ-trans (mk↔ℓ (f z) (g z)) (↔ℓ-sym (mem-pair z a' b'))))
  where
  f : (z : _) → Equiv z a ⊎ℓ Equiv z b → Equiv z a' ⊎ℓ Equiv z b'
  f z (inl h) = inl (equiv-trans h ha)
  f z (inr h) = inr (equiv-trans h hb)
  g : (z : _) → Equiv z a' ⊎ℓ Equiv z b' → Equiv z a ⊎ℓ Equiv z b
  g z (inl h) = inl (equiv-trans h (equiv-symm ha))
  g z (inr h) = inr (equiv-trans h (equiv-symm hb))

binUnion-congr : {ℓ : Level} {a a' b b' : OpSet ℓ} → Equiv a a' → Equiv b b' → Equiv (binUnion a b) (binUnion a' b')
binUnion-congr {a = a} {a'} {b} {b'} ha hb = ext (λ z → ↔ℓ-trans (mem-binUnion z a b) (↔ℓ-trans (mk↔ℓ (f z) (g z)) (↔ℓ-sym (mem-binUnion z a' b'))))
  where
  f : (z : _) → Mem z a ⊎ℓ Mem z b → Mem z a' ⊎ℓ Mem z b'
  f z (inl h) = inl (mem-congr ha h)
  f z (inr h) = inr (mem-congr hb h)
  g : (z : _) → Mem z a' ⊎ℓ Mem z b' → Mem z a ⊎ℓ Mem z b
  g z (inl h) = inl (mem-congr (equiv-symm ha) h)
  g z (inr h) = inr (mem-congr (equiv-symm hb) h)

succ-congr : {ℓ : Level} {x y : OpSet ℓ} → Equiv x y → Equiv (succ x) (succ y)
succ-congr {x = x} {y} h = ext (λ z → ↔ℓ-trans (mem-succ z x) (↔ℓ-trans (mk↔ℓ (f z) (g z)) (↔ℓ-sym (mem-succ z y))))
  where
  f : (z : _) → Mem z x ⊎ℓ Equiv z x → Mem z y ⊎ℓ Equiv z y
  f z (inl hz) = inl (mem-congr h hz)
  f z (inr hz) = inr (equiv-trans hz h)
  g : (z : _) → Mem z y ⊎ℓ Equiv z y → Mem z x ⊎ℓ Equiv z x
  g z (inl hz) = inl (mem-congr (equiv-symm h) hz)
  g z (inr hz) = inr (equiv-trans hz (equiv-symm h))

-- Infinity, clean form: ω is closed under successor for ANY of its members.
omega-succ-closed : {x : OpSet lzero} → Mem x omega → Mem (succ x) omega
omega-succ-closed {x} hx with to (mem-omega x) hx
... | n , hn = from (mem-omega _) (suc n , succ-congr hn)
