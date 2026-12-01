{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Becoming — the operational universe is NON-ENUMERABLE (the corrected §VI): no ℕ-enumeration is
-- surjective up to ≈. A Cantor diagonal on OpSet, using the distinctness of the von Neumann naturals.
-- Twin of ../VR/VRCycle/VR/SetsOp/Becoming.lean.
-- AGDA NOTE: the diagonal's index {n | vn n ∉ e n} must be SMALL for diag e to be an OpSet lzero. With Lean's
-- ∃-over-relations ≈ transcribed, Mem would be in Set₁ and the diagonal would not fit; with the coinductive ≈
-- (Pointed.agda) Mem is small and the Lean proof goes through as is.
module VR.Sets.Op.Becoming where

open import Prelude.Level
open import Prelude.Base using (inl; inr)
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-suc; ≤-trans; ≤-split)
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure
open import VR.Sets.Op.Omega
open import VR.Sets.Op.Extensionality

_<_ : ℕ → ℕ → Set
k < m = suc k ≤ m

≤-unsuc : {m n : ℕ} → suc m ≤ suc n → m ≤ n
≤-unsuc (s≤s p) = p

-- Trichotomy on ℕ.
tri : (n m : ℕ) → (n < m) ⊎ℓ ((n ≡ m) ⊎ℓ (m < n))
tri zero zero = inr (inl refl)
tri zero (suc m) = inl (s≤s z≤n)
tri (suc n) zero = inr (inr (s≤s z≤n))
tri (suc n) (suc m) with tri n m
... | inl h = inl (s≤s h)
... | inr (inl refl) = inr (inl refl)
... | inr (inr h) = inr (inr (s≤s h))

------------------------------------------------------------------------
-- §1. Members of the von Neumann naturals; their distinctness

-- The members of vn m are exactly vn 0, …, vn (m-1), up to ≈.
vn-mem-iff : (x : OpSet lzero) (m : ℕ) → Mem x (vn m) ↔ℓ Σℓ ℕ (λ k → (k < m) ×ℓ Equiv x (vn k))
vn-mem-iff x zero = mk↔ℓ (λ h → ⊥ℓ-elim (not-mem-emptySup x h)) (λ { (k , () , _) })
vn-mem-iff x (suc m) = ↔ℓ-trans (mem-succ x (vn m)) (mk↔ℓ f g)
  where
  f : Mem x (vn m) ⊎ℓ Equiv x (vn m) → Σℓ ℕ (λ k → (k < suc m) ×ℓ Equiv x (vn k))
  f (inl h) with to (vn-mem-iff x m) h
  ... | k , hk , e = k , ≤-trans hk ≤-suc , e
  f (inr h) = m , ≤-refl , h
  g : Σℓ ℕ (λ k → (k < suc m) ×ℓ Equiv x (vn k)) → Mem x (vn m) ⊎ℓ Equiv x (vn m)
  g (k , hk , e) with ≤-split (≤-unsuc hk)
  ... | inl refl = inr e
  ... | inr hk' = inl (from (vn-mem-iff x m) (k , hk' , e))

vn-lt-mem : {k m : ℕ} → k < m → Mem (vn k) (vn m)
vn-lt-mem {k} {m} h = from (vn-mem-iff (vn k) m) (k , h , equiv-refl _)

-- No von Neumann natural is a member of itself (strong induction, by a bound b).
vn-not-self-mem : (n : ℕ) → ¬ℓ (Mem (vn n) (vn n))
vn-not-self-mem n = aux (suc n) n ≤-refl
  where
  aux : (b n : ℕ) → n < b → ¬ℓ (Mem (vn n) (vn n))
  aux zero n () _
  aux (suc b) n hn hself with to (vn-mem-iff (vn n) n) hself
  ... | k , hk , hek = aux b k (≤-trans hk (≤-unsuc hn)) (to (to equiv-iff-same-mem hek (vn k)) (vn-lt-mem hk))

-- The operational naturals are distinct.
vn-inj : {n m : ℕ} → Equiv (vn n) (vn m) → n ≡ m
vn-inj {n} {m} h with tri n m
... | inl hlt = ⊥ℓ-elim (vn-not-self-mem n (from (to equiv-iff-same-mem h (vn n)) (vn-lt-mem hlt)))
... | inr (inl e) = e
... | inr (inr hgt) = ⊥ℓ-elim (vn-not-self-mem m (to (to equiv-iff-same-mem h (vn m)) (vn-lt-mem hgt)))

------------------------------------------------------------------------
-- §2. The diagonal: the universe is non-enumerable

DIdx : (ℕ → OpSet lzero) → Set
DIdx e = Σℓ ℕ (λ n → ¬ℓ (Mem (vn n) (e n)))

diag : (ℕ → OpSet lzero) → OpSet lzero
diag e = sup {I = DIdx e} (λ p → vn (fst p))

mem-diag : (e : ℕ → OpSet lzero) (k : ℕ) → Mem (vn k) (diag e) ↔ℓ ¬ℓ (Mem (vn k) (e k))
mem-diag e k = ↔ℓ-trans (mem-sup {I = DIdx e} (λ p → vn (fst p)) (vn k)) (mk↔ℓ f (λ hk → (k , hk) , equiv-refl _))
  where
  f : Σℓ (DIdx e) (λ p → Equiv (vn k) (vn (fst p))) → ¬ℓ (Mem (vn k) (e k))
  f ((n , hn) , hk) with vn-inj hk
  ... | refl = hn

-- THE OPERATIONAL UNIVERSE IS NON-ENUMERABLE: every ℕ-enumeration misses its diagonal.
universe-not-enumerable : ¬ℓ (Σℓ (ℕ → OpSet lzero) (λ e → (x : OpSet lzero) → Σℓ ℕ (λ n → Equiv (e n) x)))
universe-not-enumerable (e , he) = ⊥ℓ-elim (np (from key np))
  where
  m = fst (he (diag e))
  key : Mem (vn m) (e m) ↔ℓ ¬ℓ (Mem (vn m) (e m))
  key = ↔ℓ-trans (to equiv-iff-same-mem (snd (he (diag e))) (vn m)) (mem-diag e m)
  np : ¬ℓ (Mem (vn m) (e m))
  np p = to key p p
