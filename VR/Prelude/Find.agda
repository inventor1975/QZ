-- VR.Prelude.Find — the least witness of a decidable predicate, given one witness. Twin of
-- ../VR/VRCycle/VR/Prelude/Nat.lean (VRCycle.Nat.find / find_spec / find_min). Lean reaches it by well-founded
-- recursion from an ∃ in Prop; here the witness is data (Σ), so a bounded search up to it suffices. The result is
-- the LEAST witness — canonical, independent of which witness was given.
module VR.Prelude.Find where

open import Prelude.Base
open import Prelude.Nat

Least : (ℕ → Set) → ℕ → Set
Least P m = P m × ((k : ℕ) → suc k ≤ m → ¬ P k)

-- below n: either a least witness below n, or none below n.
search : {P : ℕ → Set} → ((k : ℕ) → Dec (P k)) → (n : ℕ) → Σ ℕ (λ m → (suc m ≤ n) × Least P m) ⊎ ((k : ℕ) → suc k ≤ n → ¬ P k)
search d zero = inr (λ k ())
search {P} d (suc n) with search d n
... | inl (m , hm , lm) = inl (m , ≤-trans hm ≤-suc , lm)
... | inr none with d n
...   | yes pn = inl (n , ≤-refl , pn , none)
...   | no npn = inr step
  where
  step : (k : ℕ) → suc k ≤ suc n → ¬ P k
  step k (s≤s hk) with ≤-split hk
  ... | inl refl = npn
  ... | inr q = none k q

findX : {P : ℕ → Set} → ((k : ℕ) → Dec (P k)) → Σ ℕ P → Σ ℕ (Least P)
findX d (n , pn) with search d (suc n)
... | inl (m , _ , lm) = m , lm
... | inr none = ⊥-elim (none n ≤-refl pn)

find : {P : ℕ → Set} → ((k : ℕ) → Dec (P k)) → Σ ℕ P → ℕ
find d H = fst (findX d H)

find-spec : {P : ℕ → Set} (d : (k : ℕ) → Dec (P k)) (H : Σ ℕ P) → P (find d H)
find-spec d H = fst (snd (findX d H))

find-min : {P : ℕ → Set} (d : (k : ℕ) → Dec (P k)) (H : Σ ℕ P) {m : ℕ} → suc m ≤ find d H → ¬ P m
find-min d H {m} h = snd (snd (findX d H)) m h

-- Trichotomy on ℕ.
cmp : (m n : ℕ) → (suc m ≤ n) ⊎ (m ≡ n) ⊎ (suc n ≤ m)
cmp zero zero = inr (inl refl)
cmp zero (suc n) = inl (s≤s z≤n)
cmp (suc m) zero = inr (inr (s≤s z≤n))
cmp (suc m) (suc n) with cmp m n
... | inl h = inl (s≤s h)
... | inr (inl e) = inr (inl (cong suc e))
... | inr (inr h) = inr (inr (s≤s h))
