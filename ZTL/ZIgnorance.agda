-- ZTL.ZIgnorance — E42: IGNORANCE DOES NOT BECOME A NUMBER. (1) A discrete Bertrand: a uniform prior on a quantity
-- and a uniform prior on its square — the same ignorance, relabelled — give two different numbers (compared by
-- cross-multiplication, no division); our verdict is Z in both, and for EVERY strictly monotone relabelling, because it
-- depends on the range and the threshold alone. (2) Ellsberg: "the unknown urn is no worse" gets F — not because it is
-- judged worse, but because the claim is not forced and the denial of the unforced is classical (¬Z = F); the verified
-- urn gets T. WHAT THIS DOES NOT SAY: nothing here shows a Bayesian is wrong. Twin of ../ZTL/lean/ZIgnorance.lean.
module ZTL.ZIgnorance where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; s≤s; ≤-refl; ≤-pred; ≤-split; subst)
open import ZTL.Values
open import ZTL.ZAbsInt using (bleN; ble-false-of-lt; absLt)

------------------------------------------------------------------------
-- 1. Two priors, two numbers, one ignorance

-- How many of 0 … n are at most c.
countLe : ℕ → ℕ → ℕ
countLe n c = mn c n + 1
  where
  mn : ℕ → ℕ → ℕ
  mn x y = if bleN x y then x else y

prior-on-w : (countLe 4 1 ≡ 2) × (4 + 1 ≡ 5)
prior-on-w = refl , refl

prior-on-w-squared : (countLe 16 1 ≡ 2) × (16 + 1 ≡ 17)
prior-on-w-squared = refl , refl

-- ONE IGNORANCE, TWO NUMBERS: 2/5 against 2/17, by cross-multiplication.
bertrand-two-numbers : ¬ (countLe 4 1 * 17 ≡ countLe 16 1 * 5)
bertrand-two-numbers ()

-- The atom is Z exactly in the gap.
absLt-Z-of-strictly-inside : (lo hi c : ℕ) → suc lo ≤ c → c ≤ hi → absLt lo hi c ≡ Z
absLt-Z-of-strictly-inside lo hi c h1 h2
  rewrite ble-false-of-lt (suc hi) c (s≤s h2) | ble-false-of-lt c lo h1 = refl

-- THE VERDICT IS REPARAMETRIZATION-INVARIANT.
verdict-reparam-invariant : (f : ℕ → ℕ) → ((x y : ℕ) → suc x ≤ y → suc (f x) ≤ f y) →
  (lo hi c : ℕ) → suc lo ≤ c → c ≤ hi → (absLt lo hi c ≡ Z) × (absLt (f lo) (f hi) (f c) ≡ Z)
verdict-reparam-invariant f mono lo hi c h1 h2 =
  absLt-Z-of-strictly-inside lo hi c h1 h2 , absLt-Z-of-strictly-inside (f lo) (f hi) (f c) (mono lo c h1) le
  where
  le : f c ≤ f hi
  le with ≤-split h2
  ... | inl e = subst (λ t → f c ≤ f t) e ≤-refl
  ... | inr lt = ≤-pred (mono c hi lt)

------------------------------------------------------------------------
-- 2. Ellsberg

known unknown : ℕ × ℕ
known = 50 , 50
unknown = 0 , 100

-- "This urn is no worse than fifty-fifty", read as the denial of "it is below fifty".
noWorse : ℕ × ℕ → V
noWorse u = znot (absLt (fst u) (snd u) 50)

known-no-worse : noWorse known ≡ T
known-no-worse = refl

-- The unknown urn does not earn it — a default deny, not a judgement.
unknown-not-earned : (absLt (fst unknown) (snd unknown) 50 ≡ Z) × (noWorse unknown ≡ F)
unknown-not-earned = refl , refl

ellsberg : (noWorse known ≡ T) × (noWorse unknown ≡ F)
ellsberg = refl , refl
