-- ZTL.ZZeta — "1 + 2 + 3 + … = −1/12" read by ZTL: the finite facts. The notation names no operation; three finite
-- facts decide each clean reading and show why the bare one is dirty:
-- * zeta-neg-one — the zeta-continuation reading as a FINITE OPERATION: the Bernoulli numbers by their recursion and
--   ζ(−1) = −B₂/2 give −1/12, by computation. (That ζ(−n) = −B_{n+1}/(n+1) IS the analytic continuation's value is
--   Mathlib's riemannZeta_neg_nat_eq_bernoulli — classical axioms, the ztl-classical register, not here.)
-- * partial-sums-unbounded, not-limit-neg-twelfth — the limit reading: S n ≥ n, and |S n − (−1/12)| > 1 for n ≥ 1
--   (scaled: 12 < 12·S n + 1).
-- * no-stable-additive-sum — no summation that is ADDITIVE and STABLE under a leading zero, with σ(1,0,0,…) ≠ 0, has
--   a domain holding (1,1,1,…) and (1,0,0,…). NOTE (found in porting, 26.11): the hypothesis that the domain holds
--   (1,2,3,…) is not used by the proof — the contradiction comes from (1,1,1,…) = (1,0,0,…) + (0,1,1,…) alone. The
--   Lean proof is the same (its step h1 is rewritten away). Kept as a parameter, so that the statement is Lean's.
-- Twin of ../ZTL/lean/ZZeta.lean.
module ZTL.ZZeta where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; z≤n; s≤s; ≤-trans; ≤-+-l; ≤-+-r; subst)
open import Prelude.NatRing using (*-mono-l)
open import Prelude.RingTactic using (ring)
open import Prelude.Int
open import Prelude.List using (_++_; range)

------------------------------------------------------------------------
-- 1. The zeta-continuation value as a finite operation (computed rationals)

-- A rational as a pair, not normalised: n / d, d > 0.
record Q : Set where
  constructor mkQ
  field
    n : ℤ
    d : ℕ
open Q

addQ : Q → Q → Q
addQ a b = mkQ (n a *ℤ pos (d b) +ℤ n b *ℤ pos (d a)) (d a * d b)

mulNat : Q → ℕ → Q
mulNat a k = mkQ (n a *ℤ pos k) (d a)

negQ : Q → Q
negQ a = mkQ (-ℤ n a) (d a)

divNat : Q → ℕ → Q
divNat a k = mkQ (n a) (d a * k)

private
  isYes : {A : Set} → Dec A → Bool
  isYes (yes _) = true
  isYes (no _) = false

-- Equality of the values: cross-multiplication.
eqv : Q → Q → Bool
eqv a b = isYes ((n a *ℤ pos (d b)) ≟ℤ (n b *ℤ pos (d a)))

choose : ℕ → ℕ → ℕ
choose m zero = 1
choose zero (suc k) = 0
choose (suc m) (suc k) = choose m k + choose m (suc k)

-- The k-th element.
nth : Q → List Q → ℕ → Q
nth dflt [] k = dflt
nth dflt (x ∷ xs) zero = x
nth dflt (x ∷ xs) (suc k) = nth dflt xs k

foldl : {A B : Set} → (B → A → B) → B → List A → B
foldl f b [] = b
foldl f b (x ∷ xs) = foldl f (f b x) xs

q0 : Q
q0 = mkQ (pos 0) 1

-- Bernoulli numbers (B₁ = −1/2) by the recursion, as a list B₀ … B_n.
bernList : ℕ → List Q
bernList zero = mkQ (pos 1) 1 ∷ []
bernList (suc m) = prev ++ (divNat (negQ s) (suc (suc m)) ∷ [])
  where
  prev = bernList m
  s = foldl (λ acc k → addQ acc (mulNat (nth q0 prev k) (choose (suc (suc m)) k))) q0 (range (suc m))

bern : ℕ → Q
bern m = nth q0 (bernList m) m

-- ζ(−1) = −B₂/2 — the value the continuation assigns, by the finite recursion.
zetaNegOne : Q
zetaNegOne = divNat (negQ (bern 2)) 2

bern-two : eqv (bern 2) (mkQ (pos 1) 6) ≡ true
bern-two = refl

zeta-neg-one : eqv zetaNegOne (mkQ (negsuc 0) 12) ≡ true
zeta-neg-one = refl

------------------------------------------------------------------------
-- 2. The limit reading: the partial sums run away

S : ℕ → ℕ
S zero = 0
S (suc m) = S m + suc m

S-ge : (m : ℕ) → m ≤ S m
S-ge zero = z≤n
S-ge (suc m) = ≤-+-l (S m) (suc m)

-- Past any N, some partial sum exceeds any bound B.
partial-sums-unbounded : (B N : ℕ) → Σ ℕ (λ m → (N ≤ m) × (suc B ≤ S m))
partial-sums-unbounded B N = (N + suc B) , (≤-+-r N (suc B) , ≤-trans (≤-+-l N (suc B)) (S-ge (N + suc B)))

private
  +1 : (m : ℕ) → m + 1 ≡ suc m
  +1 m = ring

-- |S n − (−1/12)| > 1 for n ≥ 1, scaled by 12: 12 < 12·S n + 1.
not-limit-neg-twelfth : (m : ℕ) → 1 ≤ m → suc 12 ≤ 12 * S m + 1
not-limit-neg-twelfth m hm =
  subst (λ t → suc 12 ≤ t) (sym (+1 (12 * S m))) (s≤s (*-mono-l 12 (≤-trans hm (S-ge m))))

------------------------------------------------------------------------
-- 3. No stable additive summation sums 1 + 2 + 3 + …

shift0 : (ℕ → ℕ) → ℕ → ℕ
shift0 a zero = 0
shift0 a (suc m) = a m

-- Lean: nat1 n = n + 1; here suc n, the same value with Agda's + recursing on the left.
nat1 ones e1 : ℕ → ℕ
nat1 m = suc m
ones _ = 1
e1 zero = 1
e1 (suc _) = 0

-- (1, 2, 3, …) = (1, 1, 1, …) + (0, 1, 2, …), pointwise.
nat1-split : (m : ℕ) → nat1 m ≡ ones m + shift0 nat1 m
nat1-split zero = refl
nat1-split (suc k) = refl

-- (1, 1, 1, …) = (1, 0, 0, …) + (0, 1, 1, …), pointwise.
ones-split : (m : ℕ) → ones m ≡ e1 m + shift0 ones m
ones-split zero = refl
ones-split (suc k) = refl

-- Values in any type with an addition, a zero and right cancellation; additivity is asked only where a = b + c term
-- by term (no function extensionality).
no-stable-additive-sum : {G : Set} (add : G → G → G) (zer : G)
    (cancel : (x y : G) → add x y ≡ y → x ≡ zer)
    (D : (ℕ → ℕ) → Set) (σ : (ℕ → ℕ) → G)
    (hshift : (a : ℕ → ℕ) → D a → D (shift0 a))
    (hadd : (a b c : ℕ → ℕ) → D a → D b → D c → ((m : ℕ) → a m ≡ b m + c m) → σ a ≡ add (σ b) (σ c))
    (hstable : (a : ℕ → ℕ) → D a → σ (shift0 a) ≡ σ a)
    (hones : D ones) (he1D : D e1)
    (he1 : ¬ (σ e1 ≡ zer)) (hs : D nat1) → ⊥
no-stable-additive-sum add zer cancel D σ hshift hadd hstable hones he1D he1 hs = he1 h2
  where
  e : σ ones ≡ add (σ e1) (σ (shift0 ones))
  e = hadd ones e1 (shift0 ones) hones he1D (hshift ones hones) ones-split
  h2 : σ e1 ≡ zer
  h2 = cancel (σ e1) (σ ones) (sym (trans e (cong (add (σ e1)) (hstable ones hones))))
