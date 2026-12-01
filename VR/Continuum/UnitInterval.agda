-- VR.Continuum.UnitInterval — a branch as a point of [0,1]: its N-bit numerator intval α N (the binary integer
-- α₀…α_{N-1}), 0 ≤ intval < 2^N, the prefix structure and the Cauchy bound. Twin of
-- ../VR/VRCycle/VR/Continuum/UnitInterval.lean; every int_linarith is a checked certificate over integer pairs.
module VR.Continuum.UnitInterval where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.OCRNorm
open import VR.Continuum.Branch

open OCRN intocr using () renaming (le-of-cert to ilin)

bitI : Bool → IntExpr
bitI true = oneI
bitI false = zeroI

bitI-nonneg : (b : Bool) → intLe zeroI (bitI b)
bitI-nonneg false = intLe-refl zeroI
bitI-nonneg true = intLe-of-lt zeroI oneI intPos-one

bitI-le-one : (b : Bool) → intLe (bitI b) oneI
bitI-le-one false = intLe-of-lt zeroI oneI intPos-one
bitI-le-one true = intLe-refl oneI

-- The integer numerator of the N-bit approximation.
intval : Branch → ℕ → IntExpr
intval α zero = zeroI
intval α (suc N) = iadd (iadd (intval α N) (intval α N)) (bitI (α N))

intval-succ : (α : Branch) (N : ℕ) → intval α (suc N) ≡ iadd (iadd (intval α N) (intval α N)) (bitI (α N))
intval-succ α N = refl

-- PE atoms x₀ … x₄ come from VR.Numbers.IntegersOrd.

-- The point is ≥ 0.
intval-nonneg : (α : Branch) (N : ℕ) → intLe zeroI (intval α N)
intval-nonneg α zero = intLe-refl zeroI
intval-nonneg α (suc N) =
  ilin (envI (intval α N ∷ bitI (α N) ∷ [])) ((pzero , x₀) ∷ (pzero , x₁) ∷ []) (2 ∷ 1 ∷ []) 0 0 pzero (padd (padd x₀ x₀) x₁)
    (intval-nonneg α N , bitI-nonneg (α N) , tt) refl

-- The point is < 1: intval α N < 2^N. Certificate: (P' − 2P) + 2(P − v − 1) + (1 − b).
intval-lt-pow : (α : Branch) (N : ℕ) → intLt (intval α N) (pow2 N)
intval-lt-pow α zero = intPos-one
intval-lt-pow α (suc N) =
  ilin (envI (intval α N ∷ bitI (α N) ∷ pow2 N ∷ pow2 (suc N) ∷ []))
    ((padd x₀ pone , x₂) ∷ (x₁ , pone) ∷ (padd x₂ x₂ , x₃) ∷ []) (2 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (padd x₀ x₀) x₁) pone) x₃
    (intval-lt-pow α N , bitI-le-one (α N) , intLe-of-intEq (iadd (pow2 N) (pow2 N)) (pow2 (suc N)) (intEq-symm (pow2 (suc N)) _ (pow2-succ N)) , tt) refl

-- One-step monotonicity.
intval-mono-step : (α : Branch) (N : ℕ) → intLe (iadd (intval α N) (intval α N)) (intval α (suc N))
intval-mono-step α N =
  ilin (envI (intval α N ∷ bitI (α N) ∷ [])) ((pzero , x₁) ∷ []) (1 ∷ []) 0 0 (padd x₀ x₀) (padd (padd x₀ x₀) x₁) (bitI-nonneg (α N) , tt) refl

-- Binary prefix structure: intval α (n+d) = intval α n · 2^d + r with 0 ≤ r < 2^d.
Rem : Branch → ℕ → ℕ → IntExpr
Rem α n d = iadd (intval α (n + d)) (ineg (imul (intval α n) (pow2 d)))

prefix-step : (α : Branch) (n d : ℕ) → intLe zeroI (Rem α n d) → intLt (Rem α n d) (pow2 d) →
  intLe zeroI (iadd (intval α (suc (n + d))) (ineg (imul (intval α n) (pow2 (suc d))))) ×
  intLt (iadd (intval α (suc (n + d))) (ineg (imul (intval α n) (pow2 (suc d))))) (pow2 (suc d))
prefix-step α n d ih0 ih1 =
  ilin env ((pzero , r) ∷ (pzero , x₂) ∷ (pmul x₁ x₄ , padd (pmul x₁ x₃) (pmul x₁ x₃)) ∷ []) (2 ∷ 1 ∷ 1 ∷ []) 0 0
    pzero (padd (padd (padd x₀ x₀) x₂) (pneg (pmul x₁ x₄))) (ih0 , bitI-nonneg (α (n + d)) , hQ1 , tt) refl ,
  ilin env ((padd x₃ x₃ , x₄) ∷ (padd r pone , x₃) ∷ (x₂ , pone) ∷ (padd (pmul x₁ x₃) (pmul x₁ x₃) , pmul x₁ x₄) ∷ []) (1 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0
    (padd (padd (padd (padd x₀ x₀) x₂) (pneg (pmul x₁ x₄))) pone) x₄ (hP1 , ih1 , bitI-le-one (α (n + d)) , hQ2 , tt) refl
  where
  V Vn Pd Pd1 : IntExpr
  V = intval α (n + d)
  Vn = intval α n
  Pd = pow2 d
  Pd1 = pow2 (suc d)
  env : ℕ → IntExpr
  env = envI (V ∷ Vn ∷ bitI (α (n + d)) ∷ Pd ∷ Pd1 ∷ [])
  r : PE
  r = padd x₀ (pneg (pmul x₁ x₃))
  hQ : intEq (imul Vn Pd1) (iadd (imul Vn Pd) (imul Vn Pd))
  hQ = intEq-trans (imul Vn Pd1) (imul Vn (iadd Pd Pd)) (iadd (imul Vn Pd) (imul Vn Pd))
         (imul-respects Vn Vn Pd1 (iadd Pd Pd) (intEq-refl Vn) (pow2-succ d)) (imul-iadd Vn Pd Pd)
  hQ1 : intLe (imul Vn Pd1) (iadd (imul Vn Pd) (imul Vn Pd))
  hQ1 = intLe-of-intEq (imul Vn Pd1) (iadd (imul Vn Pd) (imul Vn Pd)) hQ
  hQ2 : intLe (iadd (imul Vn Pd) (imul Vn Pd)) (imul Vn Pd1)
  hQ2 = intLe-of-intEq (iadd (imul Vn Pd) (imul Vn Pd)) (imul Vn Pd1) (intEq-symm (imul Vn Pd1) _ hQ)
  hP1 : intLe (iadd Pd Pd) Pd1
  hP1 = intLe-of-intEq (iadd Pd Pd) Pd1 (intEq-symm Pd1 (iadd Pd Pd) (pow2-succ d))

intval-prefix : (α : Branch) (n d : ℕ) → intLe zeroI (Rem α n d) × intLt (Rem α n d) (pow2 d)
intval-prefix α n zero = subst (λ t → intLe zeroI (iadd (intval α t) (ineg (imul (intval α n) oneI))) ×
                                       intLt (iadd (intval α t) (ineg (imul (intval α n) oneI))) oneI) (sym (+-zero n))
  (ilin env [] [] 0 0 pzero (padd x₀ (pneg (pmul x₀ pone))) tt refl ,
   ilin env [] [] 0 0 (padd (padd x₀ (pneg (pmul x₀ pone))) pone) pone tt refl)
  where
  env : ℕ → IntExpr
  env = envI (intval α n ∷ [])
intval-prefix α n (suc d) with intval-prefix α n d
... | ih0 , ih1 = subst (λ t → intLe zeroI (iadd (intval α t) (ineg (imul (intval α n) (pow2 (suc d))))) ×
                              intLt (iadd (intval α t) (ineg (imul (intval α n) (pow2 (suc d))))) (pow2 (suc d))) (sym (+-suc n d))
                    (prefix-step α n d ih0 ih1)

≤-dest : {n m : ℕ} → n ≤ m → Σ ℕ (λ d → n + d ≡ m)
≤-dest {zero} {m} z≤n = m , refl
≤-dest (s≤s h) = fst (≤-dest h) , cong suc (snd (≤-dest h))

-- Cauchy bound: for n ≤ m, 0 ≤ intval α m · 2^n − intval α n · 2^m < 2^m.
diff-bound-d : (α : Branch) (n d : ℕ) →
  intLe zeroI (iadd (imul (intval α (n + d)) (pow2 n)) (ineg (imul (intval α n) (pow2 (n + d))))) ×
  intLt (iadd (imul (intval α (n + d)) (pow2 n)) (ineg (imul (intval α n) (pow2 (n + d))))) (pow2 (n + d))
diff-bound-d α n d =
  ilin env ((pmul pzero x₃ , pmul r x₃) ∷ (pmul x₁ x₄ , pmul (pmul x₁ x₂) x₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
    pzero (padd (pmul x₀ x₃) (pneg (pmul x₁ x₄))) (hr0 , hpw1 , tt) refl ,
  ilin env ((pmul (padd r pone) x₃ , pmul x₂ x₃) ∷ (pmul x₂ x₃ , x₄) ∷ (pmul (pmul x₁ x₂) x₃ , pmul x₁ x₄) ∷ (pone , x₃) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (pmul x₀ x₃) (pneg (pmul x₁ x₄))) pone) x₄ (hr1 , hpw-a , hpw2 , one-le-pow2 n , tt) refl
  where
  V Vn Pd Pn Pnd : IntExpr
  V = intval α (n + d)
  Vn = intval α n
  Pd = pow2 d
  Pn = pow2 n
  Pnd = pow2 (n + d)
  env : ℕ → IntExpr
  env = envI (V ∷ Vn ∷ Pd ∷ Pn ∷ Pnd ∷ [])
  r : PE
  r = padd x₀ (pneg (pmul x₁ x₂))
  pre = intval-prefix α n d
  hpow : intEq Pnd (imul Pd Pn)
  hpow = intEq-trans Pnd (imul Pn Pd) (imul Pd Pn) (pow2-add n d) (imul-comm Pn Pd)
  hpow' : intEq (imul Vn Pnd) (imul (imul Vn Pd) Pn)
  hpow' = intEq-trans (imul Vn Pnd) (imul Vn (imul Pd Pn)) (imul (imul Vn Pd) Pn) (imul-respects Vn Vn Pnd (imul Pd Pn) (intEq-refl Vn) hpow)
            (int-ring (envI (Vn ∷ Pd ∷ Pn ∷ [])) (pmul x₀ (pmul x₁ x₂)) (pmul (pmul x₀ x₁) x₂) refl)
  hr0 : intLe (imul zeroI Pn) (imul (Rem α n d) Pn)
  hr0 = intLe-mul-right zeroI (Rem α n d) Pn (pow2-pos n) (fst pre)
  hr1 : intLe (imul (iadd (Rem α n d) oneI) Pn) (imul Pd Pn)
  hr1 = intLe-mul-right (iadd (Rem α n d) oneI) Pd Pn (pow2-pos n) (snd pre)
  hpw1 : intLe (imul Vn Pnd) (imul (imul Vn Pd) Pn)
  hpw1 = intLe-of-intEq (imul Vn Pnd) (imul (imul Vn Pd) Pn) hpow'
  hpw2 : intLe (imul (imul Vn Pd) Pn) (imul Vn Pnd)
  hpw2 = intLe-of-intEq (imul (imul Vn Pd) Pn) (imul Vn Pnd) (intEq-symm (imul Vn Pnd) _ hpow')
  hpw-a : intLe (imul Pd Pn) Pnd
  hpw-a = intLe-of-intEq (imul Pd Pn) Pnd (intEq-symm Pnd (imul Pd Pn) hpow)

intval-diff-bound : (α : Branch) {n m : ℕ} → n ≤ m →
  intLe zeroI (iadd (imul (intval α m) (pow2 n)) (ineg (imul (intval α n) (pow2 m)))) ×
  intLt (iadd (imul (intval α m) (pow2 n)) (ineg (imul (intval α n) (pow2 m)))) (pow2 m)
intval-diff-bound α {n} {m} h with ≤-dest h
... | d , refl = diff-bound-d α n d
