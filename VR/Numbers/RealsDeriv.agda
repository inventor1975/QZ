-- VR.Numbers.RealsDeriv — rules of the derivative for acts (curator 2026-12-16 23:21 «закрываем дыры»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsDeriv.lean. The derivative is `Antideriv F g δ` (RealsNewtonLeibniz).
--   D1 (g + h)' = f + f₂, δ k = δ₁(k+1) + δ₂(k+1)        (antideriv-add)
--   D2 (−g)' = −f                                          (antideriv-neg)
--   D3 (c·x)' = c                                          (antideriv-linear)
--   D4 two antiderivatives of one f: same increment on [0,1] (increment-unique)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 18 (5d3700d).
-- Not claimed: product and chain rules; pointwise constancy at an interior point.
-- Linear steps are checked Farkas certificates. --safe --without-K, no postulates.
module VR.Numbers.RealsDeriv where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit; UCFun)
open import VR.Numbers.RealsIntegral using (constF)
open import VR.Numbers.RealsIntegralLaws using (add; neg)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv; newton-leibniz)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- D1. The sum rule.
antideriv-add : (F G : UCFun) (g h : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) → Antideriv F g δ₁ → Antideriv G h δ₂ →
  Antideriv (add F G) (λ x → qadd (g x) (h x)) (λ k → δ₁ (suc k) + δ₂ (suc k))
antideriv-add F G g h δ₁ δ₂ hg hh k x y hx hy hxy hs =
  lin env hs-lo (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (((q₀ ⊞ q₁) ⊟ q₃) ⊠ (q₄ ⊟ q₅)) ((q₆ ⊞ q₈) ⊟ (q₇ ⊞ q₉)) (fst G1 , fst H1 , m , tt) refl ,
  lin env hs-hi (1 ∷ 1 ∷ 1 ∷ []) 0 0
    ((q₆ ⊞ q₈) ⊟ (q₇ ⊞ q₉)) (((q₀ ⊞ q₁) ⊞ q₃) ⊠ (q₄ ⊟ q₅)) (snd G1 , snd H1 , m , tt) refl
  where
  E e1 ek : QExpr
  E = qeps (δ₁ (suc k) + δ₂ (suc k))
  e1 = qeps (suc k)
  ek = qeps k
  a1 = qle-trans (qsub y x) E (qeps (δ₁ (suc k))) hs (qeps-le-add (δ₁ (suc k)) (δ₂ (suc k)))
  a2 = qle-trans (qsub y x) E (qeps (δ₂ (suc k))) hs (rc-qeps-anti (≤-+-l (δ₁ (suc k)) (δ₂ (suc k))))
  G1 = hg (suc k) x y hx hy hxy a1
  H1 = hh (suc k) x y hx hy hxy a2
  d0 : qle qzero (qsub y x)
  d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
  m : qle (qmul (qadd e1 e1) (qsub y x)) (qmul ek (qsub y x))
  m = qmul-le-mul-of-nonneg (qadd e1 e1) ek (qsub y x) (qle-of-qEq (qadd e1 e1) ek (qeps-succ-add k)) d0
  env = envR (UCFun.f F x ∷ UCFun.f G x ∷ e1 ∷ ek ∷ y ∷ x ∷ g y ∷ g x ∷ h y ∷ h x ∷ [])
  hs-lo = (((q₀ ⊟ q₂) ⊠ (q₄ ⊟ q₅)) , q₆ ⊟ q₇) ∷ (((q₁ ⊟ q₂) ⊠ (q₄ ⊟ q₅)) , q₈ ⊟ q₉) ∷
          ((q₂ ⊞ q₂) ⊠ (q₄ ⊟ q₅) , q₃ ⊠ (q₄ ⊟ q₅)) ∷ []
  hs-hi = (q₆ ⊟ q₇ , (q₀ ⊞ q₂) ⊠ (q₄ ⊟ q₅)) ∷ (q₈ ⊟ q₉ , (q₁ ⊞ q₂) ⊠ (q₄ ⊟ q₅)) ∷
          ((q₂ ⊞ q₂) ⊠ (q₄ ⊟ q₅) , q₃ ⊠ (q₄ ⊟ q₅)) ∷ []

-- D2. The negation rule.
antideriv-neg : (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) → Antideriv F g δ → Antideriv (neg F) (λ x → qneg (g x)) δ
antideriv-neg F g δ hg k x y hx hy hxy hs =
  lin env ((q₄ ⊟ q₅ , (q₀ ⊞ q₁) ⊠ (q₂ ⊟ q₃)) ∷ []) (1 ∷ []) 0 0
    (((⊟ q₀) ⊟ q₁) ⊠ (q₂ ⊟ q₃)) ((⊟ q₄) ⊟ (⊟ q₅)) (snd G1 , tt) refl ,
  lin env (((q₀ ⊟ q₁) ⊠ (q₂ ⊟ q₃) , q₄ ⊟ q₅) ∷ []) (1 ∷ []) 0 0
    ((⊟ q₄) ⊟ (⊟ q₅)) (((⊟ q₀) ⊞ q₁) ⊠ (q₂ ⊟ q₃)) (fst G1 , tt) refl
  where
  G1 = hg k x y hx hy hxy hs
  env = envR (UCFun.f F x ∷ qeps k ∷ y ∷ x ∷ g y ∷ g x ∷ [])

-- D3. The linear rule.
antideriv-linear : (c : QExpr) → Antideriv (constF c) (λ x → qmul c x) (λ k → k)
antideriv-linear c k x y _ _ hxy _ =
  lin env ((pzero , q₃ ⊠ (q₁ ⊟ q₂)) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊟ q₃) ⊠ (q₁ ⊟ q₂)) ((q₀ ⊠ q₁) ⊟ (q₀ ⊠ q₂)) (m , tt) refl ,
  lin env ((pzero , q₃ ⊠ (q₁ ⊟ q₂)) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊠ q₁) ⊟ (q₀ ⊠ q₂)) ((q₀ ⊞ q₃) ⊠ (q₁ ⊟ q₂)) (m , tt) refl
  where
  env = envR (c ∷ y ∷ x ∷ qeps k ∷ [])
  d0 : qle qzero (qsub y x)
  d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
  m = qmul-nonneg (qeps k) (qsub y x) (qeps-nonneg k) d0

-- D4. The increment is unique.
increment-unique : (F : UCFun) (g₁ g₂ : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) → Antideriv F g₁ δ₁ → Antideriv F g₂ δ₂ →
  rEq (rofQ (qsub (g₁ qone) (g₁ qzero))) (rofQ (qsub (g₂ qone) (g₂ qzero)))
increment-unique F g₁ g₂ δ₁ δ₂ h₁ h₂ =
  rEq-trans (rofQ (qsub (g₁ qone) (g₁ qzero))) (integral' F) (rofQ (qsub (g₂ qone) (g₂ qzero)))
    (rEq-symm (integral' F) (rofQ (qsub (g₁ qone) (g₁ qzero))) (newton-leibniz F g₁ δ₁ h₁))
    (newton-leibniz F g₂ δ₂ h₂)
  where
  open import VR.Numbers.RealsIntegral using () renaming (integral to integral')
