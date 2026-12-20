-- VR.Numbers.RealsArch — the Archimedean lemma for VR's rationals
-- (curator 2026-12-16 23:21 «закрываем дыры»). Twin of ../VR/VRCycle/VR/Numbers/RealsArch.lean.
--   A1 (∀ k, q ≤ ε_k) ⇒ q ≤ 0 — by cases on the DECIDABLE num ≤ 0 (no LEM)               (qle-zero-of-eps)
--   A2 (∀ k, |a − b| ≤ ε_k) ⇒ a = b                                                       (qEq-of-close)
--   A3 rofQ a ≈ rofQ b ⇒ a = b: the rationals embed faithfully                             (qEq-of-rEq-rofQ)
--   A4 g' = 0 ⇒ g x = g 0 as rationals, for rational x ∈ [0,1]                             (const-of-zero-deriv-q)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 20 (6c0c66d).
-- Not claimed: anything new about reals; product and chain rules.
-- Every linear step is a checked Farkas certificate over generic atoms. --safe --without-K, no postulates.
module VR.Numbers.RealsArch where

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
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.RealsIntegral using (constF)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv)
open import VR.Numbers.RealsNLUpTo using (const-of-zero-deriv)

open OCRN qocr using () renaming (le-of-cert to lin)
open OCRN intocr using () renaming (le-of-cert to ilin)

-- A1. Archimedes: a pre-rational below every ε_k is ≤ 0.
qle-zero-of-eps : (q : QExpr) → ((k : ℕ) → qle q (qeps k)) → qle q qzero
qle-zero-of-eps q h with intLe-dec (num q) zeroI
... | yes hn = ilin (envI (num q ∷ den q ∷ [])) ((atom 0 , pzero) ∷ []) (1 ∷ []) 0 0
  (pmul (atom 0) pone) (pmul pzero (atom 1)) (hn , tt) refl
... | no hn = ⊥-elim (snd (to (intLt-iff-le-not-le n n) contra) (intLe-refl n))
  where
  n d : IntExpr
  n = num q
  d = den q
  B : ℕ
  B = fst (intExpr-bound d)
  P P1 : IntExpr
  P = pow2 B
  P1 = pow2 (suc B)
  h0 : intLe zeroI n
  h0 with intLe-total n zeroI
  ... | inl h' = ⊥-elim (hn h')
  ... | inr h' = h'
  lt : intLt zeroI n
  lt = from (intLt-iff-le-not-le zeroI n) (h0 , hn)
  m : intLe (imul (iadd zeroI oneI) P1) (imul n P1)
  m = intLe-mul-right (iadd zeroI oneI) n P1 (pow2-pos (suc B)) lt
  hk : intLe (imul n P1) (imul oneI d)
  hk = h (suc B)
  hu : intLe d P
  hu = fst (snd (intExpr-bound d))
  ps : intLe (iadd P P) P1
  ps = intLe-of-intEq (iadd P P) P1 (intEq-symm P1 (iadd P P) (pow2-succ B))
  p1 : intLe oneI P
  p1 = one-le-pow2 B
  -- n + 1 ≤ n: the five hypotheses sum to −1.
  contra : intLt n n
  contra = ilin (envI (n ∷ d ∷ P ∷ P1 ∷ []))
    ((pmul (padd pzero pone) (atom 3) , pmul (atom 0) (atom 3)) ∷ (pmul (atom 0) (atom 3) , pmul pone (atom 1)) ∷
     (atom 1 , atom 2) ∷ (padd (atom 2) (atom 2) , atom 3) ∷ (pone , atom 2) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) pone) (atom 0) (m , hk , hu , ps , p1 , tt) refl

-- Atom-level steps.
le-of-sub-nonpos : (a b : QExpr) → qle (qsub a b) qzero → qle a b
le-of-sub-nonpos a b h = lin (envR (a ∷ b ∷ [])) ((q₀ ⊞ pneg q₁ , pzero) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (h , tt) refl

flip-close : (a b e : QExpr) → qle (qneg e) (qsub a b) → qle (qsub b a) e
flip-close a b e h = lin (envR (a ∷ b ∷ e ∷ [])) ((pneg q₂ , q₀ ⊞ pneg q₁) ∷ []) (1 ∷ []) 0 0 (q₁ ⊞ pneg q₀) q₂ (h , tt) refl

-- A2. |a − b| ≤ ε_k for every k ⇒ a = b.
qEq-of-close : (a b : QExpr) → ((k : ℕ) → qclose a b (qeps k)) → qEq a b
qEq-of-close a b h = qle-antisymm a b
  (le-of-sub-nonpos a b (qle-zero-of-eps (qsub a b) (λ k → fst (h k))))
  (le-of-sub-nonpos b a (qle-zero-of-eps (qsub b a) (λ k → flip-close a b (qeps k) (snd (h k)))))

-- A3. The rationals embed faithfully: rofQ a ≈ rofQ b ⇒ a = b.
qEq-of-rEq-rofQ : (a b : QExpr) → rEq (rofQ a) (rofQ b) → qEq a b
qEq-of-rEq-rofQ a b h = qEq-of-close a b (λ k → snd (h k) (fst (h k)) ≤-refl)

-- A4. Zero derivative ⇒ constant, as rationals.
const-of-zero-deriv-q : (g : QExpr → QExpr) (δ : ℕ → ℕ) → Antideriv (constF qzero) g δ → (x : QExpr) → inUnit x →
  qEq (g x) (g qzero)
const-of-zero-deriv-q g δ hg x hx = qEq-of-rEq-rofQ (g x) (g qzero) (const-of-zero-deriv g δ hg x hx)
