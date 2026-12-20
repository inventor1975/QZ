-- VR.Numbers.RealsBanachGen — Banach's fixed point theorem with a general constant.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsBanachGen.lean (curator 2026-12-17 13:23: «Ок, продолжай»).
--   G1 cpow, fiter, fiter-comm, Lip-id, Lip-fiter   G2 contr-of-lip   G3 Lip-respects, banach-gen
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 28 (be3e159).
-- Not claimed: FINDING p from c < 1; c ≥ 1.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsBanachGen where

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
open import VR.Numbers.RealsComplete using (ss; rc-three-eps)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim
open import VR.Numbers.RealsBanach
open import VR.Numbers.RealsMetricProd

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open MetricOp

-- ── G1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
cpow : QExpr → ℕ → QExpr
cpow c zero = qone
cpow c (suc n) = qmul c (cpow c n)

cpow-nonneg : (c : QExpr) → qle qzero c → (n : ℕ) → qle qzero (cpow c n)
cpow-nonneg c c0 zero = qle-of-qlt qzero qone qone-pos
cpow-nonneg c c0 (suc n) = qmul-nonneg c (cpow c n) c0 (cpow-nonneg c c0 n)

fiter : (M : MetricOp) → (X M → X M) → ℕ → X M → X M
fiter M f zero x = x
fiter M f (suc n) x = f (fiter M f n x)

fiter-comm : (M : MetricOp) (f : X M → X M) (p : ℕ) (x : X M) → fiter M f p (f x) ≡ f (fiter M f p x)
fiter-comm M f zero x = refl
fiter-comm M f (suc p) x = cong f (fiter-comm M f p x)

Lip-id : (M : MetricOp) → Lip M M (λ x → x) qone
Lip-id M x y = rle-of-rEq (d M x y) (rmul (rofQ qone) (d M x y))
  (rEq-of-seq (d M x y) (rmul (rofQ qone) (d M x y)) (λ n → qEq-symm (qmul qone (seq (d M x y) n)) (seq (d M x y) n)
    (qone-mul (seq (d M x y) n))))

Lip-fiter : (M : MetricOp) (f : X M → X M) (c : QExpr) → Lip M M f c → qle qzero c → (p : ℕ) →
  Lip M M (fiter M f p) (cpow c p)
Lip-fiter M f c hf c0 zero = Lip-id M
Lip-fiter M f c hf c0 (suc p) = Lip-comp M M M (fiter M f p) f (cpow c p) c (Lip-fiter M f c hf c0 p) hf c0

-- ── G2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
contr-of-lip : (M : MetricOp) (g : X M → X M) (q : QExpr) → Lip M M g q → qle qzero q → qle (qadd q q) qone → Contr M g
contr-of-lip M g q hg q0 hq x y j = (N1 + N2) , go
  where
  N1 = fst (hg x y (ss j))
  N2 = fst (d-nonneg M x y (ss j))
  go : (n : ℕ) → N1 + N2 ≤ n →
    qle (qsub (qadd (seq (d M (g x) (g y)) n) (seq (d M (g x) (g y)) n)) (seq (d M x y) n)) (qeps j)
  go n hn = lin env hs (2 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₀) ⊟ q₁) q₄ ps refl
    where
    a = seq (d M (g x) (g y)) n
    D = seq (d M x y) n
    e = qeps (ss j)
    env = envR (a ∷ D ∷ q ∷ e ∷ qeps j ∷ [])
    u = snd (hg x y (ss j)) n (≤-trans (≤-+-r N1 N2) hn)
    v = snd (d-nonneg M x y (ss j)) n (≤-trans (≤-+-l N1 N2) hn)
    h1 : qle qzero (qsub qone (qadd q q))
    h1 = lin env ((q₂ ⊞ q₂ , pone) ∷ []) (1 ∷ []) 0 0 pzero (pone ⊟ (q₂ ⊞ q₂)) (hq , tt) refl
    h2 : qle qzero (qadd D e)
    h2 = lin env ((pzero ⊟ q₁ , q₃) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊞ q₃) (v , tt) refl
    hs = (q₀ ⊟ (q₂ ⊠ q₁) , q₃) ∷ (pzero , (pone ⊟ (q₂ ⊞ q₂)) ⊠ (q₁ ⊞ q₃)) ∷ (pzero , q₂ ⊠ q₃) ∷
         ((q₃ ⊞ q₃) ⊞ q₃ , q₄) ∷ []
    ps : hypsOK env hs
    ps = u , qmul-nonneg (qsub qone (qadd q q)) (qadd D e) h1 h2 , qmul-nonneg q e q0 (qeps-nonneg (ss j)) ,
         rc-three-eps j , tt

-- ── G3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
Lip-respects : (M : MetricOp) (f : X M → X M) (c : QExpr) → Lip M M f c → qle qzero c → (x y : X M) →
  eqv M x y → eqv M (f x) (f y)
Lip-respects M f c hf c0 x y h = UC-respects M M f (λ k → k + B) (Lip-uc M M f c B hf c0 hB) x y h
  where
  B = fst (qexpr-bound c)
  hB : qle c (qofInt (pow2 B))
  hB = lin (envR (c ∷ qofInt (pow2 B) ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (fst (snd (qexpr-bound c)) , tt) refl

banach-gen : (M : MetricOp) → Complete M → (f : X M → X M) (c : QExpr) → Lip M M f c → qle qzero c →
  (p : ℕ) → qle (qadd (cpow c p) (cpow c p)) qone → (x0 : X M) →
  Σ (X M) (λ L → eqv M (f L) L × ((L' : X M) → eqv M (f L') L' → eqv M L L'))
banach-gen M hc f c hf c0 p hp x0 = L , eqv-symm M L (f L) h2 , λ L' hL' → huniq L' (itfix L' hL' p)
  where
  g = fiter M f p
  hg : Contr M g
  hg = contr-of-lip M g (cpow c p) (Lip-fiter M f c hf c0 p) (cpow-nonneg c c0 p) hp
  B0 = banach M hc g hg x0
  L = fst B0
  hfix = fst (snd B0)
  huniq = snd (snd B0)
  h1 : eqv M (g (f L)) (f L)
  h1 = subst (λ t → eqv M t (f L)) (sym (fiter-comm M f p L)) (Lip-respects M f c hf c0 (g L) L hfix)
  h2 : eqv M L (f L)
  h2 = huniq (f L) h1
  itfix : (L' : X M) → eqv M (f L') L' → (n : ℕ) → eqv M (fiter M f n L') L'
  itfix L' hL' zero = eqv-refl M L'
  itfix L' hL' (suc n) = eqv-trans M (f (fiter M f n L')) (f L') L'
    (Lip-respects M f c hf c0 (fiter M f n L') L' (itfix L' hL' n)) hL'
