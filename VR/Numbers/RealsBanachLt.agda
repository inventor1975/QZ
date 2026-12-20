-- VR.Numbers.RealsBanachLt — finding p from c < 1 (Bernoulli), Banach for every witnessed c < 1.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsBanachLt.lean (curator 2026-12-17 13:23: «Ок, продолжай»).
--   nmul (n·x as repeated addition), tp (2^m as doubling), nmul-add, nmul-lin, nmul-respects, nmul-nonneg, nmul-tp,
--   cpow-mono, cpow-le-one, cpow-mul, bernoulli, half-pow, banach-lt
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 29 (d001f5c).
-- Not claimed: the best p; c given as "not ≥ 1" without a witness.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsBanachLt where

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
open import VR.Numbers.RealsMax using (e0-le)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim
open import VR.Numbers.RealsBanach
open import VR.Numbers.RealsMetricProd
open import VR.Numbers.RealsBanachGen

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)
open MetricOp

nmul : ℕ → QExpr → QExpr
nmul zero x = qzero
nmul (suc n) x = qadd x (nmul n x)

tp : ℕ → ℕ
tp zero = 1
tp (suc m) = tp m + tp m

nmul-add : (x : QExpr) (a b : ℕ) → qEq (nmul (a + b) x) (qadd (nmul a x) (nmul b x))
nmul-add x zero b = qEq-symm (qadd qzero (nmul b x)) (nmul b x) (qzero-add (nmul b x))
nmul-add x (suc a) b = qEq-trans (qadd x (nmul (a + b) x)) (qadd x (qadd (nmul a x) (nmul b x)))
  (qadd (qadd x (nmul a x)) (nmul b x))
  (qadd-respects x x (nmul (a + b) x) (qadd (nmul a x) (nmul b x)) (qEq-refl x) (nmul-add x a b))
  (qEq-symm (qadd (qadd x (nmul a x)) (nmul b x)) (qadd x (qadd (nmul a x) (nmul b x))) (qadd-assoc x (nmul a x) (nmul b x)))

nmul-lin : (x y : QExpr) (n : ℕ) → qEq (qadd (nmul n x) (nmul n y)) (nmul n (qadd x y))
nmul-lin x y zero = qadd-zero qzero
nmul-lin x y (suc n) = qEq-trans (qadd (qadd x (nmul n x)) (qadd y (nmul n y)))
  (qadd (qadd x y) (qadd (nmul n x) (nmul n y))) (qadd (qadd x y) (nmul n (qadd x y)))
  (qring (envR (x ∷ y ∷ nmul n x ∷ nmul n y ∷ [])) ((q₀ ⊞ q₂) ⊞ (q₁ ⊞ q₃)) ((q₀ ⊞ q₁) ⊞ (q₂ ⊞ q₃)) refl)
  (qadd-respects (qadd x y) (qadd x y) (qadd (nmul n x) (nmul n y)) (nmul n (qadd x y)) (qEq-refl (qadd x y)) (nmul-lin x y n))

nmul-respects : (x y : QExpr) → qEq x y → (n : ℕ) → qEq (nmul n x) (nmul n y)
nmul-respects x y h zero = qEq-refl qzero
nmul-respects x y h (suc n) = qadd-respects x y (nmul n x) (nmul n y) h (nmul-respects x y h n)

nmul-nonneg : (x : QExpr) → qle qzero x → (n : ℕ) → qle qzero (nmul n x)
nmul-nonneg x hx zero = qle-refl qzero
nmul-nonneg x hx (suc n) = lin (envR (x ∷ nmul n x ∷ [])) ((pzero , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (q₀ ⊞ q₁)
  (hx , nmul-nonneg x hx n , tt) refl

nmul-tp : (m : ℕ) → qEq (nmul (tp m) (qeps m)) qone
nmul-tp zero = qEq-trans (qadd (qeps zero) qzero) (qeps zero) qone (qadd-zero (qeps zero)) qeps-zero
nmul-tp (suc m) =
  qEq-trans (nmul (tp m + tp m) e') (qadd (nmul (tp m) e') (nmul (tp m) e')) qone (nmul-add e' (tp m) (tp m))
    (qEq-trans (qadd (nmul (tp m) e') (nmul (tp m) e')) (nmul (tp m) (qadd e' e')) qone (nmul-lin e' e' (tp m))
      (qEq-trans (nmul (tp m) (qadd e' e')) (nmul (tp m) (qeps m)) qone
        (nmul-respects (qadd e' e') (qeps m) (qeps-succ-add m) (tp m)) (nmul-tp m)))
  where
  e' = qeps (suc m)

cpow-mono : (a b : QExpr) → qle qzero a → qle a b → (n : ℕ) → qle (cpow a n) (cpow b n)
cpow-mono a b a0 hab zero = qle-refl qone
cpow-mono a b a0 hab (suc n) = lin env hs (1 ∷ 1 ∷ []) 0 0 (q₀ ⊠ q₂) (q₁ ⊠ q₃) ps refl
  where
  A = cpow a n
  B = cpow b n
  env = envR (a ∷ b ∷ A ∷ B ∷ [])
  hs = (q₀ ⊠ q₂ , q₁ ⊠ q₂) ∷ (q₂ ⊠ q₁ , q₃ ⊠ q₁) ∷ []
  ps : hypsOK env hs
  ps = qmul-le-mul-of-nonneg a b A hab (cpow-nonneg a a0 n) ,
       qmul-le-mul-of-nonneg A B b (cpow-mono a b a0 hab n) (qle-trans qzero a b a0 hab) , tt

cpow-le-one : (a : QExpr) → qle qzero a → qle a qone → (n : ℕ) → qle (cpow a n) qone
cpow-le-one a a0 a1 zero = qle-refl qone
cpow-le-one a a0 a1 (suc n) = lin env hs (1 ∷ 1 ∷ []) 0 0 (q₀ ⊠ q₁) pone ps refl
  where
  A = cpow a n
  env = envR (a ∷ A ∷ [])
  hs = (q₀ ⊠ q₁ , pone ⊠ q₁) ∷ (q₁ , pone) ∷ []
  ps : hypsOK env hs
  ps = qmul-le-mul-of-nonneg a qone A a1 (cpow-nonneg a a0 n) , cpow-le-one a a0 a1 n , tt

cpow-mul : (a b : QExpr) (n : ℕ) → qEq (qmul (cpow a n) (cpow b n)) (cpow (qmul a b) n)
cpow-mul a b zero = qone-mul qone
cpow-mul a b (suc n) = qEq-trans (qmul (qmul a (cpow a n)) (qmul b (cpow b n))) (qmul (qmul a b) (qmul (cpow a n) (cpow b n)))
  (qmul (qmul a b) (cpow (qmul a b) n))
  (qring (envR (a ∷ b ∷ cpow a n ∷ cpow b n ∷ [])) (pmul (pmul q₀ q₂) (pmul q₁ q₃)) (pmul (pmul q₀ q₁) (pmul q₂ q₃)) refl)
  (qmul-respects (qmul a b) (qmul a b) (qmul (cpow a n) (cpow b n)) (cpow (qmul a b) n) (qEq-refl (qmul a b)) (cpow-mul a b n))

bernoulli : (x : QExpr) → qle qzero x → (n : ℕ) → qle (qadd qone (nmul n x)) (cpow (qadd qone x) n)
bernoulli x hx zero = lin (envR (x ∷ [])) [] [] 0 0 (pone ⊞ pzero) pone tt refl
bernoulli x hx (suc n) = lin env hs (1 ∷ 1 ∷ []) 0 0 (pone ⊞ (q₀ ⊞ q₁)) ((pone ⊞ q₀) ⊠ q₂) ps refl
  where
  Nx = nmul n x
  Z = cpow (qadd qone x) n
  env = envR (x ∷ Nx ∷ Z ∷ [])
  one0 : qle qzero (qadd qone x)
  one0 = lin env ((pzero , q₀) ∷ []) (1 ∷ []) 0 1 pzero (pone ⊞ q₀) (hx , tt) refl
  hs = ((pone ⊞ q₁) ⊠ (pone ⊞ q₀) , q₂ ⊠ (pone ⊞ q₀)) ∷ (pzero , q₁ ⊠ q₀) ∷ []
  ps : hypsOK env hs
  ps = qmul-le-mul-of-nonneg (qadd qone Nx) Z (qadd qone x) (bernoulli x hx n) one0 ,
       qmul-nonneg Nx x (nmul-nonneg x hx n) hx , tt

half-pow : (m : ℕ) → qle (qadd (cpow (qsub qone (qeps m)) (tp m)) (cpow (qsub qone (qeps m)) (tp m))) qone
half-pow m = lin env hs (1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₁ ⊞ q₁) pone ps refl
  where
  x = qeps m
  N = tp m
  y = qsub qone x
  z = qadd qone x
  Y = cpow y N
  Z = cpow z N
  W = cpow (qmul y z) N
  e0 = qeps-nonneg m
  e1 : qle x qone
  e1 = qle-trans (qeps m) (qeps zero) qone (rc-qeps-anti {zero} {m} z≤n) e0-le
  ex = envR (x ∷ [])
  hx = (pzero , q₀) ∷ (q₀ , pone) ∷ (pzero , q₀ ⊠ q₀) ∷ (q₀ ⊠ q₀ , pone ⊠ q₀) ∷ []
  px : hypsOK ex hx
  px = e0 , e1 , qmul-nonneg x x e0 e0 , qmul-le-mul-of-nonneg x qone x e1 e0 , tt
  y0 : qle qzero y
  y0 = lin ex hx (0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 pzero (pone ⊟ q₀) px refl
  w0 : qle qzero (qmul y z)
  w0 = lin ex hx (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 pzero ((pone ⊟ q₀) ⊠ (pone ⊞ q₀)) px refl
  w1 : qle (qmul y z) qone
  w1 = lin ex hx (0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 ((pone ⊟ q₀) ⊠ (pone ⊞ q₀)) pone px refl
  F2 = cpow-le-one (qmul y z) w0 w1 N
  prodE = cpow-mul y z N
  B = bernoulli x e0 N
  nt = nmul-tp m
  e2 = envR (nmul N x ∷ Z ∷ [])
  zN2 : qle (qadd qone qone) Z
  zN2 = lin e2 ((pone ⊞ q₀ , q₁) ∷ (pone , q₀) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pone ⊞ pone) q₁
    (B , qle-of-qEq qone (nmul N x) (qEq-symm (nmul N x) qone nt) , tt) refl
  env = envR (Z ∷ Y ∷ W ∷ [])
  hs = ((pone ⊞ pone) ⊠ q₁ , q₀ ⊠ q₁) ∷ (q₁ ⊠ q₀ , q₂) ∷ (q₂ , pone) ∷ []
  ps : hypsOK env hs
  ps = qmul-le-mul-of-nonneg (qadd qone qone) Z Y zN2 (cpow-nonneg y y0 N) ,
       qle-of-qEq (qmul Y Z) W prodE , F2 , tt

banach-lt : (M : MetricOp) → Complete M → (f : X M → X M) (c : QExpr) → Lip M M f c → qle qzero c →
  (m : ℕ) → qle c (qsub qone (qeps m)) → (x0 : X M) →
  Σ (X M) (λ L → eqv M (f L) L × ((L' : X M) → eqv M (f L') L' → eqv M L L'))
banach-lt M hc f c hf c0 m hm x0 = banach-gen M hc f c hf c0 (tp m) hp x0
  where
  C = cpow c (tp m)
  Y = cpow (qsub qone (qeps m)) (tp m)
  hp : qle (qadd C C) qone
  hp = lin (envR (C ∷ Y ∷ [])) ((q₀ , q₁) ∷ (q₁ ⊞ q₁ , pone) ∷ []) (2 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₀) pone
    (cpow-mono c (qsub qone (qeps m)) c0 hm (tp m) , half-pow m , tt) refl
