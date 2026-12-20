-- VR.Numbers.RealsMetricProd — metric spaces on [], step 4: products and Lipschitz maps.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMetricProd.lean (curator 2026-12-17 13:23: «Ок, продолжай»).
--   P1 qmx-close, rmx, rmx-respects, rmx-zero, rle-rmx-l/r, rmx-le-add
--   P2 prod, prod-eqv-to / prod-eqv-from (Lean: prod_eqv_iff), UC-fst, UC-snd
--   P3 Lip, rle-scale, Lip-uc, rmul-mono-l, Lip-comp
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 27 (f691c9d).
-- Not claimed: a general contraction constant c < 1 in Banach; the sum metric; infinite products.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsMetricProd where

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
open import VR.Numbers.RealsMax using (qmx; qmx-ge-l; qmx-ge-r; qmx-le)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open MetricOp

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── P1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
qmx-close : (a a' b b' e : QExpr) → qclose a a' e → qclose b b' e → qclose (qmx a b) (qmx a' b') e
qmx-close a a' b b' e (a1 , a2) (b1 , b2) =
  lin env hs (1 ∷ 0 ∷ []) 0 0 (q₅ ⊟ q₆) q₄ ps refl ,
  lin env hs (0 ∷ 1 ∷ []) 0 0 (⊟ q₄) (q₅ ⊟ q₆) ps refl
  where
  M = qmx a b
  M' = qmx a' b'
  env = envR (a ∷ a' ∷ b ∷ b' ∷ e ∷ M ∷ M' ∷ [])
  hc = (q₀ ⊟ q₁ , q₄) ∷ (⊟ q₄ , q₀ ⊟ q₁) ∷ (q₂ ⊟ q₃ , q₄) ∷ (⊟ q₄ , q₂ ⊟ q₃) ∷
       (q₀ , q₅) ∷ (q₂ , q₅) ∷ (q₁ , q₆) ∷ (q₃ , q₆) ∷ []
  pc : hypsOK env hc
  pc = a1 , a2 , b1 , b2 , qmx-ge-l a b , qmx-ge-r a b , qmx-ge-l a' b' , qmx-ge-r a' b' , tt
  u : qle M (qadd M' e)
  u = qmx-le a b (qadd M' e)
    (lin env hc (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ (q₆ ⊞ q₄) pc refl)
    (lin env hc (0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 q₂ (q₆ ⊞ q₄) pc refl)
  v : qle M' (qadd M e)
  v = qmx-le a' b' (qadd M e)
    (lin env hc (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 q₁ (q₅ ⊞ q₄) pc refl)
    (lin env hc (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 q₃ (q₅ ⊞ q₄) pc refl)
  hs = (q₅ , q₆ ⊞ q₄) ∷ (q₆ , q₅ ⊞ q₄) ∷ []
  ps : hypsOK env hs
  ps = u , v , tt

rmx : RExpr → RExpr → RExpr
rmx x y = rexpr (λ n → qmx (seq x n) (seq y n)) (λ k → (N1 k + N2 k) , λ m n hm hn →
  qmx-close (seq x m) (seq x n) (seq y m) (seq y n) (qeps k)
    (snd (cauchy x k) m n (≤-trans (≤-+-r (N1 k) (N2 k)) hm) (≤-trans (≤-+-r (N1 k) (N2 k)) hn))
    (snd (cauchy y k) m n (≤-trans (≤-+-l (N1 k) (N2 k)) hm) (≤-trans (≤-+-l (N1 k) (N2 k)) hn)))
  where
  N1 = λ k → fst (cauchy x k)
  N2 = λ k → fst (cauchy y k)

rmx-respects : (x x' y y' : RExpr) → rEq x x' → rEq y y' → rEq (rmx x y) (rmx x' y')
rmx-respects x x' y y' hx hy k = (fst (hx k) + fst (hy k)) , λ n hn →
  qmx-close (seq x n) (seq x' n) (seq y n) (seq y' n) (qeps k)
    (snd (hx k) n (≤-trans (≤-+-r (fst (hx k)) (fst (hy k))) hn))
    (snd (hy k) n (≤-trans (≤-+-l (fst (hx k)) (fst (hy k))) hn))

rmx-zero : rEq (rmx rzero rzero) rzero
rmx-zero = rEq-of-seq (rmx rzero rzero) rzero (λ _ →
  qle-antisymm (qmx qzero qzero) qzero (qmx-le qzero qzero qzero (qle-refl qzero) (qle-refl qzero)) (qmx-ge-l qzero qzero))

rle-rmx-l : (a b : RExpr) → rle a (rmx a b)
rle-rmx-l a b = rle-of-seq-le a (rmx a b) (λ n → qmx-ge-l (seq a n) (seq b n))

rle-rmx-r : (a b : RExpr) → rle b (rmx a b)
rle-rmx-r a b = rle-of-seq-le b (rmx a b) (λ n → qmx-ge-r (seq a n) (seq b n))

rmx-le-add : (a b a1 a2 b1 b2 : RExpr) → rle a (radd a1 a2) → rle b (radd b1 b2) →
  rle (rmx a b) (radd (rmx a1 b1) (rmx a2 b2))
rmx-le-add a b a1 a2 b1 b2 ha hb j = (N1 + N2) , go
  where
  N1 = fst (ha j)
  N2 = fst (hb j)
  go : (n : ℕ) → N1 + N2 ≤ n →
    qle (qsub (qmx (seq a n) (seq b n)) (qadd (qmx (seq a1 n) (seq b1 n)) (qmx (seq a2 n) (seq b2 n)))) (qeps j)
  go n hn = lin env hs (1 ∷ []) 0 0 (q₈ ⊟ (q₆ ⊞ q₇)) q₉ ps refl
    where
    A = seq a n
    B = seq b n
    A1 = seq a1 n
    A2 = seq a2 n
    B1 = seq b1 n
    B2 = seq b2 n
    X1 = qmx A1 B1
    X2 = qmx A2 B2
    env = envR (A ∷ B ∷ A1 ∷ A2 ∷ B1 ∷ B2 ∷ X1 ∷ X2 ∷ qmx A B ∷ qeps j ∷ [])
    hc = (q₀ ⊟ (q₂ ⊞ q₃) , q₉) ∷ (q₁ ⊟ (q₄ ⊞ q₅) , q₉) ∷ (q₂ , q₆) ∷ (q₄ , q₆) ∷ (q₃ , q₇) ∷ (q₅ , q₇) ∷ []
    pc : hypsOK env hc
    pc = snd (ha j) n (≤-trans (≤-+-r N1 N2) hn) , snd (hb j) n (≤-trans (≤-+-l N1 N2) hn) ,
         qmx-ge-l A1 B1 , qmx-ge-r A1 B1 , qmx-ge-l A2 B2 , qmx-ge-r A2 B2 , tt
    w : qle (qmx A B) (qadd (qadd X1 X2) (qeps j))
    w = qmx-le A B (qadd (qadd X1 X2) (qeps j))
      (lin env hc (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ ((q₆ ⊞ q₇) ⊞ q₉) pc refl)
      (lin env hc (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 q₁ ((q₆ ⊞ q₇) ⊞ q₉) pc refl)
    hs = (q₈ , (q₆ ⊞ q₇) ⊞ q₉) ∷ []
    ps : hypsOK env hs
    ps = w , tt

-- ── P2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
prod : MetricOp → MetricOp → MetricOp
prod M N = record
  { X = X M × X N
  ; d = λ p q → rmx (d M (fst p) (fst q)) (d N (snd p) (snd q))
  ; d-self = λ p → rEq-trans (rmx (d M (fst p) (fst p)) (d N (snd p) (snd p))) (rmx rzero rzero) rzero
      (rmx-respects (d M (fst p) (fst p)) rzero (d N (snd p) (snd p)) rzero (d-self M (fst p)) (d-self N (snd p))) rmx-zero
  ; d-symm = λ p q → rmx-respects (d M (fst p) (fst q)) (d M (fst q) (fst p)) (d N (snd p) (snd q)) (d N (snd q) (snd p))
      (d-symm M (fst p) (fst q)) (d-symm N (snd p) (snd q))
  ; d-tri = λ p q r → rmx-le-add (d M (fst p) (fst r)) (d N (snd p) (snd r)) (d M (fst p) (fst q)) (d M (fst q) (fst r))
      (d N (snd p) (snd q)) (d N (snd q) (snd r)) (d-tri M (fst p) (fst q) (fst r)) (d-tri N (snd p) (snd q) (snd r))
  }

prod-eqv-to : (M N : MetricOp) (p q : X M × X N) → eqv (prod M N) p q → eqv M (fst p) (fst q) × eqv N (snd p) (snd q)
prod-eqv-to M N p q h =
  rle-antisymm a rzero (rle-trans a (rmx a b) rzero (rle-rmx-l a b) h') (d-nonneg M (fst p) (fst q)) ,
  rle-antisymm b rzero (rle-trans b (rmx a b) rzero (rle-rmx-r a b) h') (d-nonneg N (snd p) (snd q))
  where
  a = d M (fst p) (fst q)
  b = d N (snd p) (snd q)
  h' : rle (rmx a b) rzero
  h' = rle-of-rEq (rmx a b) rzero h

prod-eqv-from : (M N : MetricOp) (p q : X M × X N) → eqv M (fst p) (fst q) → eqv N (snd p) (snd q) → eqv (prod M N) p q
prod-eqv-from M N p q h1 h2 = rEq-trans (rmx (d M (fst p) (fst q)) (d N (snd p) (snd q))) (rmx rzero rzero) rzero
  (rmx-respects (d M (fst p) (fst q)) rzero (d N (snd p) (snd q)) rzero h1 h2) rmx-zero

UC-fst : (M N : MetricOp) → UC (prod M N) M fst (λ k → k)
UC-fst M N k p q h = rle-trans (d M (fst p) (fst q)) (rmx (d M (fst p) (fst q)) (d N (snd p) (snd q))) (rofQ (qeps k))
  (rle-rmx-l (d M (fst p) (fst q)) (d N (snd p) (snd q))) h

UC-snd : (M N : MetricOp) → UC (prod M N) N snd (λ k → k)
UC-snd M N k p q h = rle-trans (d N (snd p) (snd q)) (rmx (d M (fst p) (fst q)) (d N (snd p) (snd q))) (rofQ (qeps k))
  (rle-rmx-r (d M (fst p) (fst q)) (d N (snd p) (snd q))) h

-- ── P3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
Lip : (M N : MetricOp) → (X M → X N) → QExpr → Set
Lip M N f c = (x y : X M) → rle (d N (f x) (f y)) (rmul (rofQ c) (d M x y))

rle-scale : (a : RExpr) (c : QExpr) (B k : ℕ) → qle qzero c → qle c (qofInt (pow2 B)) →
  rle a (rofQ (qeps (k + B))) → rle (rmul (rofQ c) a) (rofQ (qeps k))
rle-scale a c B k c0 hB h j = fst (h (j + B)) , λ n hn → go n (snd (h (j + B)) n hn)
  where
  P = qofInt (pow2 B)
  go : (n : ℕ) → qle (qsub (seq a n) (qeps (k + B))) (qeps (j + B)) → qle (qsub (qmul c (seq a n)) (qeps k)) (qeps j)
  go n u = lin env hs (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₁ ⊠ q₀) ⊟ q₅) q₆ ps refl
    where
    A = seq a n
    env = envR (A ∷ c ∷ qeps (k + B) ∷ qeps (j + B) ∷ P ∷ qeps k ∷ qeps j ∷ [])
    u' : qle A (qadd (qeps (k + B)) (qeps (j + B)))
    u' = lin env ((q₀ ⊟ q₂ , q₃) ∷ []) (1 ∷ []) 0 0 q₀ (q₂ ⊞ q₃) (u , tt) refl
    hs = (q₀ ⊠ q₁ , (q₂ ⊞ q₃) ⊠ q₁) ∷ (q₁ ⊠ q₂ , q₄ ⊠ q₂) ∷ (q₁ ⊠ q₃ , q₄ ⊠ q₃) ∷ (q₄ ⊠ q₂ , q₅) ∷ (q₄ ⊠ q₃ , q₆) ∷ []
    ps : hypsOK env hs
    ps = qmul-le-mul-of-nonneg A (qadd (qeps (k + B)) (qeps (j + B))) c u' c0 ,
         qmul-le-mul-of-nonneg c P (qeps (k + B)) hB (qeps-nonneg (k + B)) ,
         qmul-le-mul-of-nonneg c P (qeps (j + B)) hB (qeps-nonneg (j + B)) ,
         qle-of-qEq (qmul P (qeps (k + B))) (qeps k) (qpow2-mul-eps B k) ,
         qle-of-qEq (qmul P (qeps (j + B))) (qeps j) (qpow2-mul-eps B j) , tt

Lip-uc : (M N : MetricOp) (f : X M → X N) (c : QExpr) (B : ℕ) → Lip M N f c → qle qzero c →
  qle c (qofInt (pow2 B)) → UC M N f (λ k → k + B)
Lip-uc M N f c B hf c0 hB k x y h = rle-trans (d N (f x) (f y)) (rmul (rofQ c) (d M x y)) (rofQ (qeps k))
  (hf x y) (rle-scale (d M x y) c B k c0 hB h)

rmul-mono-l : (a b : RExpr) (c : QExpr) → qle qzero c → rle a b → rle (rmul (rofQ c) a) (rmul (rofQ c) b)
rmul-mono-l a b c c0 h j = fst (h (j + B)) , λ n hn → go n (snd (h (j + B)) n hn)
  where
  B = fst (qexpr-bound c)
  P = qofInt (pow2 B)
  hB : qle c P
  hB = lin (envR (c ∷ P ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (fst (snd (qexpr-bound c)) , tt) refl
  go : (n : ℕ) → qle (qsub (seq a n) (seq b n)) (qeps (j + B)) →
    qle (qsub (qmul c (seq a n)) (qmul c (seq b n))) (qeps j)
  go n u = lin env hs (1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₂ ⊠ q₀) ⊟ (q₂ ⊠ q₁)) q₅ ps refl
    where
    A = seq a n
    Bn = seq b n
    env = envR (A ∷ Bn ∷ c ∷ qeps (j + B) ∷ P ∷ qeps j ∷ [])
    u' : qle A (qadd Bn (qeps (j + B)))
    u' = lin env ((q₀ ⊟ q₁ , q₃) ∷ []) (1 ∷ []) 0 0 q₀ (q₁ ⊞ q₃) (u , tt) refl
    hs = (q₀ ⊠ q₂ , (q₁ ⊞ q₃) ⊠ q₂) ∷ (q₂ ⊠ q₃ , q₄ ⊠ q₃) ∷ (q₄ ⊠ q₃ , q₅) ∷ []
    ps : hypsOK env hs
    ps = qmul-le-mul-of-nonneg A (qadd Bn (qeps (j + B))) c u' c0 ,
         qmul-le-mul-of-nonneg c P (qeps (j + B)) hB (qeps-nonneg (j + B)) ,
         qle-of-qEq (qmul P (qeps (j + B))) (qeps j) (qpow2-mul-eps B j) , tt

Lip-comp : (M N K : MetricOp) (f : X M → X N) (g : X N → X K) (c c' : QExpr) → Lip M N f c → Lip N K g c' →
  qle qzero c' → Lip M K (λ x → g (f x)) (qmul c' c)
Lip-comp M N K f g c c' hf hg c0' x y =
  rle-trans (d K (g (f x)) (g (f y))) (rmul (rofQ c') (d N (f x) (f y))) (rmul (rofQ (qmul c' c)) (d M x y))
    (hg (f x) (f y))
    (rle-trans (rmul (rofQ c') (d N (f x) (f y))) (rmul (rofQ c') (rmul (rofQ c) (d M x y))) (rmul (rofQ (qmul c' c)) (d M x y))
      (rmul-mono-l (d N (f x) (f y)) (rmul (rofQ c) (d M x y)) c' c0' (hf x y))
      (rle-of-rEq (rmul (rofQ c') (rmul (rofQ c) (d M x y))) (rmul (rofQ (qmul c' c)) (d M x y))
        (rEq-of-seq (rmul (rofQ c') (rmul (rofQ c) (d M x y))) (rmul (rofQ (qmul c' c)) (d M x y))
          (λ n → qEq-symm (qmul (qmul c' c) (seq (d M x y) n)) (qmul c' (qmul c (seq (d M x y) n)))
            (qmul-assoc c' c (seq (d M x y) n))))))
