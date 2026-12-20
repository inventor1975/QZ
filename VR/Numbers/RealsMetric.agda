-- VR.Numbers.RealsMetric — metric spaces (Bishop) on the empty axiom list, step 1.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMetric.lean (curator 2026-12-17 12:39: «Да» on the shape).
--   M1 MetricOp: X, d : X → X → ℝ_VR, d x x ≈ 0, symmetry, triangle (rle); equality DEFINED as d x y ≈ 0;
--      derived: d-nonneg, eqv-refl/symm/trans, d-respects-l
--   M2 |q| = max(q, −q) and its laws; rabs, |x| of a VR real termwise
--   M3 qMetric, equality exactly qEq (qMetric-eqv-to / -from)
--   M4 rMetric, equality exactly rEq (rMetric-eqv-to / -from)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 24 (661a860).
-- Not claimed: [0,1] and products, Cauchy sequences and completeness, uniform continuity, Banach (steps 2–3).
-- Lean's `↔` is two functions here. Every proof tuple handed to a certificate carries its type.
-- --safe --without-K, no postulates.
module VR.Numbers.RealsMetric where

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
open import VR.Numbers.RealsArch using (qEq-of-rEq-rofQ)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- ── M2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
qabs : QExpr → QExpr
qabs q = qmx q (qneg q)

qabs-ge : (q : QExpr) → qle q (qabs q)
qabs-ge q = qmx-ge-l q (qneg q)

qabs-ge-neg : (q : QExpr) → qle (qneg q) (qabs q)
qabs-ge-neg q = qmx-ge-r q (qneg q)

qabs-le : (q c : QExpr) → qle q c → qle (qneg q) c → qle (qabs q) c
qabs-le q c h1 h2 = qmx-le q (qneg q) c h1 h2

qabs-nonneg : (q : QExpr) → qle qzero (qabs q)
qabs-nonneg q = lin env hs (1 ∷ 1 ∷ []) 1 0 pzero q₁ ps refl
  where
  env = envR (q ∷ qabs q ∷ [])
  hs = (q₀ , q₁) ∷ (⊟ q₀ , q₁) ∷ []
  ps : hypsOK env hs
  ps = qabs-ge q , qabs-ge-neg q , tt

qabs-respects : (a b : QExpr) → qEq a b → qEq (qabs a) (qabs b)
qabs-respects a b h = qle-antisymm (qabs a) (qabs b) (half a b ab ba) (half b a ba ab)
  where
  ab = qle-of-qEq a b h
  ba = qle-of-qEq b a (qEq-symm a b h)
  half : (u v : QExpr) → qle u v → qle v u → qle (qabs u) (qabs v)
  half u v uv vu = qabs-le u (qabs v)
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ q₂ ps refl)
    (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₀) q₂ ps refl)
    where
    env = envR (u ∷ v ∷ qabs v ∷ [])
    hs = (q₀ , q₁) ∷ (q₁ , q₀) ∷ (q₁ , q₂) ∷ (⊟ q₁ , q₂) ∷ []
    ps : hypsOK env hs
    ps = uv , vu , qabs-ge v , qabs-ge-neg v , tt

qabs-neg : (q : QExpr) → qEq (qabs (qneg q)) (qabs q)
qabs-neg q = qle-antisymm (qabs (qneg q)) (qabs q)
  (qabs-le (qneg q) (qabs q) (qabs-ge-neg q)
    (lin e1 ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 (⊟ (⊟ q₀)) q₁ (qabs-ge q , tt) refl))
  (qabs-le q (qabs (qneg q))
    (lin e2 ((⊟ (⊟ q₀) , q₁) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (qabs-ge-neg (qneg q) , tt) refl)
    (qabs-ge (qneg q)))
  where
  e1 = envR (q ∷ qabs q ∷ [])
  e2 = envR (q ∷ qabs (qneg q) ∷ [])

qabs-add : (a b : QExpr) → qle (qabs (qadd a b)) (qadd (qabs a) (qabs b))
qabs-add a b = qabs-le (qadd a b) (qadd (qabs a) (qabs b))
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₁) (q₂ ⊞ q₃) ps refl)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ (q₀ ⊞ q₁)) (q₂ ⊞ q₃) ps refl)
  where
  env = envR (a ∷ b ∷ qabs a ∷ qabs b ∷ [])
  hs = (q₀ , q₂) ∷ (⊟ q₀ , q₂) ∷ (q₁ , q₃) ∷ (⊟ q₁ , q₃) ∷ []
  ps : hypsOK env hs
  ps = qabs-ge a , qabs-ge-neg a , qabs-ge b , qabs-ge-neg b , tt

qabs-close : (a b e : QExpr) → qclose a b e → qclose (qabs a) (qabs b) e
qabs-close a b e (h1 , h2) =
  lin env hs (1 ∷ 0 ∷ []) 0 0 (q₂ ⊟ q₃) q₄ ps refl ,
  lin env hs (0 ∷ 1 ∷ []) 0 0 (⊟ q₄) (q₂ ⊟ q₃) ps refl
  where
  env = envR (a ∷ b ∷ qabs a ∷ qabs b ∷ e ∷ [])
  hc = ((q₀ ⊟ q₁) , q₄) ∷ (⊟ q₄ , (q₀ ⊟ q₁)) ∷ (q₀ , q₂) ∷ (⊟ q₀ , q₂) ∷ (q₁ , q₃) ∷ (⊟ q₁ , q₃) ∷ []
  pc : hypsOK env hc
  pc = h1 , h2 , qabs-ge a , qabs-ge-neg a , qabs-ge b , qabs-ge-neg b , tt
  u : qle (qabs a) (qadd (qabs b) e)
  u = qabs-le a (qadd (qabs b) e)
    (lin env hc (1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ (q₃ ⊞ q₄) pc refl)
    (lin env hc (0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₀) (q₃ ⊞ q₄) pc refl)
  v : qle (qabs b) (qadd (qabs a) e)
  v = qabs-le b (qadd (qabs a) e)
    (lin env hc (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 q₁ (q₂ ⊞ q₄) pc refl)
    (lin env hc (1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 (⊟ q₁) (q₂ ⊞ q₄) pc refl)
  hs = (q₂ , q₃ ⊞ q₄) ∷ (q₃ , q₂ ⊞ q₄) ∷ []
  ps : hypsOK env hs
  ps = u , v , tt

qabs-zero-of : (q : QExpr) → qEq q qzero → qEq (qabs q) qzero
qabs-zero-of q h = qle-antisymm (qabs q) qzero
  (qabs-le q qzero (qle-of-qEq q qzero h)
    (lin (envR (q ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 0 (⊟ q₀) pzero (qle-of-qEq qzero q (qEq-symm q qzero h) , tt) refl))
  (qabs-nonneg q)

zero-of-qabs : (q : QExpr) → qEq (qabs q) qzero → qEq q qzero
zero-of-qabs q h = qle-antisymm q qzero
  (lin env hs (1 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ pzero ps refl)
  (lin env hs (0 ∷ 1 ∷ 1 ∷ []) 0 0 pzero q₀ ps refl)
  where
  env = envR (q ∷ qabs q ∷ [])
  hs = (q₀ , q₁) ∷ (q₁ , pzero) ∷ (⊟ q₀ , q₁) ∷ []
  ps : hypsOK env hs
  ps = qabs-ge q , qle-of-qEq (qabs q) qzero h , qabs-ge-neg q , tt

rabs : RExpr → RExpr
rabs x = rexpr (λ n → qabs (seq x n))
  (λ k → fst (cauchy x k) , λ m n hm hn → qabs-close (seq x m) (seq x n) (qeps k) (snd (cauchy x k) m n hm hn))

rle-of-seq-le : (x y : RExpr) → ((n : ℕ) → qle (seq x n) (seq y n)) → rle x y
rle-of-seq-le x y h k = 0 , λ n _ →
  lin (envR (seq x n ∷ seq y n ∷ qeps k ∷ [])) ((q₀ , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂
    (h n , qeps-nonneg k , tt) refl

rle-half : (a : RExpr) → rle rzero (radd a a) → rle rzero a
rle-half a h k = fst (h k) , λ n hn →
  lin (envR (seq a n ∷ qeps k ∷ [])) ((pzero ⊟ (q₀ ⊞ q₀) , q₁) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 1 0 (pzero ⊟ q₀) q₁
    (snd (h k) n hn , qeps-nonneg k , tt) refl

-- ── M1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
record MetricOp : Set₁ where
  field
    X : Set
    d : X → X → RExpr
    d-self : (x : X) → rEq (d x x) rzero
    d-symm : (x y : X) → rEq (d x y) (d y x)
    d-tri : (x y z : X) → rle (d x z) (radd (d x y) (d y z))

rle-drop-zero : (a b c : RExpr) → rEq a rzero → rle b (radd a c) → rle b c
rle-drop-zero a b c ha h = rle-respects b b (radd a c) c (rEq-refl b)
  (rEq-trans (radd a c) (radd rzero c) c (radd-respects a rzero c c ha (rEq-refl c)) (rzero-add c)) h

module _ (M : MetricOp) where
  open MetricOp M

  eqv : X → X → Set
  eqv x y = rEq (d x y) rzero

  d-nonneg : (x y : X) → rle rzero (d x y)
  d-nonneg x y = rle-half (d x y) (rle-respects (d x x) rzero (radd (d x y) (d y x)) (radd (d x y) (d x y))
    (d-self x) (radd-respects (d x y) (d x y) (d y x) (d x y) (rEq-refl (d x y)) (d-symm y x)) (d-tri x y x))

  eqv-refl : (x : X) → eqv x x
  eqv-refl x = d-self x

  eqv-symm : (x y : X) → eqv x y → eqv y x
  eqv-symm x y h = rEq-trans (d y x) (d x y) rzero (d-symm y x) h

  eqv-trans : (x y z : X) → eqv x y → eqv y z → eqv x z
  eqv-trans x y z hxy hyz = rle-antisymm (d x z) rzero h1 (d-nonneg x z)
    where
    h1 : rle (d x z) rzero
    h1 = rle-respects (d x z) (d x z) (radd (d x y) (d y z)) rzero (rEq-refl (d x z))
      (rEq-trans (radd (d x y) (d y z)) (radd rzero rzero) rzero (radd-respects (d x y) rzero (d y z) rzero hxy hyz)
        (radd-zero rzero)) (d-tri x y z)

  d-respects-l : (x x' y : X) → eqv x x' → rEq (d x y) (d x' y)
  d-respects-l x x' y h = rle-antisymm (d x y) (d x' y)
    (rle-drop-zero (d x x') (d x y) (d x' y) h (d-tri x x' y))
    (rle-drop-zero (d x' x) (d x' y) (d x y) (eqv-symm x x' h) (d-tri x' x y))

-- ── M3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
negsub : (a b : QExpr) → qEq (qsub a b) (qneg (qsub b a))
negsub a b = qle-antisymm (qsub a b) (qneg (qsub b a))
  (lin env [] [] 0 0 (q₀ ⊟ q₁) (⊟ (q₁ ⊟ q₀)) tt refl)
  (lin env [] [] 0 0 (⊟ (q₁ ⊟ q₀)) (q₀ ⊟ q₁) tt refl)
  where
  env = envR (a ∷ b ∷ [])

tri-q : (a b c : QExpr) → qle (qabs (qsub a c)) (qadd (qabs (qsub a b)) (qabs (qsub b c)))
tri-q a b c = qabs-le (qsub a c) (qadd (qabs (qsub a b)) (qabs (qsub b c)))
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₂) (q₃ ⊞ q₄) ps refl)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ (q₀ ⊟ q₂)) (q₃ ⊞ q₄) ps refl)
  where
  env = envR (a ∷ b ∷ c ∷ qabs (qsub a b) ∷ qabs (qsub b c) ∷ [])
  hs = (q₀ ⊟ q₁ , q₃) ∷ (⊟ (q₀ ⊟ q₁) , q₃) ∷ (q₁ ⊟ q₂ , q₄) ∷ (⊟ (q₁ ⊟ q₂) , q₄) ∷ []
  ps : hypsOK env hs
  ps = qabs-ge (qsub a b) , qabs-ge-neg (qsub a b) , qabs-ge (qsub b c) , qabs-ge-neg (qsub b c) , tt

qMetric : MetricOp
qMetric = record
  { X = QExpr
  ; d = λ x y → rofQ (qabs (qsub x y))
  ; d-self = λ x → rEq-of-seq (rofQ (qabs (qsub x x))) rzero (λ _ → qabs-zero-of (qsub x x) (qadd-neg x))
  ; d-symm = λ x y → rEq-of-seq (rofQ (qabs (qsub x y))) (rofQ (qabs (qsub y x))) (λ _ →
      qEq-trans (qabs (qsub x y)) (qabs (qneg (qsub y x))) (qabs (qsub y x))
        (qabs-respects (qsub x y) (qneg (qsub y x)) (negsub x y)) (qabs-neg (qsub y x)))
  ; d-tri = λ x y z → rle-of-seq-le (rofQ (qabs (qsub x z))) (radd (rofQ (qabs (qsub x y))) (rofQ (qabs (qsub y z))))
      (λ _ → tri-q x y z)
  }

qMetric-eqv-to : (x y : QExpr) → eqv qMetric x y → qEq x y
qMetric-eqv-to x y h = qle-antisymm x y
  (lin env ((q₀ ⊟ q₁ , pzero) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (qle-of-qEq (qsub x y) qzero e , tt) refl)
  (lin env ((pzero , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 q₁ q₀ (qle-of-qEq qzero (qsub x y) (qEq-symm (qsub x y) qzero e) , tt) refl)
  where
  env = envR (x ∷ y ∷ [])
  e = zero-of-qabs (qsub x y) (qEq-of-rEq-rofQ (qabs (qsub x y)) qzero h)

qMetric-eqv-from : (x y : QExpr) → qEq x y → eqv qMetric x y
qMetric-eqv-from x y h = rEq-of-seq (rofQ (qabs (qsub x y))) rzero (λ _ → qabs-zero-of (qsub x y) e)
  where
  env = envR (x ∷ y ∷ [])
  e : qEq (qsub x y) qzero
  e = qle-antisymm (qsub x y) qzero
    (lin env ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₁) pzero (qle-of-qEq x y h , tt) refl)
    (lin env ((q₁ , q₀) ∷ []) (1 ∷ []) 0 0 pzero (q₀ ⊟ q₁) (qle-of-qEq y x (qEq-symm x y h) , tt) refl)

-- ── M4 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
rMetric : MetricOp
rMetric = record
  { X = RExpr
  ; d = λ x y → rabs (radd x (rneg y))
  ; d-self = λ x → rEq-of-seq (rabs (radd x (rneg x))) rzero (λ n → qabs-zero-of (qsub (seq x n) (seq x n)) (qadd-neg (seq x n)))
  ; d-symm = λ x y → rEq-of-seq (rabs (radd x (rneg y))) (rabs (radd y (rneg x))) (λ n →
      qEq-trans (qabs (qsub (seq x n) (seq y n))) (qabs (qneg (qsub (seq y n) (seq x n)))) (qabs (qsub (seq y n) (seq x n)))
        (qabs-respects (qsub (seq x n) (seq y n)) (qneg (qsub (seq y n) (seq x n))) (negsub (seq x n) (seq y n)))
        (qabs-neg (qsub (seq y n) (seq x n))))
  ; d-tri = λ x y z → rle-of-seq-le (rabs (radd x (rneg z))) (radd (rabs (radd x (rneg y))) (rabs (radd y (rneg z))))
      (λ n → tri-q (seq x n) (seq y n) (seq z n))
  }

rMetric-eqv-to : (x y : RExpr) → eqv rMetric x y → rEq x y
rMetric-eqv-to x y h k = fst (h k) , λ n hn → go n (fst (snd (h k) n hn))
  where
  go : (n : ℕ) → qle (qsub (qabs (qsub (seq x n) (seq y n))) qzero) (qeps k) → qclose (seq x n) (seq y n) (qeps k)
  go n c1 = lin env hs (1 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ ps refl , lin env hs (1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁) ps refl
    where
    a = seq x n
    b = seq y n
    env = envR (a ∷ b ∷ qabs (qsub a b) ∷ qeps k ∷ [])
    hs = (q₂ ⊟ pzero , q₃) ∷ (q₀ ⊟ q₁ , q₂) ∷ (⊟ (q₀ ⊟ q₁) , q₂) ∷ []
    ps : hypsOK env hs
    ps = c1 , qabs-ge (qsub a b) , qabs-ge-neg (qsub a b) , tt

rMetric-eqv-from : (x y : RExpr) → rEq x y → eqv rMetric x y
rMetric-eqv-from x y h k = fst (h k) , λ n hn → go n (snd (h k) n hn)
  where
  go : (n : ℕ) → qclose (seq x n) (seq y n) (qeps k) → qclose (qabs (qsub (seq x n) (seq y n))) qzero (qeps k)
  go n (c1 , c2) = lin env hs (1 ∷ 0 ∷ 0 ∷ []) 0 0 (q₂ ⊟ pzero) q₃ ps refl , lin env hs (0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₂ ⊟ pzero) ps refl
    where
    a = seq x n
    b = seq y n
    env = envR (a ∷ b ∷ qabs (qsub a b) ∷ qeps k ∷ [])
    u : qle (qabs (qsub a b)) (qeps k)
    u = qabs-le (qsub a b) (qeps k) c1
      (lin env ((⊟ q₃ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (⊟ (q₀ ⊟ q₁)) q₃ (c2 , tt) refl)
    hs = (q₂ , q₃) ∷ (pzero , q₂) ∷ (pzero , q₃) ∷ []
    ps : hypsOK env hs
    ps = u , qabs-nonneg (qsub a b) , qeps-nonneg k , tt
