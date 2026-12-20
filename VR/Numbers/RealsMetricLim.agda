-- VR.Numbers.RealsMetricLim — metric spaces on the empty axiom list, step 2.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMetricLim.lean (curator 2026-12-17 12:48: «Ок, строй»).
--   S1 sub, unitQ   S2 MLim, MCauchy (Lean: IsLim, IsCauchy — renamed: RealsComplete has its own IsLim),
--   rEq-zero-of-small, lim-unique, cauchy-of-lim   S3 rcauchy-of-metric, rMetric-complete (moduli as data)
--   S4 UC, UC-comp, UC-respects, UC-cauchy
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 25 (68ca672).
-- Not claimed: products, Lipschitz, Banach (step 3); completeness of ℝ_VR without inner moduli; completeness of ℚ.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsMetricLim where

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
open import VR.Numbers.RealsComplete using (RCauchySeq; reals-complete)
open import VR.Numbers.RealsMetric

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open MetricOp

-- ── rle against rational bounds ──────────────────────────────────────────────────────────────────────────────────
rle-rofQ : (a b : QExpr) → qle a b → rle (rofQ a) (rofQ b)
rle-rofQ a b h = rle-of-seq-le (rofQ a) (rofQ b) (λ _ → h)

rzero-le-eps : (k : ℕ) → rle rzero (rofQ (qeps k))
rzero-le-eps k = rle-rofQ qzero (qeps k) (qeps-nonneg k)

rle-add-q : (a b : RExpr) (e1 e2 : QExpr) → rle a (rofQ e1) → rle b (rofQ e2) → rle (radd a b) (rofQ (qadd e1 e2))
rle-add-q a b e1 e2 ha hb j = (N1 + N2) , go
  where
  N1 = fst (ha (suc j))
  N2 = fst (hb (suc j))
  go : (n : ℕ) → N1 + N2 ≤ n → qle (qsub (qadd (seq a n) (seq b n)) (qadd e1 e2)) (qeps j)
  go n hn = lin env hs (1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊟ (q₂ ⊞ q₃)) q₅ ps refl
    where
    env = envR (seq a n ∷ seq b n ∷ e1 ∷ e2 ∷ qeps (suc j) ∷ qeps j ∷ [])
    hs = (q₀ ⊟ q₂ , q₄) ∷ (q₁ ⊟ q₃ , q₄) ∷ (q₄ ⊞ q₄ , q₅) ∷ []
    ps : hypsOK env hs
    ps = snd (ha (suc j)) n (≤-trans (≤-+-r N1 N2) hn) , snd (hb (suc j)) n (≤-trans (≤-+-l N1 N2) hn) ,
         qle-of-qEq (qadd (qeps (suc j)) (qeps (suc j))) (qeps j) (qeps-succ-add j) , tt

-- the key lemma
rEq-zero-of-small : (a : RExpr) → rle rzero a → ((k : ℕ) → rle a (rofQ (qeps k))) → rEq a rzero
rEq-zero-of-small a h0 h = rle-antisymm a rzero h1 h0
  where
  h1 : rle a rzero
  h1 j = fst (h (suc j) (suc j)) , λ n hn →
    lin (envR (seq a n ∷ qeps (suc j) ∷ qeps j ∷ [])) ((q₀ ⊟ q₁ , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (q₀ ⊟ pzero) q₂
      (snd (h (suc j) (suc j)) n hn , qle-of-qEq (qadd (qeps (suc j)) (qeps (suc j))) (qeps j) (qeps-succ-add j) , tt) refl

rle-two-halves : (a b : RExpr) (k : ℕ) → rle a (rofQ (qeps (suc k))) → rle b (rofQ (qeps (suc k))) →
  rle (radd a b) (rofQ (qeps k))
rle-two-halves a b k ha hb = rle-trans (radd a b) (rofQ (qadd (qeps (suc k)) (qeps (suc k)))) (rofQ (qeps k))
  (rle-add-q a b (qeps (suc k)) (qeps (suc k)) ha hb)
  (rle-rofQ (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)))

-- ── S1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
sub : (M : MetricOp) → (X M → Set) → MetricOp
sub M P = record
  { X = Σ (X M) P
  ; d = λ a b → d M (fst a) (fst b)
  ; d-self = λ a → d-self M (fst a)
  ; d-symm = λ a b → d-symm M (fst a) (fst b)
  ; d-tri = λ a b c → d-tri M (fst a) (fst b) (fst c)
  }

unitQ : MetricOp
unitQ = sub qMetric inUnit

-- ── S2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
MLim : (M : MetricOp) → (ℕ → X M) → X M → Set
MLim M s L = (k : ℕ) → Σ ℕ (λ I → (i : ℕ) → I ≤ i → rle (d M (s i) L) (rofQ (qeps k)))

MCauchy : (M : MetricOp) → (ℕ → X M) → Set
MCauchy M s = (k : ℕ) → Σ ℕ (λ I → (i j : ℕ) → I ≤ i → I ≤ j → rle (d M (s i) (s j)) (rofQ (qeps k)))

lim-unique : (M : MetricOp) (s : ℕ → X M) (L L' : X M) → MLim M s L → MLim M s L' → eqv M L L'
lim-unique M s L L' h h' = rEq-zero-of-small (d M L L') (d-nonneg M L L') go
  where
  go : (k : ℕ) → rle (d M L L') (rofQ (qeps k))
  go k = rle-trans (d M L L') (radd (d M L si) (d M si L')) (rofQ (qeps k)) (d-tri M L si L')
    (rle-two-halves (d M L si) (d M si L') k a' b)
    where
    I1 = fst (h (suc k))
    I2 = fst (h' (suc k))
    si = s (I1 + I2)
    a = snd (h (suc k)) (I1 + I2) (≤-+-r I1 I2)
    b = snd (h' (suc k)) (I1 + I2) (≤-+-l I1 I2)
    a' = rle-respects (d M si L) (d M L si) (rofQ (qeps (suc k))) (rofQ (qeps (suc k))) (d-symm M si L)
      (rEq-refl (rofQ (qeps (suc k)))) a

cauchy-of-lim : (M : MetricOp) (s : ℕ → X M) (L : X M) → MLim M s L → MCauchy M s
cauchy-of-lim M s L h k = I , λ i j hi hj →
  rle-trans (d M (s i) (s j)) (radd (d M (s i) L) (d M L (s j))) (rofQ (qeps k)) (d-tri M (s i) L (s j))
    (rle-two-halves (d M (s i) L) (d M L (s j)) k (snd (h (suc k)) i hi)
      (rle-respects (d M (s j) L) (d M L (s j)) (rofQ (qeps (suc k))) (rofQ (qeps (suc k))) (d-symm M (s j) L)
        (rEq-refl (rofQ (qeps (suc k)))) (snd (h (suc k)) j hj)))
  where
  I = fst (h (suc k))

-- ── S4 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
UC : (M N : MetricOp) → (X M → X N) → (ℕ → ℕ) → Set
UC M N f ω = (k : ℕ) (x y : X M) → rle (d M x y) (rofQ (qeps (ω k))) → rle (d N (f x) (f y)) (rofQ (qeps k))

UC-comp : (M N P : MetricOp) (f : X M → X N) (g : X N → X P) (ωf ωg : ℕ → ℕ) → UC M N f ωf → UC N P g ωg →
  UC M P (λ x → g (f x)) (λ k → ωf (ωg k))
UC-comp M N P f g ωf ωg hf hg k x y h = hg k (f x) (f y) (hf (ωg k) x y h)

UC-respects : (M N : MetricOp) (f : X M → X N) (ω : ℕ → ℕ) → UC M N f ω → (x y : X M) → eqv M x y → eqv N (f x) (f y)
UC-respects M N f ω hf x y h = rEq-zero-of-small (d N (f x) (f y)) (d-nonneg N (f x) (f y)) (λ k → hf k x y
  (rle-trans (d M x y) rzero (rofQ (qeps (ω k))) (rle-of-rEq (d M x y) rzero h) (rzero-le-eps (ω k))))

UC-cauchy : (M N : MetricOp) (f : X M → X N) (ω : ℕ → ℕ) → UC M N f ω → (s : ℕ → X M) → MCauchy M s →
  MCauchy N (λ i → f (s i))
UC-cauchy M N f ω hf s hs k = fst (hs (ω k)) , λ i j hi hj → hf k (s i) (s j) (snd (hs (ω k)) i j hi hj)

-- ── S3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
rcauchy-of-metric : (s : ℕ → RExpr) (μ : ℕ → ℕ → ℕ) →
  ((i k m n : ℕ) → μ i k ≤ m → μ i k ≤ n → qclose (seq (s i) m) (seq (s i) n) (qeps k)) →
  (ν : ℕ → ℕ) → ((k : ℕ) → ν k ≤ ν (suc k)) →
  ((k i j : ℕ) → ν k ≤ i → ν k ≤ j → rle (d rMetric (s i) (s j)) (rofQ (qeps k))) → RCauchySeq
rcauchy-of-metric s μ hμ ν ν-mono hν = record
  { x = s ; μ = μ ; hμ = hμ ; ν = λ k → ν (suc k) ; ν-mono = λ k → ν-mono (suc k) ; hν = hν' }
  where
  hν' : (k i j : ℕ) → ν (suc k) ≤ i → ν (suc k) ≤ j →
    Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (seq (s i) n) (seq (s j) n) (qeps k))
  hν' k i j hi hj = fst (hν (suc k) i j hi hj (suc k)) , λ n hn → go n (snd (hν (suc k) i j hi hj (suc k)) n hn)
    where
    go : (n : ℕ) → qle (qsub (qabs (qsub (seq (s i) n) (seq (s j) n))) (qeps (suc k))) (qeps (suc k)) →
      qclose (seq (s i) n) (seq (s j) n) (qeps k)
    go n h1 = lin env hs (1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₄ ps refl ,
              lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₄) (q₀ ⊟ q₁) ps refl
      where
      a = seq (s i) n
      b = seq (s j) n
      env = envR (a ∷ b ∷ qabs (qsub a b) ∷ qeps (suc k) ∷ qeps k ∷ [])
      hs = (q₂ ⊟ q₃ , q₃) ∷ (q₀ ⊟ q₁ , q₂) ∷ (⊟ (q₀ ⊟ q₁) , q₂) ∷ (q₃ ⊞ q₃ , q₄) ∷ []
      ps : hypsOK env hs
      ps = h1 , qabs-ge (qsub a b) , qabs-ge-neg (qsub a b) ,
           qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k) , tt

rMetric-complete : (s : ℕ → RExpr) (μ : ℕ → ℕ → ℕ) →
  (hμ : (i k m n : ℕ) → μ i k ≤ m → μ i k ≤ n → qclose (seq (s i) m) (seq (s i) n) (qeps k)) →
  (ν : ℕ → ℕ) → (ν-mono : (k : ℕ) → ν k ≤ ν (suc k)) →
  (hν : (k i j : ℕ) → ν k ≤ i → ν k ≤ j → rle (d rMetric (s i) (s j)) (rofQ (qeps k))) →
  Σ RExpr (λ L → MLim rMetric s L)
rMetric-complete s μ hμ ν ν-mono hν = L , λ k → fst (hL k) , λ i hi j →
  fst (snd (hL k) i hi) , λ n hn → go k i n j (snd (snd (hL k) i hi) n hn)
  where
  RC = reals-complete (rcauchy-of-metric s μ hμ ν ν-mono hν)
  L = fst RC
  hL = fst (snd RC)
  go : (k i n j : ℕ) → qclose (seq (s i) n) (seq L n) (qeps k) →
    qle (qsub (qabs (qsub (seq (s i) n) (seq L n))) (qeps k)) (qeps j)
  go k i n j (c1 , c2) = lin env hs (1 ∷ 1 ∷ []) 0 0 (q₂ ⊟ q₃) q₄ ps refl
    where
    a = seq (s i) n
    b = seq L n
    env = envR (a ∷ b ∷ qabs (qsub a b) ∷ qeps k ∷ qeps j ∷ [])
    u : qle (qabs (qsub a b)) (qeps k)
    u = qabs-le (qsub a b) (qeps k) c1 (lin env ((⊟ q₃ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (⊟ (q₀ ⊟ q₁)) q₃ (c2 , tt) refl)
    hs = (q₂ , q₃) ∷ (pzero , q₄) ∷ []
    ps : hypsOK env hs
    ps = u , qeps-nonneg j , tt
