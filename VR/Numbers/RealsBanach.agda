-- VR.Numbers.RealsBanach — metric spaces on [], step 3: reals with their modulus as data, completeness, Banach.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsBanach.lean (curator 2026-12-17 12:57: «идем твоим курсом», path 2).
--   B1 RMod, toR, RMod-ofQ, rModMetric   B2 Complete, lim-hmod, rMod-complete
--   B3 Contr (contraction by ½ without multiplication), iter, iter-step, iter-tail   B4 banach (with zero-of-le-half)
-- A DIFFERENCE OF THE TWINS, said: in this Agda library RExpr's modulus is already DATA (a Σ), not a Prop, so here
-- ℝ_VR itself would be Complete; RMod mirrors the Lean layer so that the two statements correspond one to one.
-- The Cauchy modulus is written ss k + E (Lean: k + 2 + E, the same number; ss k = suc (suc k) reduces).
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 26 (7e5a223).
-- Not claimed: a general c < 1; products and Lipschitz maps.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsBanach where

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
open import VR.Numbers.RealsComplete using (RCauchySeq; module Lim; ss; rc-three-eps; rc-qeps-anti)
open import VR.Numbers.ZExp using (le-ex)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open MetricOp

-- ── the limit read in the metric of VR's reals ───────────────────────────────────────────────────────────────────
rMetric-isLim-of : (S : RCauchySeq) (L : RExpr) → Lim.IsLim S L → MLim rMetric (RCauchySeq.x S) L
rMetric-isLim-of S L h k = fst (h k) , λ i hi j → fst (snd (h k) i hi) , λ n hn → go i n j (snd (snd (h k) i hi) n hn)
  where
  go : (i n j : ℕ) → qclose (seq (RCauchySeq.x S i) n) (seq L n) (qeps k) →
    qle (qsub (qabs (qsub (seq (RCauchySeq.x S i) n) (seq L n))) (qeps k)) (qeps j)
  go i n j (c1 , c2) = lin env hs (1 ∷ 1 ∷ []) 0 0 (q₂ ⊟ q₃) q₄ ps refl
    where
    a = seq (RCauchySeq.x S i) n
    b = seq L n
    env = envR (a ∷ b ∷ qabs (qsub a b) ∷ qeps k ∷ qeps j ∷ [])
    u : qle (qabs (qsub a b)) (qeps k)
    u = qabs-le (qsub a b) (qeps k) c1 (lin env ((⊟ q₃ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (⊟ (q₀ ⊟ q₁)) q₃ (c2 , tt) refl)
    hs = (q₂ , q₃) ∷ (pzero , q₄) ∷ []
    ps : hypsOK env hs
    ps = u , qeps-nonneg j , tt

-- ── B1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
record RMod : Set where
  constructor rmod
  field
    mseq : ℕ → QExpr
    μ : ℕ → ℕ
    hμ : (k m n : ℕ) → μ k ≤ m → μ k ≤ n → qclose (mseq m) (mseq n) (qeps k)
open RMod public

toR : RMod → RExpr
toR x = rexpr (mseq x) (λ k → μ x k , hμ x k)

RMod-ofQ : QExpr → RMod
RMod-ofQ q = rmod (λ _ → q) (λ _ → 0) (λ k _ _ _ _ → qclose-refl q (qeps k) (qeps-nonneg k))

rModMetric : MetricOp
rModMetric = record
  { X = RMod
  ; d = λ x y → d rMetric (toR x) (toR y)
  ; d-self = λ x → d-self rMetric (toR x)
  ; d-symm = λ x y → d-symm rMetric (toR x) (toR y)
  ; d-tri = λ x y z → d-tri rMetric (toR x) (toR y) (toR z)
  }

-- ── B2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
Complete : MetricOp → Set
Complete M = (s : ℕ → X M) (ν : ℕ → ℕ) → ((k : ℕ) → ν k ≤ ν (suc k)) →
  ((k i j : ℕ) → ν k ≤ i → ν k ≤ j → rle (d M (s i) (s j)) (rofQ (qeps k))) → Σ (X M) (λ L → MLim M s L)

lim-hmod : (S : RCauchySeq) (k m n : ℕ) → k ≤ m → k ≤ n →
  qclose (Lim.lim-seq S m) (Lim.lim-seq S n) (qeps k)
lim-hmod S k = snd (Lim.lim-cauchy S k)

rmod-seq : (s : ℕ → RMod) (ν : ℕ → ℕ) → ((k : ℕ) → ν k ≤ ν (suc k)) →
  ((k i j : ℕ) → ν k ≤ i → ν k ≤ j → rle (d rModMetric (s i) (s j)) (rofQ (qeps k))) → RCauchySeq
rmod-seq s ν hm hν = rcauchy-of-metric (λ i → toR (s i)) (λ i k → μ (s i) k) (λ i k m n h1 h2 → hμ (s i) k m n h1 h2) ν hm hν

rMod-complete : Complete rModMetric
rMod-complete s ν hm hν = rmod (Lim.lim-seq S) (λ k → k) (lim-hmod S) ,
  rMetric-isLim-of S (Lim.lim S) (Lim.lim-isLim S)
  where
  S = rmod-seq s ν hm hν

-- ── B3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
rle-half-of : (a : RExpr) (c : QExpr) → rle (radd a a) (rofQ (qadd c c)) → rle a (rofQ c)
rle-half-of a c h j = fst (h j) , λ n hn →
  lin (envR (seq a n ∷ c ∷ qeps j ∷ [])) (((q₀ ⊞ q₀) ⊟ (q₁ ⊞ q₁) , q₂) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 1 0 (q₀ ⊟ q₁) q₂
    (snd (h j) n hn , qeps-nonneg j , tt) refl

Contr : (M : MetricOp) → (X M → X M) → Set
Contr M f = (x y : X M) → rle (radd (d M (f x) (f y)) (d M (f x) (f y))) (d M x y)

iter : (M : MetricOp) → (X M → X M) → X M → ℕ → X M
iter M f x0 zero = x0
iter M f x0 (suc n) = f (iter M f x0 n)

eps-P-split : (P : QExpr) → qle qzero P → (n : ℕ) →
  qEq (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P))
eps-P-split P p0 n = qle-antisymm (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P))
  (lin env hs (0 ∷ 1 ∷ []) 0 0 (q₀ ⊠ q₂) ((q₁ ⊠ q₂) ⊞ (q₁ ⊠ q₂)) ps refl)
  (lin env hs (1 ∷ 0 ∷ []) 0 0 ((q₁ ⊠ q₂) ⊞ (q₁ ⊠ q₂)) (q₀ ⊠ q₂) ps refl)
  where
  e = qeps-succ-add n
  env = envR (qeps n ∷ qeps (suc n) ∷ P ∷ [])
  _⊠_ = pmul
  hs = ((q₁ ⊞ q₁) ⊠ q₂ , q₀ ⊠ q₂) ∷ (q₀ ⊠ q₂ , (q₁ ⊞ q₁) ⊠ q₂) ∷ []
  ps : hypsOK env hs
  ps = qmul-le-mul-of-nonneg (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) P
         (qle-of-qEq (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) e) p0 ,
       qmul-le-mul-of-nonneg (qeps n) (qadd (qeps (suc n)) (qeps (suc n))) P
         (qle-of-qEq (qeps n) (qadd (qeps (suc n)) (qeps (suc n))) (qEq-symm (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) e)) p0 ,
       tt

module _ (M : MetricOp) (f : X M → X M) (hf : Contr M f) (x0 : X M) (P : QExpr) (p0 : qle qzero P)
         (h0 : rle (d M x0 (f x0)) (rofQ P)) where

  it : ℕ → X M
  it = iter M f x0

  iter-step : (n : ℕ) → rle (d M (it n) (it (suc n))) (rofQ (qmul (qeps n) P))
  iter-step zero = rle-trans (d M x0 (f x0)) (rofQ P) (rofQ (qmul (qeps zero) P)) h0
    (rle-rofQ P (qmul (qeps zero) P) (lin (envR (P ∷ [])) [] [] 0 0 q₀ (pone ⊠' q₀) tt refl))
    where
    _⊠'_ = pmul
  iter-step (suc n) = rle-half-of (d M (it (suc n)) (it (suc (suc n)))) (qmul (qeps (suc n)) P)
    (rle-trans (radd (d M (it (suc n)) (it (suc (suc n)))) (d M (it (suc n)) (it (suc (suc n)))))
      (d M (it n) (it (suc n))) (rofQ (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)))
      (hf (it n) (it (suc n)))
      (rle-trans (d M (it n) (it (suc n))) (rofQ (qmul (qeps n) P)) (rofQ (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)))
        (iter-step n) (rle-rofQ (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)) (qle-of-qEq (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)) (eps-P-split P p0 n)))))

  two : ℕ → QExpr
  two n = qadd (qmul (qeps n) P) (qmul (qeps n) P)

  iter-tail : (m n : ℕ) → rle (d M (it n) (it (n + m))) (rofQ (two n))
  iter-tail zero n = subst (λ t → rle (d M (it n) (it t)) (rofQ (two n))) (sym (+-zero n))
    (rle-trans (d M (it n) (it n)) rzero (rofQ (two n)) (rle-of-rEq (d M (it n) (it n)) rzero (d-self M (it n)))
      (rle-rofQ qzero (two n) (lin (envR (qeps n ∷ P ∷ [])) ((pzero , pmul q₀ q₁) ∷ []) (2 ∷ []) 0 0 pzero
        (pmul q₀ q₁ ⊞ pmul q₀ q₁) (qmul-nonneg (qeps n) P (qeps-nonneg n) p0 , tt) refl)))
  iter-tail (suc m) n = subst (λ t → rle (d M (it n) (it t)) (rofQ (two n))) (sym (+-suc n m))
    (rle-trans (d M (it n) (it (suc (n + m)))) (radd (d M (it n) (it (suc n))) (d M (it (suc n)) (it (suc (n + m)))))
      (rofQ (two n)) (d-tri M (it n) (it (suc n)) (it (suc (n + m))))
      (rle-trans (radd (d M (it n) (it (suc n))) (d M (it (suc n)) (it (suc (n + m))))) (rofQ (qadd (qmul (qeps n) P) (two (suc n)))) (rofQ (two n))
        (rle-add-q (d M (it n) (it (suc n))) (d M (it (suc n)) (it (suc (n + m)))) (qmul (qeps n) P) (two (suc n)) (iter-step n) (iter-tail m (suc n)))
        (rle-rofQ (qadd (qmul (qeps n) P) (two (suc n))) (two n) (lin env hs (0 ∷ 1 ∷ 0 ∷ []) 0 0 ((q₀ ⊠ q₂) ⊞ ((q₁ ⊠ q₂) ⊞ (q₁ ⊠ q₂))) ((q₀ ⊠ q₂) ⊞ (q₀ ⊠ q₂)) ps refl))))
    where
    _⊠_ = pmul
    env = envR (qeps n ∷ qeps (suc n) ∷ P ∷ [])
    sp = eps-P-split P p0 n
    hs = ((q₀ ⊠ q₂) , (q₁ ⊠ q₂) ⊞ (q₁ ⊠ q₂)) ∷ ((q₁ ⊠ q₂) ⊞ (q₁ ⊠ q₂) , q₀ ⊠ q₂) ∷ (pzero , q₁ ⊠ q₂) ∷ []
    ps : hypsOK env hs
    ps = qle-of-qEq (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)) sp ,
         qle-of-qEq (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)) (qmul (qeps n) P)
           (qEq-symm (qmul (qeps n) P) (qadd (qmul (qeps (suc n)) P) (qmul (qeps (suc n)) P)) sp) , qmul-nonneg (qeps (suc n)) P (qeps-nonneg (suc n)) p0 , tt

-- ── B4 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
zero-of-le-half : (a b : RExpr) → rle a b → rle (radd b b) a → rle rzero a → rEq a rzero
zero-of-le-half a b h1 h2 h0 = rEq-zero-of-small a h0 (λ k j → go k j)
  where
  go : (k j : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qsub (seq a n) (qeps k)) (qeps j))
  go k j = (N1 + N2) , λ n hn → lin (envR (seq a n ∷ seq b n ∷ qeps (ss k) ∷ qeps k ∷ qeps j ∷ []))
      ((q₀ ⊟ q₁ , q₂) ∷ ((q₁ ⊞ q₁) ⊟ q₀ , q₂) ∷ ((q₂ ⊞ q₂) ⊞ q₂ , q₃) ∷ (pzero , q₄) ∷ []) (2 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
      (q₀ ⊟ q₃) q₄
      (snd (h1 (ss k)) n (≤-trans (≤-+-r N1 N2) hn) , snd (h2 (ss k)) n (≤-trans (≤-+-l N1 N2) hn) , rc-three-eps k ,
       qeps-nonneg j , tt) refl
    where
    N1 = fst (h1 (ss k))
    N2 = fst (h2 (ss k))

banach : (M : MetricOp) → Complete M → (f : X M → X M) → Contr M f → (x0 : X M) →
  Σ (X M) (λ L → eqv M (f L) L × ((L' : X M) → eqv M (f L') L' → eqv M L L'))
banach M hc f hf x0 = L , hLf , uniq
  where
  RB = rbounded (d M x0 (f x0))
  E = fst RB
  N0 = fst (snd RB)
  hE = snd (snd RB)
  P = qofInt (pow2 E)
  h0 : rle (d M x0 (f x0)) (rofQ P)
  h0 j = N0 , λ n hn → lin (envR (seq (d M x0 (f x0)) n ∷ P ∷ qeps j ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ (pzero , q₂) ∷ [])
    (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ (fst (hE n hn) , qeps-nonneg j , tt) refl
  p0 : qle qzero P
  p0 = lin (envR (seq (d M x0 (f x0)) N0 ∷ P ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ (⊟ q₁ , q₀ ⊟ pzero) ∷ []) (1 ∷ 1 ∷ []) 1 0
    pzero q₁ (fst (hE N0 ≤-refl) , snd (hE N0 ≤-refl) , tt) refl
  itb = iter M f x0
  tailI = iter-tail M f hf x0 P p0 h0
  ν : ℕ → ℕ
  ν k = ss k + E
  cauchyI : (k i j : ℕ) → ν k ≤ i → ν k ≤ j → rle (d M (itb i) (itb j)) (rofQ (qeps k))
  cauchyI k i j hi hj with le-ex hi | le-ex hj
  ... | a , refl | b , refl =
    rle-trans (d M (itb (ν k + a)) (itb (ν k + b))) (radd (d M (itb (ν k + a)) (itb (ν k))) (d M (itb (ν k)) (itb (ν k + b))))
      (rofQ (qeps k)) (d-tri M (itb (ν k + a)) (itb (ν k)) (itb (ν k + b)))
      (rle-trans (radd (d M (itb (ν k + a)) (itb (ν k))) (d M (itb (ν k)) (itb (ν k + b)))) (rofQ (qadd (two' (ν k)) (two' (ν k)))) (rofQ (qeps k))
        (rle-add-q (d M (itb (ν k + a)) (itb (ν k))) (d M (itb (ν k)) (itb (ν k + b))) (two' (ν k)) (two' (ν k))
          (rle-respects (d M (itb (ν k)) (itb (ν k + a))) (d M (itb (ν k + a)) (itb (ν k))) (rofQ (two' (ν k))) (rofQ (two' (ν k)))
            (d-symm M (itb (ν k)) (itb (ν k + a))) (rEq-refl (rofQ (two' (ν k)))) (tailI a (ν k)))
          (tailI b (ν k)))
        (rle-rofQ (qadd (two' (ν k)) (two' (ν k))) (qeps k) fin))
    where
    two' : ℕ → QExpr
    two' n = qadd (qmul (qeps n) P) (qmul (qeps n) P)
    _⊠_ = pmul
    env = envR (qeps (ν k) ∷ P ∷ qeps (ss k) ∷ qeps (suc k) ∷ qeps k ∷ [])
    hs = (q₁ ⊠ q₀ , q₂) ∷ (q₂ ⊞ q₂ , q₃) ∷ (q₃ ⊞ q₃ , q₄) ∷ []
    ps : hypsOK env hs
    ps = qle-of-qEq (qmul P (qeps (ss k + E))) (qeps (ss k)) (qpow2-mul-eps E (ss k)) ,
         qle-of-qEq (qadd (qeps (ss k)) (qeps (ss k))) (qeps (suc k)) (qeps-succ-add (suc k)) ,
         qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k) , tt
    fin : qle (qadd (two' (ν k)) (two' (ν k))) (qeps k)
    fin = lin env hs (4 ∷ 2 ∷ 1 ∷ []) 0 0 (((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₁)) ⊞ ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₁))) q₄ ps refl
  mono : (k : ℕ) → ν k ≤ ν (suc k)
  mono k = +-mono-r E (s≤s (s≤s ≤-suc))
    where
    +-mono-r : (c : ℕ) {a b : ℕ} → a ≤ b → a + c ≤ b + c
    +-mono-r c {zero} {b} z≤n = ≤-+-l b c
    +-mono-r c (s≤s h) = s≤s (+-mono-r c h)
  LC = hc itb ν mono cauchyI
  L = fst LC
  hL = snd LC
  hLf : eqv M (f L) L
  hLf = rEq-zero-of-small (d M (f L) L) (d-nonneg M (f L) L) go
    where
    go : (k : ℕ) → rle (d M (f L) L) (rofQ (qeps k))
    go k = rle-trans (d M (f L) L) (radd (d M (f L) (f (itb I))) (d M (f (itb I)) L)) (rofQ (qeps k))
      (d-tri M (f L) (f (itb I)) L)
      (rle-trans (radd (d M (f L) (f (itb I))) (d M (f (itb I)) L)) (rofQ (qadd (qeps (ss k)) (qeps (suc k)))) (rofQ (qeps k))
        (rle-add-q (d M (f L) (f (itb I))) (d M (f (itb I)) L) (qeps (ss k)) (qeps (suc k)) c' b)
        (rle-rofQ (qadd (qeps (ss k)) (qeps (suc k))) (qeps k) (lin (envR (qeps (ss k) ∷ qeps (suc k) ∷ qeps k ∷ []))
          ((q₀ , q₁) ∷ (q₀ ⊞ q₀ , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) q₂
          (rc-qeps-anti {suc k} {ss k} ≤-suc , qle-of-qEq (qadd (qeps (ss k)) (qeps (ss k))) (qeps (suc k)) (qeps-succ-add (suc k)) ,
           qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k) , tt) refl)))
      where
      I = fst (hL (suc k))
      a = rle-respects (d M (itb I) L) (d M L (itb I)) (rofQ (qeps (suc k))) (rofQ (qeps (suc k)))
        (d-symm M (itb I) L) (rEq-refl (rofQ (qeps (suc k)))) (snd (hL (suc k)) I ≤-refl)
      b = snd (hL (suc k)) (suc I) ≤-suc
      c' : rle (d M (f L) (f (itb I))) (rofQ (qeps (ss k)))
      c' = rle-half-of (d M (f L) (f (itb I))) (qeps (ss k))
        (rle-trans (radd (d M (f L) (f (itb I))) (d M (f L) (f (itb I)))) (d M L (itb I)) (rofQ (qadd (qeps (ss k)) (qeps (ss k)))) (hf L (itb I))
          (rle-trans (d M L (itb I)) (rofQ (qeps (suc k))) (rofQ (qadd (qeps (ss k)) (qeps (ss k)))) a
            (rle-rofQ (qeps (suc k)) (qadd (qeps (ss k)) (qeps (ss k))) (qle-of-qEq (qeps (suc k)) (qadd (qeps (ss k)) (qeps (ss k)))
              (qEq-symm (qadd (qeps (ss k)) (qeps (ss k))) (qeps (suc k)) (qeps-succ-add (suc k)))))))
  uniq : (L' : X M) → eqv M (f L') L' → eqv M L L'
  uniq L' hL' = zero-of-le-half (d M L L') (d M (f L) (f L')) h1 (hf L L') (d-nonneg M L L')
    where
    z1 : rEq (d M L (f L)) rzero
    z1 = rEq-trans (d M L (f L)) (d M (f L) L) rzero (d-symm M L (f L)) hLf
    u : rle (d M L L') (d M (f L) L')
    u = rle-drop-zero (d M L (f L)) (d M L L') (d M (f L) L') z1 (d-tri M L (f L) L')
    v : rle (d M (f L) L') (d M (f L) (f L'))
    v = rle-trans (d M (f L) L') (radd (d M (f L) (f L')) (d M (f L') L')) (d M (f L) (f L')) (d-tri M (f L) (f L') L')
      (rle-trans (radd (d M (f L) (f L')) (d M (f L') L')) (radd (d M (f L) (f L')) rzero) (d M (f L) (f L'))
        (rle-of-rEq (radd (d M (f L) (f L')) (d M (f L') L')) (radd (d M (f L) (f L')) rzero)
          (radd-respects (d M (f L) (f L')) (d M (f L) (f L')) (d M (f L') L') rzero (rEq-refl (d M (f L) (f L'))) hL'))
        (rle-of-rEq (radd (d M (f L) (f L')) rzero) (d M (f L) (f L')) (radd-zero (d M (f L) (f L')))))
    h1 : rle (d M L L') (d M (f L) (f L'))
    h1 = rle-trans (d M L L') (d M (f L) L') (d M (f L) (f L')) u v
