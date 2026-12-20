-- VR.Numbers.RealsMetricCont — a uniformly continuous map is a continuous map of the ball topologies (bridge step 5b).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMetricCont.lean (curator 2026-12-17: «Ок 5б», «Принято»).
--   rle-self-add, ballLe-point, ball-transfer, radius-le, fine-cover; ucRel, ucRel-shrink, ucRel-mono, rel-center,
--   room-split; uc-preserves-cov (pattern matching on the target's cover derivation, five rules); ucContinuous
-- Index ss n = suc (suc n) (Lean: n + 2). Prediction frozen before the Lean file: ZTL girard_ztl.PREDICTION.md,
-- addendum 32 (5bc3cbc). Not claimed: formal points; OpContinuous; the converse.
-- --safe --without-K, no postulates.
module VR.Numbers.RealsMetricCont where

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
open import VR.Numbers.RealsComplete using (ss; rc-qeps-anti)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim
open import VR.Numbers.RealsMetricBalls
open import VR.Prelude.Pred
open import VR.Topology.FormalTopology
open import VR.Topology.Continuous

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)
open MetricOp

rle-self-add : (X : RExpr) (e : QExpr) → qle qzero e → rle X (radd X (rofQ e))
rle-self-add X e he = rle-of-seq-le X (radd X (rofQ e)) (λ n →
  lin (envR (seq X n ∷ e ∷ [])) ((pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ (q₀ ⊞ q₁) (he , tt) refl)

module _ (M : MetricOp) where

  ballLe-point : (c a : B M) → ballLe M c a → rle (d M (fst a) (fst c)) (rofQ (qeps (snd a)))
  ballLe-point c a h = rle-trans (d M (fst a) (fst c)) (d M (fst c) (fst a)) (rofQ (qeps (snd a)))
    (rle-of-rEq (d M (fst a) (fst c)) (d M (fst c) (fst a)) (d-symm M (fst a) (fst c)))
    (rle-trans (d M (fst c) (fst a)) (radd (d M (fst c) (fst a)) (rofQ (qeps (snd c)))) (rofQ (qeps (snd a)))
      (rle-self-add (d M (fst c) (fst a)) (qeps (snd c)) (qeps-nonneg (snd c))) h)

  ball-transfer : (c a : B M) (z : X M) → ballLe M c a → rle (d M (fst c) z) (rofQ (qeps (snd c))) →
    rle (d M (fst a) z) (rofQ (qeps (snd a)))
  ball-transfer c a z h hz =
    rle-trans (d M (fst a) z) (radd (d M (fst a) (fst c)) (d M (fst c) z)) (rofQ (qeps (snd a))) (d-tri M (fst a) (fst c) z)
      (rle-trans (radd (d M (fst a) (fst c)) (d M (fst c) z)) (radd (d M (fst c) (fst a)) (rofQ (qeps (snd c))))
        (rofQ (qeps (snd a)))
        (radd-le-add (d M (fst a) (fst c)) (d M (fst c) (fst a)) (d M (fst c) z) (rofQ (qeps (snd c)))
          (rle-of-rEq (d M (fst a) (fst c)) (d M (fst c) (fst a)) (d-symm M (fst a) (fst c))) hz) h)

  radius-le : (c u : B M) → ballLe M c u → rle (rofQ (qeps (snd c))) (rofQ (qeps (snd u)))
  radius-le c u h = rle-trans (rofQ (qeps (snd c))) (radd rzero (rofQ (qeps (snd c)))) (rofQ (qeps (snd u)))
    (rle-of-rEq (rofQ (qeps (snd c))) (radd rzero (rofQ (qeps (snd c))))
      (rEq-symm (radd rzero (rofQ (qeps (snd c)))) (rofQ (qeps (snd c))) (rzero-add (rofQ (qeps (snd c))))))
    (rle-trans (radd rzero (rofQ (qeps (snd c)))) (radd (d M (fst c) (fst u)) (rofQ (qeps (snd c)))) (rofQ (qeps (snd u)))
      (radd-le-add rzero (d M (fst c) (fst u)) (rofQ (qeps (snd c))) (rofQ (qeps (snd c))) (d-nonneg M (fst c) (fst u))
        (rle-refl (rofQ (qeps (snd c))))) h)

  fine-cover : (a : B M) (K : ℕ) →
    FormalTopology.cov (ballTop M) a (commonRefinement (ballLe M) (λ c → snd c ≡ K) (λ c → c ≡ a))
  fine-cover a K = cov-localize (ballTop M) a a (λ c → snd c ≡ K) (ballLe-refl M a) (cov-radius M a K)

ucRel : (M N : MetricOp) → (X M → X N) → B N → B M → Set
ucRel M N f b a = Σ ℕ (λ m → (z : X M) → rle (d M (fst a) z) (rofQ (qeps (snd a))) →
  rle (radd (d N (f z) (fst b)) (rofQ (qeps m))) (rofQ (qeps (snd b))))

ucRel-shrink : (M N : MetricOp) (f : X M → X N) (b : B N) (a a' : B M) → ucRel M N f b a → ballLe M a' a →
  ucRel M N f b a'
ucRel-shrink M N f b a a' (m , H) ha = m , λ z hz → H z (ball-transfer M a' a z ha hz)

ucRel-mono : (M N : MetricOp) (f : X M → X N) (b b0 : B N) (a : B M) → ucRel M N f b a → ballLe N b b0 →
  ucRel M N f b0 a
ucRel-mono M N f b b0 a (m , H) hb = m , λ z hz →
  rle-trans (radd (d N (f z) (fst b0)) em) (radd (radd (d N (f z) (fst b)) (d N (fst b) (fst b0))) em) (rofQ (qeps (snd b0)))
    (radd-le-add (d N (f z) (fst b0)) (radd (d N (f z) (fst b)) (d N (fst b) (fst b0))) em em
      (d-tri N (f z) (fst b) (fst b0)) (rle-refl em))
    (rle-trans (radd (radd (d N (f z) (fst b)) (d N (fst b) (fst b0))) em) (radd (d N (fst b) (fst b0)) (radd (d N (f z) (fst b)) em))
      (rofQ (qeps (snd b0)))
      (rle-of-rEq (radd (radd (d N (f z) (fst b)) (d N (fst b) (fst b0))) em) (radd (d N (fst b) (fst b0)) (radd (d N (f z) (fst b)) em))
        (rEq-of-seq (radd (radd (d N (f z) (fst b)) (d N (fst b) (fst b0))) em) (radd (d N (fst b) (fst b0)) (radd (d N (f z) (fst b)) em))
          (λ n → qring (envR (seq (d N (f z) (fst b)) n ∷ seq (d N (fst b) (fst b0)) n ∷ qeps m ∷ []))
            ((q₀ ⊞ q₁) ⊞ q₂) (q₁ ⊞ (q₀ ⊞ q₂)) refl)))
      (rle-trans (radd (d N (fst b) (fst b0)) (radd (d N (f z) (fst b)) em)) (radd (d N (fst b) (fst b0)) (rofQ (qeps (snd b))))
        (rofQ (qeps (snd b0)))
        (radd-le-add (d N (fst b) (fst b0)) (d N (fst b) (fst b0)) (radd (d N (f z) (fst b)) em) (rofQ (qeps (snd b)))
          (rle-refl (d N (fst b) (fst b0))) (H z hz)) hb))
  where
  em = rofQ (qeps m)

rel-center : (M N : MetricOp) (f : X M → X N) (ω : ℕ → ℕ) → UC M N f ω → (c u : B M) (n : ℕ) →
  ballLe M c u → snd u ≡ ω (ss n) → ucRel M N f (f (fst c) , n) c
rel-center M N f ω hf c u n hcu hu = suc n , go
  where
  r : rle (rofQ (qeps (snd c))) (rofQ (qeps (ω (ss n))))
  r = subst (λ t → rle (rofQ (qeps (snd c))) (rofQ (qeps t))) hu (radius-le M c u hcu)
  s : qle (qadd (qeps (ss n)) (qeps (suc n))) (qeps n)
  s = lin (envR (qeps (ss n) ∷ qeps (suc n) ∷ qeps n ∷ [])) ((q₀ , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) q₂
    (rc-qeps-anti {suc n} {ss n} ≤-suc , qle-of-qEq (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) (qeps-succ-add n) , tt) refl
  go : (z : X M) → rle (d M (fst c) z) (rofQ (qeps (snd c))) →
    rle (radd (d N (f z) (f (fst c))) (rofQ (qeps (suc n)))) (rofQ (qeps n))
  go z hz = rle-trans (radd (d N (f z) (f (fst c))) (rofQ (qeps (suc n)))) (rofQ (qadd (qeps (ss n)) (qeps (suc n)))) (rofQ (qeps n))
    (rle-add-q (d N (f z) (f (fst c))) (rofQ (qeps (suc n))) (qeps (ss n)) (qeps (suc n)) a' (rle-refl (rofQ (qeps (suc n)))))
    (rle-rofQ (qadd (qeps (ss n)) (qeps (suc n))) (qeps n) s)
    where
    a : rle (d N (f (fst c)) (f z)) (rofQ (qeps (ss n)))
    a = hf (ss n) (fst c) z (rle-trans (d M (fst c) z) (rofQ (qeps (snd c))) (rofQ (qeps (ω (ss n)))) hz r)
    a' : rle (d N (f z) (f (fst c))) (rofQ (qeps (ss n)))
    a' = rle-trans (d N (f z) (f (fst c))) (d N (f (fst c)) (f z)) (rofQ (qeps (ss n)))
      (rle-of-rEq (d N (f z) (f (fst c))) (d N (f (fst c)) (f z)) (d-symm N (f z) (f (fst c)))) a

room-split : (X0 Y : RExpr) (m : ℕ) → rle (radd X0 (rofQ (qeps m))) Y →
  rle (radd (radd X0 (rofQ (qeps (suc m)))) (rofQ (qeps (suc m)))) Y
room-split X0 Y m h = rle-trans (radd (radd X0 e1) e1) (radd X0 (rofQ (qeps m))) Y
  (rle-of-rEq (radd (radd X0 e1) e1) (radd X0 (rofQ (qeps m)))
    (rEq-of-seq (radd (radd X0 e1) e1) (radd X0 (rofQ (qeps m))) (λ n →
      qEq-trans (qadd (qadd (seq X0 n) (qeps (suc m))) (qeps (suc m))) (qadd (seq X0 n) (qadd (qeps (suc m)) (qeps (suc m))))
        (qadd (seq X0 n) (qeps m))
        (qadd-assoc (seq X0 n) (qeps (suc m)) (qeps (suc m)))
        (qadd-respects (seq X0 n) (seq X0 n) (qadd (qeps (suc m)) (qeps (suc m))) (qeps m) (qEq-refl (seq X0 n)) (qeps-succ-add m)))))
  h
  where
  e1 = rofQ (qeps (suc m))

Pre : (M N : MetricOp) → (X M → X N) → Pred (B N) → Pred (B M)
Pre M N f U a' = Σ (B N) (λ b' → U b' × ucRel M N f b' a')

uc-preserves-cov : (M N : MetricOp) (f : X M → X N) (ω : ℕ → ℕ) → UC M N f ω → {b : B N} {U : Pred (B N)} →
  CoverGen (ballLe N) (ballCov N) b U → (a : B M) → ucRel M N f b a → FormalTopology.cov (ballTop M) a (Pre M N f U)
uc-preserves-cov M N f ω hf {b} {U} (basic (lift₁ (inl hround))) a (m , H) =
  FormalTopology.cov-trans (ballTop M) a W (Pre M N f U) (fine-cover M a K) go
  where
  K = ω (ss (suc m))
  W = commonRefinement (ballLe M) (λ c → snd c ≡ K) (λ c → c ≡ a)
  go : (c : B M) → W c → FormalTopology.cov (ballTop M) c (Pre M N f U)
  go c (u , hu , .a , refl , hcu , hca) = FormalTopology.cov-refl (ballTop M) c (Pre M N f U)
    ((f (fst c) , suc m) ,
     hround (f (fst c) , suc m) (suc m , room-split (d N (f (fst c)) (fst b)) (rofQ (qeps (snd b))) m (H (fst c) (ballLe-point M c a hca))) ,
     rel-center M N f ω hf c u (suc m) hcu hu)
uc-preserves-cov M N f ω hf {b} {U} (basic (lift₁ (inr (J , hJ)))) a hr =
  FormalTopology.cov-trans (ballTop M) a W (Pre M N f U) (fine-cover M a (ω (ss J))) go
  where
  W = commonRefinement (ballLe M) (λ c → snd c ≡ ω (ss J)) (λ c → c ≡ a)
  go : (c : B M) → W c → FormalTopology.cov (ballTop M) c (Pre M N f U)
  go c (u , hu , _ , _ , hcu , _) = FormalTopology.cov-refl (ballTop M) c (Pre M N f U)
    ((f (fst c) , J) , hJ (f (fst c)) , rel-center M N f ω hf c u J hcu hu)
uc-preserves-cov M N f ω hf {b} {U} (mem hm) a hr = FormalTopology.cov-refl (ballTop M) a (Pre M N f U) (b , hm , hr)
uc-preserves-cov M N f ω hf {b} {V} (trans' {U = U} h1 h2) a hr =
  FormalTopology.cov-trans (ballTop M) a (Pre M N f U) (Pre M N f V) (uc-preserves-cov M N f ω hf h1 a hr)
    (λ a' p → uc-preserves-cov M N f ω hf (h2 (fst p) (fst (snd p))) a' (snd (snd p)))
uc-preserves-cov M N f ω hf {b} {U} (ref-mono {b = b0} hab h) a hr =
  uc-preserves-cov M N f ω hf h a (ucRel-mono M N f b b0 a hr hab)
uc-preserves-cov M N f ω hf {b} (meet {U = U} {V = V} h1 h2) a hr =
  FormalTopology.cov-trans (ballTop M) a W1 (Pre M N f CRUV) hmeet go
  where
  CRUV = commonRefinement (ballLe N) U V
  W1 = commonRefinement (ballLe M) (Pre M N f U) (Pre M N f V)
  hmeet = FormalTopology.cov-meet (ballTop M) a (Pre M N f U) (Pre M N f V)
    (uc-preserves-cov M N f ω hf h1 a hr) (uc-preserves-cov M N f ω hf h2 a hr)
  go : (c : B M) → W1 c → FormalTopology.cov (ballTop M) c (Pre M N f CRUV)
  go c (a1 , (u , hu , mu , Hu) , a2 , (v , hv , mv , Hv) , hc1 , hc2) =
    FormalTopology.cov-trans (ballTop M) c W2 (Pre M N f CRUV) (fine-cover M c (ω (ss r))) go2
    where
    r = mu + mv
    W2 = commonRefinement (ballLe M) (λ c' → snd c' ≡ ω (ss r)) (λ c' → c' ≡ c)
    go2 : (c' : B M) → W2 c' → FormalTopology.cov (ballTop M) c' (Pre M N f CRUV)
    go2 c' (w0 , hw0 , .c , refl , hcw , hcc) = FormalTopology.cov-refl (ballTop M) c' (Pre M N f CRUV)
      ((f (fst c') , r) , (u , hu , v , hv , le1 , le2) , rel-center M N f ω hf c' w0 r hcw hw0)
      where
      dU = d N (f (fst c')) (fst u)
      dV = d N (f (fst c')) (fst v)
      le1 : ballLe N (f (fst c') , r) u
      le1 = rle-trans (radd dU (rofQ (qeps r))) (radd dU (rofQ (qeps mu))) (rofQ (qeps (snd u)))
        (radd-le-add dU dU (rofQ (qeps r)) (rofQ (qeps mu)) (rle-refl dU)
          (rle-rofQ (qeps r) (qeps mu) (rc-qeps-anti {mu} {r} (≤-+-r mu mv))))
        (Hu (fst c') (ballLe-point M c' a1 (ballLe-trans M c' c a1 hcc hc1)))
      le2 : ballLe N (f (fst c') , r) v
      le2 = rle-trans (radd dV (rofQ (qeps r))) (radd dV (rofQ (qeps mv))) (rofQ (qeps (snd v)))
        (radd-le-add dV dV (rofQ (qeps r)) (rofQ (qeps mv)) (rle-refl dV)
          (rle-rofQ (qeps r) (qeps mv) (rc-qeps-anti {mv} {r} (≤-+-l mu mv))))
        (Hv (fst c') (ballLe-point M c' a2 (ballLe-trans M c' c a2 hcc hc2)))

ucContinuous : (M N : MetricOp) (f : X M → X N) (ω : ℕ → ℕ) → UC M N f ω → ContinuousMap (ballTop M) (ballTop N)
ucContinuous M N f ω hf = record
  { rel = ucRel M N f
  ; respects-le = λ {b} {a} {a'} h ha → b , ballLe-refl N b , ucRel-shrink M N f b a a' h ha
  ; preserves-cov = λ {b} {a} {U} h hc → uc-preserves-cov M N f ω hf hc a h
  }
