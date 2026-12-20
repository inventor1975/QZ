-- VR.Numbers.RealsMetricBalls — the ball formal topology of a metric space (Vickers' localic completion, its formal
-- side): the bridge from VR's metric spaces to VR's formal topology, step 5a.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMetricBalls.lean (curator 2026-12-17 13:45: «Да»).
--   radd-le-add; ballLe, ballLe-refl, ballLe-trans; ballLt, ballLe-of-lt; ballCov (Set₁, lifted), ballTop;
--   ball-shrink, ballLe-respects, cov-round, cov-radius
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 30 (3ccbabc).
-- Not claimed: UC maps as ContinuousMaps (5b), formal points, the operational layer.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.RealsMetricBalls where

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
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim
open import VR.Prelude.Pred
open import VR.Topology.FormalTopology

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)
open MetricOp

radd-le-add : (a a' b b' : RExpr) → rle a a' → rle b b' → rle (radd a b) (radd a' b')
radd-le-add a a' b b' ha hb j = (N1 + N2) , λ n hn →
  lin (envR (seq a n ∷ seq a' n ∷ seq b n ∷ seq b' n ∷ qeps (suc j) ∷ qeps j ∷ []))
    ((q₀ ⊟ q₁ , q₄) ∷ (q₂ ⊟ q₃ , q₄) ∷ (q₄ ⊞ q₄ , q₅) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₂) ⊟ (q₁ ⊞ q₃)) q₅
    (snd (ha (suc j)) n (≤-trans (≤-+-r N1 N2) hn) , snd (hb (suc j)) n (≤-trans (≤-+-l N1 N2) hn) ,
     qle-of-qEq (qadd (qeps (suc j)) (qeps (suc j))) (qeps j) (qeps-succ-add j) , tt) refl
  where
  N1 = fst (ha (suc j))
  N2 = fst (hb (suc j))

module _ (M : MetricOp) where

  B : Set
  B = X M × ℕ

  ballLe : B → B → Set
  ballLe a b = rle (radd (d M (fst a) (fst b)) (rofQ (qeps (snd a)))) (rofQ (qeps (snd b)))

  ballLe-refl : (a : B) → ballLe a a
  ballLe-refl a = rle-of-rEq (radd (d M (fst a) (fst a)) (rofQ (qeps (snd a)))) (rofQ (qeps (snd a)))
    (rEq-trans (radd (d M (fst a) (fst a)) (rofQ (qeps (snd a)))) (radd rzero (rofQ (qeps (snd a)))) (rofQ (qeps (snd a)))
      (radd-respects (d M (fst a) (fst a)) rzero (rofQ (qeps (snd a))) (rofQ (qeps (snd a))) (d-self M (fst a))
        (rEq-refl (rofQ (qeps (snd a)))))
      (rzero-add (rofQ (qeps (snd a)))))

  ballLe-trans : (a b c : B) → ballLe a b → ballLe b c → ballLe a c
  ballLe-trans a b c hab hbc =
    rle-trans (radd dxz ea) (radd (radd dxy dyz) ea) (rofQ (qeps (snd c))) t
      (rle-trans (radd (radd dxy dyz) ea) (radd dyz (radd dxy ea)) (rofQ (qeps (snd c))) (rle-of-rEq (radd (radd dxy dyz) ea) (radd dyz (radd dxy ea)) r1)
        (rle-trans (radd dyz (radd dxy ea)) (radd dyz (rofQ (qeps (snd b)))) (rofQ (qeps (snd c))) u hbc))
    where
    dxy = d M (fst a) (fst b)
    dyz = d M (fst b) (fst c)
    dxz = d M (fst a) (fst c)
    ea = rofQ (qeps (snd a))
    t = radd-le-add dxz (radd dxy dyz) ea ea (d-tri M (fst a) (fst b) (fst c)) (rle-refl ea)
    r1 : rEq (radd (radd dxy dyz) ea) (radd dyz (radd dxy ea))
    r1 = rEq-of-seq (radd (radd dxy dyz) ea) (radd dyz (radd dxy ea)) (λ n →
      qring (envR (seq dxy n ∷ seq dyz n ∷ qeps (snd a) ∷ [])) ((q₀ ⊞ q₁) ⊞ q₂) (q₁ ⊞ (q₀ ⊞ q₂)) refl)
    u = radd-le-add dyz dyz (radd dxy ea) (rofQ (qeps (snd b))) (rle-refl dyz) hab

  ballLt : B → B → Set
  ballLt a b = Σ ℕ (λ m → rle (radd (radd (d M (fst a) (fst b)) (rofQ (qeps (snd a)))) (rofQ (qeps m))) (rofQ (qeps (snd b))))

  ballLe-of-lt : (a b : B) → ballLt a b → ballLe a b
  ballLe-of-lt a b (m , hm) = rle-trans (radd dab ea) (radd (radd dab ea) (rofQ (qeps m))) (rofQ (qeps (snd b))) z hm
    where
    dab = d M (fst a) (fst b)
    ea = rofQ (qeps (snd a))
    z : rle (radd dab ea) (radd (radd dab ea) (rofQ (qeps m)))
    z = rle-of-seq-le (radd dab ea) (radd (radd dab ea) (rofQ (qeps m))) (λ n →
      lin (envR (seq dab n ∷ qeps (snd a) ∷ qeps m ∷ [])) ((pzero , q₂) ∷ []) (1 ∷ []) 0 0 (q₀ ⊞ q₁) ((q₀ ⊞ q₁) ⊞ q₂)
        (qeps-nonneg m , tt) refl)

  ballCov : B → Pred B → Set₁
  ballCov a U = Lift₁ (((c : B) → ballLt c a → U c) ⊎ Σ ℕ (λ j → (y : X M) → U (y , j)))

  ballTop : FormalTopology
  ballTop = ofPresentation B ballLe ballLe-refl ballLe-trans ballCov

  ball-shrink : (x : X M) (k : ℕ) → ballLe (x , suc k) (x , k)
  ball-shrink x k = rle-trans (radd (d M x x) (rofQ (qeps (suc k)))) (rofQ (qeps (suc k))) (rofQ (qeps k))
    (rle-of-rEq (radd (d M x x) (rofQ (qeps (suc k)))) (rofQ (qeps (suc k))) (rEq-trans (radd (d M x x) (rofQ (qeps (suc k)))) (radd rzero (rofQ (qeps (suc k)))) (rofQ (qeps (suc k)))
      (radd-respects (d M x x) rzero (rofQ (qeps (suc k))) (rofQ (qeps (suc k))) (d-self M x) (rEq-refl (rofQ (qeps (suc k)))))
      (rzero-add (rofQ (qeps (suc k))))))
    (rle-rofQ (qeps (suc k)) (qeps k) (rc-qeps-anti {k} {suc k} ≤-suc))

  ballLe-respects : (x x' : X M) (k : ℕ) → eqv M x x' → ballLe (x , k) (x' , k)
  ballLe-respects x x' k h = rle-of-rEq (radd (d M x x') (rofQ (qeps k))) (rofQ (qeps k))
    (rEq-trans (radd (d M x x') (rofQ (qeps k))) (radd rzero (rofQ (qeps k))) (rofQ (qeps k))
      (radd-respects (d M x x') rzero (rofQ (qeps k)) (rofQ (qeps k)) h (rEq-refl (rofQ (qeps k))))
      (rzero-add (rofQ (qeps k))))

  cov-round : (a : B) → FormalTopology.cov ballTop a (λ c → ballLt c a)
  cov-round a = basic (lift₁ (inl (λ c h → h)))

  cov-radius : (a : B) (j : ℕ) → FormalTopology.cov ballTop a (λ c → snd c ≡ j)
  cov-radius a j = basic (lift₁ (inr (j , λ y → refl)))
