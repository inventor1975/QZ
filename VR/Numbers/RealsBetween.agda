-- VR.Numbers.RealsBetween — the integral over [a,b] as a real (curator 2026-12-16 23:21 «закрываем дыры»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsBetween.lean.
--   I1 between a b = ∫₀^b f − ∫₀^a f                                                     (between)
--   I2 ∫ₐᵇ + ∫_b^c ≈ ∫ₐᶜ for any rationals                                               (between-add)
--   I3 lo ≤ f ≤ hi at the rationals of [a,b] only ⇒ lo·(b − a) ≤ ∫ₐᵇ f ≤ hi·(b − a) (rle)   (between-band)
--   I4 the constant c: ∫ₐᵇ c ≈ c·(b − a)                                                  (between-const)
--   I5 additivity in the act, over [0,x] and [a,b]  (upTo-add, upTo-neg, between-fadd, between-neg; addendum 40)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 17 (4a169a7); I5: 40 (13e13cb).
-- Not claimed here: real endpoints (later: RealsUpToR, addendum 43); scalar multiples c·f (later: RealsIntegralSmul, 41). Linear steps are checked Farkas certificates.
-- --safe --without-K, no postulates.
module VR.Numbers.RealsBetween where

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
open import VR.Numbers.RealsIntegralUpTo using (upTo; I; W)
open import VR.Numbers.RealsIntegralLaws using (add; neg; dist; swap4; neg-mul; neg-add)
open import VR.Numbers.RealsFTC using (band-of-close; module FT)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

module BT (F : UCFun) where
  open UCFun F
  open FT F using (Band; diff-band)

  -- I1.
  between : QExpr → QExpr → RExpr
  between a b = radd (upTo F b) (rneg (upTo F a))

  -- I2.
  between-add : (a b c : QExpr) → rEq (radd (between a b) (between b c)) (between a c)
  between-add a b c = rEq-of-seq (radd (between a b) (between b c)) (between a c) λ n →
    qring (envR (seq (upTo F b) n ∷ seq (upTo F a) n ∷ seq (upTo F c) n ∷ []))
      ((q₀ ⊞ (⊟ q₁)) ⊞ (q₂ ⊞ (⊟ q₀))) (q₂ ⊞ (⊟ q₁)) refl

  -- A band on the rationals of [a,b] only.
  BandOn : QExpr → QExpr → QExpr → QExpr → Set
  BandOn a b lo hi = (p : QExpr) → inUnit p → qle a p → qle p b → qle lo (f p) × qle (f p) hi

  -- It widens by ε_j on [a − ε_n, b] once n ≥ ω j.
  near-a : (a b : QExpr) → inUnit a → qle a b → (lo hi : QExpr) → BandOn a b lo hi → (j n : ℕ) → ω j ≤ n →
    Band a b n (qsub lo (qeps j)) (qadd hi (qeps j))
  near-a a b ha hab lo hi h j n hn p hp p1 p2 = go (qle-total a p)
    where
    ej = qeps-nonneg j
    go : qle a p ⊎ qle p a → qle (qsub lo (qeps j)) (f p) × qle (f p) (qadd hi (qeps j))
    go (inl hap) =
      lin env ((q₀ , q₂) ∷ (pzero , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₃) q₂ (fst hb , ej , tt) refl ,
      lin env ((q₂ , q₁) ∷ (pzero , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₂ (q₁ ⊞ q₃) (snd hb , ej , tt) refl
      where
      hb = h p hp hap p2
      env = envR (lo ∷ hi ∷ f p ∷ qeps j ∷ [])
    go (inr hpa) =
      lin env ((q₄ ⊟ q₃ , q₂) ∷ (q₀ , q₄) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₃) q₂ (fst bc , fst hA , tt) refl ,
      lin env ((q₂ , q₄ ⊞ q₃) ∷ (q₄ , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₂ (q₁ ⊞ q₃) (snd bc , snd hA , tt) refl
      where
      hA = h a ha (qle-refl a) hab
      cenv = envR (p ∷ a ∷ qeps n ∷ qeps (ω j) ∷ [])
      c : qclose p a (qeps (ω j))
      c = lin cenv ((q₀ , q₁) ∷ (pzero , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ (hpa , qeps-nonneg (ω j) , tt) refl ,
          lin cenv ((q₁ ⊟ q₂ , q₀) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁)
            (p1 , rc-qeps-anti {ω j} {n} hn , tt) refl
      bc = band-of-close (f p) (f a) (qeps j) (hω j p a hp ha c)
      env = envR (lo ∷ hi ∷ f p ∷ qeps j ∷ f a ∷ [])

  -- I3.
  between-band : (a b : QExpr) → inUnit a → inUnit b → qle a b → (lo hi : QExpr) → BandOn a b lo hi →
    rle (rofQ (qmul lo (qsub b a))) (between a b) × rle (between a b) (rofQ (qmul hi (qsub b a)))
  between-band a b ha hb hab lo hi h =
    (λ j → ω j , λ n hn → lo-step j n (fst (db j n hn)) (m j)) ,
    (λ j → ω j , λ n hn → hi-step j n (snd (db j n hn)) (m j))
    where
    w1 : qle (qsub b a) qone
    w1 = lin (envR (a ∷ b ∷ [])) ((pzero , q₀) ∷ (q₁ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₁ ⊟ q₀) pone (fst ha , snd hb , tt) refl
    m : (j : ℕ) → qle (qmul (qsub b a) (qeps j)) (qmul qone (qeps j))
    m j = qmul-le-mul-of-nonneg (qsub b a) qone (qeps j) w1 (qeps-nonneg j)
    db : (j n : ℕ) → ω j ≤ n →
      qle (qmul (qsub lo (qeps j)) (qsub b a)) (qsub (seq (upTo F b) n) (seq (upTo F a) n)) ×
      qle (qsub (seq (upTo F b) n) (seq (upTo F a) n)) (qmul (qadd hi (qeps j)) (qsub b a))
    db j n hn = diff-band a b ha hb hab (qsub lo (qeps j)) (qadd hi (qeps j)) n (near-a a b ha hab lo hi h j n hn)
    lo-step : (j n : ℕ) → qle (qmul (qsub lo (qeps j)) (qsub b a)) (qsub (seq (upTo F b) n) (seq (upTo F a) n)) →
      qle (qmul (qsub b a) (qeps j)) (qmul qone (qeps j)) →
      qle (qsub (qmul lo (qsub b a)) (qadd (seq (upTo F b) n) (qneg (seq (upTo F a) n)))) (qeps j)
    lo-step j n s1 mj =
      lin (envR (lo ∷ b ∷ a ∷ qeps j ∷ seq (upTo F b) n ∷ seq (upTo F a) n ∷ []))
        (((q₀ ⊟ q₃) ⊠ (q₁ ⊟ q₂) , q₄ ⊟ q₅) ∷ ((q₁ ⊟ q₂) ⊠ q₃ , pone ⊠ q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
        ((q₀ ⊠ (q₁ ⊟ q₂)) ⊟ (q₄ ⊞ (⊟ q₅))) q₃ (s1 , mj , tt) refl
    hi-step : (j n : ℕ) → qle (qsub (seq (upTo F b) n) (seq (upTo F a) n)) (qmul (qadd hi (qeps j)) (qsub b a)) →
      qle (qmul (qsub b a) (qeps j)) (qmul qone (qeps j)) →
      qle (qsub (qadd (seq (upTo F b) n) (qneg (seq (upTo F a) n))) (qmul hi (qsub b a))) (qeps j)
    hi-step j n s2 mj =
      lin (envR (hi ∷ b ∷ a ∷ qeps j ∷ seq (upTo F b) n ∷ seq (upTo F a) n ∷ []))
        ((q₄ ⊟ q₅ , (q₀ ⊞ q₃) ⊠ (q₁ ⊟ q₂)) ∷ ((q₁ ⊟ q₂) ⊠ q₃ , pone ⊠ q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
        ((q₄ ⊞ (⊟ q₅)) ⊟ (q₀ ⊠ (q₁ ⊟ q₂))) q₃ (s2 , mj , tt) refl

open BT public

-- I4. Non-vacuity: the constant c over [a,b].
between-const : (c a b : QExpr) → inUnit a → inUnit b → qle a b →
  rEq (rofQ (qmul c (qsub b a))) (between (constF c) a b)
between-const c a b ha hb hab =
  rle-antisymm (rofQ (qmul c (qsub b a))) (between (constF c) a b) (fst band) (snd band)
  where
  band = between-band (constF c) a b ha hb hab c c (λ _ _ _ _ → qle-refl c , qle-refl c)

-- ═══ I5 (2026-12-18, addendum 40): additivity in the act — over [0,x] and over [a,b] ═══

I-add : (F G : UCFun) (x : QExpr) (n : ℕ) (a : QExpr) (d : ℕ) →
  qEq (I (add F G) x a d n) (qadd (I F x a d n) (I G x a d n))
I-add F G x zero a d = dist (UCFun.f F a) (UCFun.f G a) (W x a d)
I-add F G x (suc n) a d =
  qEq-trans (qadd (I (add F G) x a (suc d) n) (I (add F G) x a' (suc d) n))
    (qadd (qadd (I F x a (suc d) n) (I G x a (suc d) n)) (qadd (I F x a' (suc d) n) (I G x a' (suc d) n)))
    (qadd (qadd (I F x a (suc d) n) (I F x a' (suc d) n)) (qadd (I G x a (suc d) n) (I G x a' (suc d) n)))
    (qadd-respects (I (add F G) x a (suc d) n) (qadd (I F x a (suc d) n) (I G x a (suc d) n))
      (I (add F G) x a' (suc d) n) (qadd (I F x a' (suc d) n) (I G x a' (suc d) n))
      (I-add F G x n a (suc d)) (I-add F G x n a' (suc d)))
    (swap4 (I F x a (suc d) n) (I G x a (suc d) n) (I F x a' (suc d) n) (I G x a' (suc d) n))
  where a' = qadd a (qeps (suc d))

I-neg : (F : UCFun) (x : QExpr) (n : ℕ) (a : QExpr) (d : ℕ) → qEq (I (neg F) x a d n) (qneg (I F x a d n))
I-neg F x zero a d = neg-mul (UCFun.f F a) (W x a d)
I-neg F x (suc n) a d =
  qEq-trans (qadd (I (neg F) x a (suc d) n) (I (neg F) x a' (suc d) n))
    (qadd (qneg (I F x a (suc d) n)) (qneg (I F x a' (suc d) n)))
    (qneg (qadd (I F x a (suc d) n) (I F x a' (suc d) n)))
    (qadd-respects (I (neg F) x a (suc d) n) (qneg (I F x a (suc d) n)) (I (neg F) x a' (suc d) n) (qneg (I F x a' (suc d) n))
      (I-neg F x n a (suc d)) (I-neg F x n a' (suc d)))
    (neg-add (I F x a (suc d) n) (I F x a' (suc d) n))
  where a' = qadd a (qeps (suc d))

-- ∫₀ˣ(f+g) ≈ ∫₀ˣf + ∫₀ˣg and ∫₀ˣ(−f) ≈ −∫₀ˣf, term by term, for any rational x.
upTo-add : (F G : UCFun) (x : QExpr) → rEq (upTo (add F G) x) (radd (upTo F x) (upTo G x))
upTo-add F G x = rEq-of-seq (upTo (add F G) x) (radd (upTo F x) (upTo G x)) (λ n → I-add F G x n qzero zero)

upTo-neg : (F : UCFun) (x : QExpr) → rEq (upTo (neg F) x) (rneg (upTo F x))
upTo-neg F x = rEq-of-seq (upTo (neg F) x) (rneg (upTo F x)) (λ n → I-neg F x n qzero zero)

-- ∫ₐᵇ(f+g) ≈ ∫ₐᵇf + ∫ₐᵇg and ∫ₐᵇ(−f) ≈ −∫ₐᵇf.
between-fadd : (F G : UCFun) (a b : QExpr) → rEq (between (add F G) a b) (radd (between F a b) (between G a b))
between-fadd F G a b = rEq-of-seq (between (add F G) a b) (radd (between F a b) (between G a b)) step
  where
  step : (n : ℕ) → qEq (seq (between (add F G) a b) n) (seq (radd (between F a b) (between G a b)) n)
  step n = qEq-trans (qadd Sb (qneg Sa)) (qadd (qadd Fb Gb) (qneg (qadd Fa Ga)))
      (qadd (qadd Fb (qneg Fa)) (qadd Gb (qneg Ga)))
      (qadd-respects Sb (qadd Fb Gb) (qneg Sa) (qneg (qadd Fa Ga)) (I-add F G b n qzero zero)
        (qneg-respects Sa (qadd Fa Ga) (I-add F G a n qzero zero)))
      (qring (envR (Fb ∷ Gb ∷ Fa ∷ Ga ∷ [])) ((q₀ ⊞ q₁) ⊞ (⊟ (q₂ ⊞ q₃))) ((q₀ ⊞ (⊟ q₂)) ⊞ (q₁ ⊞ (⊟ q₃))) refl)
    where
    Sb Sa Fb Fa Gb Ga : QExpr
    Sb = I (add F G) b qzero zero n
    Sa = I (add F G) a qzero zero n
    Fb = I F b qzero zero n
    Fa = I F a qzero zero n
    Gb = I G b qzero zero n
    Ga = I G a qzero zero n

between-neg : (F : UCFun) (a b : QExpr) → rEq (between (neg F) a b) (rneg (between F a b))
between-neg F a b = rEq-of-seq (between (neg F) a b) (rneg (between F a b)) step
  where
  step : (n : ℕ) → qEq (seq (between (neg F) a b) n) (seq (rneg (between F a b)) n)
  step n = qEq-trans (qadd Sb (qneg Sa)) (qadd (qneg Fb) (qneg (qneg Fa))) (qneg (qadd Fb (qneg Fa)))
      (qadd-respects Sb (qneg Fb) (qneg Sa) (qneg (qneg Fa)) (I-neg F b n qzero zero)
        (qneg-respects Sa (qneg Fa) (I-neg F a n qzero zero)))
      (qring (envR (Fb ∷ Fa ∷ [])) ((⊟ q₀) ⊞ (⊟ (⊟ q₁))) (⊟ (q₀ ⊞ (⊟ q₁))) refl)
    where
    Sb Sa Fb Fa : QExpr
    Sb = I (neg F) b qzero zero n
    Sa = I (neg F) a qzero zero n
    Fb = I F b qzero zero n
    Fa = I F a qzero zero n
