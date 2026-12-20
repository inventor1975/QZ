-- VR.Numbers.RealsBrouwer — Brouwer's fixed-point theorem on [0,1] for every uniformly continuous act (curator
-- 2026-12-16 23:21 «закрываем дыры»). Twin of ../VR/VRCycle/VR/Numbers/RealsBrouwer.lean. If f maps the rationals of
-- [0,1] into [0,1], h(x) = x − f(x) is again an act (modulus k ↦ (k+1) + ω(k+1)), h(0) ≤ 0 ≤ h(1), and the IVT gives
-- a real c ∈ [0,1] with f(c) ≈ c — exactly. Not claimed: f with real values at rationals (LLPO), dimension ≥ 2.
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 16 (26a746a).
-- The linear steps are checked Farkas certificates. --safe --without-K, no postulates.
module VR.Numbers.RealsBrouwer where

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
open import VR.Numbers.RealsIVT

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

zero-le-one : qle qzero qone
zero-le-one = lin (envR []) [] [] 0 1 pzero pone tt refl

e1-le-one : qle (qeps 1) qone
e1-le-one = lin (envR (qeps 1 ∷ qeps zero ∷ [])) ((q₀ ⊞ q₀ , q₁) ∷ (q₁ , pone) ∷ (pzero , q₀) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
  q₀ pone
  (qle-of-qEq (qadd (qeps 1) (qeps 1)) (qeps zero) (qeps-succ-add 0) ,
   qle-of-qEq (qeps zero) qone qeps-zero , qeps-nonneg 1 , tt) refl

-- B1: h(x) = x − f(x), an act with modulus k ↦ (k+1) + ω(k+1).
shift : UCFun → UCFun
shift F = record { f = λ x → qsub x (UCFun.f F x) ; ω = λ k → suc k + UCFun.ω F (suc k) ; hω = hw }
  where
  open UCFun F
  hw : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (suc k + ω (suc k))) →
    qclose (qsub x (f x)) (qsub y (f y)) (qeps k)
  hw k x y hx hy hc = up , dn
    where
    E e1 ew ek : QExpr
    E = qeps (suc k + ω (suc k))
    e1 = qeps (suc k)
    ew = qeps (ω (suc k))
    ek = qeps k
    a1 : qle E e1
    a1 = qeps-le-add (suc k) (ω (suc k))
    a2 : qle E ew
    a2 = rc-qeps-anti (≤-+-l (suc k) (ω (suc k)))
    s : qle (qadd e1 e1) ek
    s = qle-of-qEq (qadd e1 e1) ek (qeps-succ-add k)
    cw : qclose x y ew
    cw = lin (envR (x ∷ y ∷ E ∷ ew ∷ [])) ((q₀ ⊟ q₁ , q₂) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₃
           (fst hc , a2 , tt) refl ,
         lin (envR (x ∷ y ∷ E ∷ ew ∷ [])) ((⊟ q₂ , q₀ ⊟ q₁) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁)
           (snd hc , a2 , tt) refl
    cf : qclose (f x) (f y) e1
    cf = hω (suc k) x y hx hy cw
    env = envR (x ∷ y ∷ f x ∷ f y ∷ E ∷ e1 ∷ ek ∷ [])
    up : qle (qsub (qsub x (f x)) (qsub y (f y))) ek
    up = lin env ((q₀ ⊟ q₁ , q₄) ∷ (q₄ , q₅) ∷ (⊟ q₅ , q₂ ⊟ q₃) ∷ (q₅ ⊞ q₅ , q₆) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
           ((q₀ ⊟ q₂) ⊟ (q₁ ⊟ q₃)) q₆ (fst hc , a1 , snd cf , s , tt) refl
    dn : qle (qneg ek) (qsub (qsub x (f x)) (qsub y (f y)))
    dn = lin env ((⊟ q₄ , q₀ ⊟ q₁) ∷ (q₄ , q₅) ∷ (q₂ ⊟ q₃ , q₅) ∷ (q₅ ⊞ q₅ , q₆) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
           (⊟ q₆) ((q₀ ⊟ q₂) ⊟ (q₁ ⊟ q₃)) (snd hc , a1 , fst cf , s , tt) refl

-- B2: Brouwer on [0,1].
brouwer : (F : UCFun) → ((p : QExpr) → inUnit p → inUnit (UCFun.f F p)) →
  Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR F c hc) c))
brouwer F hmap = c , hc , fix
  where
  open UCFun F
  u0 : inUnit qzero
  u0 = qle-refl qzero , zero-le-one
  u1 : inUnit qone
  u1 = zero-le-one , qle-refl qone
  h0 : qle (qsub qzero (f qzero)) qzero
  h0 = lin (envR (f qzero ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 0 (pzero ⊟ q₀) pzero (fst (hmap qzero u0) , tt) refl
  h1 : qle qzero (qsub qone (f qone))
  h1 = lin (envR (f qone ∷ [])) ((q₀ , pone) ∷ []) (1 ∷ []) 0 0 pzero (pone ⊟ q₀) (snd (hmap qone u1) , tt) refl
  r = ivt (shift F) h0 h1
  c : RExpr
  c = fst r
  hc : (n : ℕ) → inUnit (seq c n)
  hc = fst (snd r)
  fix : rEq (onR F c hc) c
  fix k = fst (snd (snd r) k) , go
    where
    go : (n : ℕ) → fst (snd (snd r) k) ≤ n → qclose (f (seq c n)) (seq c n) (qeps k)
    go n hn =
      lin env ((⊟ q₂ , (q₀ ⊟ q₁) ⊟ pzero) ∷ []) (1 ∷ []) 0 0 (q₁ ⊟ q₀) q₂ (snd z , tt) refl ,
      lin env (((q₀ ⊟ q₁) ⊟ pzero , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) (q₁ ⊟ q₀) (fst z , tt) refl
      where
      z = snd (snd (snd r) k) n hn
      env = envR (seq c n ∷ f (seq c n) ∷ qeps k ∷ [])

-- f(x) = 1 − x/2.
halfBack : UCFun
halfBack = record { f = λ x → qsub qone (qmul x (qeps 1)) ; ω = λ k → k ; hω = hw }
  where
  hw : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps k) →
    qclose (qsub qone (qmul x (qeps 1))) (qsub qone (qmul y (qeps 1))) (qeps k)
  hw k x y _ _ h =
    lin env (((⊟ q₃) ⊠ q₂ , (q₀ ⊟ q₁) ⊠ q₂) ∷ (q₂ ⊠ q₃ , pone ⊠ q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
      ((pone ⊟ (q₀ ⊠ q₂)) ⊟ (pone ⊟ (q₁ ⊠ q₂))) q₃ (m2 , p1 , tt) refl ,
    lin env (((q₀ ⊟ q₁) ⊠ q₂ , q₃ ⊠ q₂) ∷ (q₂ ⊠ q₃ , pone ⊠ q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (⊟ q₃) ((pone ⊟ (q₀ ⊠ q₂)) ⊟ (pone ⊟ (q₁ ⊠ q₂))) (m1 , p1 , tt) refl
    where
    env = envR (x ∷ y ∷ qeps 1 ∷ qeps k ∷ [])
    m1 = qmul-le-mul-of-nonneg (qsub x y) (qeps k) (qeps 1) (fst h) (qeps-nonneg 1)
    m2 = qmul-le-mul-of-nonneg (qneg (qeps k)) (qsub x y) (qeps 1) (snd h) (qeps-nonneg 1)
    p1 = qmul-le-mul-of-nonneg (qeps 1) qone (qeps k) e1-le-one (qeps-nonneg k)

halfBack-map : (p : QExpr) → inUnit p → inUnit (UCFun.f halfBack p)
halfBack-map p (a , b) =
  lin env ((q₀ ⊠ q₁ , pone ⊠ q₁) ∷ (q₁ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (pone ⊟ (q₀ ⊠ q₁)) (mb , e1-le-one , tt) refl ,
  lin env ((pzero ⊠ q₁ , q₀ ⊠ q₁) ∷ []) (1 ∷ []) 0 0 (pone ⊟ (q₀ ⊠ q₁)) pone (ma , tt) refl
  where
  env = envR (p ∷ qeps 1 ∷ [])
  ma = qmul-le-mul-of-nonneg qzero p (qeps 1) a (qeps-nonneg 1)
  mb = qmul-le-mul-of-nonneg p qone (qeps 1) b (qeps-nonneg 1)

-- B3: the fixed point of 1 − x/2 satisfies c + c/2 = 1 (c = 2/3).
halfBack-fixed : Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR halfBack c hc) c ×
  ((k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (qadd (seq c n) (qmul (seq c n) (qeps 1))) qone (qeps k)))))
halfBack-fixed = c , hc , hf , two-thirds
  where
  r = brouwer halfBack halfBack-map
  c = fst r
  hc = fst (snd r)
  hf = snd (snd r)
  two-thirds : (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (qadd (seq c n) (qmul (seq c n) (qeps 1))) qone (qeps k))
  two-thirds k = fst (hf k) , go
    where
    go : (n : ℕ) → fst (hf k) ≤ n → qclose (qadd (seq c n) (qmul (seq c n) (qeps 1))) qone (qeps k)
    go n hn =
      lin env ((⊟ q₂ , (pone ⊟ (q₀ ⊠ q₁)) ⊟ q₀) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊞ (q₀ ⊠ q₁)) ⊟ pone) q₂ (snd z , tt) refl ,
      lin env (((pone ⊟ (q₀ ⊠ q₁)) ⊟ q₀ , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) ((q₀ ⊞ (q₀ ⊠ q₁)) ⊟ pone) (fst z , tt) refl
      where
      z = snd (hf k) n hn
      env = envR (seq c n ∷ qeps 1 ∷ qeps k ∷ [])
