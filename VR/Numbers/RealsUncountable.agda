-- VR.Numbers.RealsUncountable — VR's reals are not enumerable (curator 2026-12-16 18:14 «Да»). Twin of
-- ../VR/VRCycle/VR/Numbers/RealsUncountable.lean — and STRONGER: here for EVERY sequence of reals, because an Agda
-- RExpr carries its modulus as data (Lean needs the moduli as a hypothesis, RSeqM). Nested intervals [a_n, a_n + ε_{ix n}],
-- quartered; at step n read x_n to within an eighth and keep the right quarter if the reading is ≤ the midpoint, the left
-- otherwise (one rational comparison). The limit is apart from every x_n by a positive rational gap.
-- The linear steps are checked Farkas certificates. --safe --without-K, no postulates.
-- MEASURED 2026-12-16: `with` on a case split whose goal mentions `a (suc m)` exhausted 16G (the conversion unfolds
-- the rational comparison on symbolic terms); every case split here is therefore a function taking the case as an
-- argument (step-gen, apart-gen, nest by distance), and nextA is opaque.
module VR.Numbers.RealsUncountable where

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

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- The width index: the interval at step n has width ε_{ix n} = 4^{-n}.
ix : ℕ → ℕ
ix zero = zero
ix (suc n) = suc (suc (ix n))

ix-ge : (n : ℕ) → n ≤ ix n
ix-ge zero = z≤n
ix-ge (suc n) = s≤s (≤-trans (ix-ge n) ≤-suc)

-- One step: the right quarter (a + 3W) if the reading q is ≤ the midpoint a + 2W, else the left (a).
pickA : {P : Set} → Dec P → QExpr → QExpr → QExpr
pickA (yes _) u v = u
pickA (no _) u v = v

pick-cases : {P : Set} (d : Dec P) (u v : QExpr) → (P × (pickA d u v ≡ u)) ⊎ ((¬ P) × (pickA d u v ≡ v))
pick-cases (yes p) u v = inl (p , refl)
pick-cases (no p) u v = inr (p , refl)

flip-le : {u v : QExpr} → ¬ qle u v → qle u v ⊎ qle v u → qle v u
flip-le hq (inl h) = ⊥-elim (hq h)
flip-le hq (inr h) = h

three : QExpr → QExpr
three W = qadd (qadd W W) W

-- Opaque: outside, only its two cases are known — so the type checker never unfolds the comparison on symbolic terms
-- (measured 2026-12-16: transparent, `step-le` ran out of 16G).
opaque
  nextA : QExpr → QExpr → QExpr → QExpr
  nextA a W q = pickA (qle-dec q (qadd a (qadd W W))) (qadd a (three W)) a

opaque
  unfolding nextA
  nextA-cases : (a W q : QExpr) →
    (qle q (qadd a (qadd W W)) × (nextA a W q ≡ qadd a (three W))) ⊎ ((¬ qle q (qadd a (qadd W W))) × (nextA a W q ≡ a))
  nextA-cases a W q = pick-cases (qle-dec q (qadd a (qadd W W))) (qadd a (three W)) a

-- The two possible steps, checked once.
step-right : (a W W1 w : QExpr) → qle (qadd W W) W1 → qle (qadd W1 W1) w → qle qzero W →
  qle a (qadd a (three W)) × qle (qadd (qadd a (three W)) W) (qadd a w)
step-right a W W1 w h1 h2 h0 =
  lin env hs (0 ∷ 0 ∷ 3 ∷ []) 0 0 q₀ (q₀ ⊞ ((q₁ ⊞ q₁) ⊞ q₁)) (h1 , h2 , h0 , tt) refl ,
  lin env hs (2 ∷ 1 ∷ 0 ∷ []) 0 0 ((q₀ ⊞ ((q₁ ⊞ q₁) ⊞ q₁)) ⊞ q₁) (q₀ ⊞ q₃) (h1 , h2 , h0 , tt) refl
  where
  env = envR (a ∷ W ∷ W1 ∷ w ∷ [])
  hs = (q₁ ⊞ q₁ , q₂) ∷ (q₂ ⊞ q₂ , q₃) ∷ (pzero , q₁) ∷ []

step-left : (a W W1 w : QExpr) → qle (qadd W W) W1 → qle (qadd W1 W1) w → qle qzero W →
  qle a a × qle (qadd a W) (qadd a w)
step-left a W W1 w h1 h2 h0 =
  qle-refl a ,
  lin env hs (2 ∷ 1 ∷ 3 ∷ []) 0 0 (q₀ ⊞ q₁) (q₀ ⊞ q₃) (h1 , h2 , h0 , tt) refl
  where
  env = envR (a ∷ W ∷ W1 ∷ w ∷ [])
  hs = (q₁ ⊞ q₁ , q₂) ∷ (q₂ ⊞ q₂ , q₃) ∷ (pzero , q₁) ∷ []

module Diag (x : ℕ → RExpr) where

  μ : ℕ → ℕ → ℕ
  μ n k = fst (cauchy (x n) k)

  -- The reading of the n-th real, to within an eighth of the n-th interval.
  apx : ℕ → QExpr
  apx n = seq (x n) (μ n (suc (suc (suc (ix n)))))

  -- The left ends of the nested intervals.
  a : ℕ → QExpr
  a zero = qzero
  a (suc n) = nextA (a n) (qeps (suc (suc (ix n)))) (apx n)

  quarter1 : (m : ℕ) → qle (qadd (qeps (suc (suc (ix m)))) (qeps (suc (suc (ix m))))) (qeps (suc (ix m)))
  quarter1 m = qle-of-qEq (qadd (qeps (suc (suc (ix m)))) (qeps (suc (suc (ix m))))) (qeps (suc (ix m))) (qeps-succ-add (suc (ix m)))

  quarter2 : (m : ℕ) → qle (qadd (qeps (suc (ix m))) (qeps (suc (ix m)))) (qeps (ix m))
  quarter2 m = qle-of-qEq (qadd (qeps (suc (ix m))) (qeps (suc (ix m)))) (qeps (ix m)) (qeps-succ-add (ix m))

  -- The two-case step, on a generic value b of the next left end.
  step-gen : (m : ℕ) (b : QExpr) →
    (qle (apx m) (qadd (a m) (qadd (qeps (suc (suc (ix m)))) (qeps (suc (suc (ix m)))))) × (b ≡ qadd (a m) (three (qeps (suc (suc (ix m)))))))
    ⊎ ((¬ qle (apx m) (qadd (a m) (qadd (qeps (suc (suc (ix m)))) (qeps (suc (suc (ix m))))))) × (b ≡ a m)) →
    qle (a m) b × qle (qadd b (qeps (suc (suc (ix m))))) (qadd (a m) (qeps (ix m)))
  step-gen m b (inl (_ , refl)) = step-right (a m) (qeps (suc (suc (ix m)))) (qeps (suc (ix m))) (qeps (ix m))
    (quarter1 m) (quarter2 m) (qeps-nonneg (suc (suc (ix m))))
  step-gen m b (inr (_ , refl)) = step-left (a m) (qeps (suc (suc (ix m)))) (qeps (suc (ix m))) (qeps (ix m))
    (quarter1 m) (quarter2 m) (qeps-nonneg (suc (suc (ix m))))

  step-le : (m : ℕ) → qle (a m) (a (suc m)) × qle (qadd (a (suc m)) (qeps (ix (suc m)))) (qadd (a m) (qeps (ix m)))
  step-le m = step-gen m (a (suc m)) (nextA-cases (a m) (qeps (suc (suc (ix m)))) (apx m))

  -- Nesting: for n ≤ m, [a_m, a_m + w_m] ⊆ [a_n, a_n + w_n].
  NestP : ℕ → ℕ → Set
  NestP n m = qle (a n) (a m) × qle (qadd (a m) (qeps (ix m))) (qadd (a n) (qeps (ix n)))

  nest-refl : (n : ℕ) → NestP n n
  nest-refl n = qle-refl (a n) , qle-refl (qadd (a n) (qeps (ix n)))

  nest-step : (n m : ℕ) → NestP n m → NestP n (suc m)
  nest-step n m h =
    qle-trans (a n) (a m) (a (suc m)) (fst h) (fst (step-le m)) ,
    qle-trans (qadd (a (suc m)) (qeps (ix (suc m)))) (qadd (a m) (qeps (ix m))) (qadd (a n) (qeps (ix n)))
      (snd (step-le m)) (snd h)

  -- Nesting, by the distance d: [a_{n+d}, a_{n+d} + w] ⊆ [a_n, a_n + w_n].
  plus : ℕ → ℕ → ℕ
  plus n zero = n
  plus n (suc d) = suc (plus n d)

  nest-d : (n d : ℕ) → NestP n (plus n d)
  nest-d n zero = nest-refl n
  nest-d n (suc d) = nest-step n (plus n d) (nest-d n d)

  plus-zero : (d : ℕ) → plus zero d ≡ d
  plus-zero zero = refl
  plus-zero (suc d) = cong suc (plus-zero d)

  plus-suc : (n d : ℕ) → plus (suc n) d ≡ suc (plus n d)
  plus-suc n zero = refl
  plus-suc n (suc d) = cong suc (plus-suc n d)

  le-plus : {n m : ℕ} → n ≤ m → Σ ℕ (λ d → plus n d ≡ m)
  le-plus {zero} {m} z≤n = m , plus-zero m
  le-plus {suc n} {suc m} (s≤s h) = fst (le-plus h) , trans (plus-suc n (fst (le-plus h))) (cong suc (snd (le-plus h)))

  -- Nesting: for n ≤ m, [a_m, a_m + w_m] ⊆ [a_n, a_n + w_n].
  nest : {n m : ℕ} → n ≤ m → NestP n m
  nest {n} h = subst (NestP n) (snd (le-plus h)) (nest-d n (fst (le-plus h)))

  -- Two points of the k-th interval are within ε_k.
  close-in : (k m n : ℕ) → k ≤ m → k ≤ n → qclose (a m) (a n) (qeps k)
  close-in k m n hm hn =
    lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₆ ps refl ,
    lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₆) (q₀ ⊟ q₁) ps refl
    where
    env = envR (a m ∷ a n ∷ a k ∷ qeps (ix m) ∷ qeps (ix n) ∷ qeps (ix k) ∷ qeps k ∷ [])
    hs = (q₂ , q₀) ∷ (q₀ ⊞ q₃ , q₂ ⊞ q₅) ∷ (q₂ , q₁) ∷ (q₁ ⊞ q₄ , q₂ ⊞ q₅) ∷ (pzero , q₃) ∷ (pzero , q₄) ∷ (q₅ , q₆) ∷ []
    ps = fst (nest hm) , snd (nest hm) , fst (nest hn) , snd (nest hn) , qeps-nonneg (ix m) , qeps-nonneg (ix n) ,
         rc-qeps-anti (ix-ge k) , tt

  -- The diagonal real.
  lim : RExpr
  lim = rexpr a (λ k → k , λ m n hm hn → close-in k m n hm hn)

  -- It lies in [0,1].
  lim-unit : (m : ℕ) → qle qzero (seq lim m) × qle (seq lim m) qone
  lim-unit m = fst (nest {zero} {m} z≤n) ,
    lin (envR (a m ∷ qeps (ix m) ∷ qeps zero ∷ [])) ((q₀ ⊞ q₁ , pzero ⊞ q₂) ∷ (pzero , q₁) ∷ (q₂ , pone) ∷ [])
      (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₀ pone (snd (nest {zero} {m} z≤n) , qeps-nonneg (ix m) , qle-of-qEq (qeps zero) qone qeps-zero , tt) refl

  -- It is apart from the n-th real, by the positive rational gap ε_{ix n + 3}.
  apart-gen : (n : ℕ) →
    (qle (apx n) (qadd (a n) (qadd (qeps (suc (suc (ix n)))) (qeps (suc (suc (ix n)))))) ×
      (a (suc n) ≡ qadd (a n) (three (qeps (suc (suc (ix n)))))))
    ⊎ ((¬ qle (apx n) (qadd (a n) (qadd (qeps (suc (suc (ix n)))) (qeps (suc (suc (ix n))))))) × (a (suc n) ≡ a n)) →
    rapart lim (x n)
  apart-gen n (inl (hq , e)) = inr (g3 , suc n + M , go)
    where
    W = qeps (suc (suc (ix n)))
    g3 = suc (suc (suc (ix n)))
    M = μ n g3
    hD : qle (qadd (qeps g3) (qeps g3)) W
    hD = qle-of-qEq (qadd (qeps g3) (qeps g3)) W (qeps-succ-add (suc (suc (ix n))))
    go : (m : ℕ) → suc n + M ≤ m → qle (qeps g3) (qsub (a m) (seq (x n) m))
    go m hm = lin (envR (a m ∷ seq (x n) m ∷ apx n ∷ a n ∷ W ∷ qeps g3 ∷ []))
      ((q₃ ⊞ ((q₄ ⊞ q₄) ⊞ q₄) , q₀) ∷ (q₁ ⊟ q₂ , q₅) ∷ (q₂ , q₃ ⊞ (q₄ ⊞ q₄)) ∷ (q₅ ⊞ q₅ , q₄) ∷ [])
      (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 q₅ (q₀ ⊟ q₁) (hA , hB , hq , hD , tt) refl
      where
      hA : qle (qadd (a n) (three W)) (a m)
      hA = subst (λ b → qle b (a m)) e (fst (nest (≤-trans (≤-+-r (suc n) M) hm)))
      hB : qle (qsub (seq (x n) m) (apx n)) (qeps g3)
      hB = fst (snd (cauchy (x n) g3) m M (≤-trans (≤-+-l (suc n) M) hm) ≤-refl)
  apart-gen n (inr (hq , e)) = inl (g3 , suc n + M , go)
    where
    W = qeps (suc (suc (ix n)))
    g3 = suc (suc (suc (ix n)))
    M = μ n g3
    hD : qle (qadd (qeps g3) (qeps g3)) W
    hD = qle-of-qEq (qadd (qeps g3) (qeps g3)) W (qeps-succ-add (suc (suc (ix n))))
    hC : qle (qadd (a n) (qadd W W)) (apx n)
    hC = flip-le {apx n} {qadd (a n) (qadd W W)} hq (qle-total (apx n) (qadd (a n) (qadd W W)))
    go : (m : ℕ) → suc n + M ≤ m → qle (qeps g3) (qsub (seq (x n) m) (a m))
    go m hm = lin (envR (a m ∷ seq (x n) m ∷ apx n ∷ a n ∷ W ∷ qeps g3 ∷ qeps (ix m) ∷ []))
      ((q₀ ⊞ q₆ , q₃ ⊞ q₄) ∷ (pzero , q₆) ∷ (⊟ q₅ , q₁ ⊟ q₂) ∷ (q₃ ⊞ (q₄ ⊞ q₄) , q₂) ∷ (q₅ ⊞ q₅ , q₄) ∷ [])
      (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 q₅ (q₁ ⊟ q₀) (hA , qeps-nonneg (ix m) , hB , hC , hD , tt) refl
      where
      hA : qle (qadd (a m) (qeps (ix m))) (qadd (a n) W)
      hA = subst (λ b → qle (qadd (a m) (qeps (ix m))) (qadd b W)) e (snd (nest (≤-trans (≤-+-r (suc n) M) hm)))
      hB : qle (qneg (qeps g3)) (qsub (seq (x n) m) (apx n))
      hB = snd (snd (cauchy (x n) g3) m M (≤-trans (≤-+-l (suc n) M) hm) ≤-refl)

  lim-apart : (n : ℕ) → rapart lim (x n)
  lim-apart n = apart-gen n (nextA-cases (a n) (qeps (suc (suc (ix n)))) (apx n))

open Diag public

-- Apart is not equal.
not-rEq-of-rapart : (x y : RExpr) → rapart x y → ¬ rEq x y
not-rEq-of-rapart x y (inl h) e = rlt-irrefl y (rlt-respects x y y y e (rEq-refl y) h)
not-rEq-of-rapart x y (inr h) e = rlt-irrefl y (rlt-respects y y x y (rEq-refl y) e h)

-- VR's reals are not enumerable: every sequence of reals misses a real in [0,1], apart from all its members.
reals-not-enumerable : (x : ℕ → RExpr) → Σ RExpr (λ y → ((n : ℕ) → rapart y (x n)) × ((n : ℕ) → ¬ rEq y (x n)))
reals-not-enumerable x = lim x , lim-apart x , λ n → not-rEq-of-rapart (lim x) (x n) (lim-apart x n)

-- No sequence of reals exhausts the reals.
no-list-covers : (x : ℕ → RExpr) → ¬ ((z : RExpr) → Σ ℕ (λ n → rEq (x n) z))
no-list-covers x hall =
  not-rEq-of-rapart (lim x) (x (fst (hall (lim x)))) (lim-apart x (fst (hall (lim x))))
    (rEq-symm (x (fst (hall (lim x)))) (lim x) (snd (hall (lim x))))
