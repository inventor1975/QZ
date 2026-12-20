-- VR.Numbers.RealsNLUpToR — Newton–Leibniz at REAL points (2026-12-18, the holes queue).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsNLUpToR.lean (and of RealsNLUpTo.nl_upTo_seq).
--   G0 the depth-n form of nl-upTo (a projection: in Agda the witness is data)                    (nl-upTo-seq)
--   G1 |x − y| ≤ d, |x − y| ≤ ε_{δ 0}, |f| ≤ C on [0,1] ⇒ |g x − g y| ≤ (C + 1)·d                (g-lip)
--   G2 n ↦ g(x_n) is a real, g(x)                                                                (GR.gR)
--   G3 ∫₀ˣ f ≈ g(x) − g(0); G4 ∫ₐᵇ f ≈ g(b) − g(a); G5 at a rational q, g q        (GR.nl-upToR, GR.nl-betweenR, GR.gR-rat)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 46 (938daf0).
-- Not claimed: g given only on reals; endpoints whose terms leave [0,1].
-- Linear steps are checked Farkas certificates (generated from tools/gen/RealsNLUpToR.agda.in by vrgen.py).
-- --safe --without-K, no postulates.
module VR.Numbers.RealsNLUpToR where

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
open import VR.Numbers.RealsIntegralUpTo using (upTo; I)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv)
open import VR.Numbers.RealsNLUpTo using (module NLC)
open import VR.Numbers.RealsProduct using (ucf-bound)
open import VR.Numbers.RealsUpToR using (module UR; bound-eps; bound-of-close)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- G0. The depth-n form of nl-upTo, uniform in the rational x.
nl-upTo-seq : (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) (x : QExpr) → inUnit x →
  (k n : ℕ) → δ k ≤ n → qclose (I F x qzero zero n) (qsub (g x) (g qzero)) (qeps k)
nl-upTo-seq F g δ hg x hx k n hn = snd (NLC.nl-upTo F g δ hg x hx k) n hn

-- G1's linear pieces.
pos-c1 : (fx C : QExpr) → qclose fx qzero C → qle qzero (qadd C qone)
pos-c1 fx C (f1 , f2) = (lin (envR ((fx) ∷ (C) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 2 pzero (padd (atom 1) pone) ((f1) , (f2) , tt) refl)

up-f : (fx C e0 : QExpr) → qclose fx qzero C → qle e0 qone → qle (qadd fx e0) (qadd C qone)
up-f fx C e0 (f1 , f2) he = (lin (envR ((fx) ∷ (C) ∷ (e0) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (atom 2)) (padd (atom 1) pone) ((f1) , (he) , tt) refl)

lo-f : (fx C e0 : QExpr) → qclose fx qzero C → qle e0 qone → qle (qneg (qadd C qone)) (qsub fx e0)
lo-f fx C e0 (f1 , f2) he = (lin (envR ((fx) ∷ (C) ∷ (e0) ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 1) pone)) (padd (atom 0) (pneg (atom 2))) ((f2) , (he) , tt) refl)

nonneg-d : (x y : QExpr) → qle x y → qle qzero (qsub y x)
nonneg-d x y h = (lin (envR ((x) ∷ (y) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((h) , tt) refl)

lip-of-band : (gx gy fx C d e0 x y : QExpr) → qle (qmul (qsub fx e0) (qsub y x)) (qsub gy gx) →
  qle (qsub gy gx) (qmul (qadd fx e0) (qsub y x)) → qclose fx qzero C → qle e0 qone → qle x y → qle (qsub y x) d →
  qclose gx gy (qmul (qadd C qone) d)
lip-of-band gx gy fx C d e0 x y b1 b2 hf he hxy hd =
  (lin (envR ((gx) ∷ (gy) ∷ (fx) ∷ (C) ∷ (d) ∷ (e0) ∷ (x) ∷ (y) ∷ [])) (((pmul (padd (atom 2) (pneg (atom 5))) (padd (atom 7) (pneg (atom 6)))) , (padd (atom 1) (pneg (atom 0)))) ∷ ((pmul (pneg (padd (atom 3) pone)) (padd (atom 7) (pneg (atom 6)))) , (pmul (padd (atom 2) (pneg (atom 5))) (padd (atom 7) (pneg (atom 6))))) ∷ ((pmul (padd (atom 7) (pneg (atom 6))) (padd (atom 3) pone)) , (pmul (atom 4) (padd (atom 3) pone))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (pmul (padd (atom 3) pone) (atom 4)) ((b1) , (m2) , (m3) , tt) refl) ,
  (lin (envR ((gx) ∷ (gy) ∷ (fx) ∷ (C) ∷ (d) ∷ (e0) ∷ (x) ∷ (y) ∷ [])) (((padd (atom 1) (pneg (atom 0))) , (pmul (padd (atom 2) (atom 5)) (padd (atom 7) (pneg (atom 6))))) ∷ ((pmul (padd (atom 2) (atom 5)) (padd (atom 7) (pneg (atom 6)))) , (pmul (padd (atom 3) pone) (padd (atom 7) (pneg (atom 6))))) ∷ ((pmul (padd (atom 7) (pneg (atom 6))) (padd (atom 3) pone)) , (pmul (atom 4) (padd (atom 3) pone))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (pmul (padd (atom 3) pone) (atom 4))) (padd (atom 0) (pneg (atom 1))) ((b2) , (m1) , (m3) , tt) refl)
  where
  yx = nonneg-d x y hxy
  m1 = qmul-le-mul-of-nonneg (qadd fx e0) (qadd C qone) (qsub y x) (up-f fx C e0 hf he) yx
  m2 = qmul-le-mul-of-nonneg (qneg (qadd C qone)) (qsub fx e0) (qsub y x) (lo-f fx C e0 hf he) yx
  m3 = qmul-le-mul-of-nonneg (qsub y x) d (qadd C qone) hd (pos-c1 fx C hf)

near-of-close : (x y e : QExpr) → qclose x y e → qle (qsub y x) e
near-of-close x y e (h1 , h2) = (lin (envR ((x) ∷ (y) ∷ (e) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (atom 2) ((h2) , tt) refl)

-- G1. An antiderivative is (C + 1)-Lipschitz between points at most ε_{δ 0} apart.
g-lip : (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) (C : QExpr) →
  ((p : QExpr) → inUnit p → qclose (UCFun.f F p) qzero C) → (x y d : QExpr) → inUnit x → inUnit y →
  qclose x y d → qclose x y (qeps (δ 0)) → qclose (g x) (g y) (qmul (qadd C qone) d)
g-lip F g δ hg C hC x y d hx hy hxy hs = go (qle-total x y)
  where
  go : qle x y ⊎ qle y x → qclose (g x) (g y) (qmul (qadd C qone) d)
  go (inl h) = lip-of-band (g x) (g y) (UCFun.f F x) C d (qeps 0) x y (fst Bd) (snd Bd) (hC x hx) (qle-refl qone) h
      (near-of-close x y d hxy)
    where Bd = hg 0 x y hx hy h (near-of-close x y (qeps (δ 0)) hs)
  go (inr h) = qclose-symm (g y) (g x) (qmul (qadd C qone) d)
      (lip-of-band (g y) (g x) (UCFun.f F y) C d (qeps 0) y x (fst Bd) (snd Bd) (hC y hy) (qle-refl qone) h
        (fst hxy))
    where Bd = hg 0 y x hy hx h (fst hs)

sum-close : (Ia Ib ga gb g0 e1 e : QExpr) → qclose Ib (qsub gb g0) e1 → qclose Ia (qsub ga g0) e1 → qle (qadd e1 e1) e →
  qclose (qadd Ib (qneg Ia)) (qadd gb (qneg ga)) e
sum-close Ia Ib ga gb g0 e1 e (b1 , b2) (a1 , a2) he =
  (lin (envR ((Ia) ∷ (Ib) ∷ (ga) ∷ (gb) ∷ (g0) ∷ (e1) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (padd (atom 3) (pneg (atom 4))))) , (atom 5)) ∷ ((pneg (atom 5)) , (padd (atom 0) (pneg (padd (atom 2) (pneg (atom 4)))))) ∷ ((padd (atom 5) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 3) (pneg (atom 2))))) (atom 6) ((b1) , (a2) , (he) , tt) refl) ,
  (lin (envR ((Ia) ∷ (Ib) ∷ (ga) ∷ (gb) ∷ (g0) ∷ (e1) ∷ (e) ∷ [])) (((pneg (atom 5)) , (padd (atom 1) (pneg (padd (atom 3) (pneg (atom 4)))))) ∷ ((padd (atom 0) (pneg (padd (atom 2) (pneg (atom 4))))) , (atom 5)) ∷ ((padd (atom 5) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 6)) (padd (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 3) (pneg (atom 2))))) ((b2) , (a1) , (he) , tt) refl)

module GR (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) where
  C : QExpr
  C = fst (ucf-bound F)
  hC : (p : QExpr) → inUnit p → qclose (UCFun.f F p) qzero C
  hC = snd (snd (ucf-bound F))
  B : ℕ
  B = fst (qexpr-bound (qadd C qone))
  hB : qle (qadd C qone) (qofInt (pow2 B))
  hB = bound-of-close (qadd C qone) (qofInt (pow2 B)) (snd (qexpr-bound (qadd C qone)))

  -- G2. g at a real x whose terms lie in [0,1].
  gR : (x : RExpr) → ((n : ℕ) → inUnit (seq x n)) → RExpr
  gR x hx = rexpr (λ n → g (seq x n)) cy
    where
    cy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (g (seq x m)) (g (seq x n)) (qeps k))
    cy k = fst (cauchy x (k + B + δ 0)) , λ m n hm hn →
      qclose-mono (g (seq x m)) (g (seq x n)) (qmul (qadd C qone) (qeps (k + B))) (qeps k)
        (g-lip F g δ hg C hC (seq x m) (seq x n) (qeps (k + B)) (hx m) (hx n)
          (qclose-mono (seq x m) (seq x n) (qeps (k + B + δ 0)) (qeps (k + B)) (c m n hm hn)
            (rc-qeps-anti {k + B} {k + B + δ 0} (≤-+-r (k + B) (δ 0))))
          (qclose-mono (seq x m) (seq x n) (qeps (k + B + δ 0)) (qeps (δ 0)) (c m n hm hn)
            (rc-qeps-anti {δ 0} {k + B + δ 0} (≤-+-l (k + B) (δ 0)))))
        (bound-eps (qadd C qone) B hB k)
      where c = snd (cauchy x (k + B + δ 0))

  -- G3. Newton–Leibniz on [0, x] for a real x.
  nl-upToR : (x : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) →
    rEq (UR.upToR F x hx) (radd (gR x hx) (rneg (rofQ (g qzero))))
  nl-upToR x hx k = δ k , λ n hn → nl-upTo-seq F g δ hg (seq x n) (hx n) k n hn

  -- G4. Newton–Leibniz on [a, b] for real a, b.
  nl-betweenR : (a b : RExpr) (ha : (n : ℕ) → inUnit (seq a n)) (hb : (n : ℕ) → inUnit (seq b n)) →
    rEq (UR.betweenR F a b ha hb) (radd (gR b hb) (rneg (gR a ha)))
  nl-betweenR a b ha hb k = δ (suc k) , λ n hn →
    sum-close (I F (seq a n) qzero zero n) (I F (seq b n) qzero zero n) (g (seq a n)) (g (seq b n)) (g qzero)
      (qeps (suc k)) (qeps k)
      (nl-upTo-seq F g δ hg (seq b n) (hb n) (suc k) n hn) (nl-upTo-seq F g δ hg (seq a n) (ha n) (suc k) n hn)
      (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))

  -- G5. At a rational q, g q.
  gR-rat : (q : QExpr) (hq : inUnit q) → rEq (gR (rofQ q) (λ _ → hq)) (rofQ (g q))
  gR-rat q hq = rEq-of-seq (gR (rofQ q) (λ _ → hq)) (rofQ (g q)) (λ n → qEq-refl (g q))
