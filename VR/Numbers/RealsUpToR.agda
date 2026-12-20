-- VR.Numbers.RealsUpToR — the integral up to a REAL endpoint (2026-12-18, holes queue «вещественные концы»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsUpToR.lean (and of RealsIntegralUpTo.upTo_cauchy).
--   R1 the modulus of ∫₀^q is F.ω k uniformly in the rational q                                     (upTo-cauchy)
--   R2 at every depth |I_x − I_y| ≤ C·d when |x − y| ≤ d and |f| ≤ C on [0,1]                      (I-lip)
--   R3 for a real x with terms in [0,1] the diagonal n ↦ I_{x_n}(n) is a real, ∫₀ˣ f                (upToR)
--   R4 equal reals give equal integrals                                                            (upToR-respects)
--   R5 at a rational q it is ∫₀^q                                                                  (upToR-rat)
--   R6 ∫ₐᵇ = ∫₀ᵇ − ∫₀ᵃ for real a, b; additive in the endpoints                          (betweenR, betweenR-add)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 43 (482fe2e).
--   F1/F2 the fundamental theorem at real points, hypotheses on the representatives      (UR.ftcR, UR.ftcR-left)
--   F3 F1 with hypotheses on the reals (rle)                                              (UR.ftcR-real)
--   F4 the left form on the reals; the small case is shared                     (UR.small-case, UR.ftcR-left-real)
-- Prediction for F1/F2: addendum 44 (912de45); for F3: addendum 45 (4bbe834); for F4: addendum 47 (77d01af).
-- Not claimed: endpoints whose terms leave [0,1]. (Newton–Leibniz at real points: RealsNLUpToR.)
-- Linear steps are checked Farkas certificates (generated from tools/gen/RealsUpToR.agda.in by vrgen.py).
-- --safe --without-K, no postulates.
module VR.Numbers.RealsUpToR where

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
open import VR.Numbers.RealsIVT using (inUnit; UCFun; module UC)
open import VR.Numbers.RealsIntegralUpTo using (upTo; I)
open import VR.Numbers.RealsFTC using (module FT)
open import VR.Numbers.RealsProduct using (ucf-bound)
open import VR.Numbers.RealsComplete using (rc-qeps-anti)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- R1. The modulus of ∫₀^q is F.ω k, whatever the rational q.
upTo-cauchy : (F : UCFun) (x : QExpr) (k m n : ℕ) → UCFun.ω F k ≤ m → UCFun.ω F k ≤ n →
  qclose (I F x qzero zero m) (I F x qzero zero n) (qeps k)
upTo-cauchy F x k m n hm hn = snd (cauchy (upTo F x) k) m n hm hn

-- Generic linear steps.
lip-c0 : (fx C : QExpr) → qclose fx qzero C → qle qzero C
lip-c0 fx C (c1 , c2) = (lin (envR ((fx) ∷ (C) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 0 pzero (atom 1) ((c1) , (c2) , tt) refl)

lip-hb : (fp C : QExpr) → qclose fp qzero C → qle (qneg C) fp × qle fp C
lip-hb fp C (c1 , c2) =
  (lin (envR ((fp) ∷ (C) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((c1) , (c2) , tt) refl) ,
  (lin (envR ((fp) ∷ (C) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (atom 0) (atom 1) ((c1) , (c2) , tt) refl)

lip-d : (x y d : QExpr) → qle (qneg d) (qsub x y) → qle (qsub y x) d
lip-d x y d h = (lin (envR ((x) ∷ (y) ∷ (d) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (atom 2) ((h) , tt) refl)

lip-d' : (x y d : QExpr) → qle (qsub x y) d → qle (qsub x y) d
lip-d' x y d h = h

lip-fin : (Sx Sy C x y d : QExpr) → qle (qmul (qneg C) (qsub y x)) (qsub Sy Sx) → qle (qsub Sy Sx) (qmul C (qsub y x)) →
  qle (qmul (qsub y x) C) (qmul d C) → qclose Sx Sy (qmul C d)
lip-fin Sx Sy C x y d b1 b2 m =
  (lin (envR ((Sx) ∷ (Sy) ∷ (C) ∷ (x) ∷ (y) ∷ (d) ∷ [])) (((pmul (pneg (atom 2)) (padd (atom 4) (pneg (atom 3)))) , (padd (atom 1) (pneg (atom 0)))) ∷ ((padd (atom 1) (pneg (atom 0))) , (pmul (atom 2) (padd (atom 4) (pneg (atom 3))))) ∷ ((pmul (padd (atom 4) (pneg (atom 3))) (atom 2)) , (pmul (atom 5) (atom 2))) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (pmul (atom 2) (atom 5)) ((b1) , (b2) , (m) , tt) refl) ,
  (lin (envR ((Sx) ∷ (Sy) ∷ (C) ∷ (x) ∷ (y) ∷ (d) ∷ [])) (((pmul (pneg (atom 2)) (padd (atom 4) (pneg (atom 3)))) , (padd (atom 1) (pneg (atom 0)))) ∷ ((padd (atom 1) (pneg (atom 0))) , (pmul (atom 2) (padd (atom 4) (pneg (atom 3))))) ∷ ((pmul (padd (atom 4) (pneg (atom 3))) (atom 2)) , (pmul (atom 5) (atom 2))) ∷ []) (0 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 2) (atom 5))) (padd (atom 0) (pneg (atom 1))) ((b1) , (b2) , (m) , tt) refl)

lip-fin' : (Sx Sy C x y d : QExpr) → qle (qmul (qneg C) (qsub x y)) (qsub Sx Sy) → qle (qsub Sx Sy) (qmul C (qsub x y)) →
  qle (qmul (qsub x y) C) (qmul d C) → qclose Sx Sy (qmul C d)
lip-fin' Sx Sy C x y d b1 b2 m =
  (lin (envR ((Sx) ∷ (Sy) ∷ (C) ∷ (x) ∷ (y) ∷ (d) ∷ [])) (((pmul (pneg (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 0) (pneg (atom 1))) , (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (padd (atom 3) (pneg (atom 4))) (atom 2)) , (pmul (atom 5) (atom 2))) ∷ []) (0 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (pmul (atom 2) (atom 5)) ((b1) , (b2) , (m) , tt) refl) ,
  (lin (envR ((Sx) ∷ (Sy) ∷ (C) ∷ (x) ∷ (y) ∷ (d) ∷ [])) (((pmul (pneg (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 0) (pneg (atom 1))) , (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (padd (atom 3) (pneg (atom 4))) (atom 2)) , (pmul (atom 5) (atom 2))) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 2) (atom 5))) (padd (atom 0) (pneg (atom 1))) ((b1) , (b2) , (m) , tt) refl)

-- R2. At every depth the clipped sum is C-Lipschitz in the clip point.
I-lip : (F : UCFun) (C : QExpr) → ((p : QExpr) → inUnit p → qclose (UCFun.f F p) qzero C) →
  (x y d : QExpr) → inUnit x → inUnit y → qclose x y d → (n : ℕ) →
  qclose (I F x qzero zero n) (I F y qzero zero n) (qmul C d)
I-lip F C hC x y d hx hy (d1 , d2) n = go (qle-total x y)
  where
  C0 : qle qzero C
  C0 = lip-c0 (UCFun.f F x) C (hC x hx)
  band : (u v : QExpr) → FT.Band F u v n (qneg C) C
  band u v p hp _ _ = lip-hb (UCFun.f F p) C (hC p hp)
  go : qle x y ⊎ qle y x → qclose (I F x qzero zero n) (I F y qzero zero n) (qmul C d)
  go (inl h) = lip-fin (I F x qzero zero n) (I F y qzero zero n) C x y d (fst B) (snd B)
      (qmul-le-mul-of-nonneg (qsub y x) d C (lip-d x y d d2) C0)
    where B = FT.diff-band F x y hx hy h (qneg C) C n (band x y)
  go (inr h) = lip-fin' (I F x qzero zero n) (I F y qzero zero n) C x y d (fst B) (snd B)
      (qmul-le-mul-of-nonneg (qsub x y) d C d1 C0)
    where B = FT.diff-band F y x hy hx h (qneg C) C n (band y x)

-- C·ε_{k+B} ≤ ε_k when C ≤ 2^B.
bound-eps : (C : QExpr) (B : ℕ) → qle C (qofInt (pow2 B)) → (k : ℕ) → qle (qmul C (qeps (k + B))) (qeps k)
bound-eps C B hB k =
  (lin (envR ((C) ∷ (qofInt (pow2 B)) ∷ (qeps (k + B)) ∷ (qeps k) ∷ [])) (((pmul (atom 0) (atom 2)) , (pmul (atom 1) (atom 2))) ∷ ((pmul (atom 1) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (atom 2)) (atom 3) ((m) , (q) , tt) refl)
  where
  m = qmul-le-mul-of-nonneg C (qofInt (pow2 B)) (qeps (k + B)) hB (qeps-nonneg (k + B))
  q = qle-of-qEq (qmul (qofInt (pow2 B)) (qeps (k + B))) (qeps k) (qpow2-mul-eps B k)

bound-of-close : (C P : QExpr) → qclose C qzero P → qle C P
bound-of-close C P (h1 , h2) = (lin (envR ((C) ∷ (P) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((h1) , tt) refl)

le-gap : (a b e : QExpr) → qle a b → qle qzero e → qle (qsub a b) e
le-gap a b e h he = (lin (envR ((a) ∷ (b) ∷ (e) ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) ((h) , (he) , tt) refl)

-- F3's linear pieces.
near-step : (yn xn e1 e0 : QExpr) → qle (qsub (qadd yn (qneg xn)) e1) e1 → qle (qadd e1 e1) e0 → qle (qsub yn xn) e0
near-step yn xn e1 e0 h es = (lin (envR ((yn) ∷ (xn) ∷ (e1) ∷ (e0) ∷ [])) (((padd (padd (atom 0) (pneg (atom 1))) (pneg (atom 2))) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 3) ((h) , (es) , tt) refl)

swap-close : (xn yn e : QExpr) → qle yn xn → qle (qsub xn yn) e → qclose xn yn e
swap-close xn yn e h h1 =
  (lin (envR ((xn) ∷ (yn) ∷ (e) ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) ((h) , (h1) , tt) refl) ,
  (lin (envR ((xn) ∷ (yn) ∷ (e) ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (2 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) ((h) , (h1) , tt) refl)

swap-w : (xn yn e : QExpr) → qle yn xn → qle (qsub xn yn) e → qclose (qadd yn (qneg xn)) qzero e
swap-w xn yn e h h1 =
  (lin (envR ((xn) ∷ (yn) ∷ (e) ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (2 ∷ 1 ∷ []) 0 0 (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) (atom 2) ((h) , (h1) , tt) refl) ,
  (lin (envR ((xn) ∷ (yn) ∷ (e) ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) ((h) , (h1) , tt) refl)

shift-lo : (fx C ek : QExpr) → qclose fx qzero C → qle qzero ek → qle ek qone → qclose (qadd fx (qneg ek)) qzero (qadd C qone)
shift-lo fx C ek (f1 , f2) e0 e1 =
  (lin (envR ((fx) ∷ (C) ∷ (ek) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 1 (padd (padd (atom 0) (pneg (atom 2))) (pneg pzero)) (padd (atom 1) pone) ((f1) , (f2) , (e0) , (e1) , tt) refl) ,
  (lin (envR ((fx) ∷ (C) ∷ (ek) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 1) pone)) (padd (padd (atom 0) (pneg (atom 2))) (pneg pzero)) ((f1) , (f2) , (e0) , (e1) , tt) refl)

shift-hi : (fx C ek : QExpr) → qclose fx qzero C → qle qzero ek → qle ek qone → qclose (qadd fx ek) qzero (qadd C qone)
shift-hi fx C ek (f1 , f2) e0 e1 =
  (lin (envR ((fx) ∷ (C) ∷ (ek) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 2)) (pneg pzero)) (padd (atom 1) pone) ((f1) , (f2) , (e0) , (e1) , tt) refl) ,
  (lin (envR ((fx) ∷ (C) ∷ (ek) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (padd (atom 0) (atom 2)) (pneg pzero)) ((f1) , (f2) , (e0) , (e1) , tt) refl)

gap-lo : (P Ix Iy M CE e' e2 e1 e0 : QExpr) → qle (qsub P qzero) M → qle (qsub Ix Iy) CE → qle M (qadd CE e') →
  qle CE e2 → qle e' e2 → qle (qadd e2 e2) e1 → qle (qadd e1 e1) e0 → qle qzero e2 → qle (qsub P (qadd Iy (qneg Ix))) e0
gap-lo P Ix Iy M CE e' e2 e1 e0 hP hI hM hCE he a1 a0 h2 =
  (lin (envR ((P) ∷ (Ix) ∷ (Iy) ∷ (M) ∷ (CE) ∷ (e') ∷ (e2) ∷ (e1) ∷ (e0) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 3)) ∷ ((padd (atom 1) (pneg (atom 2))) , (atom 4)) ∷ ((atom 3) , (padd (atom 4) (atom 5))) ∷ ((atom 4) , (atom 6)) ∷ ((atom 5) , (atom 6)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((padd (atom 7) (atom 7)) , (atom 8)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (padd (atom 2) (pneg (atom 1))))) (atom 8) ((hP) , (hI) , (hM) , (hCE) , (he) , (a1) , (a0) , (h2) , tt) refl)

gap-hi : (P Ix Iy M CE e' e2 e1 e0 : QExpr) → qle (qneg M) (qsub P qzero) → qle (qneg CE) (qsub Ix Iy) → qle M (qadd CE e') →
  qle CE e2 → qle e' e2 → qle (qadd e2 e2) e1 → qle (qadd e1 e1) e0 → qle qzero e2 → qle (qsub (qadd Iy (qneg Ix)) P) e0
gap-hi P Ix Iy M CE e' e2 e1 e0 hP hI hM hCE he a1 a0 h2 =
  (lin (envR ((P) ∷ (Ix) ∷ (Iy) ∷ (M) ∷ (CE) ∷ (e') ∷ (e2) ∷ (e1) ∷ (e0) ∷ [])) (((pneg (atom 3)) , (padd (atom 0) (pneg pzero))) ∷ ((pneg (atom 4)) , (padd (atom 1) (pneg (atom 2)))) ∷ ((atom 3) , (padd (atom 4) (atom 5))) ∷ ((atom 4) , (atom 6)) ∷ ((atom 5) , (atom 6)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((padd (atom 7) (atom 7)) , (atom 8)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 2) (pneg (atom 1))) (pneg (atom 0))) (atom 8) ((hP) , (hI) , (hM) , (hCE) , (he) , (a1) , (a0) , (h2) , tt) refl)

tri-close : (a b c e1 X e : QExpr) → qclose a b e1 → qclose b c X → qle X e1 → qle (qadd e1 e1) e → qclose a c e
tri-close a b c e1 X e (a1 , a2) (c1 , c2) hX he =
  (lin (envR ((a) ∷ (b) ∷ (c) ∷ (e1) ∷ (X) ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((padd (atom 1) (pneg (atom 2))) , (atom 4)) ∷ ((atom 4) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 2))) (atom 5) ((a1) , (c1) , (hX) , (he) , tt) refl) ,
  (lin (envR ((a) ∷ (b) ∷ (c) ∷ (e1) ∷ (X) ∷ (e) ∷ [])) (((pneg (atom 3)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((pneg (atom 4)) , (padd (atom 1) (pneg (atom 2)))) ∷ ((atom 4) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 5)) (padd (atom 0) (pneg (atom 2))) ((a2) , (c2) , (hX) , (he) , tt) refl)

module UR (F : UCFun) where
  C : QExpr
  C = fst (ucf-bound F)
  hC : (p : QExpr) → inUnit p → qclose (UCFun.f F p) qzero C
  hC = snd (snd (ucf-bound F))
  B : ℕ
  B = fst (qexpr-bound C)
  hB : qle C (qofInt (pow2 B))
  hB = bound-of-close C (qofInt (pow2 B)) (snd (qexpr-bound C))

  -- R3. ∫₀ˣ f for a real x whose terms lie in [0,1].
  upToR : (x : RExpr) → ((n : ℕ) → inUnit (seq x n)) → RExpr
  upToR x hx = rexpr (λ n → I F (seq x n) qzero zero n) cy
    where
    cy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n →
      qclose (I F (seq x m) qzero zero m) (I F (seq x n) qzero zero n) (qeps k))
    cy k = N + UCFun.ω F (suc k) , λ m n hm hn →
      tri-close (I F (seq x m) qzero zero m) (I F (seq x m) qzero zero n) (I F (seq x n) qzero zero n)
        (qeps (suc k)) (qmul C (qeps (suc k + B))) (qeps k)
        (upTo-cauchy F (seq x m) (suc k) m n (≤-trans (≤-+-l N (UCFun.ω F (suc k))) hm)
          (≤-trans (≤-+-l N (UCFun.ω F (suc k))) hn))
        (I-lip F C hC (seq x m) (seq x n) (qeps (suc k + B)) (hx m) (hx n)
          (snd (cauchy x (suc k + B)) m n (≤-trans (≤-+-r N (UCFun.ω F (suc k))) hm)
            (≤-trans (≤-+-r N (UCFun.ω F (suc k))) hn)) n)
        (bound-eps C B hB (suc k))
        (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))
      where N = fst (cauchy x (suc k + B))

  -- R4. Equal reals give equal integrals.
  upToR-respects : (x y : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) (hy : (n : ℕ) → inUnit (seq y n)) → rEq x y →
    rEq (upToR x hx) (upToR y hy)
  upToR-respects x y hx hy hxy k = fst (hxy (k + B)) , λ n hn →
    qclose-mono (I F (seq x n) qzero zero n) (I F (seq y n) qzero zero n) (qmul C (qeps (k + B))) (qeps k)
      (I-lip F C hC (seq x n) (seq y n) (qeps (k + B)) (hx n) (hy n) (snd (hxy (k + B)) n hn) n)
      (bound-eps C B hB k)

  -- R5. At a rational it is ∫₀^q.
  upToR-rat : (q : QExpr) (hq : inUnit q) → rEq (upToR (rofQ q) (λ _ → hq)) (upTo F q)
  upToR-rat q hq = rEq-of-seq (upToR (rofQ q) (λ _ → hq)) (upTo F q) (λ n → qEq-refl (I F q qzero zero n))

  -- R6. ∫ₐᵇ f for real endpoints, additive in them.
  betweenR : (a b : RExpr) → ((n : ℕ) → inUnit (seq a n)) → ((n : ℕ) → inUnit (seq b n)) → RExpr
  betweenR a b ha hb = radd (upToR b hb) (rneg (upToR a ha))

  betweenR-add : (a b c : RExpr) (ha : (n : ℕ) → inUnit (seq a n)) (hb : (n : ℕ) → inUnit (seq b n))
    (hc : (n : ℕ) → inUnit (seq c n)) → rEq (radd (betweenR a b ha hb) (betweenR b c hb hc)) (betweenR a c ha hc)
  betweenR-add a b c ha hb hc = rEq-of-seq (radd (betweenR a b ha hb) (betweenR b c hb hc)) (betweenR a c ha hc)
    (λ n → qring (envR (seq (upToR b hb) n ∷ seq (upToR a ha) n ∷ seq (upToR c hc) n ∷ []))
      ((q₀ ⊞ (⊟ q₁)) ⊞ (q₂ ⊞ (⊟ q₀))) (q₂ ⊞ (⊟ q₁)) refl)

  -- F1. The fundamental theorem at real points (base point x), hypotheses on the representatives.
  ftcR : (x y : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) (hy : (n : ℕ) → inUnit (seq y n)) (k : ℕ) →
    ((n : ℕ) → qle (seq x n) (seq y n)) → ((n : ℕ) → qle (qsub (seq y n) (seq x n)) (qeps (UCFun.ω F k))) →
    rle (rmul (radd (UC.onR F x hx) (rneg (rofQ (qeps k)))) (radd y (rneg x))) (radd (upToR y hy) (rneg (upToR x hx))) ×
    rle (radd (upToR y hy) (rneg (upToR x hx))) (rmul (radd (UC.onR F x hx) (rofQ (qeps k))) (radd y (rneg x)))
  ftcR x y hx hy k hxy hyx =
    (λ j → UCFun.ω F k , λ n hn → le-gap (qmul (qsub (UCFun.f F (seq x n)) (qeps k)) (qsub (seq y n) (seq x n))) (qsub (I F (seq y n) qzero zero n) (I F (seq x n) qzero zero n)) (qeps j)
      (fst (FT.ftc-seq F (seq x n) (seq y n) (hx n) (hy n) (hxy n) k n (hyx n) hn)) (qeps-nonneg j)) ,
    (λ j → UCFun.ω F k , λ n hn → le-gap (qsub (I F (seq y n) qzero zero n) (I F (seq x n) qzero zero n)) (qmul (qadd (UCFun.f F (seq x n)) (qeps k)) (qsub (seq y n) (seq x n))) (qeps j)
      (snd (FT.ftc-seq F (seq x n) (seq y n) (hx n) (hy n) (hxy n) k n (hyx n) hn)) (qeps-nonneg j))

  -- F2. The same from the left (base point y).
  ftcR-left : (x y : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) (hy : (n : ℕ) → inUnit (seq y n)) (k : ℕ) →
    ((n : ℕ) → qle (seq x n) (seq y n)) → ((n : ℕ) → qle (qsub (seq y n) (seq x n)) (qeps (suc (UCFun.ω F k)))) →
    rle (rmul (radd (UC.onR F y hy) (rneg (rofQ (qeps k)))) (radd y (rneg x))) (radd (upToR y hy) (rneg (upToR x hx))) ×
    rle (radd (upToR y hy) (rneg (upToR x hx))) (rmul (radd (UC.onR F y hy) (rofQ (qeps k))) (radd y (rneg x)))
  ftcR-left x y hx hy k hxy hyx =
    (λ j → suc (UCFun.ω F k) , λ n hn → le-gap (qmul (qsub (UCFun.f F (seq y n)) (qeps k)) (qsub (seq y n) (seq x n))) (qsub (I F (seq y n) qzero zero n) (I F (seq x n) qzero zero n)) (qeps j)
      (fst (FT.ftc-seq-left F (seq x n) (seq y n) (hx n) (hy n) (hxy n) k n (hyx n) hn)) (qeps-nonneg j)) ,
    (λ j → suc (UCFun.ω F k) , λ n hn → le-gap (qsub (I F (seq y n) qzero zero n) (I F (seq x n) qzero zero n)) (qmul (qadd (UCFun.f F (seq y n)) (qeps k)) (qsub (seq y n) (seq x n))) (qeps j)
      (snd (FT.ftc-seq-left F (seq x n) (seq y n) (hx n) (hy n) (hxy n) k n (hyx n) hn)) (qeps-nonneg j))

  -- The case y_n ≤ x_n of F3 and F4: both sides of the band are small; only |fb| ≤ C is used.
  small-case : (xn yn fb : QExpr) → inUnit xn → inUnit yn → qclose fb qzero C → (k j n : ℕ) →
    qle (qsub xn yn) (qeps (suc (suc j) + B)) → qle yn xn →
    qle (qsub (qmul (qadd fb (qneg (qeps k))) (qadd yn (qneg xn)))
      (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))) (qeps j) ×
    qle (qsub (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))
      (qmul (qadd fb (qeps k)) (qadd yn (qneg xn)))) (qeps j)
  small-case xn yn fb hx hy hfb k j n h1 hyx =
    gap-lo (qmul u1 w) Ix Iy M CE e' (qeps t) (qeps (suc j)) (qeps j) (fst p1) (fst c) Mle b e2 a1 a0 (qeps-nonneg t) ,
    gap-hi (qmul u2 w) Ix Iy M CE e' (qeps t) (qeps (suc j)) (qeps j) (snd p2) (snd c) Mle b e2 a1 a0 (qeps-nonneg t)
    where
    t = suc (suc j)
    e' = qeps (t + B)
    Ix = I F xn qzero zero n
    Iy = I F yn qzero zero n
    u1 = qadd fb (qneg (qeps k))
    u2 = qadd fb (qeps k)
    w = qadd yn (qneg xn)
    CE = qmul C e'
    M = qmul (qadd C qone) e'
    c = I-lip F C hC xn yn e' hx hy (swap-close xn yn e' hyx h1) n
    ek1 : qle (qeps k) qone
    ek1 = rc-qeps-anti {0} {k} z≤n
    hw = swap-w xn yn e' hyx h1
    p1 = qmul-abs-bound u1 w (qadd C qone) e' (shift-lo fb C (qeps k) hfb (qeps-nonneg k) ek1) hw
    p2 = qmul-abs-bound u2 w (qadd C qone) e' (shift-hi fb C (qeps k) hfb (qeps-nonneg k) ek1) hw
    Mle : qle M (qadd CE e')
    Mle = qle-of-qEq M (qadd CE e') (qring (envR (C ∷ e' ∷ [])) ((q₀ ⊞ pone) ⊠ q₁) ((q₀ ⊠ q₁) ⊞ q₁) refl)
    b = bound-eps C B hB t
    e2 : qle e' (qeps t)
    e2 = rc-qeps-anti {t} {t + B} (≤-+-r t B)
    a1 = qle-of-qEq (qadd (qeps t) (qeps t)) (qeps (suc j)) (qeps-succ-add (suc j))
    a0 = qle-of-qEq (qadd (qeps (suc j)) (qeps (suc j))) (qeps j) (qeps-succ-add j)

  -- F3, one index: the band at depth n up to ε_j, by cases on the order of the terms.
  ftcR-real-step : (xn yn : QExpr) → inUnit xn → inUnit yn → (k j n : ℕ) → UCFun.ω F k ≤ n →
    qle (qsub xn yn) (qeps (suc (suc j) + B)) →
    qle (qsub (qadd yn (qneg xn)) (qeps (suc (UCFun.ω F k)))) (qeps (suc (UCFun.ω F k))) →
    qle (qsub (qmul (qadd (UCFun.f F xn) (qneg (qeps k))) (qadd yn (qneg xn)))
      (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))) (qeps j) ×
    qle (qsub (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))
      (qmul (qadd (UCFun.f F xn) (qeps k)) (qadd yn (qneg xn)))) (qeps j)
  ftcR-real-step xn yn hx hy k j n hn h1 h2 = go (qle-total xn yn)
    where
    Ix = I F xn qzero zero n
    Iy = I F yn qzero zero n
    Dq = qsub Iy Ix
    go : qle xn yn ⊎ qle yn xn →
      qle (qsub (qmul (qadd (UCFun.f F xn) (qneg (qeps k))) (qadd yn (qneg xn))) (qadd Iy (qneg Ix))) (qeps j) ×
      qle (qsub (qadd Iy (qneg Ix)) (qmul (qadd (UCFun.f F xn) (qeps k)) (qadd yn (qneg xn)))) (qeps j)
    go (inl hxy) =
      le-gap (qmul (qsub (UCFun.f F xn) (qeps k)) (qsub yn xn)) Dq (qeps j) (fst Bd) (qeps-nonneg j) ,
      le-gap Dq (qmul (qadd (UCFun.f F xn) (qeps k)) (qsub yn xn)) (qeps j) (snd Bd) (qeps-nonneg j)
      where
      hyx = near-step yn xn (qeps (suc (UCFun.ω F k))) (qeps (UCFun.ω F k)) h2
        (qle-of-qEq (qadd (qeps (suc (UCFun.ω F k))) (qeps (suc (UCFun.ω F k)))) (qeps (UCFun.ω F k)) (qeps-succ-add (UCFun.ω F k)))
      Bd = FT.ftc-seq F xn yn hx hy hxy k n hyx hn
    go (inr hyx) = small-case xn yn (UCFun.f F xn) hx hy (hC xn hx) k j n h1 hyx

  -- F4, one index (base point y).
  ftcR-left-real-step : (xn yn : QExpr) → inUnit xn → inUnit yn → (k j n : ℕ) → suc (UCFun.ω F k) ≤ n →
    qle (qsub xn yn) (qeps (suc (suc j) + B)) →
    qle (qsub (qadd yn (qneg xn)) (qeps (suc (suc (UCFun.ω F k))))) (qeps (suc (suc (UCFun.ω F k)))) →
    qle (qsub (qmul (qadd (UCFun.f F yn) (qneg (qeps k))) (qadd yn (qneg xn)))
      (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))) (qeps j) ×
    qle (qsub (qadd (I F yn qzero zero n) (qneg (I F xn qzero zero n)))
      (qmul (qadd (UCFun.f F yn) (qeps k)) (qadd yn (qneg xn)))) (qeps j)
  ftcR-left-real-step xn yn hx hy k j n hn h1 h2 = go (qle-total xn yn)
    where
    Ix = I F xn qzero zero n
    Iy = I F yn qzero zero n
    Dq = qsub Iy Ix
    go : qle xn yn ⊎ qle yn xn →
      qle (qsub (qmul (qadd (UCFun.f F yn) (qneg (qeps k))) (qadd yn (qneg xn))) (qadd Iy (qneg Ix))) (qeps j) ×
      qle (qsub (qadd Iy (qneg Ix)) (qmul (qadd (UCFun.f F yn) (qeps k)) (qadd yn (qneg xn)))) (qeps j)
    go (inl hxy) =
      le-gap (qmul (qsub (UCFun.f F yn) (qeps k)) (qsub yn xn)) Dq (qeps j) (fst Bd) (qeps-nonneg j) ,
      le-gap Dq (qmul (qadd (UCFun.f F yn) (qeps k)) (qsub yn xn)) (qeps j) (snd Bd) (qeps-nonneg j)
      where
      hyx = near-step yn xn (qeps (suc (suc (UCFun.ω F k)))) (qeps (suc (UCFun.ω F k))) h2
        (qle-of-qEq (qadd (qeps (suc (suc (UCFun.ω F k)))) (qeps (suc (suc (UCFun.ω F k))))) (qeps (suc (UCFun.ω F k)))
          (qeps-succ-add (suc (UCFun.ω F k))))
      Bd = FT.ftc-seq-left F xn yn hx hy hxy k n hyx hn
    go (inr hyx) = small-case xn yn (UCFun.f F yn) hx hy (hC yn hy) k j n h1 hyx

  -- F3. The fundamental theorem at real points with hypotheses on the reals.
  ftcR-real : (x y : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) (hy : (n : ℕ) → inUnit (seq y n)) (k : ℕ) →
    rle x y → rle (radd y (rneg x)) (rofQ (qeps (suc (UCFun.ω F k)))) →
    rle (rmul (radd (UC.onR F x hx) (rneg (rofQ (qeps k)))) (radd y (rneg x))) (radd (upToR y hy) (rneg (upToR x hx))) ×
    rle (radd (upToR y hy) (rneg (upToR x hx))) (rmul (radd (UC.onR F x hx) (rofQ (qeps k))) (radd y (rneg x)))
  ftcR-real x y hx hy k hxy hyx = (λ j → Nn j , λ n hn → fst (st j n hn)) , (λ j → Nn j , λ n hn → snd (st j n hn))
    where
    N1 : ℕ → ℕ
    N1 j = fst (hxy (suc (suc j) + B))
    N2 = fst (hyx (suc (UCFun.ω F k)))
    Nn : ℕ → ℕ
    Nn j = N1 j + N2 + UCFun.ω F k
    st : (j n : ℕ) → Nn j ≤ n → _
    st j n hn = ftcR-real-step (seq x n) (seq y n) (hx n) (hy n) k j n
      (≤-trans (≤-+-l (N1 j + N2) (UCFun.ω F k)) hn)
      (snd (hxy (suc (suc j) + B)) n (≤-trans (≤-trans (≤-+-r (N1 j) N2) (≤-+-r (N1 j + N2) (UCFun.ω F k))) hn))
      (snd (hyx (suc (UCFun.ω F k))) n (≤-trans (≤-trans (≤-+-l (N1 j) N2) (≤-+-r (N1 j + N2) (UCFun.ω F k))) hn))

  -- F4. The left form at real points with hypotheses on the reals.
  ftcR-left-real : (x y : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) (hy : (n : ℕ) → inUnit (seq y n)) (k : ℕ) →
    rle x y → rle (radd y (rneg x)) (rofQ (qeps (suc (suc (UCFun.ω F k))))) →
    rle (rmul (radd (UC.onR F y hy) (rneg (rofQ (qeps k)))) (radd y (rneg x))) (radd (upToR y hy) (rneg (upToR x hx))) ×
    rle (radd (upToR y hy) (rneg (upToR x hx))) (rmul (radd (UC.onR F y hy) (rofQ (qeps k))) (radd y (rneg x)))
  ftcR-left-real x y hx hy k hxy hyx = (λ j → Nn j , λ n hn → fst (st j n hn)) , (λ j → Nn j , λ n hn → snd (st j n hn))
    where
    N1 : ℕ → ℕ
    N1 j = fst (hxy (suc (suc j) + B))
    N2 = fst (hyx (suc (suc (UCFun.ω F k))))
    Nn : ℕ → ℕ
    Nn j = N1 j + N2 + suc (UCFun.ω F k)
    st : (j n : ℕ) → Nn j ≤ n → _
    st j n hn = ftcR-left-real-step (seq x n) (seq y n) (hx n) (hy n) k j n
      (≤-trans (≤-+-l (N1 j + N2) (suc (UCFun.ω F k))) hn)
      (snd (hxy (suc (suc j) + B)) n (≤-trans (≤-trans (≤-+-r (N1 j) N2) (≤-+-r (N1 j + N2) (suc (UCFun.ω F k)))) hn))
      (snd (hyx (suc (suc (UCFun.ω F k)))) n (≤-trans (≤-trans (≤-+-l (N1 j) N2) (≤-+-r (N1 j + N2) (suc (UCFun.ω F k)))) hn))
