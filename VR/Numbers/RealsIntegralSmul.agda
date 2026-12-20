-- VR.Numbers.RealsIntegralSmul — a rational multiple of an act, and the integral law for it (2026-12-18, holes queue).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsIntegralSmul.lean.
--   c·F is an act when |c| ≤ 2^B is supplied (B and its proof are data; ω k = F.ω (k + B))      (smul)
--   Riemann / clipped sums of any act G with G.f x ≈ c·F.f x are c times F's — no bound used  (R-scale, I-scale)
--   ∫₀¹(c·F) ≈ c·∫₀¹F, ∫₀ˣ(c·F) ≈ c·∫₀ˣF, ∫ₐᵇ(c·F) ≈ c·∫ₐᵇF                  (integral-smul, upTo-smul, between-smul)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 41 (6bd0828).
-- Not claimed: a real multiplier; finding B from c; real endpoints. Linear steps are checked Farkas certificates
-- (generated from tools/gen/RealsIntegralSmul.agda.in by tools/gen/vrgen.py). --safe --without-K, no postulates.
module VR.Numbers.RealsIntegralSmul where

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
open import VR.Numbers.RealsIVT using (inUnit; UCFun)
open import VR.Numbers.RealsIntegral using (R; integral)
open import VR.Numbers.RealsIntegralUpTo using (upTo; I; W)
open import VR.Numbers.RealsBetween using (between)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- Generic ring identities.
assoc3 : (x y w : QExpr) → qEq (qmul (qmul x y) w) (qmul x (qmul y w))
assoc3 x y w = qring (envR (x ∷ y ∷ w ∷ [])) ((q₀ ⊠ q₁) ⊠ q₂) (q₀ ⊠ (q₁ ⊠ q₂)) refl

distl : (c u v : QExpr) → qEq (qadd (qmul c u) (qmul c v)) (qmul c (qadd u v))
distl c u v = qring (envR (c ∷ u ∷ v ∷ [])) ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₂)) (q₀ ⊠ (q₁ ⊞ q₂)) refl

distsub : (c u v : QExpr) → qEq (qadd (qmul c u) (qneg (qmul c v))) (qmul c (qadd u (qneg v)))
distsub c u v = qring (envR (c ∷ u ∷ v ∷ [])) ((q₀ ⊠ q₁) ⊞ (⊟ (q₀ ⊠ q₂))) (q₀ ⊠ (q₁ ⊞ (⊟ q₂))) refl

-- Generic: fx, fy within e'; |c| ≤ P; P·e' ≤ e ⇒ c·fx, c·fy within e.
smul-close : (c fx fy P ep e : QExpr) → qclose fx fy ep → qclose c qzero P → qle (qmul P ep) e →
  qclose (qmul c fx) (qmul c fy) e
smul-close c fx fy P ep e (h1 , h2) hc hq = g1 , g2
  where
  hD : qclose (qsub fx fy) qzero ep
  hD = (lin (envR ((fx) ∷ (fy) ∷ (ep) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((h1) , (h2) , tt) refl) ,
       (lin (envR ((fx) ∷ (fy) ∷ (ep) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((h1) , (h2) , tt) refl)
  m : qclose (qmul (qsub fx fy) c) qzero (qmul ep P)
  m = qmul-abs-bound (qsub fx fy) c ep P hD hc
  m1 = fst m
  m2 = snd m
  g1 = (lin (envR ((c) ∷ (fx) ∷ (fy) ∷ (P) ∷ (ep) ∷ (e) ∷ [])) (((padd (pmul (padd (atom 1) (pneg (atom 2))) (atom 0)) (pneg pzero)) , (pmul (atom 4) (atom 3))) ∷ ((pmul (atom 3) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) (atom 5) ((m1) , (hq) , tt) refl)
  g2 = (lin (envR ((c) ∷ (fx) ∷ (fy) ∷ (P) ∷ (ep) ∷ (e) ∷ [])) (((pneg (pmul (atom 4) (atom 3))) , (padd (pmul (padd (atom 1) (pneg (atom 2))) (atom 0)) (pneg pzero))) ∷ ((pmul (atom 3) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 5)) (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) ((m2) , (hq) , tt) refl)

-- c·F is an act, given |c| ≤ 2^B.
smul : (c : QExpr) (B : ℕ) → qclose c qzero (qofInt (pow2 B)) → UCFun → UCFun
smul c B hB F = record { f = λ x → qmul c (UCFun.f F x) ; ω = λ k → UCFun.ω F (k + B) ;
  hω = λ k x y hx hy h → smul-close c (UCFun.f F x) (UCFun.f F y) (qofInt (pow2 B)) (qeps (k + B)) (qeps k)
    (UCFun.hω F (k + B) x y hx hy h) hB
    (qle-of-qEq (qmul (qofInt (pow2 B)) (qeps (k + B))) (qeps k) (qpow2-mul-eps B k)) }

-- Riemann sums scale, for any act G whose values are c times F's (no bound on c).
R-scale : (c : QExpr) (F G : UCFun) → ((x : QExpr) → qEq (UCFun.f G x) (qmul c (UCFun.f F x))) →
  (n : ℕ) (a : QExpr) (d : ℕ) → qEq (R G a d n) (qmul c (R F a d n))
R-scale c F G hG zero a d =
  qEq-trans (qmul (UCFun.f G a) (qeps d)) (qmul (qmul c (UCFun.f F a)) (qeps d)) (qmul c (qmul (UCFun.f F a) (qeps d)))
    (qmul-respects (UCFun.f G a) (qmul c (UCFun.f F a)) (qeps d) (qeps d) (hG a) (qEq-refl (qeps d)))
    (assoc3 c (UCFun.f F a) (qeps d))
R-scale c F G hG (suc n) a d =
  qEq-trans (qadd (R G a (suc d) n) (R G a' (suc d) n))
    (qadd (qmul c (R F a (suc d) n)) (qmul c (R F a' (suc d) n)))
    (qmul c (qadd (R F a (suc d) n) (R F a' (suc d) n)))
    (qadd-respects (R G a (suc d) n) (qmul c (R F a (suc d) n)) (R G a' (suc d) n) (qmul c (R F a' (suc d) n))
      (R-scale c F G hG n a (suc d)) (R-scale c F G hG n a' (suc d)))
    (distl c (R F a (suc d) n) (R F a' (suc d) n))
  where a' = qadd a (qeps (suc d))

-- Clipped sums scale the same way.
I-scale : (c : QExpr) (F G : UCFun) → ((x : QExpr) → qEq (UCFun.f G x) (qmul c (UCFun.f F x))) →
  (x : QExpr) (n : ℕ) (a : QExpr) (d : ℕ) → qEq (I G x a d n) (qmul c (I F x a d n))
I-scale c F G hG x zero a d =
  qEq-trans (qmul (UCFun.f G a) (W x a d)) (qmul (qmul c (UCFun.f F a)) (W x a d)) (qmul c (qmul (UCFun.f F a) (W x a d)))
    (qmul-respects (UCFun.f G a) (qmul c (UCFun.f F a)) (W x a d) (W x a d) (hG a) (qEq-refl (W x a d)))
    (assoc3 c (UCFun.f F a) (W x a d))
I-scale c F G hG x (suc n) a d =
  qEq-trans (qadd (I G x a (suc d) n) (I G x a' (suc d) n))
    (qadd (qmul c (I F x a (suc d) n)) (qmul c (I F x a' (suc d) n)))
    (qmul c (qadd (I F x a (suc d) n) (I F x a' (suc d) n)))
    (qadd-respects (I G x a (suc d) n) (qmul c (I F x a (suc d) n)) (I G x a' (suc d) n) (qmul c (I F x a' (suc d) n))
      (I-scale c F G hG x n a (suc d)) (I-scale c F G hG x n a' (suc d)))
    (distl c (I F x a (suc d) n) (I F x a' (suc d) n))
  where a' = qadd a (qeps (suc d))

smul-f : (c : QExpr) (B : ℕ) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (x : QExpr) →
  qEq (UCFun.f (smul c B hB F) x) (qmul c (UCFun.f F x))
smul-f c B hB F x = qEq-refl (qmul c (UCFun.f F x))

-- ∫₀¹(c·F) ≈ c·∫₀¹F.
integral-smul : (c : QExpr) (B : ℕ) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) →
  rEq (integral (smul c B hB F)) (rmul (rofQ c) (integral F))
integral-smul c B hB F = rEq-of-seq (integral (smul c B hB F)) (rmul (rofQ c) (integral F))
  (λ n → R-scale c F (smul c B hB F) (smul-f c B hB F) n qzero zero)

-- ∫₀ˣ(c·F) ≈ c·∫₀ˣF.
upTo-smul : (c : QExpr) (B : ℕ) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (x : QExpr) →
  rEq (upTo (smul c B hB F) x) (rmul (rofQ c) (upTo F x))
upTo-smul c B hB F x = rEq-of-seq (upTo (smul c B hB F) x) (rmul (rofQ c) (upTo F x))
  (λ n → I-scale c F (smul c B hB F) (smul-f c B hB F) x n qzero zero)

-- ∫ₐᵇ(c·F) ≈ c·∫ₐᵇF.
between-smul : (c : QExpr) (B : ℕ) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (a b : QExpr) →
  rEq (between (smul c B hB F) a b) (rmul (rofQ c) (between F a b))
between-smul c B hB F a b = rEq-of-seq (between (smul c B hB F) a b) (rmul (rofQ c) (between F a b)) step
  where
  step : (n : ℕ) → qEq (seq (between (smul c B hB F) a b) n) (seq (rmul (rofQ c) (between F a b)) n)
  step n = qEq-trans (qadd Sb (qneg Sa)) (qadd (qmul c Fb) (qneg (qmul c Fa))) (qmul c (qadd Fb (qneg Fa)))
      (qadd-respects Sb (qmul c Fb) (qneg Sa) (qneg (qmul c Fa))
        (I-scale c F (smul c B hB F) (smul-f c B hB F) b n qzero zero)
        (qneg-respects Sa (qmul c Fa) (I-scale c F (smul c B hB F) (smul-f c B hB F) a n qzero zero)))
      (distsub c Fb Fa)
    where
    Sb Sa Fb Fa : QExpr
    Sb = I (smul c B hB F) b qzero zero n
    Sa = I (smul c B hB F) a qzero zero n
    Fb = I F b qzero zero n
    Fa = I F a qzero zero n
