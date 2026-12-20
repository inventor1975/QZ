-- VR.Numbers.RealsBits — bounds FOUND, not supplied (2026-12-18, holes queue, addendum 48).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsBits.lean.
--   K1 ibits e = O-inv (a + b) for e = a − b, −2^B ≤ e ≤ 2^B                       (ibits, intExpr-bits; RealsOp)
--   K2 qbits q = ibits (num q), |q| ≤ 2^(qbits q)                                    (qbits, qexpr-bits; RealsOp)
--   K3 the bound of R2 as a definition                                             (ucfC, ucfC-spec; RealsProduct)
--   K4 the users, nothing supplied: c·F and ∫(c·F) ≈ c·∫F; F·G an act      (smulQ, integral-smulQ, mulB, mulB-f)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 48 (8929851).
-- Not claimed: the SMALLEST B; bounds for real multipliers. In Agda the old bounds were Σ (data) already; what is
-- new here is the explicit formula, shared with Lean. Linear steps are checked Farkas certificates
-- (generated from tools/gen/RealsBits.agda.in by tools/gen/vrgen.py). --safe --without-K, no postulates.
module VR.Numbers.RealsBits where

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
open import VR.Numbers.RealsIntegral using (integral)
open import VR.Numbers.RealsProduct using (ucfC; ucfC-spec)
open import VR.Numbers.RealsIntegralSmul using (smul; integral-smul)
open import VR.Numbers.RealsProductUC using (mul)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- |F x| ≤ 2^B on [0,1] with B = qbits (ucfC F) found.
ucf-pow2 : (F : UCFun) (x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (qofInt (pow2 (qbits (ucfC F))))
ucf-pow2 F x hx =
  (lin (envR ((fx) ∷ (C) ∷ (P) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((padd (atom 1) (pneg pzero)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 2) ((c1) , (b1) , tt) refl) ,
  (lin (envR ((fx) ∷ (C) ∷ (P) ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ ((padd (atom 1) (pneg pzero)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg pzero)) ((c2) , (b1) , tt) refl)
  where
  fx = UCFun.f F x
  C = ucfC F
  P = qofInt (pow2 (qbits (ucfC F)))
  c1 = fst (snd (ucfC-spec F) x hx)
  c2 = snd (snd (ucfC-spec F) x hx)
  b1 = fst (qexpr-bits (ucfC F))

-- K4: c·F with the bound of c found.
smulQ : QExpr → UCFun → UCFun
smulQ c F = smul c (qbits c) (qexpr-bits c) F

integral-smulQ : (c : QExpr) (F : UCFun) → rEq (integral (smulQ c F)) (rmul (rofQ c) (integral F))
integral-smulQ c F = integral-smul c (qbits c) (qexpr-bits c) F

-- K4: the product of two acts, both bounds found.
mulB : UCFun → UCFun → UCFun
mulB F G = mul F G (qbits (ucfC F)) (qbits (ucfC G)) (ucf-pow2 F) (ucf-pow2 G)

mulB-f : (F G : UCFun) (x : QExpr) → UCFun.f (mulB F G) x ≡ qmul (UCFun.f F x) (UCFun.f G x)
mulB-f F G x = refl
