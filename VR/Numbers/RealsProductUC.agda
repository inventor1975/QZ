-- VR.Numbers.RealsProductUC — the product's derivative f·h + g·f₂ as an act, and integration by parts (2026-12-18).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsProductUC.lean. Bounds are SUPPLIED (in Lean they exist only in Prop).
--   U1 the product of two acts bounded by 2^BF, 2^BG is an act, ω k = F.ω (k+1+BG) + G.ω (k+1+BF)          (mul)
--   U2 a raw g with HasDeriv p g δ, |p| ≤ C, C + 1 ≤ 2^B is an act with values g, ω n = δ 0 + (n + B)      (ofDeriv)
--   U3 with one B bounding f, f₂, g, h: f·h + g·f₂ is an act, the derivative of g·h       (prodDeriv, prodDeriv-antideriv)
--   U4 ∫₀¹(f·h + g·f₂) ≈ g(1)h(1) − g(0)h(0); split: ∫₀¹ f·h ≈ (g(1)h(1) − g(0)h(0)) − ∫₀¹ g·f₂
--                                                                  (integration-by-parts, integration-by-parts-split)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 42 (a1f56fd).
-- Not claimed: the bounds found rather than supplied; real multipliers; endpoints other than 0 and 1.
-- Linear steps are checked Farkas certificates (generated from tools/gen/RealsProductUC.agda.in by vrgen.py).
-- --safe --without-K, no postulates.
module VR.Numbers.RealsProductUC where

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
open import VR.Numbers.RealsIntegral using (integral)
open import VR.Numbers.RealsIntegralLaws using (add; integral-add)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv; module NL)
open import VR.Numbers.RealsProduct using (HasDeriv; size; product-rule)
open import VR.Numbers.RealsChain using (lip-small)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- 2^B + 1 ≤ 2^(B+1).
pow2-succ-ge : (B : ℕ) → qle (qadd (qofInt (pow2 B)) qone) (qofInt (pow2 (suc B)))
pow2-succ-ge B = (lin (envR ((qofInt (pow2 B)) ∷ (qofInt (iadd (pow2 B) (pow2 B))) ∷ (qofInt (pow2 (suc B))) ∷ [])) ((pone , (atom 0)) ∷ ((atom 1) , (atom 2)) ∷ ((padd (atom 0) (atom 0)) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) pone) (atom 2) ((h1) , (h2) , (h3) , tt) refl)
  where
  h1 : qle qone (qofInt (pow2 B))
  h1 = qofInt-le oneI (pow2 B) (one-le-den (qeps B))
  h2 : qle (qofInt (iadd (pow2 B) (pow2 B))) (qofInt (pow2 (suc B)))
  h2 = qofInt-le (iadd (pow2 B) (pow2 B)) (pow2 (suc B))
    (intLe-of-intEq (iadd (pow2 B) (pow2 B)) (pow2 (suc B)) (intEq-symm (pow2 (suc B)) (iadd (pow2 B) (pow2 B)) (pow2-succ B)))
  h3 : qle (qadd (qofInt (pow2 B)) (qofInt (pow2 B))) (qofInt (iadd (pow2 B) (pow2 B)))
  h3 = qle-of-qEq (qadd (qofInt (pow2 B)) (qofInt (pow2 B))) (qofInt (iadd (pow2 B) (pow2 B)))
    (qEq-symm (qofInt (iadd (pow2 B) (pow2 B))) (qadd (qofInt (pow2 B)) (qofInt (pow2 B))) (qofInt-add (pow2 B) (pow2 B)))

qeps-le-one : (k : ℕ) → qle (qeps k) qone
qeps-le-one k = rc-qeps-anti {zero} {k} z≤n

-- Generic: the product's increment, from the two factors' increments and bounds.
mul-step : (fx fy gx gy a b PF PG h e : QExpr) → qclose fx fy a → qclose gx gy b →
  qclose gx qzero PG → qclose fy qzero PF → qle (qmul PG a) h → qle (qmul PF b) h → qle (qadd h h) e →
  qclose (qmul fx gx) (qmul fy gy) e
mul-step fx fy gx gy a b PF PG h e (f1 , f2) (g1 , g2) hG hF p1 p2 he = r1 , r2
  where
  dF : qclose (qsub fx fy) qzero a
  dF = (lin (envR ((fx) ∷ (fy) ∷ (a) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((f1) , (f2) , tt) refl) ,
       (lin (envR ((fx) ∷ (fy) ∷ (a) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((f1) , (f2) , tt) refl)
  dG : qclose (qsub gx gy) qzero b
  dG = (lin (envR ((gx) ∷ (gy) ∷ (b) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((g1) , (g2) , tt) refl) ,
       (lin (envR ((gx) ∷ (gy) ∷ (b) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((g1) , (g2) , tt) refl)
  m1 = qmul-abs-bound (qsub fx fy) gx a PG dF hG
  m2 = qmul-abs-bound fy (qsub gx gy) PF b hF dG
  a1 = fst m1
  a2 = snd m1
  b1 = fst m2
  b2 = snd m2
  r1 = (lin (envR ((fx) ∷ (fy) ∷ (gx) ∷ (gy) ∷ (a) ∷ (b) ∷ (PF) ∷ (PG) ∷ (h) ∷ (e) ∷ [])) (((padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (pneg pzero)) , (pmul (atom 4) (atom 7))) ∷ ((padd (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (pneg pzero)) , (pmul (atom 6) (atom 5))) ∷ ((pmul (atom 7) (atom 4)) , (atom 8)) ∷ ((pmul (atom 6) (atom 5)) , (atom 8)) ∷ ((padd (atom 8) (atom 8)) , (atom 9)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 3)))) (atom 9) ((a1) , (b1) , (p1) , (p2) , (he) , tt) refl)
  r2 = (lin (envR ((fx) ∷ (fy) ∷ (gx) ∷ (gy) ∷ (a) ∷ (b) ∷ (PF) ∷ (PG) ∷ (h) ∷ (e) ∷ [])) (((pneg (pmul (atom 4) (atom 7))) , (padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (pneg pzero))) ∷ ((pneg (pmul (atom 6) (atom 5))) , (padd (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (pneg pzero))) ∷ ((pmul (atom 7) (atom 4)) , (atom 8)) ∷ ((pmul (atom 6) (atom 5)) , (atom 8)) ∷ ((padd (atom 8) (atom 8)) , (atom 9)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 9)) (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 3)))) ((a2) , (b2) , (p1) , (p2) , (he) , tt) refl)

-- U1. The product of two bounded acts is an act (bounds as data).
mul : (F G : UCFun) (BF BG : ℕ) → ((x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (qofInt (pow2 BF))) →
  ((x : QExpr) → inUnit x → qclose (UCFun.f G x) qzero (qofInt (pow2 BG))) → UCFun
mul F G BF BG hF hG = record { f = λ x → qmul (UCFun.f F x) (UCFun.f G x) ; ω = w ; hω = hw }
  where
  w : ℕ → ℕ
  w k = UCFun.ω F (suc k + BG) + UCFun.ω G (suc k + BF)
  hw : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (w k)) →
    qclose (qmul (UCFun.f F x) (UCFun.f G x)) (qmul (UCFun.f F y) (UCFun.f G y)) (qeps k)
  hw k x y hx hy h =
    mul-step (UCFun.f F x) (UCFun.f F y) (UCFun.f G x) (UCFun.f G y) (qeps (suc k + BG)) (qeps (suc k + BF))
      (qofInt (pow2 BF)) (qofInt (pow2 BG)) (qeps (suc k)) (qeps k)
      (UCFun.hω F (suc k + BG) x y hx hy
        (qclose-mono x y (qeps (w k)) (qeps (UCFun.ω F (suc k + BG))) h
          (rc-qeps-anti (≤-+-r (UCFun.ω F (suc k + BG)) (UCFun.ω G (suc k + BF))))))
      (UCFun.hω G (suc k + BF) x y hx hy
        (qclose-mono x y (qeps (w k)) (qeps (UCFun.ω G (suc k + BF))) h
          (rc-qeps-anti (≤-+-l (UCFun.ω F (suc k + BG)) (UCFun.ω G (suc k + BF))))))
      (hG x hx) (hF y hy)
      (qle-of-qEq (qmul (qofInt (pow2 BG)) (qeps (suc k + BG))) (qeps (suc k)) (qpow2-mul-eps BG (suc k)))
      (qle-of-qEq (qmul (qofInt (pow2 BF)) (qeps (suc k + BF))) (qeps (suc k)) (qpow2-mul-eps BF (suc k)))
      (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))

-- Generic steps of U2.
od-delta : (x y e d : QExpr) → qle (qneg e) (qsub x y) → qle e d → qle (qsub y x) d
od-delta x y e d h1 h2 = (lin (envR ((x) ∷ (y) ∷ (e) ∷ (d) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (atom 3) ((h1) , (h2) , tt) refl)

od-delta' : (x y e d : QExpr) → qle (qsub x y) e → qle e d → qle (qsub x y) d
od-delta' x y e d h1 h2 = (lin (envR ((x) ∷ (y) ∷ (e) ∷ (d) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 3) ((h1) , (h2) , tt) refl)

od-d0 : (x y : QExpr) → qle x y → qle qzero (qsub y x)
od-d0 x y h = (lin (envR ((x) ∷ (y) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((h) , tt) refl)

od-k0 : (p0 C : QExpr) → qclose p0 qzero C → qle qzero (qadd C qone)
od-k0 p0 C (c1 , c2) = (lin (envR ((p0) ∷ (C) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 2 pzero (padd (atom 1) pone) ((c1) , (c2) , tt) refl)

od-fin : (gx gy e : QExpr) → qclose (qsub gy gx) qzero e → qclose gx gy e
od-fin gx gy e (s1 , s2) =
  (lin (envR ((gx) ∷ (gy) ∷ (e) ∷ [])) (((padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) ((s1) , (s2) , tt) refl) ,
  (lin (envR ((gx) ∷ (gy) ∷ (e) ∷ [])) (((padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) ((s1) , (s2) , tt) refl)

od-fin' : (gx gy e : QExpr) → qclose (qsub gx gy) qzero e → qclose gx gy e
od-fin' gx gy e (s1 , s2) =
  (lin (envR ((gx) ∷ (gy) ∷ (e) ∷ [])) (((padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) ((s1) , (s2) , tt) refl) ,
  (lin (envR ((gx) ∷ (gy) ∷ (e) ∷ [])) (((padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) ((s1) , (s2) , tt) refl)

-- U2. A raw function with a bounded derivative is an act (its values are g).
ofDeriv : (p g : QExpr → QExpr) (δ : ℕ → ℕ) → HasDeriv p g δ → (C : QExpr) →
  ((x : QExpr) → inUnit x → qclose (p x) qzero C) → (B : ℕ) → qle (qadd C qone) (qofInt (pow2 B)) → UCFun
ofDeriv p g δ hg C hC B hB = record { f = g ; ω = w ; hω = hw }
  where
  w : ℕ → ℕ
  w n = δ 0 + (n + B)
  k0 : qle qzero (qadd C qone)
  k0 = od-k0 (p qzero) C (hC qzero (qle-refl qzero , qeps-nonneg 0))
  side : (n : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (w n)) →
    qclose (qsub (g y) (g x)) qzero (qeps n)
  side n x y hx hy hxy hd =
    lip-small (qsub (g y) (g x)) (qadd C qone) (qsub y x) B n
      (size (g y) (g x) (p x) (qeps 0) y x C (fst ab) (snd ab) (hC x hx) (qeps-le-one 0) d0)
      k0 hB d0 (qle-trans (qsub y x) (qeps (w n)) (qeps (n + B)) hd (rc-qeps-anti (≤-+-l (δ 0) (n + B))))
    where
    d0 = od-d0 x y hxy
    ab = hg 0 x y hx hy hxy (qle-trans (qsub y x) (qeps (w n)) (qeps (δ 0)) hd (rc-qeps-anti (≤-+-r (δ 0) (n + B))))
  pick : (n : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (w n)) → qle x y ⊎ qle y x →
    qclose (g x) (g y) (qeps n)
  pick n x y hx hy (h1 , h2) (inl hxy) =
    od-fin (g x) (g y) (qeps n) (side n x y hx hy hxy (od-delta x y (qeps (w n)) (qeps (w n)) h2 (qle-refl (qeps (w n)))))
  pick n x y hx hy (h1 , h2) (inr hyx) =
    od-fin' (g x) (g y) (qeps n) (side n y x hy hx hyx (od-delta' x y (qeps (w n)) (qeps (w n)) h1 (qle-refl (qeps (w n)))))
  hw : (n : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (w n)) → qclose (g x) (g y) (qeps n)
  hw n x y hx hy h = pick n x y hx hy h (qle-total x y)

-- U3. f·h + g·f₂ as an act, with one B bounding f, f₂, g, h on [0,1].
module PD (F F₂ : UCFun) (g h : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) (hg : Antideriv F g δ₁) (hh : Antideriv F₂ h δ₂) (B : ℕ)
  (bF : (x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (qofInt (pow2 B)))
  (bF₂ : (x : QExpr) → inUnit x → qclose (UCFun.f F₂ x) qzero (qofInt (pow2 B)))
  (bg : (x : QExpr) → inUnit x → qclose (g x) qzero (qofInt (pow2 B)))
  (bh : (x : QExpr) → inUnit x → qclose (h x) qzero (qofInt (pow2 B))) where

  Gu Hu : UCFun
  Gu = ofDeriv (UCFun.f F) g δ₁ hg (qofInt (pow2 B)) bF (suc B) (pow2-succ-ge B)
  Hu = ofDeriv (UCFun.f F₂) h δ₂ hh (qofInt (pow2 B)) bF₂ (suc B) (pow2-succ-ge B)

  FH GF₂ prodDeriv : UCFun
  FH = mul F Hu B B bF bh
  GF₂ = mul Gu F₂ B B bg bF₂
  prodDeriv = add FH GF₂

  prodDeriv-f : (x : QExpr) → UCFun.f prodDeriv x ≡ qadd (qmul (UCFun.f F x) (h x)) (qmul (g x) (UCFun.f F₂ x))
  prodDeriv-f x = refl

  -- U3. It is the derivative of g·h, in VR's own sense.
  prodDeriv-antideriv : Σ (ℕ → ℕ) (λ δ → Antideriv prodDeriv (λ x → qmul (g x) (h x)) δ)
  prodDeriv-antideriv = (λ k → δ₁ (k + 2 + Bp) + (δ₂ (k + 2 + Bp) + (k + 2 + Bp))) , snd PR
    where
    PR = product-rule F F₂ g h δ₁ δ₂ hg hh
    Bp = fst PR

  -- U4. Integration by parts.
  integration-by-parts : rEq (integral prodDeriv) (rofQ (qsub (qmul (g qone) (h qone)) (qmul (g qzero) (h qzero))))
  integration-by-parts = NL.newton-leibniz prodDeriv (λ x → qmul (g x) (h x)) (fst prodDeriv-antideriv) (snd prodDeriv-antideriv)

-- P ≈ X and P ≈ A + B give A ≈ X − B.
split-of-sum : (P A Bi X : RExpr) → rEq P X → rEq P (radd A Bi) → rEq A (radd X (rneg Bi))
split-of-sum P A Bi X i1 i2 =
  rEq-trans A (radd A rzero) (radd X (rneg Bi)) (rEq-symm (radd A rzero) A (radd-zero A))
    (rEq-trans (radd A rzero) (radd A (radd Bi (rneg Bi))) (radd X (rneg Bi))
      (radd-respects A A rzero (radd Bi (rneg Bi)) (rEq-refl A) (rEq-symm (radd Bi (rneg Bi)) rzero (radd-neg Bi)))
      (rEq-trans (radd A (radd Bi (rneg Bi))) (radd (radd A Bi) (rneg Bi)) (radd X (rneg Bi))
        (rEq-symm (radd (radd A Bi) (rneg Bi)) (radd A (radd Bi (rneg Bi))) (radd-assoc A Bi (rneg Bi)))
        (radd-respects (radd A Bi) X (rneg Bi) (rneg Bi)
          (rEq-trans (radd A Bi) P X (rEq-symm P (radd A Bi) i2) i1) (rEq-refl (rneg Bi)))))

module PD2 (F F₂ : UCFun) (g h : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) (hg : Antideriv F g δ₁) (hh : Antideriv F₂ h δ₂) (B : ℕ)
  (bF : (x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (qofInt (pow2 B)))
  (bF₂ : (x : QExpr) → inUnit x → qclose (UCFun.f F₂ x) qzero (qofInt (pow2 B)))
  (bg : (x : QExpr) → inUnit x → qclose (g x) qzero (qofInt (pow2 B)))
  (bh : (x : QExpr) → inUnit x → qclose (h x) qzero (qofInt (pow2 B))) where
  open PD F F₂ g h δ₁ δ₂ hg hh B bF bF₂ bg bh

  -- U4, split: ∫₀¹ f·h ≈ (g(1)h(1) − g(0)h(0)) − ∫₀¹ g·f₂.
  integration-by-parts-split :
    rEq (integral FH) (radd (rofQ (qsub (qmul (g qone) (h qone)) (qmul (g qzero) (h qzero)))) (rneg (integral GF₂)))
  integration-by-parts-split =
    split-of-sum (integral prodDeriv) (integral FH) (integral GF₂) (rofQ (qsub (qmul (g qone) (h qone)) (qmul (g qzero) (h qzero))))
      integration-by-parts (integral-add FH GF₂)
