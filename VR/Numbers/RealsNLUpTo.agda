-- VR.Numbers.RealsNLUpTo — Newton–Leibniz on [0,x] and [a,b]; zero derivative ⇒ constant
-- (curator 2026-12-16 23:21 «закрываем дыры»). Twin of ../VR/VRCycle/VR/Numbers/RealsNLUpTo.lean.
--   P1 on [a, a + ε_d], mesh below δ k: the clipped sum left of x is within ε_k·W of g(a + W) − g(a)   (chordC)
--   P2 ∫₀^x f ≈ g x − g 0                                                                          (nl-upTo)
--   P3 ∫ₐᵇ f ≈ g b − g a                                                                           (nl-between)
--   P4 g' = 0 ⇒ g x ≈ g 0 (as reals)                                                               (const-of-zero-deriv)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 19 (bd52718).
-- Not claimed: real x; qEq of g x and g 0 (no Archimedean lemma here); product and chain rules.
-- Every linear step is a checked Farkas certificate over generic atoms. --safe --without-K, no postulates.
module VR.Numbers.RealsNLUpTo where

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
open import VR.Numbers.RealsMax using (Box; box-left; box-right; box0; plus; plus-suc; plus-zero)
open import VR.Numbers.RealsIntegral using (constF)
open import VR.Numbers.RealsIntegralUpTo using (wcl; wcl-left; wcl-full; wcl-nonneg; wcl-le; W; W-add; I; upTo; W-top;
  upTo-const; eqL; eqR)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv; module NL; leaf-gen; box-lo; le-add; width)
open import VR.Numbers.RealsBetween using (between)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── Generic steps (atoms only) ──────────────────────────────────────────────────────────────
-- a point a + w of a box stays in [0,1].
pt-unit : (a e w : QExpr) → qle qzero a → qle (qadd a e) qone → qle qzero w → qle w e → inUnit (qadd a w)
pt-unit a e w b1 b2 w0 w1 =
  lin env ((pzero , q₀) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (q₀ ⊞ q₂) (b1 , w0 , tt) refl ,
  lin env ((q₀ ⊞ q₁ , pone) ∷ (q₂ , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₂) pone (b2 , w1 , tt) refl
  where env = envR (a ∷ e ∷ w ∷ [])

eq-of : (x y : QExpr) → qle x y → qle y x → qEq x y
eq-of = qle-antisymm

-- case "right cell empty": a + WL ≈ a + W, a' + WR ≈ a'.
eqA1 : (a W WL WR : QExpr) → qEq W (qadd WL WR) → qEq WR qzero → qEq (qadd a WL) (qadd a W)
eqA1 a W WL WR hW z = eq-of (qadd a WL) (qadd a W)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₂) (q₀ ⊞ q₁) ps refl)
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₁) (q₀ ⊞ q₂) ps refl)
  where
  env = envR (a ∷ W ∷ WL ∷ WR ∷ [])
  hs = (q₁ , q₂ ⊞ q₃) ∷ (q₂ ⊞ q₃ , q₁) ∷ (q₃ , pzero) ∷ (pzero , q₃) ∷ []
  ps = eqL W (qadd WL WR) hW , eqR W (qadd WL WR) hW , eqL WR qzero z , eqR WR qzero z , tt

eqA2 : (a' WR : QExpr) → qEq WR qzero → qEq (qadd a' WR) a'
eqA2 a' WR z = eq-of (qadd a' WR) a'
  (lin env hs (1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₁) q₀ ps refl) (lin env hs (0 ∷ 1 ∷ []) 0 0 q₀ (q₀ ⊞ q₁) ps refl)
  where
  env = envR (a' ∷ WR ∷ [])
  hs = (q₁ , pzero) ∷ (pzero , q₁) ∷ []
  ps = eqL WR qzero z , eqR WR qzero z , tt

-- case "left cell full": a + WL ≈ a + e, a + W ≈ (a + e) + WR.
eqB1 : (a e WL : QExpr) → qEq WL e → qEq (qadd a WL) (qadd a e)
eqB1 a e WL f = eq-of (qadd a WL) (qadd a e)
  (lin env hs (1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₂) (q₀ ⊞ q₁) ps refl) (lin env hs (0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) (q₀ ⊞ q₂) ps refl)
  where
  env = envR (a ∷ e ∷ WL ∷ [])
  hs = (q₂ , q₁) ∷ (q₁ , q₂) ∷ []
  ps = eqL WL e f , eqR WL e f , tt

eqB2 : (a e W WL WR : QExpr) → qEq W (qadd WL WR) → qEq WL e → qEq (qadd a W) (qadd (qadd a e) WR)
eqB2 a e W WL WR hW f = eq-of (qadd a W) (qadd (qadd a e) WR)
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₂) ((q₀ ⊞ q₁) ⊞ q₄) ps refl)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊞ q₄) (q₀ ⊞ q₂) ps refl)
  where
  env = envR (a ∷ e ∷ W ∷ WL ∷ WR ∷ [])
  hs = (q₂ , q₃ ⊞ q₄) ∷ (q₃ ⊞ q₄ , q₂) ∷ (q₃ , q₁) ∷ (q₁ , q₃) ∷ []
  ps = eqL W (qadd WL WR) hW , eqR W (qadd WL WR) hW , eqL WL e f , eqR WL e f , tt

sumA : (GL GR GW Ga : QExpr) → qEq GL GW → qEq GR Ga → qEq (qadd GL GR) (qadd GW Ga)
sumA GL GR GW Ga h1 h2 = eq-of (qadd GL GR) (qadd GW Ga)
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₁) (q₂ ⊞ q₃) ps refl)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₂ ⊞ q₃) (q₀ ⊞ q₁) ps refl)
  where
  env = envR (GL ∷ GR ∷ GW ∷ Ga ∷ [])
  hs = (q₀ , q₂) ∷ (q₂ , q₀) ∷ (q₁ , q₃) ∷ (q₃ , q₁) ∷ []
  ps = eqL GL GW h1 , eqR GL GW h1 , eqL GR Ga h2 , eqR GR Ga h2 , tt

sumB : (GL GR GW Ga : QExpr) → qEq GL Ga → qEq GR GW → qEq (qadd GL GR) (qadd GW Ga)
sumB GL GR GW Ga h1 h2 = eq-of (qadd GL GR) (qadd GW Ga)
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊞ q₁) (q₂ ⊞ q₃) ps refl)
  (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₂ ⊞ q₃) (q₀ ⊞ q₁) ps refl)
  where
  env = envR (GL ∷ GR ∷ GW ∷ Ga ∷ [])
  hs = (q₀ , q₃) ∷ (q₃ , q₀) ∷ (q₁ , q₂) ∷ (q₂ , q₁) ∷ []
  ps = eqL GL Ga h1 , eqR GL Ga h1 , eqL GR GW h2 , eqR GR GW h2 , tt

-- One split of the clipped chord (atoms; MW = ek·W, ML = ek·WL, MR = ek·WR).
step-c : (IL IR G0 GL Ga GR GW MW ML MR : QExpr) → qEq (qadd GL GR) (qadd GW Ga) → qEq MW (qadd ML MR) →
  qle IL (qadd (qsub GL G0) ML) → qle (qsub GL G0) (qadd IL ML) →
  qle IR (qadd (qsub GR Ga) MR) → qle (qsub GR Ga) (qadd IR MR) →
  qle (qadd IL IR) (qadd (qsub GW G0) MW) × qle (qsub GW G0) (qadd (qadd IL IR) MW)
step-c IL IR G0 GL Ga GR GW MW ML MR hG hM l1 l2 r1 r2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) ((q₆ ⊟ q₂) ⊞ q₇) ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₆ ⊟ q₂) ((q₀ ⊞ q₁) ⊞ q₇) ps refl
  where
  env = envR (IL ∷ IR ∷ G0 ∷ GL ∷ Ga ∷ GR ∷ GW ∷ MW ∷ ML ∷ MR ∷ [])
  hs = (q₀ , (q₃ ⊟ q₂) ⊞ q₈) ∷ ((q₃ ⊟ q₂) , q₀ ⊞ q₈) ∷ (q₁ , (q₅ ⊟ q₄) ⊞ q₉) ∷ ((q₅ ⊟ q₄) , q₁ ⊞ q₉) ∷
       (q₃ ⊞ q₅ , q₆ ⊞ q₄) ∷ (q₆ ⊞ q₄ , q₃ ⊞ q₅) ∷ (q₇ , q₈ ⊞ q₉) ∷ (q₈ ⊞ q₉ , q₇) ∷ []
  ps = l1 , l2 , r1 , r2 , eqL (qadd GL GR) (qadd GW Ga) hG , eqR (qadd GL GR) (qadd GW Ga) hG ,
       eqL MW (qadd ML MR) hM , eqR MW (qadd ML MR) hM , tt

-- The root: within ε_k·W, W ≈ x ≤ 1, gives qclose.
root-c : (Rn GW Gx G0 Wt ek : QExpr) → qEq GW Gx → qle (qmul Wt ek) (qmul qone ek) →
  qle Rn (qadd (qsub GW G0) (qmul ek Wt)) → qle (qsub GW G0) (qadd Rn (qmul ek Wt)) → qclose Rn (qsub Gx G0) ek
root-c Rn GW Gx G0 Wt ek hg m s1 s2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ (q₂ ⊟ q₃)) q₅ ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) (q₀ ⊟ (q₂ ⊟ q₃)) ps refl
  where
  env = envR (Rn ∷ GW ∷ Gx ∷ G0 ∷ Wt ∷ ek ∷ [])
  hs = (q₀ , (q₁ ⊟ q₃) ⊞ (q₅ ⊠ q₄)) ∷ ((q₁ ⊟ q₃) , q₀ ⊞ (q₅ ⊠ q₄)) ∷ (q₁ , q₂) ∷ (q₂ , q₁) ∷ (q₄ ⊠ q₅ , pone ⊠ q₅) ∷ []
  ps = s1 , s2 , eqL GW Gx hg , eqR GW Gx hg , m , tt

-- Two roots at ε_{k+1} give the difference at ε_k.
diff-c : (Sb Sa Gb Ga G0 e1 ek : QExpr) → qclose Sb (qsub Gb G0) e1 → qclose Sa (qsub Ga G0) e1 → qEq (qadd e1 e1) ek →
  qclose (qadd Sb (qneg Sa)) (qsub Gb Ga) ek
diff-c Sb Sa Gb Ga G0 e1 ek c1 c2 e =
  lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ (⊟ q₁)) ⊟ (q₂ ⊟ q₃)) q₆ ps refl ,
  lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₆) ((q₀ ⊞ (⊟ q₁)) ⊟ (q₂ ⊟ q₃)) ps refl
  where
  env = envR (Sb ∷ Sa ∷ Gb ∷ Ga ∷ G0 ∷ e1 ∷ ek ∷ [])
  hs = (q₀ ⊟ (q₂ ⊟ q₄) , q₅) ∷ (⊟ q₅ , q₀ ⊟ (q₂ ⊟ q₄)) ∷ (q₁ ⊟ (q₃ ⊟ q₄) , q₅) ∷ (⊟ q₅ , q₁ ⊟ (q₃ ⊟ q₄)) ∷
       (q₅ ⊞ q₅ , q₆) ∷ []
  ps = fst c1 , snd c1 , fst c2 , snd c2 , eqL (qadd e1 e1) ek e , tt

-- g' = 0: the constant sum 0·x squeezes g x − g 0.
zero-c : (S gx g0 ek x : QExpr) → qclose S (qsub gx g0) ek → qle (qmul qzero x) S → qle S (qmul qzero x) →
  qclose gx g0 ek
zero-c S gx g0 ek x c b1 b2 =
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₁ ⊟ q₂) q₃ ps refl ,
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (⊟ q₃) (q₁ ⊟ q₂) ps refl
  where
  env = envR (S ∷ gx ∷ g0 ∷ ek ∷ x ∷ [])
  hs = (q₀ ⊟ (q₁ ⊟ q₂) , q₃) ∷ (⊟ q₃ , q₀ ⊟ (q₁ ⊟ q₂)) ∷ (pzero ⊠ q₄ , q₀) ∷ (q₀ , pzero ⊠ q₄) ∷ []
  ps = fst c , snd c , b1 , b2 , tt

module NLC (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) where
  open UCFun F
  open NL F g δ hg using (g-resp)

  -- P1, the clipped chord.
  chordC : (x : QExpr) (k n : ℕ) (a : QExpr) (d : ℕ) → Box a d → δ k ≤ plus d n →
    qle (I F x a d n) (qadd (qsub (g (qadd a (W x a d))) (g a)) (qmul (qeps k) (W x a d))) ×
    qle (qsub (g (qadd a (W x a d))) (g a)) (qadd (I F x a d n) (qmul (qeps k) (W x a d)))
  chordC x k zero a d (b1 , b2) hk =
    leaf-gen (f a) (W x a d) (qeps k) a (g (qadd a (W x a d))) (g a) (fst C) (snd C)
    where
    w0 = wcl-nonneg a (qeps d) x (qeps-nonneg d)
    w1 = wcl-le a (qeps d) x (qeps-nonneg d)
    C = hg k a (qadd a (W x a d)) (box-lo a (qeps d) b1 b2 (qeps-nonneg d)) (pt-unit a (qeps d) (W x a d) b1 b2 w0 w1)
          (le-add a (W x a d) w0)
          (width a (W x a d) (qeps (δ k)) (qle-trans (W x a d) (qeps d) (qeps (δ k)) w1 (rc-qeps-anti {δ k} {d} hk)))
  chordC x k (suc n) a d (b1 , b2) hk = go (qle-total x a')
    where
    a' = qadd a (qeps (suc d))
    e1 = qeps (suc d)
    Wt = W x a d
    WL = W x a (suc d)
    WR = W x a' (suc d)
    hk' = subst (λ t → δ k ≤ t) (sym (plus-suc d n)) hk
    BL = box-left {a} {d} (b1 , b2)
    BR = box-right {a} {d} (b1 , b2)
    L = chordC x k n a (suc d) BL hk'
    Q = chordC x k n a' (suc d) BR hk'
    hW = W-add x a d
    e0 = qeps-nonneg (suc d)
    uW = pt-unit a (qeps d) Wt b1 b2 (wcl-nonneg a (qeps d) x (qeps-nonneg d)) (wcl-le a (qeps d) x (qeps-nonneg d))
    uL = pt-unit a e1 WL (fst BL) (snd BL) (wcl-nonneg a e1 x e0) (wcl-le a e1 x e0)
    uR = pt-unit a' e1 WR (fst BR) (snd BR) (wcl-nonneg a' e1 x e0) (wcl-le a' e1 x e0)
    ua' = box-lo a' e1 (fst BR) (snd BR) e0
    hM : qEq (qmul (qeps k) Wt) (qadd (qmul (qeps k) WL) (qmul (qeps k) WR))
    hM = qEq-trans (qmul (qeps k) Wt) (qmul (qeps k) (qadd WL WR)) (qadd (qmul (qeps k) WL) (qmul (qeps k) WR))
      (qmul-respects (qeps k) (qeps k) Wt (qadd WL WR) (qEq-refl (qeps k)) hW)
      (qring (envR (qeps k ∷ WL ∷ WR ∷ [])) (q₀ ⊠ (q₁ ⊞ q₂)) ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₂)) refl)
    fin : qEq (qadd (g (qadd a WL)) (g (qadd a' WR))) (qadd (g (qadd a Wt)) (g a')) →
      qle (I F x a d (suc n)) (qadd (qsub (g (qadd a Wt)) (g a)) (qmul (qeps k) Wt)) ×
      qle (qsub (g (qadd a Wt)) (g a)) (qadd (I F x a d (suc n)) (qmul (qeps k) Wt))
    fin hG = step-c (I F x a (suc d) n) (I F x a' (suc d) n) (g a) (g (qadd a WL)) (g a') (g (qadd a' WR))
      (g (qadd a Wt)) (qmul (qeps k) Wt) (qmul (qeps k) WL) (qmul (qeps k) WR) hG hM (fst L) (snd L) (fst Q) (snd Q)
    go : qle x a' ⊎ qle a' x →
      qle (I F x a d (suc n)) (qadd (qsub (g (qadd a Wt)) (g a)) (qmul (qeps k) Wt)) ×
      qle (qsub (g (qadd a Wt)) (g a)) (qadd (I F x a d (suc n)) (qmul (qeps k) Wt))
    go (inl hA) = fin (sumA (g (qadd a WL)) (g (qadd a' WR)) (g (qadd a Wt)) (g a')
      (g-resp (qadd a WL) (qadd a Wt) uL uW (eqA1 a Wt WL WR hW z))
      (g-resp (qadd a' WR) a' uR ua' (eqA2 a' WR z)))
      where z = wcl-left a' e1 x e0 hA
    go (inr hB) = fin (sumB (g (qadd a WL)) (g (qadd a' WR)) (g (qadd a Wt)) (g a')
      (g-resp (qadd a WL) a' uL ua' (eqB1 a e1 WL fl))
      (g-resp (qadd a' WR) (qadd a Wt) uR uW (qEq-symm (qadd a Wt) (qadd a' WR) (eqB2 a e1 Wt WL WR hW fl))))
      where fl = wcl-full a e1 x e0 hB

  -- P2, Newton–Leibniz on [0,x].
  nl-upTo : (x : QExpr) → inUnit x → rEq (upTo F x) (rofQ (qsub (g x) (g qzero)))
  nl-upTo x hx k = δ k , λ n hn →
    root-c (I F x qzero zero n) (g (qadd qzero Wt)) (g x) (g qzero) Wt (qeps k) gq m
      (fst (C n hn)) (snd (C n hn))
    where
    Wt = W x qzero zero
    C : (n : ℕ) → δ k ≤ n → _
    C n hn = chordC x k n qzero zero box0 (subst (λ t → δ k ≤ t) (sym (plus-zero n)) hn)
    wt = W-top F x hx
    w0 = wcl-nonneg qzero (qeps zero) x (qeps-nonneg zero)
    w1 : qle Wt qone
    w1 = lin (envR (Wt ∷ x ∷ [])) ((q₀ , q₁) ∷ (q₁ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ pone (eqL Wt x wt , snd hx , tt) refl
    m = qmul-le-mul-of-nonneg Wt qone (qeps k) w1 (qeps-nonneg k)
    u : inUnit (qadd qzero Wt)
    u = lin (envR (Wt ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 0 pzero (pzero ⊞ q₀) (w0 , tt) refl ,
        lin (envR (Wt ∷ [])) ((q₀ , pone) ∷ []) (1 ∷ []) 0 0 (pzero ⊞ q₀) pone (w1 , tt) refl
    q : qEq (qadd qzero Wt) x
    q = eq-of (qadd qzero Wt) x
      (lin (envR (Wt ∷ x ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 (pzero ⊞ q₀) q₁ (eqL Wt x wt , tt) refl)
      (lin (envR (Wt ∷ x ∷ [])) ((q₁ , q₀) ∷ []) (1 ∷ []) 0 0 q₁ (pzero ⊞ q₀) (eqR Wt x wt , tt) refl)
    gq = g-resp (qadd qzero Wt) x u hx q

  -- P3, Newton–Leibniz on [a,b].
  nl-between : (a b : QExpr) → inUnit a → inUnit b → rEq (between F a b) (rofQ (qsub (g b) (g a)))
  nl-between a b ha hb k = (N1 + N2) , λ n hn →
    diff-c (seq (upTo F b) n) (seq (upTo F a) n) (g b) (g a) (g qzero) (qeps (suc k)) (qeps k)
      (snd (nl-upTo b hb (suc k)) n (≤-trans (≤-+-r N1 N2) hn))
      (snd (nl-upTo a ha (suc k)) n (≤-trans (≤-+-l N1 N2) hn))
      (qeps-succ-add k)
    where
    N1 = fst (nl-upTo b hb (suc k))
    N2 = fst (nl-upTo a ha (suc k))

open NLC public

-- P4. Zero derivative ⇒ constant (as reals).
const-of-zero-deriv : (g : QExpr → QExpr) (δ : ℕ → ℕ) → Antideriv (constF qzero) g δ → (x : QExpr) → inUnit x →
  rEq (rofQ (g x)) (rofQ (g qzero))
const-of-zero-deriv g δ hg x hx k = fst R , λ n hn →
  zero-c (seq (upTo (constF qzero) x) n) (g x) (g qzero) (qeps k) x (snd R n hn)
    (fst (upTo-const qzero x hx n)) (snd (upTo-const qzero x hx n))
  where
  R = nl-upTo (constF qzero) g δ hg x hx k
