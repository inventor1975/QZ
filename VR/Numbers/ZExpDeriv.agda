-- VR.Numbers.ZExpDeriv — exp′ = exp on [0,1], as reals.
-- Twin of ../ZTL/lean/ZExpDeriv.lean (Logik2, 2026-12-17). ZExp has exp on VR's continuum and its exact per-index
-- slope E-slope; here exp's derivative in the form of VR's FTC: rle between reals, rationals x ≤ y in [0,1].
--   exp-deriv-lo  (exp x − ε_k)(y − x) ≤ exp y − exp x, at every step size (E-slope once t_n(1) ≤ ε_k)
--   exp-deriv     ∃ B, y − x ≤ ε_{k+B} ⇒ also exp y − exp x ≤ (exp x + ε_k)(y − x)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 23 (1968ac7).
-- Not claimed: negative arguments or [−R, R]; exp as a UCFun; exp′ = exp for rexpR of a real argument.
-- Lean defines inUnit locally (ZTL builds VR from its own copy); here VR's RealsIVT.inUnit, the same definition.
-- Every proof tuple handed to a certificate carries its type. --safe --without-K, no postulates.
module VR.Numbers.ZExpDeriv where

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
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.ZExp using (tm; eseq; rexp; Good; good-exists; tm-small; tm-nonneg; E-slope; E-le-SR; E-nonneg;
  S; S-bounded; scale; scale-l)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

o0 : qle qzero qone
o0 = qle-of-qlt qzero qone qone-pos

unit-close : (x : QExpr) → inUnit x → qclose x qzero qone
unit-close x (h1 , h2) =
  lin env hs (0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ pzero) pone ps refl ,
  lin env hs (1 ∷ 0 ∷ []) 0 1 (⊟ pone) (q₀ ⊟ pzero) ps refl
  where
  env = envR (x ∷ [])
  hs = (pzero , q₀) ∷ (q₀ , pone) ∷ []
  ps : hypsOK env hs
  ps = h1 , h2 , tt

-- the lower bound, at every step size
exp-deriv-lo : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y →
  rle (rmul (radd (rexp x) (rofQ (qneg (qeps k)))) (rofQ (qsub y x))) (radd (rexp y) (rneg (rexp x)))
exp-deriv-lo k x y hx hy hxy j = suc N , go
  where
  GK = good-exists qone
  TS = tm-small o0 {fst GK} (snd GK) k
  N : ℕ
  N = fst TS
  d0 : qle qzero (qsub y x)
  d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
  go : (n : ℕ) → suc N ≤ n →
    qle (qsub (qmul (qadd (eseq x n) (qneg (qeps k))) (qsub y x)) (qadd (eseq y n) (qneg (eseq x n)))) (qeps j)
  go zero ()
  go (suc m) (s≤s hm) = lin env hs (1 ∷ 1 ∷ 1 ∷ []) 0 0 L q₆ ps refl
    where
    Ex = eseq x (suc m)
    Ey = eseq y (suc m)
    t = tm qone m
    s1 = fst (E-slope {x} {y} {qone} hxy (unit-close x hx) (unit-close y hy) m)
    ht = snd (snd TS) m hm
    t0 = tm-nonneg o0 m
    et = envR (Ex ∷ qeps k ∷ t ∷ [])
    H : qle (qadd Ex (qneg (qeps k))) (qsub Ex t)
    H = lin et ((q₂ ⊞ q₂ , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ (⊟ q₁)) (q₀ ⊟ q₂) (ht , t0 , tt) refl
    m1 = scale {qadd Ex (qneg (qeps k))} {qsub Ex t} {qsub y x} H d0
    -- atoms: Ex, Ey, ε_k, t, y, x, ε_j
    env = envR (Ex ∷ Ey ∷ qeps k ∷ t ∷ y ∷ x ∷ qeps j ∷ [])
    D = q₄ ⊟ q₅
    L = ((q₀ ⊞ (⊟ q₂)) ⊠ D) ⊟ (q₁ ⊞ (⊟ q₀))
    hs = ((q₀ ⊞ (⊟ q₂)) ⊠ D , (q₀ ⊟ q₃) ⊠ D) ∷ (D ⊠ (q₀ ⊟ q₃) , q₁ ⊟ q₀) ∷ (pzero , q₆) ∷ []
    ps : hypsOK env hs
    ps = m1 , s1 , qeps-nonneg j , tt

-- exp′ = exp on [0,1], with the modulus δ k = k + B
exp-deriv : Σ ℕ (λ B → (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (k + B)) →
  rle (rmul (radd (rexp x) (rofQ (qneg (qeps k)))) (rofQ (qsub y x))) (radd (rexp y) (rneg (rexp x))) ×
  rle (radd (rexp y) (rneg (rexp x))) (rmul (radd (rexp x) (rofQ (qeps k))) (rofQ (qsub y x))))
exp-deriv = B , λ k x y hx hy hxy hd → exp-deriv-lo k x y hx hy hxy , up k x y hx hy hxy hd
  where
  SB = S-bounded {qone} o0
  H : QExpr
  H = fst SB
  B : ℕ
  B = fst (qexpr-bound H)
  P = qofInt (pow2 B)
  up : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (k + B)) →
    rle (radd (rexp y) (rneg (rexp x))) (rmul (radd (rexp x) (rofQ (qeps k))) (rofQ (qsub y x)))
  up k x y hx hy hxy hd j = 1 , go
    where
    d0 : qle qzero (qsub y x)
    d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
    go : (n : ℕ) → 1 ≤ n →
      qle (qsub (qadd (eseq y n) (qneg (eseq x n))) (qmul (qadd (eseq x n) (qeps k)) (qsub y x))) (qeps j)
    go zero ()
    go (suc m) _ = lin env hs (1 ∷ 1 ∷ 1 ∷ []) 0 0 L q₇ ps refl
      where
      Ex = eseq x (suc m)
      Ey = eseq y (suc m)
      s2 = snd (E-slope {x} {y} {qone} hxy (unit-close x hx) (unit-close y hy) m)
      ey = E-le-SR {y} {qone} (unit-close y hy) m
      hH = snd SB (suc m)
      hB = fst (snd (qexpr-bound H))
      eP = envR (Ey ∷ S qone (suc m) ∷ H ∷ P ∷ [])
      hP : qle Ey P
      hP = lin eP ((q₀ , q₁) ∷ (q₁ , q₂) ∷ (q₂ ⊟ pzero , q₃) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₀ q₃ (ey , hH , hB , tt) refl
      p0 : qle qzero P
      p0 = qle-trans qzero Ey P (E-nonneg y m) hP
      m1 = scale-l {Ey} {P} {qsub y x} hP d0
      m2 = scale {qsub y x} {qeps (k + B)} {P} hd p0
      e = qle-of-qEq (qmul P (qeps (k + B))) (qeps k) (qpow2-mul-eps B k)
      -- atoms: Ex, Ey, y, x, P, ε_{k+B}, ε_k, ε_j
      env = envR (Ex ∷ Ey ∷ y ∷ x ∷ P ∷ qeps (k + B) ∷ qeps k ∷ qeps j ∷ [])
      D = q₂ ⊟ q₃
      hE = (q₁ ⊟ q₀ , D ⊠ q₁) ∷ (D ⊠ q₁ , D ⊠ q₄) ∷ (D ⊠ q₄ , q₅ ⊠ q₄) ∷ (q₄ ⊠ q₅ , q₆) ∷ []
      pE : hypsOK env hE
      pE = s2 , m1 , m2 , e , tt
      hEy : qle Ey (qadd Ex (qeps k))
      hEy = lin env hE (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 q₁ (q₀ ⊞ q₆) pE refl
      m3 = scale-l {Ey} {qadd Ex (qeps k)} {qsub y x} hEy d0
      L = (q₁ ⊞ (⊟ q₀)) ⊟ ((q₀ ⊞ q₆) ⊠ D)
      hs = (q₁ ⊟ q₀ , D ⊠ q₁) ∷ (D ⊠ q₁ , D ⊠ (q₀ ⊞ q₆)) ∷ (pzero , q₇) ∷ []
      ps : hypsOK env hs
      ps = s2 , m3 , qeps-nonneg j , tt
