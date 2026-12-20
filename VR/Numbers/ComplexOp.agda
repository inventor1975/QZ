-- VR.Numbers.ComplexOp — ℂ over VR's operational reals (curator 2026-12-16). Twin of
-- ../VR/VRCycle/VR/Numbers/ComplexOp.lean. ℚ(i) was already there (VRClassical/Continuum/GaussianRational); this is ℂ with
-- REAL parts: a pair of RExpr, identity componentwise, ring laws closed by the CR normaliser on the reals (rcr), the
-- inverse with the act in hand (a positivity witness for |z|², via rinvPos). No order. --safe --without-K, no postulates.
module VR.Numbers.ComplexOp where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Numbers.RealsOp using (RExpr; rEq; rEq-refl; rEq-symm; rEq-trans; radd; rneg; rmul; rzero; rone; rcr;
  radd-respects; rneg-respects; rmul-respects; PosWitness; rinvPos; rinvPos-mul)

open CRN rcr using () renaming (eq-of-normC to rring)

R : List RExpr → ℕ → RExpr
R = envOf rone

-- A complex number over the operational reals.
record CExpr : Set where
  constructor cexpr
  field
    re : RExpr
    im : RExpr
open CExpr public

-- Identity: componentwise.
cEq : CExpr → CExpr → Set
cEq z w = rEq (re z) (re w) × rEq (im z) (im w)

cEq-refl : (z : CExpr) → cEq z z
cEq-refl z = rEq-refl (re z) , rEq-refl (im z)

cEq-symm : (z w : CExpr) → cEq z w → cEq w z
cEq-symm z w (h1 , h2) = rEq-symm (re z) (re w) h1 , rEq-symm (im z) (im w) h2

cEq-trans : (z w u : CExpr) → cEq z w → cEq w u → cEq z u
cEq-trans z w u (h1 , h2) (g1 , g2) = rEq-trans (re z) (re w) (re u) h1 g1 , rEq-trans (im z) (im w) (im u) h2 g2

czero cone ci : CExpr
czero = cexpr rzero rzero
cone = cexpr rone rzero
ci = cexpr rzero rone           -- the imaginary unit

cofR : RExpr → CExpr
cofR x = cexpr x rzero

cadd : CExpr → CExpr → CExpr
cadd z w = cexpr (radd (re z) (re w)) (radd (im z) (im w))

cneg : CExpr → CExpr
cneg z = cexpr (rneg (re z)) (rneg (im z))

-- (a + bi)(c + di) = (ac − bd) + (ad + bc)i
cmul : CExpr → CExpr → CExpr
cmul z w = cexpr (radd (rmul (re z) (re w)) (rneg (rmul (im z) (im w)))) (radd (rmul (re z) (im w)) (rmul (im z) (re w)))

cconj : CExpr → CExpr
cconj z = cexpr (re z) (rneg (im z))

cnormSq : CExpr → RExpr
cnormSq z = radd (rmul (re z) (re z)) (rmul (im z) (im z))

-- The same operations on ring expressions, so the normaliser sees exactly what cmul builds.
mRe mIm : PE → PE → PE → PE → PE
mRe a b c d = padd (pmul a c) (pneg (pmul b d))
mIm a b c d = padd (pmul a d) (pmul b c)

A0 A1 A2 A3 A4 A5 : PE
A0 = atom 0 ; A1 = atom 1 ; A2 = atom 2 ; A3 = atom 3 ; A4 = atom 4 ; A5 = atom 5

-- The operations respect the identity.
cadd-respects : (z z' w w' : CExpr) → cEq z z' → cEq w w' → cEq (cadd z w) (cadd z' w')
cadd-respects z z' w w' (h1 , h2) (g1 , g2) =
  radd-respects (re z) (re z') (re w) (re w') h1 g1 , radd-respects (im z) (im z') (im w) (im w') h2 g2

cneg-respects : (z z' : CExpr) → cEq z z' → cEq (cneg z) (cneg z')
cneg-respects z z' (h1 , h2) = rneg-respects (re z) (re z') h1 , rneg-respects (im z) (im z') h2

cmul-respects : (z z' w w' : CExpr) → cEq z z' → cEq w w' → cEq (cmul z w) (cmul z' w')
cmul-respects z z' w w' (h1 , h2) (g1 , g2) =
  radd-respects (rmul (re z) (re w)) (rmul (re z') (re w')) (rneg (rmul (im z) (im w))) (rneg (rmul (im z') (im w')))
    (rmul-respects (re z) (re z') (re w) (re w') h1 g1)
    (rneg-respects (rmul (im z) (im w)) (rmul (im z') (im w')) (rmul-respects (im z) (im z') (im w) (im w') h2 g2)) ,
  radd-respects (rmul (re z) (im w)) (rmul (re z') (im w')) (rmul (im z) (re w)) (rmul (im z') (re w')) (rmul-respects (re z) (re z') (im w) (im w') h1 g2) (rmul-respects (im z) (im z') (re w) (re w') h2 g1)

-- Commutative-ring laws.
cadd-comm : (z w : CExpr) → cEq (cadd z w) (cadd w z)
cadd-comm z w = rring e (padd A0 A2) (padd A2 A0) refl , rring e (padd A1 A3) (padd A3 A1) refl
  where e = R (re z ∷ im z ∷ re w ∷ im w ∷ [])

cadd-assoc : (z w u : CExpr) → cEq (cadd (cadd z w) u) (cadd z (cadd w u))
cadd-assoc z w u = rring e (padd (padd A0 A2) A4) (padd A0 (padd A2 A4)) refl ,
                   rring e (padd (padd A1 A3) A5) (padd A1 (padd A3 A5)) refl
  where e = R (re z ∷ im z ∷ re w ∷ im w ∷ re u ∷ im u ∷ [])

czero-add : (z : CExpr) → cEq (cadd czero z) z
czero-add z = rring e (padd pzero A0) A0 refl , rring e (padd pzero A1) A1 refl
  where e = R (re z ∷ im z ∷ [])

cadd-neg : (z : CExpr) → cEq (cadd z (cneg z)) czero
cadd-neg z = rring e (padd A0 (pneg A0)) pzero refl , rring e (padd A1 (pneg A1)) pzero refl
  where e = R (re z ∷ im z ∷ [])

cmul-comm : (z w : CExpr) → cEq (cmul z w) (cmul w z)
cmul-comm z w = rring e (mRe A0 A1 A2 A3) (mRe A2 A3 A0 A1) refl , rring e (mIm A0 A1 A2 A3) (mIm A2 A3 A0 A1) refl
  where e = R (re z ∷ im z ∷ re w ∷ im w ∷ [])

cmul-assoc : (z w u : CExpr) → cEq (cmul (cmul z w) u) (cmul z (cmul w u))
cmul-assoc z w u =
  rring e (mRe (mRe A0 A1 A2 A3) (mIm A0 A1 A2 A3) A4 A5) (mRe A0 A1 (mRe A2 A3 A4 A5) (mIm A2 A3 A4 A5)) refl ,
  rring e (mIm (mRe A0 A1 A2 A3) (mIm A0 A1 A2 A3) A4 A5) (mIm A0 A1 (mRe A2 A3 A4 A5) (mIm A2 A3 A4 A5)) refl
  where e = R (re z ∷ im z ∷ re w ∷ im w ∷ re u ∷ im u ∷ [])

cone-mul : (z : CExpr) → cEq (cmul cone z) z
cone-mul z = rring e (mRe pone pzero A0 A1) A0 refl , rring e (mIm pone pzero A0 A1) A1 refl
  where e = R (re z ∷ im z ∷ [])

cmul-add : (z w u : CExpr) → cEq (cmul z (cadd w u)) (cadd (cmul z w) (cmul z u))
cmul-add z w u =
  rring e (mRe A0 A1 (padd A2 A4) (padd A3 A5)) (padd (mRe A0 A1 A2 A3) (mRe A0 A1 A4 A5)) refl ,
  rring e (mIm A0 A1 (padd A2 A4) (padd A3 A5)) (padd (mIm A0 A1 A2 A3) (mIm A0 A1 A4 A5)) refl
  where e = R (re z ∷ im z ∷ re w ∷ im w ∷ re u ∷ im u ∷ [])

-- i · i ≈ −1.
ci-sq : cEq (cmul ci ci) (cneg cone)
ci-sq = rring e (mRe pzero pone pzero pone) (pneg pone) refl , rring e (mIm pzero pone pzero pone) (pneg pzero) refl
  where e = R []

-- z · z̄ ≈ |z|².
cmul-cconj : (z : CExpr) → cEq (cmul z (cconj z)) (cofR (cnormSq z))
cmul-cconj z = rring e (mRe A0 A1 A0 (pneg A1)) (padd (pmul A0 A0) (pmul A1 A1)) refl ,
               rring e (mIm A0 A1 A0 (pneg A1)) pzero refl
  where e = R (re z ∷ im z ∷ [])

-- The inverse, with the act in hand: z⁻¹ = z̄ / |z|², given a positivity witness for |z|².
cinv : (z : CExpr) (k N : ℕ) → PosWitness (cnormSq z) k N → CExpr
cinv z k N hw = cexpr (rmul (re z) v) (rneg (rmul (im z) v))
  where v = rinvPos (cnormSq z) k N hw

-- z · z⁻¹ ≈ 1.
cmul-cinv : (z : CExpr) (k N : ℕ) (hw : PosWitness (cnormSq z) k N) → cEq (cmul z (cinv z k N hw)) cone
cmul-cinv z k N hw =
  rEq-trans (re (cmul z (cinv z k N hw))) (rmul (cnormSq z) v) rone
    (rring e (mRe A0 A1 (pmul A0 A2) (pneg (pmul A1 A2))) (pmul (padd (pmul A0 A0) (pmul A1 A1)) A2) refl)
    (rinvPos-mul (cnormSq z) k N hw) ,
  rring e (mIm A0 A1 (pmul A0 A2) (pneg (pmul A1 A2))) pzero refl
  where
  v = rinvPos (cnormSq z) k N hw
  e = R (re z ∷ im z ∷ v ∷ [])
