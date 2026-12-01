-- Q.QZ27C — CONTROL of QZ27 on a document of the calibration E4: the five-qubit code. Twin of ../ZTL/lean/QZ27C.lean
-- (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
-- Five qubits: the kernel's lattice of dimension 2·2^5 = 64, no matrix written out. Known: g1 = XZZXI and g2 = IXZZX
-- show +1; g1·g2 = +XYIYX.
--   verdict-plus    "XYIYX shows +1" is TRUE IN THE LATTICE   (knowledge ≤ value)
--   verdict-minus   "−XYIYX shows +1" is FALSE IN THE LATTICE (knowledge ≤ ¬value)
--   check-sees      the same row check, asked the wrong way round, answers "no"
-- For every ordered field F (no concrete rational is compared: the conversion trap measured on Q.QZ25 does not arise).
-- What this control does NOT show (as in Lean): that the knowledge is not zero - that is QZ29.
-- Written with AI (Logik2).
module Q.QZ27C where

open import Prelude.Base
open import Prelude.List
open import ZTL.Formula using (Fm; atom)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Bridge using (NLat)
import Q.Bridge
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27A using (Qs; W-at; nth; tv; impOn; module Lat)
open import Q.QZ27P using (Ltr; idx; yS; sgnS; mulS; fstS; Rf)
open import Prelude.Nat using (subst)
open import Q.QZ27S using (idx-nodup; module St)

-- letters: X^x·Z^z
cI cX cZ cW : Ltr
cI = false , false
cX = true , false
cZ = false , true
cW = true , true

g1 g2 m : List Ltr
g1 = cX ∷ cZ ∷ cZ ∷ cX ∷ cI ∷ []
g2 = cI ∷ cX ∷ cZ ∷ cZ ∷ cX ∷ []
-- XYIYX: the letters X, X·Z, I, X·Z, X; Y = i·X·Z twice gives the phase i² (the sign bit below is true)
m = cX ∷ cW ∷ cI ∷ cW ∷ cX ∷ []

Zs : List (Ltr × Ltr)
Zs = (cX , cI) ∷ (cZ , cX) ∷ (cZ , cZ) ∷ (cX , cZ) ∷ (cI , cX) ∷ []

-- THE INDEX LIST IS OPAQUE (Logic1's measurement, 2026-11-30): conversion cannot unfold the sums over it, the cells W
-- or the Gram-Schmidt join over its columns, so nothing of size 2^n is computed - as the Lean file says. That it IS the
-- index list of a string is said by hl, with the string named (with `hl _ refl` Agda tries to invert idx).
opaque
  l : List ℕ
  l = idx g1

  hl : (Ls : List Ltr) → idx Ls ≡ idx g1 → idx Ls ≡ l
  hl Ls p = p

-- the bit-rows: g1·g2 is the string m with the sign bit true
product-is : _≡_ {A = Bool × (Bool × List Ltr)} (Q.QZ27A.bx (Q.QZ27A.bx (Q.QZ27A.bx false false) (yS g1 && yS g2)) (sgnS Zs) , (Q.QZ27A.bx (yS g1) (yS g2) , mulS Zs))
  (true , (yS m , m))
product-is = refl

module Ctl {α : Set} (F : OF α) (I : Inv F) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  nd : NoDup F l
  nd = subst (NoDup F) (hl g1 refl) (idx-nodup F g1)
  open Steps F I l nd using (Proj; projLat; projRep; proj-closed)
  open St F I l nd h1 using (R; hA; qe; _≤L_; lmeet; lng; Fix; mem; has-mem; has-congr; fix-of-le; fix-mul'; fix-congr; le-of-has; mul-str; neg-str; negM; module Cells)
  open NLat projLat using (meet-le-l; meet-le-r)

  G1 G2 Mp Mm : Proj
  G1 = mem false g1 (hl g1 refl)
  G2 = mem false g2 (hl g2 refl)
  Mp = mem true m (hl m refl)
  Mm = mem false m (hl m refl)

  -- the knowledge: the lattice's meet of what is settled
  K : Proj
  K = lmeet G1 G2

  -- the one question of the claim
  ps : List (Mat F)
  ps = fst Mp ∷ []

  qs : Qs R ps
  qs = Good.pr (snd Mp) , (tt , tt)

  open Cells ps qs

  -- the knowledge is fixed by the matrix of +XYIYX, so it lies below its member. Each step with its type written out:
  -- left to unification, the step from fix-mul' to fix-congr unfolds the products over the 64 indices (MEASURED
  -- 2026-11-30: killed by its 4G cap after 8 min; the same terms with their types: 0.5 s).
  b1 : Fix (fst K) (Rf F I false (yS g1) g1)
  b1 = fix-of-le {K} {G1} {Rf F I false (yS g1) g1} (has-mem false g1 (hl g1 refl)) (meet-le-l G1 G2)
  b2 : Fix (fst K) (Rf F I false (yS g2) g2)
  b2 = fix-of-le {K} {G2} {Rf F I false (yS g2) g2} (has-mem false g2 (hl g2 refl)) (meet-le-r G1 G2)
  g12 : meq F l (matMul F l (Rf F I false (yS g1) g1) (Rf F I false (yS g2) g2)) (Rf F I true (yS m) m)
  g12 = mul-str false (yS g1) false (yS g2) Zs (hl (fstS Zs) refl)
  b3 : Fix (fst K) (Rf F I true (yS m) m)
  b3 = fix-congr {fst K} {matMul F l (Rf F I false (yS g1) g1) (Rf F I false (yS g2) g2)} {Rf F I true (yS m) m}
    (fix-mul' {fst K} {Rf F I false (yS g1) g1} {Rf F I false (yS g2) g2} b1 b2) g12

  below : K ≤L Mp
  below = le-of-has {K} {Mp} {Rf F I true (yS m) m} (has-mem true m (hl m refl)) b3

  reads-p : Reads Mp (λ bs → nth R bs 0)
  reads-p = Alg.≈-sym R (W-at R ps 0)

  -- TRUE IN THE LATTICE: the claim "XYIYX shows +1" (atom 0), knowing g1 and g2
  verdict-plus : K ≤L qe (λ _ → Mp) (atom 0)
  verdict-plus = verdict-true (λ _ → Mp) (λ _ → (0 , false)) (atom 0) reads-p K Mp (λ bs → nth R bs 0) below reads-p refl

  -- −XYIYX reads as "not" the question
  reads-m : Reads Mm (λ bs → not (nth R bs 0))
  reads-m = reads-flip Mp Mm {Rf F I true (yS m) m} (λ bs → nth R bs 0) (has-mem true m (hl m refl)) reads-p
    (has-congr {Mm} {Rf F I false (yS m) m} {negM (Rf F I true (yS m) m)} (has-mem false m (hl m refl))
      (λ i j hi hj → sym (neg-str true (yS m) m (hl m refl) i j hi hj)))

  -- FALSE IN THE LATTICE: the claim "−XYIYX shows +1" (atom 0), knowing g1 and g2
  verdict-minus : K ≤L lng (qe (λ _ → Mm) (atom 0))
  verdict-minus = verdict-false (λ _ → Mm) (λ _ → (0 , true)) (atom 0) reads-m K Mp (λ bs → nth R bs 0) below reads-p refl

  -- THE CHECK SEES A WRONG VERDICT: "true" for the claim with the minus sign does not pass, nor "false" for the plus
  check-sees : (impOn R ps (λ bs → nth R bs 0) (tv R (λ _ → (0 , true)) (atom 0)) ≡ false) ×
    (impOn R ps (λ bs → nth R bs 0) (λ bs → not (tv R (λ _ → (0 , false)) (atom 0) bs)) ≡ false)
  check-sees = refl , refl
