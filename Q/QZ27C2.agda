-- Q.QZ27C2 — second CONTROL of QZ27: a claim over TWO questions of the five-qubit code. Twin of
-- ../ZTL/lean/QZ27C2.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
-- Known: XYIYX shows +1 (it is g1·g2). g1 = XZZXI and g2 = IXZZX are each undetermined, but
--   verdict-agree    "g1 and g2 give the same answer"  (g1 xnor g2) is TRUE IN THE LATTICE
--   verdict-differ   "g1 and g2 give different answers" (g1 xor g2) is FALSE IN THE LATTICE
--   check-sees       the row check refuses "g1" alone, "not g1" alone, and the two verdicts swapped
-- Differences from Lean, said: the letters, strings and index list are Q.QZ27C's (Lean writes them again); each step
-- carries its type; the index list l is Q.QZ27C's, OPAQUE (so no conversion unfolds a sum over its 64 indices).
-- Written with AI (Logik2).
module Q.QZ27C2 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import ZTL.Formula using (Fm; atom; xor; xnor)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.Bridge using (NLat)
import Q.Bridge
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27A using (Qs; W-at; W-congr; nth; tv; impOn; bx; module Lat)
open import Q.QZ27P using (Ltr; idx; yS; sgnS; swapS; fstS; sndS; Rf; module Proj2)
open import Q.QZ27S using (idx-nodup; module St)
open import Q.QZ27C using (g1; g2; m; Zs; l; hl)

module Ctl {α : Set} (F : OF α) (I : Inv F) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  nd : NoDup F l
  nd = subst (NoDup F) (hl g1 refl) (idx-nodup F g1)
  open Steps F I l nd using (Proj; projLat; projRep; proj-closed)
  open St F I l nd h1 using (R; hA; qe; _≤L_; lmeet; lng; Fix; Has; mem; has-mem; fix-of-le; fix-congr; le-of-has; mul-str; comm-str; module Cells)
  open Proj2 F I l nd h1 using (Pm; P-comm)
  module LA = Lat R projLat

  G1 G2 K : Proj
  G1 = mem false g1 (hl g1 refl)
  G2 = mem false g2 (hl g2 refl)
  -- the knowledge: the one settled member
  K = mem true m (hl m refl)

  M1 M2 : Mat F
  M1 = Rf F I false (yS g1) g1
  M2 = Rf F I false (yS g2) g2

  ps : List (Mat F)
  ps = fst G1 ∷ fst G2 ∷ []

  -- g1 and g2 commute (bit-rows), so their projections do
  c12m : meq F l (matMul F l M1 M2) (matMul F l M2 M1)
  c12m = comm-str false (yS g1) false (yS g2) Zs (hl (fstS Zs) refl) refl

  c12 : Algebra.Cm R (fst G1) (fst G2)
  c12 = P-comm {M1} {M2} c12m

  qs : Qs R ps
  qs = Good.pr (snd G1) , ((c12 , tt) , (Good.pr (snd G2) , (tt , tt)))

  open Cells ps qs

  r1 : Reads G1 (λ bs → nth R bs 0)
  r1 = Alg.≈-sym R (W-at R ps 0)
  r2 : Reads G2 (λ bs → nth R bs 1)
  r2 = Alg.≈-sym R (W-at R ps 1)

  -- the member "g1 and g2 agree"
  Z : Proj
  Z = LA.same G1 G2

  hz : Has Z (matMul F l M1 M2)
  hz = same-has G1 G2 {M1} {M2} (λ bs → nth R bs 0) (λ bs → nth R bs 1) (has-mem false g1 (hl g1 refl)) r1 (has-mem false g2 (hl g2 refl)) r2

  g12 : meq F l (matMul F l M1 M2) (Rf F I true (yS m) m)
  g12 = mul-str false (yS g1) false (yS g2) Zs (hl (fstS Zs) refl)

  fk : Fix (fst K) (Rf F I true (yS m) m)
  fk = fix-of-le {K} {K} {Rf F I true (yS m) m} (has-mem true m (hl m refl)) (Good.pr (snd K) , Good.pr (snd K))

  fz : Fix (fst K) (matMul F l M1 M2)
  fz = fix-congr {fst K} {Rf F I true (yS m) m} {matMul F l M1 M2} fk (λ i j hi hj → sym (g12 i j hi hj))

  -- the knowledge lies below it: it is fixed by the matrix of g1·g2 = XYIYX
  below : K ≤L Z
  below = le-of-has {K} {Z} {matMul F l M1 M2} hz fz

  χ : List Bool → Bool
  χ bs = (nth R bs 0 && nth R bs 1) || (not (nth R bs 0) && not (nth R bs 1))

  rz : Reads Z χ
  rz = same-reads G1 G2 (λ bs → nth R bs 0) (λ bs → nth R bs 1) r1 r2

  val : ℕ → Proj
  val zero = G1
  val (suc _) = G2

  ix : ℕ → ℕ × Bool
  ix zero = 0 , false
  ix (suc _) = 1 , false

  -- the atoms tied to their questions
  tied : Tied val ix (xnor (atom 0) (atom 1))
  tied = r1 , r2

  -- TRUE IN THE LATTICE: "g1 and g2 give the same answer", knowing XYIYX - K ≤ qe val (xnor (atom 0) (atom 1))
  verdict-agree : K ≤L qe val (xnor (atom 0) (atom 1))
  verdict-agree = verdict-true val ix (xnor (atom 0) (atom 1)) tied K Z χ below rz refl

  -- FALSE IN THE LATTICE: "g1 and g2 give different answers" - K ≤ ¬ qe val (xor (atom 0) (atom 1))
  verdict-differ : K ≤L lng (qe val (xor (atom 0) (atom 1)))
  verdict-differ = verdict-false val ix (xor (atom 0) (atom 1)) tied K Z χ below rz refl

  -- THE CHECK SEES WRONG VERDICTS
  check-sees : (impOn R ps χ (tv R ix (atom 0)) ≡ false) × ((impOn R ps χ (λ bs → not (tv R ix (atom 0) bs)) ≡ false) ×
    ((impOn R ps χ (tv R ix (xor (atom 0) (atom 1))) ≡ false) × (impOn R ps χ (λ bs → not (tv R ix (xnor (atom 0) (atom 1)) bs)) ≡ false)))
  check-sees = refl , (refl , (refl , refl))
