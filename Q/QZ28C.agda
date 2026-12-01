-- Q.QZ28C — CONTROL of QZ28 on the five-qubit code: detectability of an error and two INCONSISTENT documents. Twin of
-- ../ZTL/lean/QZ28C.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
--   detects          the code detects e = XIIII: the claim ¬(code ∧ e) ∧ ¬(code ∧ ¬e) lies above every member
--   inconsistent     ZIIII and XIIII both settled "+1": the knowledge is below ⊥
--   inconsistent2    ZZIII and −ZZIII both settled "+1": their product is −1, the knowledge is below ⊥
--   check-sees       the anticommutation test answers "no" for a commuting pair
-- For every ordered field F. Differences from Lean, said: each lattice step carries its implicit arguments; the index
-- list is opaque (hl says it is each string's). Written with AI (Logik2).
module Q.QZ28C where

open import Prelude.Base
open import Prelude.List
open import ZTL.Formula using (Fm; atom; conj; neg; top)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27P using (Ltr; idx; yS; sgnS; swapS; mulS; fstS; sndS; Rf)
open import Prelude.Nat using (subst)
open import Q.QZ27S using (idx-nodup; module St)
open import Q.QZ28 using (module Q28)

cI cX cZ : Ltr
cI = false , false
cX = true , false
cZ = false , true

g1 g2 g3 g4 e z1 zz : List Ltr
g1 = cX ∷ cZ ∷ cZ ∷ cX ∷ cI ∷ []
g2 = cI ∷ cX ∷ cZ ∷ cZ ∷ cX ∷ []
g3 = cX ∷ cI ∷ cX ∷ cZ ∷ cZ ∷ []
g4 = cZ ∷ cX ∷ cI ∷ cX ∷ cZ ∷ []
e = cX ∷ cI ∷ cI ∷ cI ∷ cI ∷ []
z1 = cZ ∷ cI ∷ cI ∷ cI ∷ cI ∷ []
zz = cZ ∷ cZ ∷ cI ∷ cI ∷ cI ∷ []

-- g4 against e, letter by letter; and the others
Z4e Zze Zzz Z12 : List (Ltr × Ltr)
Z4e = (cZ , cX) ∷ (cX , cI) ∷ (cI , cI) ∷ (cX , cI) ∷ (cZ , cI) ∷ []
Zze = (cZ , cX) ∷ (cI , cI) ∷ (cI , cI) ∷ (cI , cI) ∷ (cI , cI) ∷ []
Zzz = (cZ , cZ) ∷ (cZ , cZ) ∷ (cI , cI) ∷ (cI , cI) ∷ (cI , cI) ∷ []
Z12 = (cX , cI) ∷ (cZ , cX) ∷ (cZ , cZ) ∷ (cX , cZ) ∷ (cI , cX) ∷ []

-- THE INDEX LIST IS OPAQUE (as in Q.QZ27C; Logic1's measurement 2026-11-30): no conversion unfolds a sum over it
opaque
  l : List ℕ
  l = idx g1

  hl : (Ls : List Ltr) → idx Ls ≡ idx g1 → idx Ls ≡ l
  hl Ls p = p

-- the code space and the error, as the claim writes them
Code Claim Know : Fm
Code = conj (conj (conj (atom 0) (atom 1)) (atom 2)) (atom 3)
Claim = conj (neg (conj Code (atom 4))) (neg (conj Code (neg (atom 4))))
Know = conj (conj top (atom 0)) (atom 1)

eqB : Bool → Bool → Bool
eqB true b = b
eqB false b = not b

-- THE CHECK SEES A COMMUTING PAIR: g1 and g2 commute, so the test of anti-str answers "no" for them
check-sees : (eqB (sgnS Z12) (not (sgnS (swapS Z12))) ≡ false) × (eqB (sgnS Z4e) (not (sgnS (swapS Z4e))) ≡ true)
check-sees = refl , refl

module Ctl {α : Set} (F : OF α) (I : Inv F) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  nd : NoDup F l
  nd = subst (NoDup F) (hl g1 refl) (idx-nodup F g1)
  open Steps F I l nd using (Proj; projLat)
  open St F I l nd h1 using (R; qe; _≤L_; lmeet; lng; lle-trans; Has; Fix; mem; has-mem; has-neg; has-congr; neg-str;
    mul-str; fix-of-le; fix-mul'; fix-congr; negM)
  open Q28 F I l nd h1 using (meet-bot; anti-str; up-neg; below-bot-of-minus; minus-one-str)
  open NLat projLat using (meet-le-l; meet-le-r; le-meet) renaming (bt to lbt; tp to ltp)

  A0 A1 A2 A3 A4 : Proj
  A0 = mem false g1 (hl g1 refl)
  A1 = mem false g2 (hl g2 refl)
  A2 = mem false g3 (hl g3 refl)
  A3 = mem false g4 (hl g4 refl)
  A4 = mem false e (hl e refl)

  val : ℕ → Proj
  val zero = A0
  val (suc zero) = A1
  val (suc (suc zero)) = A2
  val (suc (suc (suc zero))) = A3
  val (suc (suc (suc (suc zero)))) = A4
  val (suc (suc (suc (suc (suc _))))) = A0

  -- the members as the claim's formula builds them
  C3 : Proj
  C3 = lmeet (lmeet (lmeet A0 A1) A2) A3

  -- g4 ∧ e ≤ ⊥ and g4 ∧ ¬e ≤ ⊥: g4 and e anticommute (as bit-rows: refl)
  ge : lmeet A3 A4 ≤L lbt
  ge = meet-bot {A3} {A4} {Rf F I false (yS g4) g4} {Rf F I false (yS e) e} (has-mem false g4 (hl g4 refl)) (has-mem false e (hl e refl))
    (anti-str false (yS g4) false (yS e) Z4e (hl (fstS Z4e) refl) refl)

  hne : Has (lng A4) (Rf F I true (yS e) e)
  hne = has-congr {lng A4} {negM (Rf F I false (yS e) e)} {Rf F I true (yS e) e} (has-neg {A4} {Rf F I false (yS e) e} (has-mem false e (hl e refl)))
    (neg-str false (yS e) e (hl e refl))

  gne : lmeet A3 (lng A4) ≤L lbt
  gne = meet-bot {A3} {lng A4} {Rf F I false (yS g4) g4} {Rf F I true (yS e) e} (has-mem false g4 (hl g4 refl)) hne
    (anti-str false (yS g4) true (yS e) Z4e (hl (fstS Z4e) refl) refl)

  -- (code ∧ x) ≤ g4 ∧ x
  cx : (x : Proj) → lmeet C3 x ≤L lmeet A3 x
  cx x = le-meet {lmeet C3 x} {A3} {x}
    (lle-trans {lmeet C3 x} {C3} {A3} (meet-le-l C3 x) (meet-le-r (lmeet (lmeet A0 A1) A2) A3))
    (meet-le-r C3 x)

  d1 : lmeet C3 A4 ≤L lbt
  d1 = lle-trans {lmeet C3 A4} {lmeet A3 A4} {lbt} (cx A4) ge

  d2 : lmeet C3 (lng A4) ≤L lbt
  d2 = lle-trans {lmeet C3 (lng A4)} {lmeet A3 (lng A4)} {lbt} (cx (lng A4)) gne

  -- THE CODE DETECTS e: the claim lies above every member of the lattice
  detects : (s : Proj) → s ≤L qe val Claim
  detects s = le-meet {s} {lng (lmeet C3 A4)} {lng (lmeet C3 (lng A4))}
    (up-neg {lmeet C3 A4} d1 s) (up-neg {lmeet C3 (lng A4)} d2 s)

  -- ═══ a knowledge that cannot hold ═══

  B0 B1 : Proj
  B0 = mem false z1 (hl z1 refl)
  B1 = mem false e (hl e refl)

  valK : ℕ → Proj
  valK zero = B0
  valK (suc _) = B1

  KB : Proj
  KB = lmeet (lmeet ltp B0) B1

  kb : KB ≤L lmeet B0 B1
  kb = le-meet {KB} {B0} {B1} (lle-trans {KB} {lmeet ltp B0} {B0} (meet-le-l (lmeet ltp B0) B1) (meet-le-r ltp B0))
    (meet-le-r (lmeet ltp B0) B1)

  -- INCONSISTENT: ZIIII and XIIII both settled "+1"
  inconsistent : qe valK Know ≤L lbt
  inconsistent = lle-trans {KB} {lmeet B0 B1} {lbt} kb
    (meet-bot {B0} {B1} {Rf F I false (yS z1) z1} {Rf F I false (yS e) e} (has-mem false z1 (hl z1 refl)) (has-mem false e (hl e refl))
      (anti-str false (yS z1) false (yS e) Zze (hl (fstS Zze) refl) refl))

  C0 C1 : Proj
  C0 = mem false zz (hl zz refl)
  C1 = mem true zz (hl zz refl)

  valM : ℕ → Proj
  valM zero = C0
  valM (suc _) = C1

  KM : Proj
  KM = lmeet (lmeet ltp C0) C1

  f0 : Fix (fst KM) (Rf F I false (yS zz) zz)
  f0 = fix-of-le {KM} {C0} {Rf F I false (yS zz) zz} (has-mem false zz (hl zz refl))
    (lle-trans {KM} {lmeet ltp C0} {C0} (meet-le-l (lmeet ltp C0) C1) (meet-le-r ltp C0))

  f1 : Fix (fst KM) (Rf F I true (yS zz) zz)
  f1 = fix-of-le {KM} {C1} {Rf F I true (yS zz) zz} (has-mem true zz (hl zz refl)) (meet-le-r (lmeet ltp C0) C1)

  pz : meq F l (matMul F l (Rf F I false (yS zz) zz) (Rf F I true (yS zz) zz)) (Rf F I true false (mulS Zzz))
  pz = mul-str false (yS zz) true (yS zz) Zzz (hl (fstS Zzz) refl)

  fm : Fix (fst KM) (Rf F I true false (mulS Zzz))
  fm = fix-congr {fst KM} {matMul F l (Rf F I false (yS zz) zz) (Rf F I true (yS zz) zz)} {Rf F I true false (mulS Zzz)}
    (fix-mul' {fst KM} {Rf F I false (yS zz) zz} {Rf F I true (yS zz) zz} f0 f1) pz

  -- INCONSISTENT through the product: ZZIII and −ZZIII both settled "+1"; their product is −1
  inconsistent2 : qe valM Know ≤L lbt
  inconsistent2 = below-bot-of-minus {KM} {Rf F I true false (mulS Zzz)} fm
    (minus-one-str (mulS Zzz) (hl (mulS Zzz) refl) (refl , (refl , (refl , (refl , (refl , tt))))))
