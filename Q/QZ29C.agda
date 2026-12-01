-- Q.QZ29C — CONTROL of QZ29: the code space of [[5,1,3]] is NOT zero; "I know Z, I ask X" is UNDETERMINED. Twin of
-- ../ZTL/lean/QZ29C.lean (Logic1's Lean - what the certificate writer emits, 2026-11-29/30; Agda twin by Logik2,
-- 2026-11-30). --safe --without-K, no postulates.
-- The document: k1 = IXZZX, k2 = XZZXI, k3 = ZZXIX, k4 = ZXIXZ settled "+1"; the claim m = XIXZZ, their product.
--   Ctl.verdict        what is known lies below the claim (QZ27: cells of signs)
--   Ctl.t0 … t4        the trace of ⊤, ⊤·k1, …, ⊤·k1·k2·k3·k4 is not zero: each settled string halves it, by a string
--                      the writer found (anticommutes with it, commutes with the earlier ones)
--   Ctl.consistent     what is known is NOT below ⊥;  Ctl.not-opposite  it is NOT below ¬m
--   check-sees         the writer's string for k4 anticommutes with k4 by the test of anti-str; the identity does not
--   U.undetermined     one qubit, Z settled, claim X: what is known lies below neither X nor ¬X
-- For every ordered field F. Differences from Lean, said: the index lists are OPAQUE (Logic1's measurement 2026-11-30:
-- no conversion unfolds a sum over 2·2^n indices; hl says a list is each string's); the letter-by-letter lists are
-- built by zipS (Lean writes them out); implicit arguments are explicit. Written with AI (Logik2).
module Q.QZ29C where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import ZTL.Formula using (Fm; atom; conj; top)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27A using (Qs; nth; tv; impOn; comm-one; comm-mul-r)
open import Q.QZ27P using (Ltr; idx; yS; sgnS; swapS; mulS; fstS; sndS; Rf)
open import Q.QZ27S using (idx-nodup; module St)
open import Q.QZ27W using (module Wr)
open import Q.QZ28 using (module Q28)
open import Q.QZ29 using (module Q29)

cI cX cZ : Ltr
cI = false , false
cX = true , false
cZ = false , true

-- two strings letter against letter
zipS : List Ltr → List Ltr → List (Ltr × Ltr)
zipS [] _ = []
zipS (a ∷ as) [] = []
zipS (a ∷ as) (b ∷ bs) = (a , b) ∷ zipS as bs

eqB : Bool → Bool → Bool
eqB true b = b
eqB false b = not b

k1 k2 k3 k4 m d1 d2 d3 d4 : List Ltr
k1 = cI ∷ cX ∷ cZ ∷ cZ ∷ cX ∷ []
k2 = cX ∷ cZ ∷ cZ ∷ cX ∷ cI ∷ []
k3 = cZ ∷ cZ ∷ cX ∷ cI ∷ cX ∷ []
k4 = cZ ∷ cX ∷ cI ∷ cX ∷ cZ ∷ []
m = cX ∷ cI ∷ cX ∷ cZ ∷ cZ ∷ []
-- the writer's halving strings: d_j anticommutes with k_j and commutes with k_1 … k_(j−1)
d1 = cI ∷ cI ∷ cX ∷ cI ∷ cI ∷ []
d2 = cI ∷ cX ∷ cI ∷ cI ∷ cI ∷ []
d3 = cX ∷ cI ∷ cI ∷ cI ∷ cI ∷ []
d4 = cX ∷ cX ∷ cX ∷ cX ∷ cI ∷ []

-- the products so far, as bit-rows
Z01 Z012 Z0123 : List (Ltr × Ltr)
Z01 = zipS k1 k2
Z012 = zipS (mulS Z01) k3
Z0123 = zipS (mulS Z012) k4

-- THE CHECK SEES: the writer's string for k4 anticommutes with it; the string of identities does not
check-sees : (eqB (sgnS (zipS d4 k4)) (not (sgnS (swapS (zipS d4 k4)))) ≡ true) ×
  (eqB (sgnS (zipS (cI ∷ cI ∷ cI ∷ cI ∷ cI ∷ []) k4)) (not (sgnS (swapS (zipS (cI ∷ cI ∷ cI ∷ cI ∷ cI ∷ []) k4)))) ≡ false)
check-sees = refl , refl

opaque
  l : List ℕ
  l = idx k1

  hl : (Ls : List Ltr) → idx Ls ≡ idx k1 → idx Ls ≡ l
  hl Ls p = p

module Ctl {α : Set} (F : OF α) (I : Inv F) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  nd : NoDup F l
  nd = subst (NoDup F) (hl k1 refl) (idx-nodup F k1)
  open Steps F I l nd using (Proj; projLat)
  open St F I l nd h1 using (R; hA; qe; _≤L_; lmeet; lng; lle-trans; Has; Fix; mem; has-mem; fix-of-le; fix-mul'; fix-congr;
    le-of-has; mul-str; comm-str; module Cells)
  open Q28 F I l nd h1 using (anti-str)
  open Q29 F I l nd h1 using (pm; pm-le-l; pm-le-r; step-ne; comm-mem; comm-has; top-ne; sq-str)
    renaming (consistent to q-consistent; not-opposite to q-not-opposite)
  open Wr F I l nd h1 using (rq)
  open Algebra R using (Cm; cm-symm; cm-mul)
  open NLat projLat using (meet-le-l; meet-le-r; le-meet; le-top) renaming (tp to ltp; bt to lbt)

  str : List Ltr → Mat F
  str Ls = Rf F I false false Ls

  -- strings commute / anticommute, as bit-rows
  cs : (a b : List Ltr) → idx (fstS (zipS a b)) ≡ idx k1 → sgnS (zipS a b) ≡ sgnS (swapS (zipS a b)) → _
  cs a b e c = comm-str false false false false (zipS a b) (hl (fstS (zipS a b)) e) c

  as : (a b : List Ltr) → idx (fstS (zipS a b)) ≡ idx k1 → sgnS (zipS a b) ≡ not (sgnS (swapS (zipS a b))) → _
  as a b e c = anti-str false false false false (zipS a b) (hl (fstS (zipS a b)) e) c

  A0 A1 A2 A3 A4 Q0 : Proj
  A0 = mem false k1 (hl k1 refl)
  A1 = mem false k2 (hl k2 refl)
  A2 = mem false k3 (hl k3 refl)
  A3 = mem false k4 (hl k4 refl)
  A4 = mem false m (hl m refl)
  Q0 = mem false m (hl m refl)

  val : ℕ → Proj
  val zero = A0
  val (suc zero) = A1
  val (suc (suc zero)) = A2
  val (suc (suc (suc zero))) = A3
  val (suc (suc (suc (suc zero)))) = A4
  val (suc (suc (suc (suc (suc _))))) = A0

  ps : List (Mat F)
  ps = fst Q0 ∷ []

  qs : Qs R ps
  qs = Good.pr (snd Q0) , (tt , tt)

  open Cells ps qs using (Reads; Tied; verdict-true)

  rq0 : Reads Q0 (λ bs → nth R bs 0)
  rq0 = rq ps 0 Q0 refl

  -- the claim m; what is known: the settled answers, starting from the whole space
  Claim Know : Fm
  Claim = atom 4
  Know = conj (conj (conj (conj top (atom 0)) (atom 1)) (atom 2)) (atom 3)

  ix : ℕ → ℕ × Bool
  ix _ = 0 , false

  tied : Tied val ix Claim
  tied = rq0

  Kn : Proj
  Kn = qe val Know

  N1 N2 N3 : Proj
  N1 = lmeet ltp A0
  N2 = lmeet N1 A1
  N3 = lmeet N2 A2

  hs0 : Has A0 (str k1)
  hs0 = has-mem false k1 (hl k1 refl)
  hs1 : Has A1 (str k2)
  hs1 = has-mem false k2 (hl k2 refl)
  hs2 : Has A2 (str k3)
  hs2 = has-mem false k3 (hl k3 refl)
  hs3 : Has A3 (str k4)
  hs3 = has-mem false k4 (hl k4 refl)

  -- the knowledge is fixed by the matrix of each settled string
  fk0 : Fix (fst Kn) (str k1)
  fk0 = fix-of-le {Kn} {A0} {str k1} hs0
    (lle-trans {Kn} {N3} {A0} (meet-le-l N3 A3) (lle-trans {N3} {N2} {A0} (meet-le-l N2 A2)
      (lle-trans {N2} {N1} {A0} (meet-le-l N1 A1) (meet-le-r ltp A0))))
  fk1 : Fix (fst Kn) (str k2)
  fk1 = fix-of-le {Kn} {A1} {str k2} hs1
    (lle-trans {Kn} {N3} {A1} (meet-le-l N3 A3) (lle-trans {N3} {N2} {A1} (meet-le-l N2 A2) (meet-le-r N1 A1)))
  fk2 : Fix (fst Kn) (str k3)
  fk2 = fix-of-le {Kn} {A2} {str k3} hs2 (lle-trans {Kn} {N3} {A2} (meet-le-l N3 A3) (meet-le-r N2 A2))
  fk3 : Fix (fst Kn) (str k4)
  fk3 = fix-of-le {Kn} {A3} {str k4} hs3 (meet-le-r N3 A3)

  -- the products of the settled strings, as the writer multiplies them
  P1 P2 : Mat F
  P1 = Rf F I true false (mulS Z01)
  P2 = Rf F I true false (mulS Z012)

  f1 : Fix (fst Kn) P1
  f1 = fix-congr {fst Kn} {matMul F l (str k1) (str k2)} {P1} (fix-mul' {fst Kn} {str k1} {str k2} fk0 fk1)
    (mul-str false false false false Z01 (hl (fstS Z01) refl))
  f2 : Fix (fst Kn) P2
  f2 = fix-congr {fst Kn} {matMul F l P1 (str k3)} {P2} (fix-mul' {fst Kn} {P1} {str k3} f1 fk2)
    (mul-str true false false false Z012 (hl (fstS Z012) refl))
  f3 : Fix (fst Kn) (str m)
  f3 = fix-congr {fst Kn} {matMul F l P2 (str k4)} {str m} (fix-mul' {fst Kn} {P2} {str k4} f2 fk3)
    (mul-str true false false false Z0123 (hl (fstS Z0123) refl))

  -- a common element: the claim's question is the product of the settled strings
  below : Kn ≤L Q0
  below = le-of-has {Kn} {Q0} {str m} (has-mem false m (hl m refl)) f3

  -- THE VERDICT true: in the kernel's lattice of projections, what is known is below it
  verdict : qe val Know ≤L qe val Claim
  verdict = verdict-true val ix Claim tied Kn Q0 (λ bs → nth R bs 0) below rq0 refl

  -- ═══ the knowledge is NOT the zero subspace: one settled string after another halves the trace ═══

  t0 : ¬ (Q.QZ29.trc F l (fst ltp) ≡ OF.zer F)
  t0 = top-ne k1 (hl k1 refl)

  kz1 : Cm (fst ltp) (fst A0)
  kz1 = cm-symm (comm-one R (fst A0))
  K1 : Proj
  K1 = pm ltp A0 kz1

  t1 : ¬ (Q.QZ29.trc F l (fst K1) ≡ OF.zer F)
  t1 = step-ne {fst ltp} {str k1} {str d1} {A0} hs0 (sq-str false d1 (hl d1 refl)) (comm-one R (str d1))
    (as d1 k1 refl refl) t0
  b1 : K1 ≤L N1
  b1 = le-meet {K1} {ltp} {A0} (lle-trans {K1} {ltp} {ltp} (pm-le-l ltp A0 kz1) (le-top ltp)) (pm-le-r ltp A0 kz1)

  kz2 : Cm (fst K1) (fst A1)
  kz2 = cm-mul hA {fst ltp} {fst A0} {fst A1} (cm-symm (comm-one R (fst A1)))
    (comm-mem {A0} {A1} {str k1} {str k2} hs0 hs1 (cs k1 k2 refl refl))
  K2 : Proj
  K2 = pm K1 A1 kz2

  dk2 : Cm (str d2) (fst K1)
  dk2 = comm-mul-r R hA {str d2} {fst ltp} {fst A0} (comm-one R (str d2)) (comm-has {str d2} {str k1} {A0} hs0 (cs d2 k1 refl refl))
  t2 : ¬ (Q.QZ29.trc F l (fst K2) ≡ OF.zer F)
  t2 = step-ne {fst K1} {str k2} {str d2} {A1} hs1 (sq-str false d2 (hl d2 refl)) dk2 (as d2 k2 refl refl) t1
  b2 : K2 ≤L N2
  b2 = le-meet {K2} {N1} {A1} (lle-trans {K2} {K1} {N1} (pm-le-l K1 A1 kz2) b1) (pm-le-r K1 A1 kz2)

  kz3 : Cm (fst K2) (fst A2)
  kz3 = cm-mul hA {fst K1} {fst A1} {fst A2}
    (cm-mul hA {fst ltp} {fst A0} {fst A2} (cm-symm (comm-one R (fst A2))) (comm-mem {A0} {A2} {str k1} {str k3} hs0 hs2 (cs k1 k3 refl refl)))
    (comm-mem {A1} {A2} {str k2} {str k3} hs1 hs2 (cs k2 k3 refl refl))
  K3 : Proj
  K3 = pm K2 A2 kz3

  dk3 : Cm (str d3) (fst K2)
  dk3 = comm-mul-r R hA {str d3} {fst K1} {fst A1}
    (comm-mul-r R hA {str d3} {fst ltp} {fst A0} (comm-one R (str d3)) (comm-has {str d3} {str k1} {A0} hs0 (cs d3 k1 refl refl)))
    (comm-has {str d3} {str k2} {A1} hs1 (cs d3 k2 refl refl))
  t3 : ¬ (Q.QZ29.trc F l (fst K3) ≡ OF.zer F)
  t3 = step-ne {fst K2} {str k3} {str d3} {A2} hs2 (sq-str false d3 (hl d3 refl)) dk3 (as d3 k3 refl refl) t2
  b3 : K3 ≤L N3
  b3 = le-meet {K3} {N2} {A2} (lle-trans {K3} {K2} {N2} (pm-le-l K2 A2 kz3) b2) (pm-le-r K2 A2 kz3)

  kz4 : Cm (fst K3) (fst A3)
  kz4 = cm-mul hA {fst K2} {fst A2} {fst A3}
    (cm-mul hA {fst K1} {fst A1} {fst A3}
      (cm-mul hA {fst ltp} {fst A0} {fst A3} (cm-symm (comm-one R (fst A3))) (comm-mem {A0} {A3} {str k1} {str k4} hs0 hs3 (cs k1 k4 refl refl)))
      (comm-mem {A1} {A3} {str k2} {str k4} hs1 hs3 (cs k2 k4 refl refl)))
    (comm-mem {A2} {A3} {str k3} {str k4} hs2 hs3 (cs k3 k4 refl refl))
  K4 : Proj
  K4 = pm K3 A3 kz4

  dk4 : Cm (str d4) (fst K3)
  dk4 = comm-mul-r R hA {str d4} {fst K2} {fst A2}
    (comm-mul-r R hA {str d4} {fst K1} {fst A1}
      (comm-mul-r R hA {str d4} {fst ltp} {fst A0} (comm-one R (str d4)) (comm-has {str d4} {str k1} {A0} hs0 (cs d4 k1 refl refl)))
      (comm-has {str d4} {str k2} {A1} hs1 (cs d4 k2 refl refl)))
    (comm-has {str d4} {str k3} {A2} hs2 (cs d4 k3 refl refl))
  t4 : ¬ (Q.QZ29.trc F l (fst K4) ≡ OF.zer F)
  t4 = step-ne {fst K3} {str k4} {str d4} {A3} hs3 (sq-str false d4 (hl d4 refl)) dk4 (as d4 k4 refl refl) t3
  b4 : K4 ≤L Kn
  b4 = le-meet {K4} {N3} {A3} (lle-trans {K4} {K3} {N3} (pm-le-l K3 A3 kz4) b3) (pm-le-r K3 A3 kz4)

  -- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE: a member with a trace that is not zero lies below it
  consistent : ¬ (qe val Know ≤L lbt)
  consistent = q-consistent {K4} {Kn} t4 b4

  -- … so the verdict true is not vacuous: what is known does NOT lie below the claim's negation
  not-opposite : ¬ (qe val Know ≤L lng (qe val Claim))
  not-opposite = q-not-opposite {Kn} {qe val Claim} consistent verdict

-- ═══ SECOND CONTROL: one qubit, Z settled "+1", the claim X - UNDETERMINED ═══
opaque
  lu : List ℕ
  lu = idx (cZ ∷ [])

  hlu : (Ls : List Ltr) → idx Ls ≡ idx (cZ ∷ []) → idx Ls ≡ lu
  hlu Ls p = p

module U {α : Set} (F : OF α) (I : Inv F) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  zl xl : List Ltr
  zl = cZ ∷ []
  xl = cX ∷ []
  nd : NoDup F lu
  nd = subst (NoDup F) (hlu zl refl) (idx-nodup F zl)
  open Steps F I lu nd using (Proj; projLat)
  open St F I lu nd h1 using (R; hA; qe; _≤L_; lmeet; lng; lle-trans; Has; mem; has-mem; has-neg; has-congr; neg-str; negM;
    comm-str; module Cells)
  open Q28 F I lu nd h1 using (anti-str)
  open Q29 F I lu nd h1 using (pm; pm-le-l; pm-le-r; step-ne; step-w; start-w; comm-has; top-ne; sq-str; witness-not-le; witness-not-le-neg)
  open Wr F I lu nd h1 using (rq) renaming (module Cells to WCells)
  open Algebra R using (Cm; cm-symm)
  open NLat projLat using (le-meet; le-top) renaming (tp to ltp; bt to lbt)

  str : Bool → List Ltr → Mat F
  str s Ls = Rf F I s false Ls

  A0 A1 Q0 : Proj
  A0 = mem false zl (hlu zl refl)
  A1 = mem false xl (hlu xl refl)
  Q0 = mem false xl (hlu xl refl)

  val : ℕ → Proj
  val zero = A0
  val (suc zero) = A1
  val (suc (suc _)) = A0

  ps : List (Mat F)
  ps = fst Q0 ∷ []

  qs : Qs R ps
  qs = Good.pr (snd Q0) , (tt , tt)

  open Cells ps qs using (Reads; Tied; verdict-true; verdict-false)

  rq0 : Reads Q0 (λ bs → nth R bs 0)
  rq0 = rq ps 0 Q0 refl

  Claim Know : Fm
  Claim = atom 1
  Know = conj top (atom 0)

  ix : ℕ → ℕ × Bool
  ix _ = 0 , false

  tied : Tied val ix Claim
  tied = rq0

  hs0 : Has A0 (str false zl)
  hs0 = has-mem false zl (hlu zl refl)

  t0 : ¬ (Q.QZ29.trc F lu (fst ltp) ≡ OF.zer F)
  t0 = top-ne zl (hlu zl refl)

  kz1 : Cm (fst ltp) (fst A0)
  kz1 = cm-symm (comm-one R (fst A0))
  K1 : Proj
  K1 = pm ltp A0 kz1

  t1 : ¬ (Q.QZ29.trc F lu (fst K1) ≡ OF.zer F)
  t1 = step-ne {fst ltp} {str false zl} {str false xl} {A0} hs0 (sq-str false xl (hlu xl refl)) (comm-one R (str false xl))
    (anti-str false false false false (zipS xl zl) (hlu xl refl) refl) t0
  b1 : K1 ≤L qe val Know
  b1 = le-meet {K1} {ltp} {A0} (lle-trans {K1} {ltp} {ltp} (pm-le-l ltp A0 kz1) (le-top ltp)) (pm-le-r ltp A0 kz1)

  -- the matrix of Z commutes with what is known (the product ⊤·k1)
  dk : Cm (str false zl) (fst K1)
  dk = comm-mul-r R hA {str false zl} {fst ltp} {fst A0} (comm-one R (str false zl))
    (comm-has {str false zl} {str false zl} {A0} hs0 (comm-str false false false false (zipS zl zl) (hlu zl refl) refl))

  -- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE
  consistent : ¬ (qe val Know ≤L lbt)
  consistent = Q29.consistent F I lu nd h1 {K1} {qe val Know} t1 b1

  -- the row of signs +X: the claim is true on it
  module Wt where
    hq0 : Has Q0 (str false xl)
    hq0 = has-mem false xl (hlu xl refl)
    u0 : ¬ (Q.QZ29.trc F lu (matMul F lu (fst K1) (fst ltp)) ≡ OF.zer F)
    u0 = start-w {K1} t1
    cz1 : Cm (fst ltp) (fst Q0)
    cz1 = cm-symm (comm-one R (fst Q0))
    E1 : Proj
    E1 = pm ltp Q0 cz1
    -- question 0 does not follow from what is settled: Z anticommutes with it and commutes with what is known
    u1 : ¬ (Q.QZ29.trc F lu (matMul F lu (fst K1) (fst E1)) ≡ OF.zer F)
    u1 = step-w {K1} {ltp} {Q0} {str false xl} {str false zl} cz1 hq0 (sq-str false zl (hlu zl refl)) dk (comm-one R (str false zl))
      (anti-str false false false false (zipS zl xl) (hlu zl refl) refl) u0
    ev : E1 ≤L qe val Claim
    ev = verdict-true val ix Claim tied E1 Q0 (λ bs → nth R bs 0) (pm-le-r ltp Q0 cz1) rq0 refl

  -- the row of signs −X: the claim is false on it
  module Wf where
    hq0 : Has (lng Q0) (str true xl)
    hq0 = has-congr {lng Q0} {negM (str false xl)} {str true xl} (has-neg {Q0} {str false xl} (has-mem false xl (hlu xl refl)))
      (neg-str false false xl (hlu xl refl))
    u0 : ¬ (Q.QZ29.trc F lu (matMul F lu (fst K1) (fst ltp)) ≡ OF.zer F)
    u0 = start-w {K1} t1
    cz1 : Cm (fst ltp) (fst (lng Q0))
    cz1 = cm-symm (comm-one R (fst (lng Q0)))
    E1 : Proj
    E1 = pm ltp (lng Q0) cz1
    u1 : ¬ (Q.QZ29.trc F lu (matMul F lu (fst K1) (fst E1)) ≡ OF.zer F)
    u1 = step-w {K1} {ltp} {lng Q0} {str true xl} {str false zl} cz1 hq0 (sq-str false zl (hlu zl refl)) dk (comm-one R (str false zl))
      (anti-str false false true false (zipS zl xl) (hlu zl refl) refl) u0
    ev : E1 ≤L lng (qe val Claim)
    ev = verdict-false val ix Claim tied E1 (lng Q0) (λ bs → not (nth R bs 0)) (pm-le-r ltp (lng Q0) cz1)
      (WCells.rneg ps qs Q0 (λ bs → nth R bs 0) rq0) refl

  -- THE VERDICT undetermined: what is known lies below neither the claim nor its negation
  undetermined : ¬ (qe val Know ≤L qe val Claim) × ¬ (qe val Know ≤L lng (qe val Claim))
  undetermined = witness-not-le {K1} {Wf.E1} {qe val Know} {qe val Claim} Wf.u1 b1 Wf.ev ,
    witness-not-le-neg {K1} {Wt.E1} {qe val Know} {qe val Claim} Wt.u1 b1 Wt.ev
