-- Q.CtxKS18Comm — the last tail of T2 for the 18-vector set: two of its rays, (0,0,0,1) and (1,1,1,1) (rays 0 and 17
-- of calib/ks18_set.py), have projections over the canonical rationals that do NOT commute (entry (3,0): 1/4 against
-- 0); so by Q.CtxSplit.first-commutes the full space cannot split along them: the QZ judge MUST withdraw the stable
-- verdict on the KS formula. Logik2, 2026-11-28. Values computed inside `opaque unfolding normI mk'` and read back.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.CtxKS18Comm where

open import Prelude.Base
open import Prelude.List
open import Prelude.Decide using (isYes)
open import Q.Canon using (QC; normI; mk')
open import Q.RatQ using (qOF; czero; cone; frac; decEqC)
open import Q.Born using (NoDup; matMul; Mat)
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
import Q.Bridge
open import Q.OF using (OF)
open import Q.Ray using (ray; ray-sym; ray-isP; ip)
open import Q.GS using (Good; module Steps)
open import Q.QLat using (qInv)
open import Q.Qubit using (eqQ; eqQ-sound)
open import Q.CtxSplit using (no-split-of')
open import Q.Cx using (module C2)
open C2 using (l4; nd4)

open Steps qOF qInv l4 nd4 using (Proj; projLat; projRep)

v0 v17 : ℕ → QC
v0 zero = czero
v0 (suc zero) = czero
v0 (suc (suc zero)) = czero
v0 (suc (suc (suc _))) = cone
v17 _ = cone

c17 : QC
c17 = frac 1 false 3      -- 1/4 = 1 / ⟨v17, v17⟩

-- (no aliases for the two projections: an alias in a type compared with the unfolded term unfolds VR's arithmetic —
-- the Q.R2 trap; MEASURED here too: > 300 s with aliases)

eqQ-complete : (a b : QC) → a ≡ b → eqQ a b ≡ true
eqQ-complete a b e = go (decEqC a b)
  where
  go : (d : Dec (a ≡ b)) → isYes d ≡ true
  go (yes _) = refl
  go (no n) = ⊥-elim (n e)

opaque
  unfolding normI mk'

  b-u0 : eqQ (OF.mul qOF cone (ip qOF l4 v0 v0)) (OF.one qOF) ≡ true
  b-u0 = refl

  b-u17 : eqQ (OF.mul qOF c17 (ip qOF l4 v17 v17)) (OF.one qOF) ≡ true
  b-u17 = refl


-- (each piece a top-level lemma with its type written: built inline inside the record, the same terms ran > 300 s —
-- MEASURED; separately: seconds)
un0 : OF.mul qOF cone (ip qOF l4 v0 v0) ≡ OF.one qOF
un0 = eqQ-sound (OF.mul qOF cone (ip qOF l4 v0 v0)) (OF.one qOF) b-u0

un17 : OF.mul qOF c17 (ip qOF l4 v17 v17) ≡ OF.one qOF
un17 = eqQ-sound (OF.mul qOF c17 (ip qOF l4 v17 v17)) (OF.one qOF) b-u17

pr0 : Theory.IsP (Q.Born.matAlg qOF l4 nd4) (ray qOF cone v0)
pr0 = ray-isP qOF l4 nd4 cone v0 un0

pr17 : Theory.IsP (Q.Born.matAlg qOF l4 nd4) (ray qOF c17 v17)
pr17 = ray-isP qOF l4 nd4 c17 v17 un17

g0 : Good qOF l4 nd4 (ray qOF cone v0)
g0 = record { sy = ray-sym qOF l4 cone v0 ; pr = pr0 }

g17 : Good qOF l4 nd4 (ray qOF c17 v17)
g17 = record { sy = ray-sym qOF l4 c17 v17 ; pr = pr17 }

r0 r17 : Proj
r0 = ray qOF cone v0 , g0
r17 = ray qOF c17 v17 , g17

opaque
  unfolding normI mk'

  b-30 : eqQ (matMul qOF l4 (ray qOF cone v0) (ray qOF c17 v17) 3 0) (matMul qOF l4 (ray qOF c17 v17) (ray qOF cone v0) 3 0) ≡ false
  b-30 = refl

  -- THE TWO PROJECTIONS DO NOT COMMUTE (entry (3,0): 1/4 against 0)
  no-comm : ¬ Algebra.Cm (Q.Born.matAlg qOF l4 nd4) (ray qOF cone v0) (ray qOF c17 v17)
  no-comm h = t≢f (trans (sym (eqQ-complete (matMul qOF l4 (ray qOF cone v0) (ray qOF c17 v17) 3 0)
    (matMul qOF l4 (ray qOF c17 v17) (ray qOF cone v0) 3 0) (h 3 0 (there (there (there here))) here))) b-30)
    where
    t≢f : true ≡ false → ⊥
    t≢f ()

-- THE FULL SPACE DOES NOT SPLIT ALONG THE TWO RAYS: the stable verdict must be withdrawn. (Type taken from
-- Q.CtxSplit.no-split-of', not restated; the rays reach the arithmetic only as the literal `ray …` terms: restating
-- Splits, or naming the projections through another copy of Rep.e, made Agda unfold the Gram–Schmidt join / VR's
-- rationals — MEASURED > 600 s each.)
ks18-no-split : _
ks18-no-split = no-split-of' (Q.Born.matAlg qOF l4 nd4) projLat projRep r0 r17 (ray qOF cone v0) (ray qOF c17 v17) refl refl no-comm
