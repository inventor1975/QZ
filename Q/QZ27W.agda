-- Q.QZ27W — the certificate writer's small steps over Q.QZ27S. Twin of ../ZTL/lean/QZ27W.lean (Logic1's Lean,
-- 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
--   ms, mt, mm, negM-congr   meq is symmetric, transitive, a congruence of the product and of minus
--   le-self                  a member is below itself
--   rq, rtop                 question k reads as "sign k is yes"; the top reads as "true"
--   Cells.rneg, Cells.rmeet  the lattice's ¬ and ∧ read as not and and
--   fixI                     everything is fixed by the identity string
-- Differences from Lean, said: rq and rtop state Q.QZ27A's `Reads` written out (fst z ≈ W ps f), so they need no
-- questions-of-a-context proof; rneg and rmeet are in the module Cells (ps, hq), as Q.QZ27A's readings are.
-- Written with AI (Logik2).
module Q.QZ27W where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra; mat-assoc)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27A using (Qs; W; W-at; W-true; nth; qat; module Lat)
open import Q.QZ27P using (Ltr; idx; IsI; Rf; R-one)
open import Q.QZ27S using (module St)

module Wr {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  open OF F renaming (neg to fneg)
  open Steps F I l hn using (Proj; projLat; projRep; proj-closed)
  open St F I l hn h1 using (R; hA; Fix; fix-congr; negM; _≤L_; lmeet; lng)
  open NLat projLat using () renaming (tp to ltp)

  ms : {A B : Mat F} → meq F l A B → meq F l B A
  ms e i j hi hj = sym (e i j hi hj)

  mt : {A B C : Mat F} → meq F l A B → meq F l B C → meq F l A C
  mt e e' i j hi hj = trans (e i j hi hj) (e' i j hi hj)

  mm : {A A' B B' : Mat F} → meq F l A A' → meq F l B B' → meq F l (matMul F l A B) (matMul F l A' B')
  mm e e' = Alg.mul-congr R e e'

  negM-congr : {G G' : Mat F} → meq F l G G' → meq F l (negM G) (negM G')
  negM-congr e i j hi hj = cong fneg (e i j hi hj)

  -- a member is below itself
  le-self : (z : Proj) → z ≤L z
  le-self z = Good.pr (snd z) , Good.pr (snd z)

  -- question k of the list reads as "sign k is yes"
  rq : (ps : List (Mat F)) (k : ℕ) (z : Proj) → fst z ≡ qat R ps k → Alg._≈_ R (fst z) (W R ps (λ bs → nth R bs k))
  rq ps k z e = subst (λ t → Alg._≈_ R t (W R ps (λ bs → nth R bs k))) (sym e) (Alg.≈-sym R (W-at R ps k))

  rtop : (ps : List (Mat F)) → Alg._≈_ R (fst ltp) (W R ps (λ _ → true))
  rtop ps = Alg.≈-sym R (W-true R ps)

  module Cells (ps : List (Mat F)) (hq : Qs R ps) where
    open Lat.Cells R projLat hA projRep proj-closed ps hq

    rneg : (x : Proj) (f : List Bool → Bool) → Reads x f → Reads (lng x) (λ bs → not (f bs))
    rneg x f rx = reads-neg x f rx

    rmeet : (x y : Proj) (f g : List Bool → Bool) → Reads x f → Reads y g → Reads (lmeet x y) (λ bs → f bs && g bs)
    rmeet x y f g rx ry = reads-meet x y f g rx ry

  -- everything is fixed by the identity string
  fixI : (v : Mat F) (Ls : List Ltr) → idx Ls ≡ l → IsI Ls → Fix v (Rf F I false false Ls)
  fixI v Ls hl hI = fix-congr {v} {matOne F} {Rf F I false false Ls} (Alg.one-mul R v , Alg.mul-one R v)
    (λ i j hi hj → sym (R-one F I Ls i j hI (subst (λ L → i ∈ L) (sym hl) hi) (subst (λ L → j ∈ L) (sym hl) hj)))
