-- Q.QZ28 — the meet of members whose matrices anticommute is below ⊥: certificates of INCONSISTENT and of E4
-- detectability. Twin of ../ZTL/lean/QZ28.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30).
-- --safe --without-K, no postulates.
--   anti-pt, anti-str       two strings anticommute when the Z-against-X parity differs the two ways
--   minus-one-str           the string of identities with two units of phase is −1
--   Q28.meet-bot            members with matrices G, H, G·H = −(H·G) → x ∧ y ≤ ⊥        (Q.QZ27A.anti-zero)
--   Q28.below-bot-of-minus  a member fixed by a matrix that is −1 → below ⊥            (Q.QZ27A.sign-zero)
--   Q28.nn-le, neg-top-le-bot, up-neg, down-neg, up-join-excl   the steps of the order
-- Differences from Lean, said: the lattice part is the module Q28 (F, I, l, hn, h1) - Q.QZ27S.St takes h1;
-- anti-pt and minus-one-str take Q.GS.Inv (Q.QZ27P does). Written with AI (Logik2).
module Q.QZ28 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra; mat-assoc)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27A using (bx; mn; anti-zero; sign-zero; mat-noTwo)
import Q.QZ27A
open import Q.QZ27P using (Ltr; idx; IsI; fstS; sndS; mulS; sgnS; swapS; fst-swap; snd-swap; mul-swap; idx-snd; idx-fst; xc; ac;
  Rf; R-neg; R-mul; R-one)
open import Q.QZ27S using (module St)
open import Q.QZ27W using (module Wr)

xn : (X t : Bool) → bx X (not t) ≡ not (bx X t)
xn true true = refl
xn true false = refl
xn false true = refl
xn false false = refl

module _ {α : Set} (F : OF α) (I : Inv F) where
  open OF F renaming (neg to fneg)
  open OFL F using (zero-add)

  -- at one index: the two products of two strings whose Z-against-X parities differ are opposite
  anti-pt : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) → sgnS Zs ≡ not (sgnS (swapS Zs)) → (i j : ℕ) →
    i ∈ idx (fstS Zs) → j ∈ idx (fstS Zs) →
    matMul F (idx (fstS Zs)) (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs)) i j ≡
      fneg (matMul F (idx (fstS Zs)) (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs)) i j)
  anti-pt a b a' b' Zs hc i j hi hj =
    trans (R-mul F I a b a' b' Zs i j hi hj)
      (trans (cong (λ t → Rf F I t (bx b b') (mulS Zs) i j) (trans (cong (bx P) hc) (xn P ssw)))
        (trans (sym (R-neg F I (bx P ssw) (bx b b') (mulS Zs) i j mi mj)) (cong fneg (sym h'))))
    where
    P = bx (bx a a') (b && b')
    sw = swapS Zs
    ssw = sgnS sw
    mi : i ∈ idx (mulS Zs)
    mi = subst (λ L → i ∈ L) (idx-fst Zs) hi
    mj : j ∈ idx (mulS Zs)
    mj = subst (λ L → j ∈ L) (idx-fst Zs) hj
    es : idx (fstS Zs) ≡ idx (fstS sw)
    es = sym (trans (cong idx (fst-swap Zs)) (idx-snd Zs))
    h = R-mul F I a' b' a b sw i j (subst (λ L → i ∈ L) es hi) (subst (λ L → j ∈ L) es hj)
    lhsEq : matMul F (idx (fstS Zs)) (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs)) i j ≡
      matMul F (idx (fstS sw)) (Rf F I a' b' (fstS sw)) (Rf F I a b (sndS sw)) i j
    lhsEq = trans (cong (λ L → matMul F L (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs)) i j) (sym (idx-snd Zs)))
      (cong₂ (λ L1 L2 → matMul F (idx L1) (Rf F I a' b' L1) (Rf F I a b L2) i j) (sym (fst-swap Zs)) (sym (snd-swap Zs)))
    rhsEq : Rf F I (bx (bx (bx a' a) (b' && b)) ssw) (bx b' b) (mulS sw) i j ≡ Rf F I (bx P ssw) (bx b b') (mulS Zs) i j
    rhsEq = trans (cong (λ L → Rf F I (bx (bx (bx a' a) (b' && b)) ssw) (bx b' b) L i j) (mul-swap Zs))
      (cong₂ (λ u v → Rf F I u v (mulS Zs) i j) (cong (λ u → bx u ssw) (cong₂ bx (xc a' a) (ac b' b))) (xc b' b))
    h' = trans lhsEq (trans h rhsEq)

module Q28 {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  open OF F renaming (neg to fneg)
  open OFL F using (zero-add)
  open Steps F I l hn using (Proj; projLat; mat-ng-ng)
  open St F I l hn h1 using (R; hA; Has; Fix; negM; fix-of-le; _≤L_; lmeet; ljoin; lng; lle-trans)
  open Wr F I l hn h1 using (le-self)
  open Theory R using (le-congr)
  open NLat projLat using (meet-le-l; meet-le-r; le-meet; le-join-l; le-join-r; anti; le-neg-bot) renaming (tp to ltp; bt to lbt)

  -- G·H = −(H·G) on the index list
  Anti : Mat F → Mat F → Set
  Anti G H = meq F l (matMul F l G H) (negM (matMul F l H G))

  -- TWO STRINGS ANTICOMMUTE when the parity of "the first has Z where the second has X" differs the two ways
  anti-str : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) → idx (fstS Zs) ≡ l → sgnS Zs ≡ not (sgnS (swapS Zs)) →
    Anti (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs))
  anti-str a b a' b' Zs hl hc = subst (λ L → meq F L (matMul F L (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs)))
      (negM (matMul F L (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs))))) hl
    (λ i j hi hj → anti-pt F I a b a' b' Zs hc i j hi hj)

  -- THE STRING OF IDENTITIES WITH TWO UNITS OF PHASE IS −1
  minus-one-str : (Ls : List Ltr) → idx Ls ≡ l → IsI Ls → meq F l (Rf F I true false Ls) (negM (matOne F))
  minus-one-str Ls hl hI = subst (λ L → meq F L (Rf F I true false Ls) (negM (matOne F))) hl
    (λ i j hi hj → trans (sym (R-neg F I false false Ls i j hi hj)) (cong fneg (R-one F I Ls i j hI hi hj)))

  negM-neg : (X : Mat F) → meq F l (negM X) (mn R X)
  negM-neg X i j _ _ = sym (zero-add (fneg (X i j)))

  -- a member that is the zero matrix is below ⊥
  le-bot-of-zero : {s : Proj} → meq F l (fst s) (matZero F) → s ≤L lbt
  le-bot-of-zero {s} z = Alg.≈-trans R (Q.QZ27A.mul-zero R (fst s)) (Alg.≈-sym R z) , Alg.≈-trans R (Q.QZ27A.zero-mul R (fst s)) (Alg.≈-sym R z)

  -- THE MEET OF TWO MEMBERS WHOSE MATRICES ANTICOMMUTE IS BELOW ⊥
  meet-bot : {x y : Proj} {G H : Mat F} → Has x G → Has y H → Anti G H → lmeet x y ≤L lbt
  meet-bot {x} {y} {G} {H} hx hy ha = le-bot-of-zero {lmeet x y}
      (anti-zero R hA (mat-noTwo F l hn) {G} {H} {fst (lmeet x y)} (fst fx) (fst fy) (Alg.≈-trans R ha (negM-neg (matMul F l H G))))
    where
    fx : Fix (fst (lmeet x y)) G
    fx = fix-of-le {lmeet x y} {x} {G} hx (meet-le-l x y)
    fy : Fix (fst (lmeet x y)) H
    fy = fix-of-le {lmeet x y} {y} {H} hy (meet-le-r x y)

  -- A MEMBER FIXED BY −1 IS BELOW ⊥
  below-bot-of-minus : {s : Proj} {G : Mat F} → Fix (fst s) G → meq F l G (negM (matOne F)) → s ≤L lbt
  below-bot-of-minus {s} {G} f hg = le-bot-of-zero {s}
    (sign-zero R (mat-noTwo F l hn) {matOne F} {fst s} (Alg.one-mul R (fst s))
      (Alg.≈-trans R (Alg.mul-congr R (Alg.≈-sym R (Alg.≈-trans R hg (negM-neg (matOne F)))) (Alg.≈-refl R (fst s))) (fst f)))

  -- ═══ the steps of the order ═══

  -- ¬¬z ≤ z
  nn-le : (z : Proj) → lng (lng z) ≤L z
  nn-le z = le-congr (λ i j hi hj → sym (mat-ng-ng (fst z) i j hi hj)) (Alg.≈-refl R (fst z)) (le-self z)

  -- ¬⊤ ≤ ⊥
  neg-top-le-bot : lng ltp ≤L lbt
  neg-top-le-bot = le-bot-of-zero {lng ltp} (Alg.sub-self R (matOne F))

  -- x ≤ ⊥ → everything is below ¬x
  up-neg : {x : Proj} → x ≤L lbt → (s : Proj) → s ≤L lng x
  up-neg {x} d s = lle-trans {s} {lng lbt} {lng x} (le-neg-bot s) (anti {x} {lbt} d)

  -- everything is below x → ¬x ≤ ⊥
  down-neg : {x : Proj} → ((s : Proj) → s ≤L x) → lng x ≤L lbt
  down-neg {x} u = lle-trans {lng x} {lng ltp} {lbt} (anti {ltp} {x} (u ltp)) neg-top-le-bot

  -- ¬x ∧ ¬y ≤ ⊥ → everything is below x ∨ y
  up-join-excl : {x y : Proj} → lmeet (lng x) (lng y) ≤L lbt → (s : Proj) → s ≤L ljoin x y
  up-join-excl {x} {y} d s =
    lle-trans {s} {lng (lng (ljoin x y))} {ljoin x y}
      (lle-trans {s} {lng (lmeet (lng x) (lng y))} {lng (lng (ljoin x y))} (up-neg {lmeet (lng x) (lng y)} d s) (anti {lng (ljoin x y)} {lmeet (lng x) (lng y)} a))
      (nn-le (ljoin x y))
    where
    a : lng (ljoin x y) ≤L lmeet (lng x) (lng y)
    a = le-meet {lng (ljoin x y)} {lng x} {lng y} (anti {x} {ljoin x y} (le-join-l x y)) (anti {y} {ljoin x y} (le-join-r x y))
