-- Q.CtxSplit — the last link of T2: a splitting state COMMUTES with every question it splits along; so where the
-- first dirty ray fails to commute with a later one, Q.Stable's Splits fails and the QZ judge must withdraw the
-- stable verdict. Logik2, 2026-11-28 (word-first T2(d), QZ/THEOREMS-WORDFIRST.md). In any algebra of Q.Proj with a
-- lattice represented in it (OnLat.Rep): no associativity needed, only split-comm (Q.Comm, splitting ⇒ commuting) and
-- split-sum (Q.Proj, a split state is the sum of its two cells).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.CtxSplit where

open import Prelude.Base
open import Prelude.List
open import Q.Bridge using (NLat)
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.Stable using (module Stable)

module _ {A : Set} (R : Alg A) {B : Set} (L : NLat B) where
  open Alg R
  open Theory R
  open Algebra R using (Cm; cm-congr; module InLat)
  open OnLat L
  open Rep
  open InLat L using (split-comm)
  open NLat L renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng)
  open Stable L using (Splits)

  AllL : {X : Set} → (X → Set) → List X → Set
  AllL P [] = ⊤
  AllL P (x ∷ xs) = P x × AllL P xs

  -- a sum of two that commute with z commutes with z
  cm-add : {a b z : A} → Cm a z → Cm b z → Cm (add a b) z
  cm-add {a} {b} {z} ha hb = ≈-trans (add-mul a b z) (≈-trans (add-congr ha hb) (≈-sym (mul-add z a b)))

  -- A SPLITTING STATE COMMUTES WITH EVERY QUESTION IT SPLITS ALONG (at every depth of the list)
  splits-comm-all : (E : Rep) (s : B) (xs : List B) → Splits s xs → AllL (λ z → Cm (e E s) (e E z)) xs
  splits-comm-all E s [] _ = tt
  splits-comm-all E s (x ∷ rest) (h0 , h1 , h2) =
    split-comm E s x h0 , go rest (splits-comm-all E (lmeet s x) rest h1) (splits-comm-all E (lmeet s (lng x)) rest h2)
    where
    go : (zs : List B) → AllL (λ z → Cm (e E (lmeet s x)) (e E z)) zs → AllL (λ z → Cm (e E (lmeet s (lng x))) (e E z)) zs →
      AllL (λ z → Cm (e E s) (e E z)) zs
    go [] _ _ = tt
    go (z ∷ zs) (c1 , cs1) (c2 , cs2) =
      cm-congr (≈-sym (split-sum E s x h0)) (≈-refl (e E z)) (cm-add c1 c2) , go zs cs1 cs2

  -- x ≤ x, through the representation (NLat itself does not list reflexivity)
  le-refl-rep : (E : Rep) (x : B) → x ≤L x
  le-refl-rep E x = le-of E (isP E x , isP E x)

  -- ⊤ ∧ x is x, as projections
  top-meet : (E : Rep) (x : B) → e E (lmeet tp x) ≈ e E x
  top-meet E x = le-antisym (le-to E (meet-le-r tp x)) (le-to E (le-meet (le-top x) (le-refl-rep E x)))

  -- THE JUDGE'S CHECK: if the full space splits along x then along the rest, x commutes with every later question.
  -- So one later ray that does not commute with x makes Splits fail - the stable verdict is withdrawn.
  first-commutes : (E : Rep) (x : B) (rest : List B) → Splits tp (x ∷ rest) → AllL (λ z → Cm (e E x) (e E z)) rest
  first-commutes E x rest (_ , h1 , _) = conv rest (splits-comm-all E (lmeet tp x) rest h1)
    where
    conv : (zs : List B) → AllL (λ z → Cm (e E (lmeet tp x)) (e E z)) zs → AllL (λ z → Cm (e E x) (e E z)) zs
    conv [] _ = tt
    conv (z ∷ zs) (c , cs) = cm-congr (top-meet E x) (≈-refl (e E z)) c , conv zs cs

  -- the contrapositive the judge uses: two questions that do not commute — the full space does not split along them
  no-split-of : (E : Rep) (x y : B) → ¬ Cm (e E x) (e E y) → ¬ Splits tp (x ∷ y ∷ [])
  no-split-of E x y nc h = nc (fst (first-commutes E x (y ∷ []) h))

  -- the same, with the two projections named by matrices the caller writes: the equalities are closed by refl at the
  -- level of matrices (so no comparison happens inside the arithmetic of the entries — the Q.R2 trap)
  no-split-of' : (E : Rep) (x y : B) (X Y : A) → e E x ≡ X → e E y ≡ Y → ¬ Cm X Y → ¬ Splits tp (x ∷ y ∷ [])
  no-split-of' E x y X Y ex ey nc h = nc (subst2' ex ey (fst (first-commutes E x (y ∷ []) h)))
    where
    subst2' : {p p' q q' : A} → p ≡ p' → q ≡ q' → Cm p q → Cm p' q'
    subst2' refl refl c = c

