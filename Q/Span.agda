-- Q.Span — a subspace given by a SPANNING LIST (as the program holds it) has its projection. Twin of
-- research/qz/QZ14.lean (Logik1, 2026-11-28). projOf A = gs from zero over the list: projOf-fixes, projOf-least (the
-- least symmetric projection holding every vector of A); le-iff-fixed (ORDER = span inclusion); projOf-append (UNION =
-- join); projOf-cols; projOf-compl (the columns of 1 − projOf A span the complement); kills-iff-orth (and it is the
-- ORTHOGONAL one). Not proved (as in Lean): that subspace.py computes these operations — the rep_probe measurement.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Span where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Born
open import Q.Ray using (ray; ip; ip-comm)
open import Q.GS
open import Prelude.Nat using (subst)

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)
  open Theory (matAlg F l hn)
  open Steps F I l hn
  open Good

  -- the projection of a spanning list
  projOf : List (Vec F) → Mat F
  projOf A = gs (matZero F) A

  projOf-good : (A : List (Vec F)) → Good F l hn (projOf A)
  projOf-good A = gs-good A good-zero

  -- it holds every vector of the list
  projOf-fixes : (A : List (Vec F)) → AllFixed (projOf A) A
  projOf-fixes A = gs-fixes A good-zero

  -- 0 is a part of everything
  zero-le : (R : Mat F) → Le (matZero F) R
  zero-le R = (λ _ j _ _ → S-all-zero F _ l (λ k _ → zero-mul (R k j))) , (λ i _ _ _ → S-all-zero F _ l (λ k _ → mul-zero (R i k)))

  -- …and it is the least symmetric projection that does
  projOf-least : {R : Mat F} → Good F l hn R → (A : List (Vec F)) → AllFixed R A → Le (projOf A) R
  projOf-least {R} GR A h = gs-least GR A (zero-le R) h

  -- what a part holds, the whole holds
  fixed-of-le : {P R : Mat F} → Le P R → {u : Vec F} → veq F l (mv F l P u) u → veq F l (mv F l R u) u
  fixed-of-le {P} {R} h {u} hu i hi = trans e1 (trans e2 (hu i hi))
    where
    e1 : mv F l R u i ≡ mv F l R (mv F l P u) i
    e1 = mv-congr F l {R} {R} {u} {mv F l P u} (λ _ _ _ _ → refl) (λ k hk → sym (hu k hk)) i hi
    e2 : mv F l R (mv F l P u) i ≡ mv F l P u i
    e2 = trans (sym (mv-mul F l R P u i)) (mv-congr F l {matMul F l R P} {P} {u} {u} (snd h) (λ _ _ → refl) i hi)

  allFixed-of-le : {P R : Mat F} → Le P R → (A : List (Vec F)) → AllFixed P A → AllFixed R A
  allFixed-of-le h [] _ = tt
  allFixed-of-le h (_ ∷ A) hf = fixed-of-le h (fst hf) , allFixed-of-le h A (snd hf)

  -- ORDER: one projection is a part of another exactly when the other holds the first list
  le-iff-fixed : (A B : List (Vec F)) → Le (projOf A) (projOf B) ↔ AllFixed (projOf B) A
  le-iff-fixed A B = mk↔ (λ h → allFixed-of-le h A (projOf-fixes A)) (λ h → projOf-least (projOf-good B) A h)

  allFixed-append : {M : Mat F} (A B : List (Vec F)) → AllFixed M A → AllFixed M B → AllFixed M (A ++ B)
  allFixed-append [] B _ hB = hB
  allFixed-append (_ ∷ A) B hA hB = fst hA , allFixed-append A B (snd hA) hB

  allFixed-left : {M : Mat F} (A B : List (Vec F)) → AllFixed M (A ++ B) → AllFixed M A
  allFixed-left [] _ _ = tt
  allFixed-left (_ ∷ A) B h = fst h , allFixed-left A B (snd h)

  allFixed-right : {M : Mat F} (A B : List (Vec F)) → AllFixed M (A ++ B) → AllFixed M B
  allFixed-right [] _ h = h
  allFixed-right (_ ∷ A) B h = allFixed-right A B (snd h)

  -- JOIN: the projection of the two lists together is the join of the two projections
  projOf-append : (A B : List (Vec F)) → meq F l (projOf (A ++ B)) (join (projOf A) (projOf B))
  projOf-append A B = le-antisym h2 h1
    where
    GA = projOf-good A
    GB = projOf-good B
    GAB = projOf-good (A ++ B)
    GJ = join-good {projOf A} {projOf B} GA
    fAB = projOf-fixes (A ++ B)
    h1 : Le (join (projOf A) (projOf B)) (projOf (A ++ B))
    h1 = join-le {projOf A} {projOf B} GAB (projOf-least GAB A (allFixed-left A B fAB)) (projOf-least GAB B (allFixed-right A B fAB))
    h2 : Le (projOf (A ++ B)) (join (projOf A) (projOf B))
    h2 = projOf-least GJ (A ++ B) (allFixed-append A B
      (allFixed-of-le (le-join-l {projOf A} {projOf B} GA) A (projOf-fixes A))
      (allFixed-of-le (le-join-r {projOf A} {projOf B} GA GB) B (projOf-fixes B)))

  -- a symmetric projection holds its own columns
  own-cols : {R : Mat F} → Good F l hn R → (j : ℕ) → j ∈ l → veq F l (mv F l R (col F R j)) (col F R j)
  own-cols GR = cols-of-le (le-refl-good GR)

  -- a symmetric projection is the projection of its own columns
  projOf-cols : {R : Mat F} → Good F l hn R → meq F l (projOf (cols R l)) R
  projOf-cols {R} GR = le-antisym
    (projOf-least GR (cols R l) (cols-allFixed l (own-cols GR)))
    (le-of-cols (sy (projOf-good (cols R l))) (sy GR) (allFixed-cols l (projOf-fixes (cols R l))))

  -- COMPLEMENT: the columns of 1 − projOf A span the complement
  projOf-compl : (A : List (Vec F)) → meq F l (projOf (cols (matSub F (matOne F) (projOf A)) l)) (matSub F (matOne F) (projOf A))
  projOf-compl A = projOf-cols (good-ng (projOf-good A))

  -- ── the complement is the orthogonal one ──
  AllOrth : Vec F → List (Vec F) → Set
  AllOrth u [] = ⊤
  AllOrth u (a ∷ A) = (ip F l a u ≡ zer) × AllOrth u A

  ip-zero-r : {u : Vec F} → veq F l u (vzero F) → (v : Vec F) → ip F l v u ≡ zer
  ip-zero-r {u} h v = trans (ip-comm F l v u) (ip-zero-l F l h v)

  ip-vsub-l : (a b u : Vec F) → ip F l (vsub F a b) u ≡ add (ip F l a u) (neg (ip F l b u))
  ip-vsub-l a b u = trans (S-congr _ (λ i → add (mul (a i) (u i)) (neg (mul (b i) (u i)))) l
      (λ i _ → trans (add-mul (a i) (neg (b i)) (u i)) (cong (add (mul (a i) (u i))) (neg-mul (b i) (u i)))))
    (trans (S-add (λ i → mul (a i) (u i)) (λ i → neg (mul (b i) (u i))) l) (cong (add (ip F l a u)) (S-neg (λ i → mul (b i) (u i)) l)))

  -- one step keeps "sends u to 0" when the new vector is orthogonal to u
  step-kills : {J : Mat F} → Good F l hn J → (q u : Vec F) → veq F l (mv F l J u) (vzero F) → ip F l q u ≡ zer →
    veq F l (mv F l (step F I l J q) u) (vzero F)
  step-kills {J} G q u hu hq = go (Inv.dec I (rr J q))
    where
    go : Dec (rr J q ≡ zer) → veq F l (mv F l (step F I l J q) u) (vzero F)
    go (yes h) = subst (λ M → veq F l (mv F l M u) (vzero F)) (sym (step-zero F I l J q h)) hu
    go (no h) = subst (λ M → veq F l (mv F l M u) (vzero F)) (sym (step-pos F I l J q h)) kill
      where
      e0 : ip F l (resid F l J q) u ≡ zer
      e0 = trans (ip-vsub-l q (mv F l J q) u) (trans (cong₂ (λ a b → add a (neg b)) hq
        (trans (ip-mv-sym F l (sy G) q u) (ip-zero-r hu q))) (trans (cong (add zer) neg-zero) (add-zero zer)))
      kill : veq F l (mv F l (matAdd F J (ray F (cc J q) (resid F l J q))) u) (vzero F)
      kill i hi = trans (mv-add-mat F l J (ray F (cc J q) (resid F l J q)) u i)
        (trans (cong (add (mv F l J u i)) (trans (mv-ray F l (cc J q) (resid F l J q) u i)
          (trans (cong (λ t → mul (mul (cc J q) t) (resid F l J q i)) e0) (eq-of-normC (E ((cc J q) ∷ (resid F l J q i) ∷ [])) (pmul (pmul (atom 0) pzero) (atom 1)) pzero refl))))
          (trans (add-zero _) (hu i hi)))

  gs-kills : (u : Vec F) (qs : List (Vec F)) {J : Mat F} → Good F l hn J → veq F l (mv F l J u) (vzero F) →
    AllOrth u qs → veq F l (mv F l (gs J qs) u) (vzero F)
  gs-kills u [] _ hu _ = hu
  gs-kills u (q ∷ qs) G hu ho = gs-kills u qs (good-step G q) (step-kills G q u hu (fst ho)) (snd ho)

  orth-of-kills : {P : Mat F} → symM F l P → (u : Vec F) → veq F l (mv F l P u) (vzero F) → (A : List (Vec F)) → AllFixed P A → AllOrth u A
  orth-of-kills sP u hu [] _ = tt
  orth-of-kills {P} sP u hu (a ∷ A) hf =
    trans (ip-congr F l (λ k hk → sym (fst hf k hk)) (λ _ _ → refl)) (trans (ip-mv-sym F l sP a u) (ip-zero-r hu a)) ,
    orth-of-kills sP u hu A (snd hf)

  -- THE COMPLEMENT IS THE ORTHOGONAL ONE: projOf A sends u to 0 exactly when u is orthogonal to every vector of A
  kills-iff-orth : (A : List (Vec F)) (u : Vec F) → veq F l (mv F l (projOf A) u) (vzero F) ↔ AllOrth u A
  kills-iff-orth A u = mk↔ (λ h → orth-of-kills (sy (projOf-good A)) u h A (projOf-fixes A))
    (λ h → gs-kills u A good-zero (λ _ _ → S-all-zero F _ l (λ k _ → zero-mul (u k))) h)
