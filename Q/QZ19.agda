-- Q.QZ19 — an ordered field of the kernel with a square root of d added is one again, for every d. Twin of
-- ../ZTL/lean/QZ19.lean (Logik1, 2026-11-28); built from Q.Ext2 (the twin of QZ15) with the number under the root a
-- PARAMETER dd and 0 ≤ dd a parameter dnn (Lean: the instance NonNeg). The numbers are pairs (a , b), read a + b·√d,
-- over any OF in which d has no square root (NoRoot: x·x = d·(y·y) → y = 0) and whose order is decidable; the order
-- goes through the norm N = a² − d·b²:  a + b√d ≥ 0  :⇔  (a ≥ 0 and N ≥ 0) or (b ≥ 0 and N ≤ 0). The one step of
-- Ext2 true of 2 only (halving, le-of-double, in posAB-mul) is replaced by cancelling d (le-of-d-mul: d·x ≤ d·y gives
-- x ≤ y, since d ≥ 0 and d = 0 would have a root); sq-zero-of-d goes through the root too. Where Ext2 wrote 2 for
-- "twice" (N(p + q) = N p + N q + 2(…)), it is still two = 1 + 1. extOF: F[√d] is an OF (every law, the absolute
-- value included); extInv, extMinMax. Ring identities through VR's normaliser (holes filled by tools/gen/agdagen.py
-- from tools/gen/QZ19.agda.in). Not here: that a given d has no root in a given field (d = 2: Q.Sqrt2.no-sqrt2,
-- d = 3: Q.Sqrt3.no-sqrt3). --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ19 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Born using (MinMax; neg-le-neg)
open import Q.GS using (Inv)

-- a + b·√2
Ed : Set → Set
Ed α = α × α

module _ {α : Set} (F : OF α) (dd : α) (dnn : OF.le F (OF.zer F) dd) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  ext2 : {p q : Ed α} → fst p ≡ fst q → snd p ≡ snd q → p ≡ q
  ext2 h1 h2 = cong₂ _,_ h1 h2

  -- ── the operations ──
  -- twice (the 2 of (p + q)², not the number under the root)
  two : α
  two = add one one

  eadd : Ed α → Ed α → Ed α
  eadd p q = add (fst p) (fst q) , add (snd p) (snd q)

  eneg : Ed α → Ed α
  eneg p = neg (fst p) , neg (snd p)

  emul : Ed α → Ed α → Ed α
  emul p q = add (mul (fst p) (fst q)) (mul dd (mul (snd p) (snd q))) , add (mul (fst p) (snd q)) (mul (snd p) (fst q))

  ezero eone : Ed α
  ezero = zer , zer
  eone = one , zer

  -- the norm: a² − 2b²
  nrm : Ed α → α
  nrm p = add (mul (fst p) (fst p)) (neg (mul dd (mul (snd p) (snd p))))

  -- ── the ring laws, and THE NORM IS MULTIPLICATIVE (nrm-mul) ──
  eadd-comm : (p q : Ed α) → eadd p q ≡ eadd q p
  eadd-comm p q = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 0) (atom 2)) (padd (atom 2) (atom 0)) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 1) (atom 3)) (padd (atom 3) (atom 1)) refl)
  eadd-assoc : (p q s : Ed α) → (eadd (eadd p q) s) ≡ (eadd p (eadd q s))
  eadd-assoc p q s = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (padd (atom 0) (atom 2)) (atom 4)) (padd (atom 0) (padd (atom 2) (atom 4))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (padd (atom 1) (atom 3)) (atom 5)) (padd (atom 1) (padd (atom 3) (atom 5))) refl)
  eadd-zero : (p : Ed α) → eadd p ezero ≡ p
  eadd-zero p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 0) pzero) (atom 0) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 1) pzero) (atom 1) refl)
  eadd-neg : (p : Ed α) → (eadd p (eneg p)) ≡ ezero
  eadd-neg p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 1) (pneg (atom 1))) pzero refl)
  emul-comm : (p q : Ed α) → emul p q ≡ emul q p
  emul-comm p q = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) (padd (pmul (atom 3) (atom 1)) (pmul (atom 0) (pmul (atom 4) (atom 2)))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))) (padd (pmul (atom 2) (atom 1)) (pmul (atom 3) (atom 0))) refl)
  emul-assoc : (p q s : Ed α) → (emul (emul p q) s) ≡ (emul p (emul q s))
  emul-assoc p q s = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) (atom 5)) (pmul (atom 0) (pmul (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3))) (atom 6)))) (padd (pmul (atom 1) (padd (pmul (atom 3) (atom 5)) (pmul (atom 0) (pmul (atom 4) (atom 6))))) (pmul (atom 0) (pmul (atom 2) (padd (pmul (atom 3) (atom 6)) (pmul (atom 4) (atom 5)))))) refl)
    (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) (atom 6)) (pmul (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3))) (atom 5))) (padd (pmul (atom 1) (padd (pmul (atom 3) (atom 6)) (pmul (atom 4) (atom 5)))) (pmul (atom 2) (padd (pmul (atom 3) (atom 5)) (pmul (atom 0) (pmul (atom 4) (atom 6)))))) refl)
  emul-one : (p : Ed α) → emul p eone ≡ p
  emul-one p = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 1) pone) (pmul (atom 0) (pmul (atom 2) pzero))) (atom 1) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 0) pzero) (pmul (atom 1) pone)) (atom 1) refl)
  emul-zero : (p : Ed α) → emul p ezero ≡ ezero
  emul-zero p = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 1) pzero) (pmul (atom 0) (pmul (atom 2) pzero))) pzero refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 0) pzero) (pmul (atom 1) pzero)) pzero refl)
  emul-add : (p q s : Ed α) → (emul p (eadd q s)) ≡ (eadd (emul p q) (emul p s))
  emul-add p q s = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (atom 1) (padd (atom 3) (atom 5))) (pmul (atom 0) (pmul (atom 2) (padd (atom 4) (atom 6))))) (padd (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) (padd (pmul (atom 1) (atom 5)) (pmul (atom 0) (pmul (atom 2) (atom 6))))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (atom 0) (padd (atom 3) (atom 5))) (pmul (atom 1) (padd (atom 2) (atom 4)))) (padd (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))) (padd (pmul (atom 0) (atom 5)) (pmul (atom 1) (atom 4)))) refl)
  eneg-mul : (p q : Ed α) → (emul (eneg p) q) ≡ (eneg (emul p q))
  eneg-mul p q = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (pneg (atom 1)) (atom 3)) (pmul (atom 0) (pmul (pneg (atom 2)) (atom 4)))) (pneg (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4))))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (pneg (atom 0)) (atom 3)) (pmul (pneg (atom 1)) (atom 2))) (pneg (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2)))) refl)
  eneg-neg : (p : Ed α) → (eneg (eneg p)) ≡ p
  eneg-neg p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (pneg (pneg (atom 1))) (atom 1) refl)
  e-cancel : (p q : Ed α) → (eadd p (eneg (eadd p q))) ≡ eneg q
  e-cancel p q = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 0) (pneg (padd (atom 0) (atom 2)))) (pneg (atom 2)) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 1) (pneg (padd (atom 1) (atom 3)))) (pneg (atom 3)) refl)
  e-cancel2 : (p q : Ed α) → (eadd q (eneg (eadd p q))) ≡ eneg p
  e-cancel2 p q = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 2) (pneg (padd (atom 0) (atom 2)))) (pneg (atom 0)) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (atom 3) (pneg (padd (atom 1) (atom 3)))) (pneg (atom 1)) refl)
  i-sub0 : (p : Ed α) → (eadd p (eneg ezero)) ≡ p
  i-sub0 p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 1) (pneg pzero)) (atom 1) refl)
  i-0sub : (p : Ed α) → (eadd ezero (eneg p)) ≡ eneg p
  i-0sub p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd pzero (pneg (atom 0))) (pneg (atom 0)) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd pzero (pneg (atom 1))) (pneg (atom 1)) refl)
  i-trans : (p q s : Ed α) → (eadd (eadd s (eneg q)) (eadd q (eneg p))) ≡ (eadd s (eneg p))
  i-trans p q s = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (padd (atom 4) (pneg (atom 2))) (padd (atom 2) (pneg (atom 0)))) (padd (atom 4) (pneg (atom 0))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (padd (atom 5) (pneg (atom 3))) (padd (atom 3) (pneg (atom 1)))) (padd (atom 5) (pneg (atom 1))) refl)
  i-addle : (p q s x : Ed α) → (eadd (eadd q (eneg p)) (eadd x (eneg s))) ≡ (eadd (eadd q x) (eneg (eadd p s)))
  i-addle p q s x = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ (fst x) ∷ (snd x) ∷ [])) (padd (padd (atom 2) (pneg (atom 0))) (padd (atom 6) (pneg (atom 4)))) (padd (padd (atom 2) (atom 6)) (pneg (padd (atom 0) (atom 4)))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ (fst x) ∷ (snd x) ∷ [])) (padd (padd (atom 3) (pneg (atom 1))) (padd (atom 7) (pneg (atom 5)))) (padd (padd (atom 3) (atom 7)) (pneg (padd (atom 1) (atom 5)))) refl)
  i-mulle : (p q s : Ed α) → (emul p (eadd s (eneg q))) ≡ (eadd (emul p s) (eneg (emul p q)))
  i-mulle p q s = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (atom 1) (padd (atom 5) (pneg (atom 3)))) (pmul (atom 0) (pmul (atom 2) (padd (atom 6) (pneg (atom 4)))))) (padd (padd (pmul (atom 1) (atom 5)) (pmul (atom 0) (pmul (atom 2) (atom 6)))) (pneg (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ [])) (padd (pmul (atom 0) (padd (atom 5) (pneg (atom 3)))) (pmul (atom 1) (padd (atom 4) (pneg (atom 2))))) (padd (padd (pmul (atom 0) (atom 5)) (pmul (atom 1) (atom 4))) (pneg (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))))) refl)
  i-flip : (p q : Ed α) → (eneg (eadd q (eneg p))) ≡ (eadd p (eneg q))
  i-flip p q = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (pneg (padd (atom 2) (pneg (atom 0)))) (padd (atom 0) (pneg (atom 2))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (pneg (padd (atom 3) (pneg (atom 1)))) (padd (atom 1) (pneg (atom 3))) refl)
  i-mulneg : (p q : Ed α) → (emul p (eneg q)) ≡ (eneg (emul p q))
  i-mulneg p q = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (atom 1) (pneg (atom 3))) (pmul (atom 0) (pmul (atom 2) (pneg (atom 4))))) (pneg (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4))))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (atom 0) (pneg (atom 3))) (pmul (atom 1) (pneg (atom 2)))) (pneg (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2)))) refl)
  i-negnegmul : (p q : Ed α) → (emul (eneg p) (eneg q)) ≡ emul p q
  i-negnegmul p q = ext2 (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (pneg (atom 1)) (pneg (atom 3))) (pmul (atom 0) (pmul (pneg (atom 2)) (pneg (atom 4))))) (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (pneg (atom 0)) (pneg (atom 3))) (pmul (pneg (atom 1)) (pneg (atom 2)))) (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))) refl)
  i-abs2 : (p q s x : Ed α) → (eadd (eadd p (eneg (eneg s))) (eadd q (eneg (eneg x)))) ≡ (eadd (eadd p q) (eneg (eneg (eadd s x))))
  i-abs2 p q s x = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ (fst x) ∷ (snd x) ∷ [])) (padd (padd (atom 0) (pneg (pneg (atom 4)))) (padd (atom 2) (pneg (pneg (atom 6))))) (padd (padd (atom 0) (atom 2)) (pneg (pneg (padd (atom 4) (atom 6))))) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ (fst s) ∷ (snd s) ∷ (fst x) ∷ (snd x) ∷ [])) (padd (padd (atom 1) (pneg (pneg (atom 5)))) (padd (atom 3) (pneg (pneg (atom 7))))) (padd (padd (atom 1) (atom 3)) (pneg (pneg (padd (atom 5) (atom 7))))) refl)
  i-aa : (p : Ed α) → (eadd p (eneg (eneg p))) ≡ eadd p p
  i-aa p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 0) (pneg (pneg (atom 0)))) (padd (atom 0) (atom 0)) refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (atom 1) (pneg (pneg (atom 1)))) (padd (atom 1) (atom 1)) refl)
  i-nn0 : (p : Ed α) → (eadd (eneg p) (eneg (eneg p))) ≡ ezero
  i-nn0 p = ext2 (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (pneg (atom 0)) (pneg (pneg (atom 0)))) pzero refl)
    (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (pneg (atom 1)) (pneg (pneg (atom 1)))) pzero refl)
  nrm-mul : (p q : Ed α) → nrm (emul p q) ≡ mul (nrm p) (nrm q)
  nrm-mul p q = (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4)))) (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4))))) (pneg (pmul (atom 0) (pmul (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3))) (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3))))))) (pmul (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (padd (pmul (atom 3) (atom 3)) (pneg (pmul (atom 0) (pmul (atom 4) (atom 4)))))) refl)
  nrm-neg : (p : Ed α) → nrm (eneg p) ≡ nrm p
  nrm-neg p = (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ [])) (padd (pmul (pneg (atom 1)) (pneg (atom 1))) (pneg (pmul (atom 0) (pmul (pneg (atom 2)) (pneg (atom 2)))))) (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) refl)
  nrm-add : (p q : Ed α) → nrm (eadd p q) ≡ add (add (nrm p) (nrm q)) (mul two (add (mul (fst p) (fst q)) (neg (mul dd (mul (snd p) (snd q))))))
  nrm-add p q = (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (padd (atom 1) (atom 3)) (padd (atom 1) (atom 3))) (pneg (pmul (atom 0) (pmul (padd (atom 2) (atom 4)) (padd (atom 2) (atom 4)))))) (padd (padd (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (padd (pmul (atom 3) (atom 3)) (pneg (pmul (atom 0) (pmul (atom 4) (atom 4)))))) (pmul (padd pone pone) (padd (pmul (atom 1) (atom 3)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 4))))))) refl)
  nrm-add-neg : (p q : Ed α) → neg (nrm (eadd p q)) ≡ add (add (neg (nrm p)) (neg (nrm q))) (mul two (add (mul dd (mul (snd p) (snd q))) (neg (mul (fst p) (fst q)))))
  nrm-add-neg p q = (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (pneg (padd (pmul (padd (atom 1) (atom 3)) (padd (atom 1) (atom 3))) (pneg (pmul (atom 0) (pmul (padd (atom 2) (atom 4)) (padd (atom 2) (atom 4))))))) (padd (padd (pneg (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2)))))) (pneg (padd (pmul (atom 3) (atom 3)) (pneg (pmul (atom 0) (pmul (atom 4) (atom 4))))))) (pmul (padd pone pone) (padd (pmul (atom 0) (pmul (atom 2) (atom 4))) (pneg (pmul (atom 1) (atom 3)))))) refl)
  nrm-double : (p : Ed α) → nrm (eadd p p) ≡ add (add (nrm p) (nrm p)) (add (nrm p) (nrm p))
  nrm-double p = (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ [])) (padd (pmul (padd (atom 1) (atom 1)) (padd (atom 1) (atom 1))) (pneg (pmul (atom 0) (pmul (padd (atom 2) (atom 2)) (padd (atom 2) (atom 2)))))) (padd (padd (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2)))))) (padd (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))))) refl)


  nrm-zero : nrm ezero ≡ zer
  nrm-zero = (eq-of-normC (E ((dd) ∷ [])) (padd (pmul pzero pzero) (pneg (pmul (atom 0) (pmul pzero pzero)))) pzero refl)

  -- ── the order of the base field: what is used ──
  lsub : {u u' v v' : α} → u ≡ u' → v ≡ v' → le u v → le u' v'
  lsub refl refl h = h

  le-of-eq' : {x y : α} → x ≡ y → le x y
  le-of-eq' refl = le-refl _

  either : {A : Set} → A ⊎ A → A
  either (inl a) = a
  either (inr a) = a

  zero-le-one : le zer one
  zero-le-one = lsub refl (mul-one one) (sq-nonneg one)

  nn-add : {x y : α} → le zer x → le zer y → le zer (add x y)
  nn-add hx hy = lsub (add-zero zer) refl (add-le-add hx hy)

  two-nonneg : le zer two
  two-nonneg = nn-add zero-le-one zero-le-one

  neg-nn : {x : α} → le x zer → le zer (neg x)
  neg-nn h = lsub neg-zero refl (neg-le-neg F h)

  neg-np : {x : α} → le zer x → le (neg x) zer
  neg-np h = lsub refl neg-zero (neg-le-neg F h)

  np-of-neg-nn : {x : α} → le zer (neg x) → le x zer
  np-of-neg-nn {x} h = lsub (neg-neg x) refl (neg-np h)

  zero-of-sum : {a b : α} → le zer a → le zer b → add a b ≡ zer → a ≡ zer
  zero-of-sum {a} {b} ha hb h = le-antisymm (lsub (add-zero a) h (add-le-add (le-refl a) hb)) ha

  sub-nn : {a b : α} → le a b → le zer (add b (neg a))
  sub-nn {a} {b} h = lsub (add-neg a) refl (add-le-add h (le-refl (neg a)))

  le-of-sub-nn : {a b : α} → le zer (add a (neg b)) → le b a
  le-of-sub-nn {a} {b} h = lsub (zero-add b) (eq-of-normC (E ((a) ∷ (b) ∷ [])) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) (atom 0) refl) (add-le-add h (le-refl b))

  le-of-sub-np : {a b : α} → le (add a (neg b)) zer → le a b
  le-of-sub-np {a} {b} h = lsub (eq-of-normC (E ((a) ∷ (b) ∷ [])) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) (atom 0) refl) (zero-add b) (add-le-add h (le-refl b))

  -- 0 ≤ u ≤ v and 0 ≤ v', u' ≤ v': u·u' ≤ v·v'
  mul-mono : {u v u' v' : α} → le zer u → le u v → le zer v' → le u' v' → le (mul u u') (mul v v')
  mul-mono {u} {v} {u'} {v'} hu huv hv' hu'v' =
    le-trans (mul-le-mul-left hu hu'v') (lsub (mul-comm v' u) (mul-comm v' v) (mul-le-mul-left hv' huv))

  -- for numbers that are not negative, the squares compare as the numbers do
  le-of-sq-le : {x z : α} → le zer x → le zer z → le (mul z z) (mul x x) → le z x
  le-of-sq-le {x} {z} hx hz h = go (le-total z x)
    where
    go : le z x ⊎ le x z → le z x
    go (inl h1) = h1
    go (inr h1) = go2 (mul-eq-zero e2)
      where
      e : mul z z ≡ mul x x
      e = le-antisymm h (mul-mono hx h1 hz h1)
      e2 : mul (add z (neg x)) (add z x) ≡ zer
      e2 = trans (eq-of-normC (E ((z) ∷ (x) ∷ [])) (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (atom 1))) (padd (pmul (atom 0) (atom 0)) (pneg (pmul (atom 1) (atom 1)))) refl) (trans (cong (λ t → add t (neg (mul x x))) e) (add-neg (mul x x)))
      go2 : (add z (neg x) ≡ zer) ⊎ (add z x ≡ zer) → le z x
      go2 (inl e3) = lsub (sym (trans (eq-neg-of-add e3) (neg-neg x))) refl (le-refl x)
      go2 (inr e3) = lsub (sym ez) (sym ex) (le-refl zer)
        where
        ez : z ≡ zer
        ez = zero-of-sum hz hx e3
        ex : x ≡ zer
        ex = trans (sym (zero-add x)) (trans (cong (λ t → add t x) (sym ez)) e3)

  -- 0 ≤ x and y² ≤ x²: 0 ≤ x + y, and 0 ≤ x − y
  nn-add-of-sq : {x y : α} → le zer x → le (mul y y) (mul x x) → le zer (add x y)
  nn-add-of-sq {x} {y} hx h = go (le-total zer y)
    where
    go : le zer y ⊎ le y zer → le zer (add x y)
    go (inl hy) = nn-add hx hy
    go (inr hy) = lsub refl (cong (add x) (neg-neg y))
      (sub-nn (le-of-sq-le hx (neg-nn hy) (lsub (sym (eq-of-normC (E ((y) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl)) refl h)))

  nn-sub-of-sq : {x y : α} → le zer x → le (mul y y) (mul x x) → le zer (add x (neg y))
  nn-sub-of-sq {x} {y} hx h = nn-add-of-sq hx (lsub (sym (eq-of-normC (E ((y) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl)) refl h)

  -- ── the order of the extension ──
  -- dd has no square root in the base field (said without division)
  NoRoot : Set
  NoRoot = (x y : α) → mul x x ≡ mul dd (mul y y) → y ≡ zer

  PosA PosB Pos : Ed α → Set
  PosA p = le zer (fst p) × le zer (nrm p)
  PosB p = le zer (snd p) × le (nrm p) zer
  Pos p = PosA p ⊎ PosB p

  sqA : {p : Ed α} → PosA p → le (mul dd (mul (snd p) (snd p))) (mul (fst p) (fst p))
  sqA h = le-of-sub-nn (snd h)

  sqB : {p : Ed α} → PosB p → le (mul (fst p) (fst p)) (mul dd (mul (snd p) (snd p)))
  sqB h = le-of-sub-np (snd h)

  d-sq-nonneg : (b : α) → le zer (mul dd (mul b b))
  d-sq-nonneg b = mul-nonneg dnn (sq-nonneg b)

  idA : (x y : α) → mul (mul x y) (mul x y) ≡ mul (mul x x) (mul y y)
  idA x y = (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) refl)

  idB : (x y : α) → mul (mul dd (mul x y)) (mul dd (mul x y)) ≡ mul (mul dd (mul x x)) (mul dd (mul y y))
  idB x y = (eq-of-normC (E ((dd) ∷ (x) ∷ (y) ∷ [])) (pmul (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (atom 0) (pmul (atom 1) (atom 2)))) (pmul (pmul (atom 0) (pmul (atom 1) (atom 1))) (pmul (atom 0) (pmul (atom 2) (atom 2)))) refl)

  -- (2bb')² ≤ (aa')² when both are A
  hsqAA : {p q : Ed α} → PosA p → PosA q →
    le (mul (mul dd (mul (snd p) (snd q))) (mul dd (mul (snd p) (snd q)))) (mul (mul (fst p) (fst q)) (mul (fst p) (fst q)))
  hsqAA {p} {q} hp hq = le-trans (le-of-eq' (idB (snd p) (snd q)))
    (le-trans (mul-mono (d-sq-nonneg (snd p)) (sqA {p} hp) (sq-nonneg (fst q)) (sqA {q} hq)) (le-of-eq' (sym (idA (fst p) (fst q)))))

  hsqBB : {p q : Ed α} → PosB p → PosB q →
    le (mul (mul (fst p) (fst q)) (mul (fst p) (fst q))) (mul (mul dd (mul (snd p) (snd q))) (mul dd (mul (snd p) (snd q))))
  hsqBB {p} {q} hp hq = le-trans (le-of-eq' (idA (fst p) (fst q)))
    (le-trans (mul-mono (sq-nonneg (fst p)) (sqB {p} hp) (d-sq-nonneg (snd q)) (sqB {q} hq)) (le-of-eq' (sym (idB (snd p) (snd q)))))

  -- A + A is A
  posA-add : {p q : Ed α} → PosA p → PosA q → PosA (eadd p q)
  posA-add {p} {q} hp hq = nn-add (fst hp) (fst hq) , le-trans hN (le-of-eq' (sym (nrm-add p q)))
    where
    hd : le zer (add (mul (fst p) (fst q)) (neg (mul dd (mul (snd p) (snd q)))))
    hd = nn-sub-of-sq (mul-nonneg (fst hp) (fst hq)) (hsqAA {p} {q} hp hq)
    hN = nn-add (nn-add (snd hp) (snd hq)) (mul-nonneg two-nonneg hd)

  -- B + B is B
  posB-add : {p q : Ed α} → PosB p → PosB q → PosB (eadd p q)
  posB-add {p} {q} hp hq = nn-add (fst hp) (fst hq) , np-of-neg-nn (le-trans hN (le-of-eq' (sym (nrm-add-neg p q))))
    where
    hx : le zer (mul dd (mul (snd p) (snd q)))
    hx = mul-nonneg dnn (mul-nonneg (fst hp) (fst hq))
    hd : le zer (add (mul dd (mul (snd p) (snd q))) (neg (mul (fst p) (fst q))))
    hd = nn-sub-of-sq hx (hsqBB {p} {q} hp hq)
    hN = nn-add (nn-add (neg-nn (snd hp)) (neg-nn (snd hq))) (mul-nonneg two-nonneg hd)

  -- ── a number and its negative both not negative: zero (here dd having no root is used) ──
  sq-zero : {a : α} → le (mul a a) zer → a ≡ zer
  sq-zero {a} h = either (mul-eq-zero (le-antisymm h (sq-nonneg a)))

  sq-zero-of-d : NoRoot → {b : α} → le (mul dd (mul b b)) zer → b ≡ zer
  sq-zero-of-d nr {b} h = nr zer b (trans (mul-zero zer) (sym (le-antisymm h (d-sq-nonneg b))))

  z2 : (t : α) → t ≡ zer → mul dd (mul t t) ≡ zer
  z2 t e = trans (cong (λ u → mul dd (mul u u)) e) (trans (cong (mul dd) (mul-zero zer)) (mul-zero dd))

  nrm0 : NoRoot → (p : Ed α) → nrm p ≡ zer → (fst p ≡ zer) × (snd p ≡ zer)
  nrm0 nr p e = either (mul-eq-zero ha) , hb
    where
    e2 : mul (fst p) (fst p) ≡ mul dd (mul (snd p) (snd p))
    e2 = trans (eq-neg-of-add e) (neg-neg _)
    hb : snd p ≡ zer
    hb = nr (fst p) (snd p) e2
    ha : mul (fst p) (fst p) ≡ zer
    ha = trans e2 (z2 (snd p) hb)

  pos-antisymm : NoRoot → {p : Ed α} → Pos p → Pos (eneg p) → (fst p ≡ zer) × (snd p ≡ zer)
  pos-antisymm nr {p} (inl hA) (inl hA') = ha , sq-zero-of-d nr (lsub refl (trans (cong (λ t → mul t t) ha) (mul-zero zer)) (sqA {p} hA))
    where
    ha : fst p ≡ zer
    ha = le-antisymm (np-of-neg-nn (fst hA')) (fst hA)
  pos-antisymm nr {p} (inl hA) (inr hB') = nrm0 nr p (le-antisymm (lsub (nrm-neg p) refl (snd hB')) (snd hA))
  pos-antisymm nr {p} (inr hB) (inl hA') = nrm0 nr p (le-antisymm (snd hB) (lsub refl (nrm-neg p) (snd hA')))
  pos-antisymm nr {p} (inr hB) (inr hB') = sq-zero (lsub refl (z2 (snd p) hb) (sqB {p} hB)) , hb
    where
    hb : snd p ≡ zer
    hb = le-antisymm (np-of-neg-nn (fst hB')) (fst hB)

  -- ── the not-negative numbers are closed under addition and multiplication ──
  posAB-add : NoRoot → {p q : Ed α} → PosA p → PosB q → Pos (eadd p q)
  posAB-add nr {p} {q} hp hq = go (le-total zer (nrm (eadd p q)))
    where
    goA : le zer (nrm (eadd p q)) → le zer (add (fst p) (fst q)) ⊎ le (add (fst p) (fst q)) zer → Pos (eadd p q)
    goA hN (inl ha) = inl (ha , hN)
    goA hN (inr ha) = inl (lsub refl (sym (trans (cong (add (fst p)) (fst z)) (add-zero (fst p)))) (fst hp) , hN)
      where
      hns : PosA (eneg (eadd p q))
      hns = neg-nn ha , le-trans hN (le-of-eq' (sym (nrm-neg (eadd p q))))
      z = pos-antisymm nr {q} (inr hq) (inl (subst PosA (e-cancel p q) (posA-add {p} {eneg (eadd p q)} hp hns)))
    goB : le (nrm (eadd p q)) zer → le zer (add (snd p) (snd q)) ⊎ le (add (snd p) (snd q)) zer → Pos (eadd p q)
    goB hN (inl hb) = inr (hb , hN)
    goB hN (inr hb) = inr (lsub refl (sym (trans (cong (λ t → add t (snd q)) (snd z)) (zero-add (snd q)))) (fst hq) , hN)
      where
      hns : PosB (eneg (eadd p q))
      hns = neg-nn hb , le-trans (le-of-eq' (nrm-neg (eadd p q))) hN
      z = pos-antisymm nr {p} (inl hp) (inr (subst PosB (e-cancel2 p q) (posB-add {q} {eneg (eadd p q)} hq hns)))
    go : le zer (nrm (eadd p q)) ⊎ le (nrm (eadd p q)) zer → Pos (eadd p q)
    go (inl hN) = goA hN (le-total zer (add (fst p) (fst q)))
    go (inr hN) = goB hN (le-total zer (add (snd p) (snd q)))

  -- THE SUM OF TWO NOT-NEGATIVE NUMBERS IS NOT NEGATIVE
  pos-add : NoRoot → {p q : Ed α} → Pos p → Pos q → Pos (eadd p q)
  pos-add nr {p} {q} (inl hA) (inl hA') = inl (posA-add {p} {q} hA hA')
  pos-add nr {p} {q} (inl hA) (inr hB') = posAB-add nr {p} {q} hA hB'
  pos-add nr {p} {q} (inr hB) (inl hA') = subst Pos (eadd-comm q p) (posAB-add nr {q} {p} hA' hB)
  pos-add nr {p} {q} (inr hB) (inr hB') = inr (posB-add {p} {q} hB hB')

  posAA-mul : {p q : Ed α} → PosA p → PosA q → PosA (emul p q)
  posAA-mul {p} {q} hp hq = nn-add-of-sq (mul-nonneg (fst hp) (fst hq)) (hsqAA {p} {q} hp hq) ,
    le-trans (mul-nonneg (snd hp) (snd hq)) (le-of-eq' (sym (nrm-mul p q)))

  -- d·x ≤ d·y gives x ≤ y: d is not negative and not zero (zero has a root)
  le-of-d-mul : NoRoot → {x y : α} → le (mul dd x) (mul dd y) → le x y
  le-of-d-mul nr {x} {y} h = go (le-total x y)
    where
    go : le x y ⊎ le y x → le x y
    go (inl h') = h'
    go (inr h') = go2 (mul-eq-zero e0)
      where
      e : mul dd x ≡ mul dd y
      e = le-antisymm h (mul-le-mul-left dnn h')
      e0 : mul dd (add x (neg y)) ≡ zer
      e0 = trans (eq-of-normC (E ((dd) ∷ (x) ∷ (y) ∷ [])) (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) refl) (trans (cong (λ t → add t (neg (mul dd y))) e) (add-neg (mul dd y)))
      all0 : dd ≡ zer → (z : α) → z ≡ zer
      all0 hd z = nr zer z (trans (mul-zero zer) (sym (trans (cong (λ t → mul t (mul z z)) hd) (zero-mul (mul z z)))))
      go2 : (dd ≡ zer) ⊎ (add x (neg y) ≡ zer) → le x y
      go2 (inl hd) = lsub (sym (all0 hd x)) (sym (all0 hd y)) (le-refl zer)
      go2 (inr hxy) = le-of-sub-np (lsub (sym hxy) refl (le-refl zer))

  posAB-mul : NoRoot → {p q : Ed α} → PosA p → PosB q → PosB (emul p q)
  posAB-mul nr {p} {q} hp hq = nn-add-of-sq (mul-nonneg (fst hp) (fst hq)) hsq ,
    lsub (sym (nrm-mul p q)) refl (lsub (mul-comm (nrm q) (nrm p)) refl (nonpos-mul (snd hq) (snd hp)))
    where
    -- (bc)² ≤ (ad)²: from d·b² ≤ a² and c² ≤ d·d'², with d cancelled
    h1 : le (mul (mul dd (mul (snd p) (snd p))) (mul (fst q) (fst q))) (mul (mul (fst p) (fst p)) (mul dd (mul (snd q) (snd q))))
    h1 = mul-mono (d-sq-nonneg (snd p)) (sqA {p} hp) (d-sq-nonneg (snd q)) (sqB {q} hq)
    h2 : le (mul dd (mul (mul (snd p) (snd p)) (mul (fst q) (fst q)))) (mul dd (mul (mul (fst p) (fst p)) (mul (snd q) (snd q))))
    h2 = lsub (eq-of-normC (E ((dd) ∷ (mul (snd p) (snd p)) ∷ (mul (fst q) (fst q)) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 0) (pmul (atom 1) (atom 2))) refl)
              (eq-of-normC (E ((dd) ∷ (mul (fst p) (fst p)) ∷ (mul (snd q) (snd q)) ∷ [])) (pmul (atom 1) (pmul (atom 0) (atom 2))) (pmul (atom 0) (pmul (atom 1) (atom 2))) refl) h1
    hsq : le (mul (mul (snd p) (fst q)) (mul (snd p) (fst q))) (mul (mul (fst p) (snd q)) (mul (fst p) (snd q)))
    hsq = lsub (sym (idA (snd p) (fst q))) (sym (idA (fst p) (snd q))) (le-of-d-mul nr h2)

  posBB-mul : {p q : Ed α} → PosB p → PosB q → PosA (emul p q)
  posBB-mul {p} {q} hp hq = lsub refl (add-comm _ _) (nn-add-of-sq hx (hsqBB {p} {q} hp hq)) ,
    lsub refl (trans (eq-of-normC (E ((nrm p) ∷ (nrm q) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl) (sym (nrm-mul p q))) (mul-nonneg (neg-nn (snd hp)) (neg-nn (snd hq)))
    where
    hx : le zer (mul dd (mul (snd p) (snd q)))
    hx = mul-nonneg dnn (mul-nonneg (fst hp) (fst hq))

  -- THE PRODUCT OF TWO NOT-NEGATIVE NUMBERS IS NOT NEGATIVE
  pos-mul : NoRoot → {p q : Ed α} → Pos p → Pos q → Pos (emul p q)
  pos-mul nr {p} {q} (inl hA) (inl hA') = inl (posAA-mul {p} {q} hA hA')
  pos-mul nr {p} {q} (inl hA) (inr hB') = inr (posAB-mul nr {p} {q} hA hB')
  pos-mul nr {p} {q} (inr hB) (inl hA') = subst Pos (emul-comm q p) (inr (posAB-mul nr {q} {p} hA' hB))
  pos-mul nr {p} {q} (inr hB) (inr hB') = inl (posBB-mul {p} {q} hB hB')

  -- ── the ordered field ──
  pos-zero : Pos ezero
  pos-zero = inl (le-refl zer , le-of-eq' (sym nrm-zero))

  -- p ≤ q: q − p is not negative
  ele : Ed α → Ed α → Set
  ele p q = Pos (eadd q (eneg p))

  pos-of-zero-le : {p : Ed α} → ele ezero p → Pos p
  pos-of-zero-le {p} h = subst Pos (i-sub0 p) h

  zero-le-of-pos : {p : Ed α} → Pos p → ele ezero p
  zero-le-of-pos {p} h = subst Pos (sym (i-sub0 p)) h

  negpos-of-le-zero : {p : Ed α} → ele p ezero → Pos (eneg p)
  negpos-of-le-zero {p} h = subst Pos (i-0sub p) h

  -- a number is not negative or its negative is not
  pos-total : (p : Ed α) → Pos p ⊎ Pos (eneg p)
  pos-total p = go (le-total zer (nrm p))
    where
    goA : le zer (nrm p) → le zer (fst p) ⊎ le (fst p) zer → Pos p ⊎ Pos (eneg p)
    goA hN (inl ha) = inl (inl (ha , hN))
    goA hN (inr ha) = inr (inl (neg-nn ha , lsub refl (sym (nrm-neg p)) hN))
    goB : le (nrm p) zer → le zer (snd p) ⊎ le (snd p) zer → Pos p ⊎ Pos (eneg p)
    goB hN (inl hb) = inl (inr (hb , hN))
    goB hN (inr hb) = inr (inr (neg-nn hb , lsub (sym (nrm-neg p)) refl hN))
    go : le zer (nrm p) ⊎ le (nrm p) zer → Pos p ⊎ Pos (eneg p)
    go (inl hN) = goA hN (le-total zer (fst p))
    go (inr hN) = goB hN (le-total zer (snd p))

  half-nn : {x : α} → le zer (add x x) → le zer x
  half-nn h = le-of-double (lsub (sym (add-zero zer)) refl h)

  half-np : {x : α} → le (add x x) zer → le x zer
  half-np h = le-of-double (lsub refl (sym (add-zero zer)) h)

  pos-half : {d : Ed α} → Pos (eadd d d) → Pos d
  pos-half {d} (inl hA) = inl (half-nn (fst hA) , half-nn (half-nn (lsub refl (nrm-double d) (snd hA))))
  pos-half {d} (inr hB) = inr (half-nn (fst hB) , half-np (half-np (lsub (nrm-double d) refl (snd hB))))

  zero-of-nrm-zero : NoRoot → {p : Ed α} → nrm p ≡ zer → p ≡ ezero
  zero-of-nrm-zero nr {p} e = ext2 (fst z) (snd z)
    where
    z = nrm0 nr p e

  emul-eq-zero : NoRoot → {p q : Ed α} → emul p q ≡ ezero → (p ≡ ezero) ⊎ (q ≡ ezero)
  emul-eq-zero nr {p} {q} h = go1 (mul-eq-zero k1)
    where
    h1 : add (mul (fst p) (fst q)) (mul dd (mul (snd p) (snd q))) ≡ zer
    h1 = cong fst h
    h2 : add (mul (fst p) (snd q)) (mul (snd p) (fst q)) ≡ zer
    h2 = cong snd h
    -- N·c = a·(ac + 2bd) − 2b·(ad + bc),  N·d = a·(ad + bc) − b·(ac + 2bd)
    k1 : mul (nrm p) (fst q) ≡ zer
    k1 = trans (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (pmul (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (atom 3)) (padd (pmul (atom 1) (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4))))) (pneg (pmul (pmul (atom 0) (atom 2)) (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3)))))) refl)
      (trans (cong₂ (λ s t → add (mul (fst p) s) (neg (mul (mul dd (snd p)) t))) h1 h2) (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 1) pzero) (pneg (pmul (pmul (atom 0) (atom 2)) pzero))) pzero refl))
    k2 : mul (nrm p) (snd q) ≡ zer
    k2 = trans (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (pmul (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (atom 4)) (padd (pmul (atom 1) (padd (pmul (atom 1) (atom 4)) (pmul (atom 2) (atom 3)))) (pneg (pmul (atom 2) (padd (pmul (atom 1) (atom 3)) (pmul (atom 0) (pmul (atom 2) (atom 4))))))) refl)
      (trans (cong₂ (λ s t → add (mul (fst p) t) (neg (mul (snd p) s))) h1 h2) (eq-of-normC (E ((fst p) ∷ (snd p) ∷ [])) (padd (pmul (atom 0) pzero) (pneg (pmul (atom 1) pzero))) pzero refl))
    go2 : fst q ≡ zer → (nrm p ≡ zer) ⊎ (snd q ≡ zer) → (p ≡ ezero) ⊎ (q ≡ ezero)
    go2 ea (inl e) = inl (zero-of-nrm-zero nr e)
    go2 ea (inr eb) = inr (ext2 ea eb)
    go1 : (nrm p ≡ zer) ⊎ (fst q ≡ zer) → (p ≡ ezero) ⊎ (q ≡ ezero)
    go1 (inl e) = inl (zero-of-nrm-zero nr e)
    go1 (inr ea) = go2 ea (mul-eq-zero k2)

  -- ── the absolute value (the order of the base field must be decidable) ──
  ifDec : {A X : Set} → Dec A → X → X → X
  ifDec (yes _) x y = x
  ifDec (no _) x y = y

  decAnd : {A B : Set} → Dec A → Dec B → Dec (A × B)
  decAnd (yes a) (yes b) = yes (a , b)
  decAnd (yes a) (no nb) = no (λ h → nb (snd h))
  decAnd (no na) _ = no (λ h → na (fst h))

  decOr : {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
  decOr (yes a) _ = yes (inl a)
  decOr (no na) (yes b) = yes (inr b)
  decOr (no na) (no nb) = no (λ { (inl a) → na a ; (inr b) → nb b })

  module WithDec (dle : (x y : α) → Dec (le x y)) where
    posDec : (p : Ed α) → Dec (Pos p)
    posDec p = decOr (decAnd (dle _ _) (dle _ _)) (decAnd (dle _ _) (dle _ _))

    eabs : Ed α → Ed α
    eabs p = ifDec (posDec p) p (eneg p)

    eabs-pos : {p : Ed α} → Pos p → eabs p ≡ p
    eabs-pos {p} h = go (posDec p)
      where
      go : (d : Dec (Pos p)) → ifDec d p (eneg p) ≡ p
      go (yes _) = refl
      go (no n) = ⊥-elim (n h)

    eneg-zero-of : {p : Ed α} → (fst p ≡ zer) × (snd p ≡ zer) → p ≡ eneg p
    eneg-zero-of {p} h = ext2 (trans (fst h) (sym (trans (cong neg (fst h)) neg-zero))) (trans (snd h) (sym (trans (cong neg (snd h)) neg-zero)))

    -- where the negative is not negative, the absolute value is the negative
    eabs-negpos : NoRoot → {p : Ed α} → Pos (eneg p) → eabs p ≡ eneg p
    eabs-negpos nr {p} h = go (posDec p)
      where
      go : (d : Dec (Pos p)) → ifDec d p (eneg p) ≡ eneg p
      go (yes hp) = eneg-zero-of (pos-antisymm nr hp h)
      go (no _) = refl

    pos-eabs : (p : Ed α) → Pos (eabs p)
    pos-eabs p = go (posDec p)
      where
      go2 : ¬ Pos p → Pos p ⊎ Pos (eneg p) → Pos (eneg p)
      go2 n (inl h) = ⊥-elim (n h)
      go2 n (inr h) = h
      go : (d : Dec (Pos p)) → Pos (ifDec d p (eneg p))
      go (yes hp) = hp
      go (no n) = go2 n (pos-total p)

    -- a ≤ |a|, −a ≤ |a|
    le-eabs : NoRoot → (p : Ed α) → Pos (eadd (eabs p) (eneg p))
    le-eabs nr p = go (pos-total p)
      where
      go : Pos p ⊎ Pos (eneg p) → Pos (eadd (eabs p) (eneg p))
      go (inl h) = subst (λ r → Pos (eadd r (eneg p))) (sym (eabs-pos h)) (subst Pos (sym (eadd-neg p)) pos-zero)
      go (inr h) = subst (λ r → Pos (eadd r (eneg p))) (sym (eabs-negpos nr h)) (pos-add nr h h)

    neg-le-eabs : NoRoot → (p : Ed α) → Pos (eadd (eabs p) (eneg (eneg p)))
    neg-le-eabs nr p = go (pos-total p)
      where
      go : Pos p ⊎ Pos (eneg p) → Pos (eadd (eabs p) (eneg (eneg p)))
      go (inl h) = subst (λ r → Pos (eadd r (eneg (eneg p)))) (sym (eabs-pos h)) (subst Pos (sym (i-aa p)) (pos-add nr h h))
      go (inr h) = subst (λ r → Pos (eadd r (eneg (eneg p)))) (sym (eabs-negpos nr h)) (subst Pos (sym (i-nn0 p)) pos-zero)

    abs-mul' : NoRoot → (a b : Ed α) → eabs (emul a b) ≡ emul (eabs a) (eabs b)
    abs-mul' nr a b = go (pos-total a) (pos-total b)
      where
      go : Pos a ⊎ Pos (eneg a) → Pos b ⊎ Pos (eneg b) → eabs (emul a b) ≡ emul (eabs a) (eabs b)
      go (inl ha) (inl hb) = trans (eabs-pos (pos-mul nr ha hb)) (sym (cong₂ emul (eabs-pos ha) (eabs-pos hb)))
      go (inl ha) (inr hb) = trans (eabs-negpos nr (subst Pos (i-mulneg a b) (pos-mul nr ha hb)))
        (sym (trans (cong₂ emul (eabs-pos ha) (eabs-negpos nr hb)) (i-mulneg a b)))
      go (inr ha) (inl hb) = trans (eabs-negpos nr (subst Pos (eneg-mul a b) (pos-mul nr ha hb)))
        (sym (trans (cong₂ emul (eabs-negpos nr ha) (eabs-pos hb)) (eneg-mul a b)))
      go (inr ha) (inr hb) = trans (eabs-pos (subst Pos (i-negnegmul a b) (pos-mul nr ha hb)))
        (sym (trans (cong₂ emul (eabs-negpos nr ha) (eabs-negpos nr hb)) (i-negnegmul a b)))

    abs-add' : NoRoot → (a b : Ed α) → ele (eabs (eadd a b)) (eadd (eabs a) (eabs b))
    abs-add' nr a b = go (pos-total (eadd a b))
      where
      go : Pos (eadd a b) ⊎ Pos (eneg (eadd a b)) → ele (eabs (eadd a b)) (eadd (eabs a) (eabs b))
      go (inl h) = subst (λ r → Pos (eadd (eadd (eabs a) (eabs b)) (eneg r))) (sym (eabs-pos h))
        (subst Pos (i-addle a (eabs a) b (eabs b)) (pos-add nr (le-eabs nr a) (le-eabs nr b)))
      go (inr h) = subst (λ r → Pos (eadd (eadd (eabs a) (eabs b)) (eneg r))) (sym (eabs-negpos nr h))
        (subst Pos (i-abs2 (eabs a) (eabs b) a b) (pos-add nr (neg-le-eabs nr a) (neg-le-eabs nr b)))

    abs-neg' : NoRoot → (p : Ed α) → eabs (eneg p) ≡ eabs p
    abs-neg' nr p = go (pos-total p)
      where
      go : Pos p ⊎ Pos (eneg p) → eabs (eneg p) ≡ eabs p
      go (inl h) = trans (eabs-negpos nr (subst Pos (sym (eneg-neg p)) h)) (trans (eneg-neg p) (sym (eabs-pos h)))
      go (inr h) = trans (eabs-pos h) (sym (eabs-negpos nr h))

    -- THE ORDERED FIELD F[√2]: a field of the kernel again
    extOF : NoRoot → OF (Ed α)
    extOF nr = record
      { zer = ezero ; one = eone ; add = eadd ; mul = emul ; neg = eneg ; le = ele
      ; add-comm = eadd-comm ; add-assoc = eadd-assoc ; add-zero = eadd-zero ; add-neg = eadd-neg
      ; mul-comm = emul-comm ; mul-assoc = emul-assoc ; mul-one = emul-one ; mul-zero = emul-zero
      ; mul-add = emul-add ; neg-mul = eneg-mul ; neg-neg = eneg-neg
      ; le-refl = λ p → subst Pos (sym (eadd-neg p)) pos-zero
      ; le-trans = λ {p} {q} {s} h1 h2 → subst Pos (i-trans p q s) (pos-add nr h2 h1)
      ; add-le-add = λ {a} {b} {c} {d} h1 h2 → subst Pos (i-addle a b c d) (pos-add nr h1 h2)
      ; mul-le-mul-left = λ {a} {b} {c} hc h → subst Pos (i-mulle c a b) (pos-mul nr (pos-of-zero-le hc) h)
      ; mul-nonneg = λ ha hb → zero-le-of-pos (pos-mul nr (pos-of-zero-le ha) (pos-of-zero-le hb))
      ; sq-nonneg = λ p → zero-le-of-pos {emul p p} (inl (nn-add (sq-nonneg (fst p)) (d-sq-nonneg (snd p)) ,
          le-trans (sq-nonneg (nrm p)) (le-of-eq' (sym (nrm-mul p p)))))
      ; nonpos-mul = λ {a} {b} ha hb → subst Pos (trans (eneg-mul a b) (sym (i-0sub (emul a b))))
          (pos-mul nr (negpos-of-le-zero ha) (pos-of-zero-le hb))
      ; le-of-double = λ {a} {b} h → pos-half (subst Pos (sym (i-addle a b a b)) h)
      ; le-total = λ p q → tot p q (pos-total (eadd q (eneg p)))
      ; le-antisymm = λ {p} {q} h1 h2 → anti nr p q h1 h2
      ; mul-eq-zero = emul-eq-zero nr
      ; abs = eabs
      ; abs-mul = abs-mul' nr
      ; abs-add = abs-add' nr
      ; abs-zero = eabs-pos pos-zero
      ; abs-nonneg = λ p → zero-le-of-pos (pos-eabs p)
      ; abs-of-nonneg = λ h → eabs-pos (pos-of-zero-le h)
      ; abs-neg = abs-neg' nr
      }
      where
      tot : (p q : Ed α) → Pos (eadd q (eneg p)) ⊎ Pos (eneg (eadd q (eneg p))) → ele p q ⊎ ele q p
      tot p q (inl h) = inl h
      tot p q (inr h) = inr (subst Pos (i-flip p q) h)
      anti : NoRoot → (p q : Ed α) → ele p q → ele q p → p ≡ q
      anti nr p q h1 h2 = ext2 (sym (trans (eq-neg-of-add (fst z)) (neg-neg (fst p)))) (sym (trans (eq-neg-of-add (snd z)) (neg-neg (snd p))))
        where
        z = pos-antisymm nr h1 (subst Pos (sym (i-flip p q)) h2)

    -- ── the inverse, the test for zero, the minimum and the maximum ──
    -- 0 ≤ p as the ordered field F[√d] says it, from Pos p. Stated HERE, over an abstract F: at a concrete instance
    -- (Q(√5), QZTower) the same conversion unfolds the field's record against the numbers — >15 min, MEASURED 29.11.
    zero-le-ext : (nr : NoRoot) {p : Ed α} → Pos p → OF.le (extOF nr) (OF.zer (extOF nr)) p
    zero-le-ext nr {p} h = zero-le-of-pos {p} h

    module WithInv (I : Inv F) where
      -- (a + b√2)⁻¹ = (a − b√2)/N
      einv : Ed α → Ed α
      einv p = mul (fst p) (Inv.inv I (nrm p)) , mul (neg (snd p)) (Inv.inv I (nrm p))

      emul-inv : NoRoot → {p : Ed α} → ¬ (p ≡ ezero) → emul p (einv p) ≡ eone
      emul-inv nr {p} h = ext2
        (trans (eq-of-normC (E ((dd) ∷ (fst p) ∷ (snd p) ∷ (Inv.inv I (nrm p)) ∷ [])) (padd (pmul (atom 1) (pmul (atom 1) (atom 3))) (pmul (atom 0) (pmul (atom 2) (pmul (pneg (atom 2)) (atom 3))))) (pmul (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (pmul (atom 2) (atom 2))))) (atom 3)) refl) hu)
        (eq-of-normC (E ((fst p) ∷ (snd p) ∷ (Inv.inv I (nrm p)) ∷ [])) (padd (pmul (atom 0) (pmul (pneg (atom 1)) (atom 2))) (pmul (atom 1) (pmul (atom 0) (atom 2)))) pzero refl)
        where
        hu : mul (nrm p) (Inv.inv I (nrm p)) ≡ one
        hu = Inv.mul-inv I (λ e → h (zero-of-nrm-zero nr e))

      edec : (p : Ed α) → Dec (p ≡ ezero)
      edec p = go (Inv.dec I (fst p)) (Inv.dec I (snd p))
        where
        go : Dec (fst p ≡ zer) → Dec (snd p ≡ zer) → Dec (p ≡ ezero)
        go (no ha) _ = no (λ e → ha (cong fst e))
        go (yes ha) (no hb) = no (λ e → hb (cong snd e))
        go (yes ha) (yes hb) = yes (ext2 ha hb)

      -- the extension has the inverse and the test for zero that Gram–Schmidt (Q.GS) asks for
      extInv : (nr : NoRoot) → Inv (extOF nr)
      extInv nr = record { inv = einv ; mul-inv = λ h → emul-inv nr h ; dec = edec }

    emn emx : Ed α → Ed α → Ed α
    emn p q = ifDec (posDec (eadd q (eneg p))) p q
    emx p q = ifDec (posDec (eadd q (eneg p))) q p

    -- …and the minimum and the maximum that Q.Born's scale asks for
    extMinMax : (nr : NoRoot) → MinMax (extOF nr)
    extMinMax nr = record { mn = emn ; mx = emx ; le-mn = λ {a} {x} {y} h1 h2 → lm a x y h1 h2 (posDec (eadd y (eneg x)))
                           ; mx-le = λ {a} {x} {y} h1 h2 → ml a x y h1 h2 (posDec (eadd y (eneg x))) }
      where
      lm : (a x y : Ed α) → ele a x → ele a y → (d : Dec (Pos (eadd y (eneg x)))) → ele a (ifDec d x y)
      lm a x y h1 h2 (yes _) = h1
      lm a x y h1 h2 (no _) = h2
      ml : (a x y : Ed α) → ele x a → ele y a → (d : Dec (Pos (eadd y (eneg x)))) → ele (ifDec d y x) a
      ml a x y h1 h2 (yes _) = h2
      ml a x y h1 h2 (no _) = h1
