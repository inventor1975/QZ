-- ZTL.ZLiar — the liar is never true: at no fixed point of the jump. Twin of ../ZTL/lean/ZLiar.lean (2026-12-14).
-- liar-fixed: L := ¬L has exactly one fixed point, [n]; liar-never-true / liar-never-false; the truth-teller is t at
-- [t] and f at [f] (underdetermined, not paradoxical); the strong liar L := ¬L ∧ L is f at every fixed point.
-- Not "no readings, hence not EARNED" — that would hold vacuously. "Not true" is said ABOUT the liar, not its value.
module ZTL.ZLiar where

open import Prelude.Base
open import Prelude.List
open import ZTL.Formula
open import ZTL.ZGround

liarS tellerS strongS : Sys
liarS = neg (atom 0) ∷ []
tellerS = atom 0 ∷ []
strongS = conj (neg (atom 0)) (atom 0) ∷ []

liar-step-t : jumpS liarS (t ∷ []) ≡ f ∷ []
liar-step-t = refl
liar-step-f : jumpS liarS (f ∷ []) ≡ t ∷ []
liar-step-f = refl
liar-step-n : jumpS liarS (n ∷ []) ≡ n ∷ []
liar-step-n = refl

liar-fixed : (M : PVal) → jumpS liarS M ≡ M → M ≡ n ∷ []
liar-fixed [] ()
liar-fixed (t ∷ []) ()
liar-fixed (f ∷ []) ()
liar-fixed (n ∷ []) _ = refl
liar-fixed (_ ∷ _ ∷ _) ()

n≢t : ¬ (n ≡ t)
n≢t ()
n≢f : ¬ (n ≡ f)
n≢f ()

liar-never-true : (M : PVal) → jumpS liarS M ≡ M → ¬ (getP M 0 ≡ t)
liar-never-true M h e with liar-fixed M h
... | refl = n≢t e

liar-never-false : (M : PVal) → jumpS liarS M ≡ M → ¬ (getP M 0 ≡ f)
liar-never-false M h e with liar-fixed M h
... | refl = n≢f e

truthteller-true : (jumpS tellerS (t ∷ []) ≡ t ∷ []) × (getP (t ∷ []) 0 ≡ t)
truthteller-true = refl , refl
truthteller-false : (jumpS tellerS (f ∷ []) ≡ f ∷ []) × (getP (f ∷ []) 0 ≡ f)
truthteller-false = refl , refl

strong-step-t : jumpS strongS (t ∷ []) ≡ f ∷ []
strong-step-t = refl
strong-step-f : jumpS strongS (f ∷ []) ≡ f ∷ []
strong-step-f = refl
strong-step-n : jumpS strongS (n ∷ []) ≡ f ∷ []
strong-step-n = refl

strong-liar-false : (M : PVal) → jumpS strongS M ≡ M → M ≡ f ∷ []
strong-liar-false [] ()
strong-liar-false (t ∷ []) ()
strong-liar-false (f ∷ []) _ = refl
strong-liar-false (n ∷ []) ()
strong-liar-false (_ ∷ _ ∷ _) ()
