-- ZTL.Contextuality — the truth table itself falls: Mermin–Peres and GHZ. Values ±1 as Bool (true = "−1"); a product of
-- ±1's is +1 iff the xor-parity of the minus-bits is false. Mermin–Peres: rows multiply to +1, columns to +1, +1, −1 —
-- NO assignment of ±1 to the nine cells satisfies all six (0 of 512). GHZ: XXX = +1, XYY = YXY = YYX = −1 — no
-- assignment to the six single-particle values (0 of 64). The honest split: this proves the COMBINATORIAL impossibility;
-- that the sign patterns are QUANTUM's is the stand's matrix arithmetic. Twin of ../ZTL/lean/Contextuality.lean
-- (Lean's decide over ∃ is the parity argument here: xor of all constraint sums is false, each cell cancelling).
module ZTL.Contextuality where

open import Prelude.Base

_⊕_ : Bool → Bool → Bool
_⊕_ = _!=B_

allB : (Bool → Bool) → Bool
allB p = p true && p false

allB-sound : (p : Bool → Bool) → allB p ≡ true → (b : Bool) → p b ≡ true
allB-sound p h true = &&-l' h
  where
  &&-l' : {a c : Bool} → (a && c) ≡ true → a ≡ true
  &&-l' {true} _ = refl
  &&-l' {false} ()
allB-sound p h false = &&-r' (p true) h
  where
  &&-r' : (a : Bool) {c : Bool} → (a && c) ≡ true → c ≡ true
  &&-r' true h' = h'
  &&-r' false ()

==B-sound : {p q : Bool} → (p ==B q) ≡ true → p ≡ q
==B-sound {true} {true} _ = refl
==B-sound {false} {false} _ = refl
==B-sound {true} {false} ()
==B-sound {false} {true} ()

MerminSum : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
MerminSum a b c d e f g h i =
  (a ⊕ (b ⊕ c)) ⊕ ((d ⊕ (e ⊕ f)) ⊕ ((g ⊕ (h ⊕ i)) ⊕ ((a ⊕ (d ⊕ g)) ⊕ ((b ⊕ (e ⊕ h)) ⊕ (c ⊕ (f ⊕ i))))))

module Mermin where
  P9 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  P9 a b c d e f g h i = MerminSum a b c d e f g h i ==B false
  P8 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  P8 a b c d e f g h = allB (P9 a b c d e f g h)
  P7 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  P7 a b c d e f g = allB (P8 a b c d e f g)
  P6 : Bool → Bool → Bool → Bool → Bool → Bool → Bool
  P6 a b c d e f = allB (P7 a b c d e f)
  P5 : Bool → Bool → Bool → Bool → Bool → Bool
  P5 a b c d e = allB (P6 a b c d e)
  P4 : Bool → Bool → Bool → Bool → Bool
  P4 a b c d = allB (P5 a b c d)
  P3 : Bool → Bool → Bool → Bool
  P3 a b c = allB (P4 a b c)
  P2 : Bool → Bool → Bool
  P2 a b = allB (P3 a b)
  P1 : Bool → Bool
  P1 a = allB (P2 a)

-- The parity heart: the xor of all six constraint sums is false, every cell cancelling.
mermin-parity-core : (a b c d e f g h i : Bool) → MerminSum a b c d e f g h i ≡ false
mermin-parity-core a b c d e f g h i = ==B-sound (allB-sound (P9 a b c d e f g h) (allB-sound (P8 a b c d e f g) (allB-sound (P7 a b c d e f)
  (allB-sound (P6 a b c d e) (allB-sound (P5 a b c d) (allB-sound (P4 a b c) (allB-sound (P3 a b) (allB-sound (P2 a) (allB-sound P1 refl a) b) c) d) e) f) g) h) i)
  where open Mermin

Square : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Set
Square a b c d e f g h i =
  ((a ⊕ (b ⊕ c)) ≡ false) × ((d ⊕ (e ⊕ f)) ≡ false) × ((g ⊕ (h ⊕ i)) ≡ false) ×
  ((a ⊕ (d ⊕ g)) ≡ false) × ((b ⊕ (e ⊕ h)) ≡ false) × ((c ⊕ (f ⊕ i)) ≡ true)

-- THE MERMIN–PERES MAGIC SQUARE HAS NO VALUATION.
mermin-square-no-valuation : (a b c d e f g h i : Bool) → ¬ Square a b c d e f g h i
mermin-square-no-valuation a b c d e f g h i (r1 , r2 , r3 , c1 , c2 , c3) =
  true≢false (trans (sym sum-true) (mermin-parity-core a b c d e f g h i))
  where
  sum-true : MerminSum a b c d e f g h i ≡ true
  sum-true rewrite r1 | r2 | r3 | c1 | c2 | c3 = refl

GhzSum : Bool → Bool → Bool → Bool → Bool → Bool → Bool
GhzSum x1 x2 x3 y1 y2 y3 = (x1 ⊕ (x2 ⊕ x3)) ⊕ ((x1 ⊕ (y2 ⊕ y3)) ⊕ ((y1 ⊕ (x2 ⊕ y3)) ⊕ (y1 ⊕ (y2 ⊕ x3))))

module Ghz where
  Q6 : Bool → Bool → Bool → Bool → Bool → Bool → Bool
  Q6 x1 x2 x3 y1 y2 y3 = GhzSum x1 x2 x3 y1 y2 y3 ==B false
  Q5 : Bool → Bool → Bool → Bool → Bool → Bool
  Q5 x1 x2 x3 y1 y2 = allB (Q6 x1 x2 x3 y1 y2)
  Q4 : Bool → Bool → Bool → Bool → Bool
  Q4 x1 x2 x3 y1 = allB (Q5 x1 x2 x3 y1)
  Q3 : Bool → Bool → Bool → Bool
  Q3 x1 x2 x3 = allB (Q4 x1 x2 x3)
  Q2 : Bool → Bool → Bool
  Q2 x1 x2 = allB (Q3 x1 x2)
  Q1 : Bool → Bool
  Q1 x1 = allB (Q2 x1)

ghz-parity-core : (x1 x2 x3 y1 y2 y3 : Bool) → GhzSum x1 x2 x3 y1 y2 y3 ≡ false
ghz-parity-core x1 x2 x3 y1 y2 y3 = ==B-sound (allB-sound (Q6 x1 x2 x3 y1 y2) (allB-sound (Q5 x1 x2 x3 y1) (allB-sound (Q4 x1 x2 x3)
  (allB-sound (Q3 x1 x2) (allB-sound (Q2 x1) (allB-sound Q1 refl x1) x2) x3) y1) y2) y3)
  where open Ghz

GHZ : Bool → Bool → Bool → Bool → Bool → Bool → Set
GHZ x1 x2 x3 y1 y2 y3 = ((x1 ⊕ (x2 ⊕ x3)) ≡ false) × ((x1 ⊕ (y2 ⊕ y3)) ≡ true) × ((y1 ⊕ (x2 ⊕ y3)) ≡ true) × ((y1 ⊕ (y2 ⊕ x3)) ≡ true)

-- GHZ, ALL-VERSUS-NOTHING.
ghz-no-valuation : (x1 x2 x3 y1 y2 y3 : Bool) → ¬ GHZ x1 x2 x3 y1 y2 y3
ghz-no-valuation x1 x2 x3 y1 y2 y3 (h1 , h2 , h3 , h4) = true≢false (trans (sym sum-true) (ghz-parity-core x1 x2 x3 y1 y2 y3))
  where
  sum-true : GhzSum x1 x2 x3 y1 y2 y3 ≡ true
  sum-true rewrite h1 | h2 | h3 | h4 = refl
