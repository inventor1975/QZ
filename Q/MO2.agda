-- Q.MO2 — QZ, the classes of the three theorems are not empty, and the conditions bite.
-- MO2 (ZTL.QuantumWitness.Q: ⊥, ⊤ and two contexts {a, a'}, {b, b'}; non-distributive) is a lattice of Q.Bridge:
--   mo2            : NLat Q
-- so Q.Bridge, Q.Stable and Q.Range all speak about the smallest quantum lattice. On it:
--   mo2-no-split   : the state a does not split along b      (two questions that cannot be asked together)
--   mo2-split      : the state ⊤ splits along b              (nothing asked: one context)
--   half, qubit    : the degrees 0, ½, 1 form a Scale, and "one qubit prepared up along Z" (a sure, a' impossible,
--                    b and b' one half each) is a probability on MO2 in the sense of Q.Range
--   fréchet-fails-across : there P(a ∧ b) = 0 although P(a) + P(b) − 1 = ½, and P(a' ∨ b) = 1 although
--                    P(a') + P(b) = ½ — the two classical bounds that order does not give are both false.
--   qubitCount     : the same qubit counted out of two (a: 2, b: 1) is a Count in the sense of Q.Count, so the class
--                    of Q.Count is not empty either.
-- Twin of the witnesses in research/qz: QZ3.mo2, QZ4.mo2_no_split, QZ4.mo2_split, QZ5.half, QZ5.qubit,
-- QZ5.frechet_fails_across, QZ6.qubitCount (2026-11-27). Lean's `decide` over the six elements is here one Boolean table per fact,
-- checked by `refl`, and unfolded by allQ-sound. Arrows: Q imports ZTL; ZTL never imports Q. Written with AI.
module Q.MO2 where

open import Prelude.Base
open import ZTL.QuantumWitness
open import Q.Bridge using (NLat)
import Q.Stable
import Q.Range
import Q.Count
open import Prelude.Nat using (_+_; z≤n; s≤s) renaming (_≤_ to _≤ℕ_)

-- reading a Boolean table of two or three variables
all2-sound : (p : Q → Q → Bool) → allQ (λ x → allQ (λ y → p x y)) ≡ true → (x y : Q) → p x y ≡ true
all2-sound p h x y = allQ-sound (λ y → p x y) (allQ-sound (λ x → allQ (λ y → p x y)) h x) y

all3-sound : (p : Q → Q → Q → Bool) → allQ (λ x → allQ (λ y → allQ (λ z → p x y z))) ≡ true →
  (x y z : Q) → p x y z ≡ true
all3-sound p h x y z =
  allQ-sound (λ z → p x y z) (all2-sound (λ x y → allQ (λ z → p x y z)) h x y) z

imp1 : (x z : Bool) → (not x || z) ≡ true → x ≡ true → z ≡ true
imp1 true z h _ = h
imp1 false z _ ()

imp2 : (x y z : Bool) → (not x || (not y || z)) ≡ true → x ≡ true → y ≡ true → z ≡ true
imp2 true true z h _ _ = h
imp2 true false z _ _ ()
imp2 false y z _ ()

nope : {C : Set} → false ≡ true → C
nope ()

-- MO2 meets every requirement of Q.Bridge.
mo2 : NLat Q
mo2 = record
  { _≤_ = λ x y → leq x y ≡ true
  ; meet = meet
  ; join = join
  ; ng = neg
  ; tp = top
  ; bt = bot
  ; le-trans = λ {x} {y} {z} → imp2 (leq x y) (leq y z) (leq x z)
      (all3-sound (λ x y z → not (leq x y) || (not (leq y z) || leq x z)) refl x y z)
  ; meet-le-l = all2-sound (λ x y → leq (meet x y) x) refl
  ; meet-le-r = all2-sound (λ x y → leq (meet x y) y) refl
  ; le-meet = λ {s} {x} {y} → imp2 (leq s x) (leq s y) (leq s (meet x y))
      (all3-sound (λ s x y → not (leq s x) || (not (leq s y) || leq s (meet x y))) refl s x y)
  ; le-join-l = all2-sound (λ x y → leq x (join x y)) refl
  ; le-join-r = all2-sound (λ x y → leq y (join x y)) refl
  ; join-le = λ {x} {y} {z} → imp2 (leq x z) (leq y z) (leq (join x y) z)
      (all3-sound (λ x y z → not (leq x z) || (not (leq y z) || leq (join x y) z)) refl x y z)
  ; anti = λ {x} {y} → imp1 (leq x y) (leq (neg y) (neg x))
      (all2-sound (λ x y → not (leq x y) || leq (neg y) (neg x)) refl x y)
  ; le-nn = allQ-sound (λ x → leq x (neg (neg x))) refl
  ; le-top = allQ-sound (λ s → leq s top) refl
  ; le-neg-bot = allQ-sound (λ s → leq s (neg bot)) refl
  }

open Q.Stable.Stable mo2 using (Splits)

-- In MO2 the state a does not split along b: the two questions cannot be asked together.
mo2-no-split : ¬ (Splits a (b ∷ []))
mo2-no-split h = nope (fst h)

-- …while with nothing asked the state ⊤ splits along b: one context.
mo2-split : Splits top (b ∷ [])
mo2-split = refl , tt , tt

-- The three degrees that occur: 0, ½, 1.
data H : Set where
  o h i : H

hle : H → H → Bool
hle o _ = true
hle h o = false
hle h h = true
hle h i = true
hle i o = false
hle i h = false
hle i i = true

hco : H → H
hco o = i
hco h = h
hco i = o

hmn hmx : H → H → H
hmn x y = if hle x y then x else y
hmx x y = if hle x y then y else x

allH : (H → Bool) → Bool
allH p = p o && p h && p i

allH-sound : (p : H → Bool) → allH p ≡ true → (x : H) → p x ≡ true
allH-sound p k o = and-l {p o} k
allH-sound p k h = and-l {p h} (and-r {p o} k)
allH-sound p k i = and-r {p h} (and-r {p o} k)

allH2-sound : (p : H → H → Bool) → allH (λ x → allH (λ y → p x y)) ≡ true → (x y : H) → p x y ≡ true
allH2-sound p k x y = allH-sound (λ y → p x y) (allH-sound (λ x → allH (λ y → p x y)) k x) y

allH3-sound : (p : H → H → H → Bool) → allH (λ x → allH (λ y → allH (λ z → p x y z))) ≡ true →
  (x y z : H) → p x y z ≡ true
allH3-sound p k x y z = allH-sound (λ z → p x y z) (allH2-sound (λ x y → allH (λ z → p x y z)) k x y) z

half : Q.Range.Scale H
half = record
  { _⊑_ = λ x y → hle x y ≡ true
  ; zr = o
  ; on = i
  ; co = hco
  ; mn = hmn
  ; mx = hmx
  ; ⊑-trans = λ {x} {y} {z} → imp2 (hle x y) (hle y z) (hle x z)
      (allH3-sound (λ x y z → not (hle x y) || (not (hle y z) || hle x z)) refl x y z)
  ; co-anti = λ {x} {y} → imp1 (hle x y) (hle (hco y) (hco x))
      (allH2-sound (λ x y → not (hle x y) || hle (hco y) (hco x)) refl x y)
  ; ⊑-mn = λ {p} {x} {y} → imp2 (hle p x) (hle p y) (hle p (hmn x y))
      (allH3-sound (λ p x y → not (hle p x) || (not (hle p y) || hle p (hmn x y))) refl p x y)
  ; mx-⊑ = λ {p} {x} {y} → imp2 (hle x p) (hle y p) (hle (hmx x y) p)
      (allH3-sound (λ p x y → not (hle x p) || (not (hle y p) || hle (hmx x y) p)) refl p x y)
  ; ⊑-zero-of = λ p → imp1 (hle i (hco p)) (hle p o) (allH-sound (λ p → not (hle i (hco p)) || hle p o) refl p)
  }

-- the Born probabilities of one qubit prepared "up along Z": a sure, a' impossible, b and b' one half each
born : Q → H
born bot = o
born top = i
born a = i
born a' = o
born b = h
born b' = h

open Q.Range.Range mo2 half using (Prob)

qubit : Prob
qubit = record
  { μ = born
  ; mono = λ {x} {y} → imp1 (leq x y) (hle (born x) (born y))
      (all2-sound (λ x y → not (leq x y) || hle (born x) (born y)) refl x y)
  ; neg-le = allQ-sound (λ x → hle (born (neg x)) (hco (born x))) refl
  ; neg-ge = allQ-sound (λ x → hle (hco (born x)) (born (neg x))) refl
  ; zero-le = allQ-sound (λ x → hle o (born x)) refl
  ; le-one = allQ-sound (λ x → hle (born x) i) refl
  ; top-ge = refl
  ; bot-le = refl
  }

-- On that qubit the two classical bounds that order does NOT give are both false.
fréchet-fails-across :
  (born (meet a b) ≡ o) × (born a ≡ i) × (born b ≡ h) × (born (join a' b) ≡ i) × (born a' ≡ o)
fréchet-fails-across = refl , refl , refl , refl , refl

-- The qubit counted out of two: ⊤ 2, a 2, a' 0, b 1, b' 1, ⊥ 0.
twice : Q → ℕ
twice bot = 0
twice top = 2
twice a = 2
twice a' = 0
twice b = 1
twice b' = 1

leN : ℕ → ℕ → Bool
leN zero _ = true
leN (suc m) zero = false
leN (suc m) (suc n) = leN m n

leN-sound : (m n : ℕ) → leN m n ≡ true → m ≤ℕ n
leN-sound zero n _ = z≤n
leN-sound (suc m) zero ()
leN-sound (suc m) (suc n) e = s≤s (leN-sound m n e)

eqN-sound : (m n : ℕ) → eqN m n ≡ true → m ≡ n
eqN-sound zero zero _ = refl
eqN-sound zero (suc n) ()
eqN-sound (suc m) zero ()
eqN-sound (suc m) (suc n) e = cong suc (eqN-sound m n e)

imp3 : (x y w z : Bool) → (not x || (not y || (not w || z))) ≡ true → x ≡ true → y ≡ true → w ≡ true → z ≡ true
imp3 true true true z e _ _ _ = e
imp3 true true false z _ _ _ ()
imp3 true false w z _ _ ()
imp3 false y w z _ ()

open Q.Count.Counting mo2 using (Count)

-- MO2 with "a sure, b one half", counted out of two, is a Count: the class of Q.Count is not empty.
qubitCount : Count
qubitCount = record
  { c = twice
  ; mono = λ {x} {y} k → leN-sound (twice x) (twice y)
      (imp1 (leq x y) (leN (twice x) (twice y)) (all2-sound (λ x y → not (leq x y) || leN (twice x) (twice y)) refl x y) k)
  ; super = λ {u} {u'} {y} k1 k2 k3 → leN-sound (twice u + twice u') (twice y)
      (imp3 (leq u y) (leq u' y) (leq u (neg u')) (leN (twice u + twice u') (twice y))
        (all3-sound (λ u u' y → not (leq u y) || (not (leq u' y) || (not (leq u (neg u')) || leN (twice u + twice u') (twice y))))
          refl u u' y) k1 k2 k3)
  ; split = λ s x k → eqN-sound (twice s) (twice (meet s x) + twice (meet s (neg x)))
      (imp1 (leq s (join (meet s x) (meet s (neg x)))) (eqN (twice s) (twice (meet s x) + twice (meet s (neg x))))
        (all2-sound (λ s x → not (leq s (join (meet s x) (meet s (neg x)))) || eqN (twice s) (twice (meet s x) + twice (meet s (neg x))))
          refl s x) k)
  }
