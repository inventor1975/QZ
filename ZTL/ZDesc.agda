-- ZTL.ZDesc — free logic and definite descriptions, zero-trust. A non-denoting singular term gets the mark: an atomic
-- statement about it is Z, and the greedy lift propagates it — a free logic distinct from the negative (F), positive
-- (T) and supervaluational (gap) schools. Existence is EARNED SELF-IDENTITY (E!(t) := eqI t t, Quine); ιx.φ(x) denotes
-- the unique grounded satisfier, otherwise a marked reference. Excluded middle FAILS on a non-denoting atom (P ∨ ¬P = F),
-- where supervaluation makes it super-true. Twin of ../ZTL/lean/ZDesc.lean (on ZTL.Collections.Indisc = Lean's ZEq).
module ZTL.ZDesc where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Collections.Indisc

Ebang : Indiv → V
Ebang t = eqI t t

exists-is-self-identity : (t : Indiv) → Ebang t ≡ eqI t t
exists-is-self-identity _ = refl

grounded-exists : (Ebang g0 ≡ T) × (Ebang g1 ≡ T) × (Ebang g2 ≡ T)
grounded-exists = refl , refl , refl

-- Non-existence is Z, not a free F: ZTL marks the missing reference.
nonexist-marked : (Ebang m1 ≡ Z) × (Ebang m2 ≡ Z)
nonexist-marked = refl , refl

-- The definite description: the unique grounded individual with p, or a marked reference.
iotaOf : Bool → Bool → Bool → Indiv
iotaOf true false false = g0
iotaOf false true false = g1
iotaOf false false true = g2
iotaOf false false false = m1
iotaOf true true false = m1
iotaOf true false true = m1
iotaOf false true true = m1
iotaOf true true true = m1

theIota : (Indiv → Bool) → Indiv
theIota p = iotaOf (p g0) (p g1) (p g2)

pOnlyG0 pEmpty pTwo : Indiv → Bool
pOnlyG0 g0 = true
pOnlyG0 g1 = false
pOnlyG0 g2 = false
pOnlyG0 m1 = false
pOnlyG0 m2 = false
pEmpty g0 = false
pEmpty g1 = false
pEmpty g2 = false
pEmpty m1 = false
pEmpty m2 = false
pTwo g0 = true
pTwo g1 = true
pTwo g2 = false
pTwo m1 = false
pTwo m2 = false

-- A unique description denotes its satisfier, which then exists.
iota-unique-denotes : (theIota pOnlyG0 ≡ g0) × (Ebang (theIota pOnlyG0) ≡ T)
iota-unique-denotes = refl , refl

-- "The F" with no F is a non-denoting reference: marked, and Z.
iota-empty-marked : (theIota pEmpty ≡ m1) × (Ebang (theIota pEmpty) ≡ Z)
iota-empty-marked = refl , refl

-- "The F" with several F's is likewise non-denoting — uniqueness unearned.
iota-multiple-marked : Ebang (theIota pTwo) ≡ Z
iota-multiple-marked = refl

-- A generic grounded predicate, Z on a non-denoting reference.
baldOf : Indiv → V
baldOf x = if marked x then Z else decV (x ≟I g0) T F

-- EXCLUDED MIDDLE FAILS ON A NON-DENOTING ATOM.
lem-fails-nondenoting : zor (baldOf (theIota pEmpty)) (znot (baldOf (theIota pEmpty))) ≡ F
lem-fails-nondenoting = refl

-- Greedy propagation: joined to a guarded tautology, the mark evaporates in a compound.
mark-evaporates-in-compound : (baldOf (theIota pEmpty) ≡ Z) × (zor (baldOf (theIota pEmpty)) T ≡ T)
mark-evaporates-in-compound = refl , refl
