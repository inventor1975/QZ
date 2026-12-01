-- ZTL.ZEps — Hilbert's ε beside Russell's ι: ε always picks, and its pick denotes iff something satisfies the predicate.
-- Twin of ../ZTL/lean/ZEps.lean (Logik2, 2026-11-28).
module ZTL.ZEps where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Collections.Indisc
open import ZTL.ZDesc using (Ebang; theIota; pOnlyG0; pEmpty; pTwo)

epsB : Bool → Bool → Bool → Indiv
epsB true true true = g0
epsB true true false = g0
epsB true false true = g0
epsB true false false = g0
epsB false true true = g1
epsB false true false = g1
epsB false false true = g2
epsB false false false = m1

theEps : (Indiv → Bool) → Indiv
theEps p = epsB (p g0) (p g1) (p g2)

existsB : (Indiv → Bool) → Bool
existsB p = p g0 || p g1 || p g2

denotesB : Indiv → Bool
denotesB g0 = true
denotesB g1 = true
denotesB g2 = true
denotesB m1 = false
denotesB m2 = false

eps-denotes-iff-exists : (p : Indiv → Bool) → denotesB (theEps p) ≡ existsB p
eps-denotes-iff-exists p with p g0 | p g1 | p g2
... | true | true | true = refl
... | true | true | false = refl
... | true | false | true = refl
... | true | false | false = refl
... | false | true | true = refl
... | false | true | false = refl
... | false | false | true = refl
... | false | false | false = refl

eps-empty-marked : (theEps pEmpty ≡ m1) × (Ebang (theEps pEmpty) ≡ Z)
eps-empty-marked = refl , refl

eps-witness-denotes : (theEps pOnlyG0 ≡ g0) × (Ebang (theEps pOnlyG0) ≡ T)
eps-witness-denotes = refl , refl

iota-eps-split : (theIota pTwo ≡ m1) × (theEps pTwo ≡ g0)
iota-eps-split = refl , refl

eps-axiom-instance : pTwo g0 ≡ true → pTwo (theEps pTwo) ≡ true
eps-axiom-instance _ = refl
