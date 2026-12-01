{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Leak — Stage N7: the unbounded ∀ imports the dirt. A = {x : x∈Empt ∧ ¬ x∈Empt} has no member, is
-- clean at every decided probe, yet "A is empty" is quarantined — in the LAZY register (grounds cells, does not judge
-- claims). Twin of ../VR/VRCycle/VR/SetsNaive/Leak.lean.
module VR.Sets.Naive.Leak where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D; Empt; E-in-Empt)
open import VR.Sets.Naive.Strength

A : Tm
A = abs (and (mem x0 Empt) (neg (mem x0 Empt)))

A-inst : (c : Tm) → inst (and (mem x0 Empt) (neg (mem x0 Empt))) c ≡ and (mem c Empt) (neg (mem c Empt))
A-inst c = refl

A-no-member : (c : Tm) → ¬ Val true (mem c A)
A-no-member c (memT (andT h1 (negT h2))) = consistent h1 h2

-- Where c∈Empt is decided, c∈A is earned FALSE.
A-clean-where-decided : {c : Tm} {b : Bool} → Val b (mem c Empt) → Val false (mem c A)
A-clean-where-decided {b = true} h = memF (andFr (negF h))
A-clean-where-decided {b = false} h = memF (andFl h)

E-in-A-false : Val false (mem E A)
E-in-A-false = A-clean-where-decided E-in-Empt

V-in-A-false : Val false (mem VSet A)
V-in-A-false = A-clean-where-decided V-not-in-Empt

-- … but at the dirty probe D∈A is quarantined.
A-dirty-at-D : (b : Bool) → ¬ Val b (mem D A)
A-dirty-at-D true h = A-no-member D h
A-dirty-at-D false (memF (andFl h)) = Empt-dirty-at-D false h
A-dirty-at-D false (memF (andFr (negF h))) = Empt-dirty-at-D true h

A-closed : Cl A
A-closed = refl

-- THE LEAK: A has no member and is clean at every decided probe, yet "A is empty" is quarantined.
A-emptiness-quarantine : (b : Bool) → ¬ Val b (mem A Empt)
A-emptiness-quarantine true (memT (allT f)) with f D D-closed
... | negT hD = A-dirty-at-D false hD
A-emptiness-quarantine false (memF (allF c _ (negF h))) = A-no-member c h
