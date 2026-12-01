{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Bridge — Stage N4: the bridge to the carrier, and what it FORGETS.
-- Twin of ../VR/VRCycle/VR/SetsNaive/Bridge.lean. Every term is an operational set through its EARNED memberships
-- (the T-graph); an earned membership is an operational one. The price: the clean ∅ E = {x : ¬⊤} and the dirty
-- D = {x : R∈R} are ONE OpSet, yet "has no members" is earned for E and quarantined for D (carrier-forgets-mark).
module VR.Sets.Naive.Bridge where

open import Prelude.Base hiding (all)
open import Prelude.Level using (lzero; _,_)
open import VR.Sets.Op.Pointed using (OpSet; opset; Equiv; Mem; equiv-refl; bisim-of-rel; IsBisim)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground

-- The T-graph of a term: the closed terms, an edge a → b iff a ∈ b is earned.
tGraph : Tm → OpSet lzero
tGraph t = opset Tm (λ a b → Val true (mem a b)) t

-- An earned membership is an operational membership.
mem-to-op : {a t : Tm} → Val true (mem a t) → Mem (tGraph a) (tGraph t)
mem-to-op {a} h = a , h , equiv-refl (tGraph a)

E D Empt : Tm
E = abs (neg top)                       -- the clean empty set
D = abs (mem R R)                       -- a dirty set: every membership rests on Russell's cell
Empt = abs (all (neg (mem x0 (var 1)))) -- the set of the empty sets {y : ∀z ¬ z∈y}

E-no-member : (a : Tm) → ¬ Val true (mem a E)
E-no-member a (memT (negT ()))

D-no-member : (a : Tm) → ¬ Val true (mem a D)
D-no-member a (memT h) = russell-quarantine true h

-- E and D are the SAME operational set.
E-equiv-D : Equiv (tGraph E) (tGraph D)
E-equiv-D = bisim-of-rel {x = tGraph E} {tGraph D} {R = λ x y → (x ≡ E) × (y ≡ D)} hR (refl , refl)
  where
  hR : IsBisim (tGraph E) (tGraph D) (λ x y → (x ≡ E) × (y ≡ D))
  hR .E .D (refl , refl) = (λ a' h → ⊥-elim (E-no-member a' h)) , (λ b' h → ⊥-elim (D-no-member b' h))

-- E is EARNED to be empty …
E-in-Empt : Val true (mem E Empt)
E-in-Empt = memT (allT (λ _ _ → negT (memF (negF top))))

-- … D's emptiness is QUARANTINED.
D-Empt-quarantine : (b : Bool) → ¬ Val b (mem D Empt)
D-Empt-quarantine true (memT (allT f)) with f E refl
... | negT (memF h) = russell-quarantine false h
D-Empt-quarantine false (memF (allF c _ (negF (memT h)))) = russell-quarantine true h

-- THE TWO-VALUED CARRIER FORGETS THE MARK.
carrier-forgets-mark : Equiv (tGraph E) (tGraph D) × Val true (mem E Empt) × ((b : Bool) → ¬ Val b (mem D Empt))
carrier-forgets-mark = E-equiv-D , E-in-Empt , D-Empt-quarantine
