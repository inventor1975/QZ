{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Strength — Stage N6: TOTAL cleanliness is trivial. The dirty probe D = {x : R∈R} is the bottom of
-- information: a set deciding D decides every object the same way (∅ or V); every nontrivial set is dirty at D.
-- Strength must be measured relative to CLEAN probes. Twin of ../VR/VRCycle/VR/SetsNaive/Strength.lean.
module VR.Sets.Naive.Strength where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D; Empt; D-no-member; E-in-Empt)
open import VR.Sets.Naive.Ext

D-no-value : (a : Tm) (b : Bool) → ¬ Val b (mem a D)
D-no-value a true h = D-no-member a h
D-no-value a false (memF h) = russell-quarantine false h

D-closed : Cl D
D-closed = refl

-- THE DIRTY PROBE IS THE BOTTOM OF INFORMATION: what is grounded about D is grounded, the same way, about every object.
D-bottom : {t : Tm} → Cl t → (χ : Fm) (b : Bool) → Val b (inst χ D) → Val b (inst χ t)
D-bottom {t} ht χ b = indiscernible hρ H (refl , refl) χ b
  where
  hρ : Inert (λ x y → (x ≡ D) × (y ≡ t))
  hρ .D .t (refl , refl) k c = Cl-subst D-closed k c , Cl-subst ht k c
  H : Ext (λ x y → (x ≡ D) × (y ≡ t))
  H .D .t (refl , refl) a a' _ b hv = ⊥-elim (D-no-value a b hv)

inst-mem-closed : {X : Tm} → Cl X → (t : Tm) → inst (mem x0 X) t ≡ mem t X
inst-mem-closed hX t = cong (mem t) (Cl-subst hX 0 t)

-- TOTAL CLEANLINESS IS TRIVIAL: deciding D means deciding every object the same way.
total-trivial : {X : Tm} → Cl X → (b : Bool) → Val b (mem D X) → (t : Tm) → Cl t → Val b (mem t X)
total-trivial {X} hX b h t ht =
  subst (Val b) (inst-mem-closed hX t) (D-bottom ht (mem x0 X) b (subst (Val b) (sym (inst-mem-closed hX D)) h))

-- EVERY NONTRIVIAL NAIVE SET IS QUARANTINED AT THE DIRTY PROBE.
nontrivial-dirty-at-D : {X s t : Tm} → Cl X → Cl s → Cl t → Val true (mem s X) → Val false (mem t X) → (b : Bool) → ¬ Val b (mem D X)
nontrivial-dirty-at-D {t = t} hX hs ht hin hout true h = consistent (total-trivial hX true h t ht) hout
nontrivial-dirty-at-D {s = s} hX hs ht hin hout false h = consistent (total-trivial hX false h s hs) hin

Empt-closed : Cl Empt
Empt-closed = refl

-- V is earned NOT empty (E is in it).
V-not-in-Empt : Val false (mem VSet Empt)
V-not-in-Empt = memF (allF E refl (negF (memT top)))

-- The set of empty sets is nontrivial, hence dirty at D — from the general theorem.
Empt-dirty-at-D : (b : Bool) → ¬ Val b (mem D Empt)
Empt-dirty-at-D b = nontrivial-dirty-at-D {s = E} {t = VSet} Empt-closed refl refl E-in-Empt V-not-in-Empt b
