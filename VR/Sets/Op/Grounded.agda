{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Grounded — groundedness is a property of the SET (respects ≈) and hereditary.
-- Twin of ../VR/VRCycle/VR/SetsOp/Grounded.lean.
module VR.Sets.Op.Grounded where

open import Prelude.Level
open import VR.Sets.Op.Pointed

-- Accessibility transports along the (coinductive) bisimulation.
acc-bisim : {a b : Level} {x : OpSet a} {y : OpSet b} {u : V x} {v : V y} → Bisim x y u v → Acc (E x) u → Acc (E y) v
acc-bisim {x = x} {y} {u} {v} h (acc f) = acc g
  where
  g : (v' : V y) → E y v' v → Acc (E y) v'
  g v' hv' with bwd h v' hv'
  ... | u' , hu' , h' = acc-bisim h' (f u' hu')

-- Lean's form: along any bisimulation relation R.
acc-bisim-rel : {a b r : Level} {x : OpSet a} {y : OpSet b} {R : V x → V y → Set r} → IsBisim x y R →
  (u : V x) → Acc (E x) u → (v : V y) → R u v → Acc (E y) v
acc-bisim-rel {x = x} {y} {R} hbi u hacc v r = acc-bisim {x = x} {y} (bisim-of-rel {x = x} {y} {R} hbi {u} {v} r) hacc

isGrounded-congr : {a b : Level} {x : OpSet a} {y : OpSet b} → Equiv x y → IsGrounded x → IsGrounded y
isGrounded-congr = acc-bisim

-- Groundedness is a property of the set, not of the graph presenting it.
isGrounded-iff : {a b : Level} {x : OpSet a} {y : OpSet b} → Equiv x y → IsGrounded x ↔ℓ IsGrounded y
isGrounded-iff h = mk↔ℓ (isGrounded-congr h) (isGrounded-congr (equiv-symm h))

-- ZFC-mode is hereditary: a member of a grounded set is grounded.
mem-grounded : {a b : Level} {x : OpSet a} {z : OpSet b} → IsGrounded x → Mem z x → IsGrounded z
mem-grounded (acc f) (u , hu , hzu) = isGrounded-congr (equiv-symm hzu) (f u hu)
