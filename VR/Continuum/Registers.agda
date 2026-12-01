-- VR.Continuum.Registers — the register gap, unconditional: the countable register of performed acts (nodes)
-- cannot exhaust the becoming register (branches). Twin of ../VR/VRCycle/VR/Continuum/Registers.lean.
module VR.Continuum.Registers where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Continuum.Spread
open import VR.Continuum.Branch

no-node-surjection : ¬ Σ (List Bool → Branch) (λ f → (b : Branch) → Σ (List Bool) (λ s → f s ≡ b))
no-node-surjection (f , hf) = branches-not-enumerable ((λ n → f (decodeNode n)) ,
  λ α → encodeNode (fst (hf α)) , trans (cong f (decodeNode-encodeNode (fst (hf α)))) (snd (hf α)))
