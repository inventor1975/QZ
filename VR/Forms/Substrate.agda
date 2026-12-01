{-# OPTIONS --guardedness #-}
-- VR.Forms.Substrate — the substrate thesis (Stage 6), over OpSet: every operand and result carries operational
-- substrate — an operational set its own identity bisimulation, a formal term its inscription.
-- Twin of ../VR/VRCycle/VR/Forms/Substrate.lean. Carrier lives in Set₁ (it holds OpSet lzero).
module VR.Forms.Substrate where

open import Prelude.Base using (⊤; tt; _×_; _,_)
open import Prelude.Level using (lzero)
open import VR.Forms.Language
open import VR.Sets.Op.Pointed using (OpSet; Equiv; equiv-refl; empty)
open import VR.Sets.Op.Omega using (omega)

data Carrier : Set₁ where
  obj : OpSet lzero → Carrier
  term : FormalTerm → Carrier

Operational : Carrier → Set
Operational (obj a) = Equiv a a
Operational (term _) = ⊤

-- TOTALITY of the operational substrate.
operational-total : (c : Carrier) → Operational c
operational-total (obj a) = equiv-refl a
operational-total (term _) = tt

-- The empty set — the limit case — carries operational substrate.
operational-empty : Operational (obj empty)
operational-empty = equiv-refl _

-- Both registers of ω carry operational substrate.
omega-substrate : Operational (obj omega) × Operational (term ⌜ "omega" ⌝)
omega-substrate = equiv-refl _ , tt
