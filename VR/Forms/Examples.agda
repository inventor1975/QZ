{-# OPTIONS --guardedness #-}
-- VR.Forms.Examples — Parts V–VII: non-realisable formal terms and a mixed formula. Twin of
-- ../VR/VRCycle/VR/Forms/Examples.lean. Non-realisability is metatheoretic: the closed world sends them to ⊥.
module VR.Forms.Examples where

open import Prelude.Level
open import VR.Forms.Language
open import VR.Forms.Realisability
open import VR.Sets.Op.Pointed using (Mem)
open import VR.Sets.Op.Omega using (vn; omega; empty-mem-omega)

not-isRealisable-Russell : ¬ℓ (isRealisable ⌜ "Russell_class" ⌝)
not-isRealisable-Russell h = h

not-isRealisable-Vitali : ¬ℓ (isRealisable ⌜ "Vitali" ⌝)
not-isRealisable-Vitali h = h

not-isRealisable-classical-R : ¬ℓ (isRealisable ⌜ "classical_R" ⌝)
not-isRealisable-classical-R h = h

not-isRealisable-classical-powerset-N : ¬ℓ (isRealisable ⌜ "classical_powerset_N" ⌝)
not-isRealisable-classical-powerset-N h = h

-- §VII.2 positive mixed formula: the operational ω contains ∅, and ⌜ω⌝ has an operational correlate.
mixed-omega-two-register : Mem (vn 0) omega ×ℓ isRealisable ⌜ "omega" ⌝
mixed-omega-two-register = empty-mem-omega , isRealisable-omega
