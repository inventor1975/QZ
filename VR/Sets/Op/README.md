# VR/Sets/Op

The operational set universe (VR-Sets, Brouwer edition). Lean: ../VR/VRCycle/VR/SetsOp/ — all 12 files ported
(Pointed, Builder, Closure, Omega, Extensionality, Congruence, Becoming, Describable, Schemas, Grounded, Power, AFA).

Agda differences (findings, not cosmetics):
- identity is the COINDUCTIVE greatest bisimulation `Bisim` (`--guardedness`); Lean's `∃ R` over relations is a Prop
  only by impredicativity. `equiv-iff-rel` proves the two agree.
- the power set climbs one universe: `powerset : OpSet ℓ → OpSet (lsuc ℓ)`; its law holds across levels.
- Separation by SMALL species `OpSet ℓ → Set ℓ`.
