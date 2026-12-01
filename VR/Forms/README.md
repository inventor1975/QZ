# VR/Forms

VR-Forms: two registers (operational / formal), formal terms, realisability, the translation π, and Theorem III.1
(conservativity) in three storeys. Lean: ../VR/VRCycle/VR/Forms/ — all 8 files ported.

Agda differences: formal terms carry Agda's builtin String (so Prelude.Base takes ℕ from Agda.Builtin.Nat);
realisability statements quantify over OpSet lzero and live in Set₁; in the comprehension storey lift/subst on
indices are defined by recursion (liftVar, substIdx) with characterisation lemmas matching Lean's if-forms.
