# VR/Sets/Naive

Naive sets on ZTL ground. VR imports ZTL here (ZTL.Values, in Identity and Curry) and in VR/ZTL (Part II: SetsOp raised onto ZTL).
Lean: ../VR/VRCycle/VR/SetsNaive/ — all 19 files ported (N1–N18b).

Agda differences: the named language (`Named`, `Realise`) and the passport (`FixPt`) live in Set₁; IntensionalStrong's
StrEq quantifies over small valuations, and `strEq-lift` (finite support) recovers every level — Lean's impredicative
quantifier is eliminated. Constructors are prefixed per language: n (Named), e (Levels), c (Curry), i (Intensional).
