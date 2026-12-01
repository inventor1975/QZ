-- VR.Apparatus.InterMorphism — a map between pre-set types is an inter-apparatus morphism when it preserves the
-- equivalences (so it descends to the quotients). Twin of ../VR/VRCycle/VR/Apparatus/InterMorphism.lean.
module VR.Apparatus.InterMorphism where

open import Prelude.Base
open import VR.Apparatus.Reference

InterApparatusMorphism : {Q1 Q2 : Set} (S1 : Setoid Q1) (S2 : Setoid Q2) → (Q1 → Q2) → Set
InterApparatusMorphism S1 S2 f = (x y : _) → _≈_ S1 x y → _≈_ S2 (f x) (f y)

InterApparatusMorphism-compose : {Q1 Q2 Q3 : Set} {S1 : Setoid Q1} {S2 : Setoid Q2} {S3 : Setoid Q3} {f : Q1 → Q2} {g : Q2 → Q3} →
  InterApparatusMorphism S1 S2 f → InterApparatusMorphism S2 S3 g → InterApparatusMorphism S1 S3 (λ x → g (f x))
InterApparatusMorphism-compose {f = f} hf hg x y hxy = hg (f x) (f y) (hf x y hxy)
