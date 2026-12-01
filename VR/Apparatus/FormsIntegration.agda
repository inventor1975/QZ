{-# OPTIONS --guardedness #-}
-- VR.Apparatus.FormsIntegration — VR-Forms read through the apparatus: (FormalTerm, isRealisable) and
-- (FormalTerm, translate-pi) are predicate-wrapping apparatus (identity AsPoint), and the VR-Forms transit pattern
-- IS a Mode B operation (specific ⟹ existential; the converse fails). Twin of
-- ../VR/VRCycle/VR/Apparatus/FormsIntegration.lean.
module VR.Apparatus.FormsIntegration where

open import Prelude.Base using (⊤; tt; _≡_; refl)
open import VR.Apparatus.Identity
open import VR.Apparatus.Wrapping
open import VR.Apparatus.ModeB
open import VR.Forms.Language
open import VR.Forms.Realisability
open import VR.Forms.Transit

-- A1: (FormalTerm, isRealisable) is a predicate-wrapping apparatus.
instPredicateOpFormalTerm : PredicateOperationality FormalTerm isRealisable
instPredicateOpFormalTerm = mkPO

formal-identityNature : identityNature instPredicateOpFormalTerm ≡ AsPoint
formal-identityNature = refl

-- A2: (FormalTerm, translate-pi) is a predicate-wrapping apparatus.
instPredicateOpTranslatePi : PredicateOperationality FormalTerm translate-pi
instPredicateOpTranslatePi = mkPO

-- B1: THE VR-FORMS TRANSIT PATTERN IS A MODE B OPERATION.
vr-forms-transit-isModeBOp : IsModeBOp translate-pi isRealisable (λ _ → ⊤) (λ t → t)
vr-forms-transit-isModeBOp t h _ = translate-implies-realisable t h
