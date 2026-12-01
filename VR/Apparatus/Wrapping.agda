-- VR.Apparatus.Wrapping — the predicate-wrapping marker: a substrate type T with a predicate P selecting the
-- operational sub-collection; its identity nature is AsPoint. Twin of ../VR/VRCycle/VR/Apparatus/Wrapping.lean.
-- Level-polymorphic (VR.Apparatus.FormsIntegration wraps isRealisable : FormalTerm → Set₁).
module VR.Apparatus.Wrapping where

open import Prelude.Base
open import VR.Apparatus.Identity

-- A marker (Lean: a Prop-class with no fields).
record PredicateOperationality {a p : Level} (T : Set a) (P : T → Set p) : Set where
  constructor mkPO

identityNature : {a p : Level} {T : Set a} {P : T → Set p} → PredicateOperationality T P → IdentityNature
identityNature _ = AsPoint
