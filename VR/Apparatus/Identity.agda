-- VR.Apparatus.Identity — how objects are identified in a usage context: AsPoint (predicate-wrapping over a
-- substrate type) or AsReference (identity as position in a membership graph). A usage indicator, not a type
-- property. Twin of ../VR/VRCycle/VR/Apparatus/Identity.lean (PLAN.md Finding B).
module VR.Apparatus.Identity where

open import Prelude.Base

data IdentityNature : Set where
  AsPoint AsReference : IdentityNature

AsPoint-ne-AsReference : ¬ (AsPoint ≡ AsReference)
AsPoint-ne-AsReference ()
