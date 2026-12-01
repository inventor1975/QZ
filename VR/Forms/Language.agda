-- VR.Forms.Language — VR-Forms Stage 1: the two registers, formal terms, the ⌜·⌝ sign. Twin of
-- ../VR/VRCycle/VR/Forms/Language.lean (shallow embedding: a formal term is a description string plus a register
-- marker; ⌜·⌝ is the mode of consideration, not an operation). Strings: Agda's builtin String (no stdlib) — a
-- builtin type with primitive equality, trusted by --safe as Lean trusts its String.
module VR.Forms.Language where

open import Prelude.Base
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String using (primStringEquality)
import Agda.Builtin.Bool as BB

toBool : BB.Bool → Bool
toBool BB.true = true
toBool BB.false = false

strEq : String → String → Bool
strEq s s' = toBool (primStringEquality s s')

-- The two registers (§II.2, Definition II.1).
data Register : Set where
  operational formal : Register

-- A formal term (§II.3, Definition II.2): a description and its register. Principle of forms (§II.4): every
-- record is one — no side conditions.
record FormalTerm : Set where
  constructor mkFT
  field
    description : String
    register : Register
open FormalTerm public

-- ⌜τ⌝: the term τ read in the formal register.
⌜_⌝ : String → FormalTerm
⌜ s ⌝ = mkFT s formal

regEq : Register → Register → Bool
regEq operational operational = true
regEq formal formal = true
regEq operational formal = false
regEq formal operational = false

-- Boolean equality of formal terms (by the builtin string test; used only for classification by description).
ftEq : FormalTerm → FormalTerm → Bool
ftEq (mkFT d r) (mkFT d' r') = strEq d d' && regEq r r'
