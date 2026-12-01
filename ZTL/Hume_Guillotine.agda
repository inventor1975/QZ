-- ZTL.Hume_Guillotine — no ought from is, as a conservativity theorem. The descriptive axioms (an inhabited domain of
-- acts; Fact any predicate) do not constrain the normative predicate AT ALL: every descriptive model extends with ANY
-- ought-assignment, facts intact — so no contingent ought-sentence is entailed, in either direction. Add a bridge
-- (a premise that MENTIONS ought) and the derivation is bare modus ponens: the guillotine cuts exactly at the bridge.
-- Scope: per theory, these two schematic axioms. Twin of ../ZTL/lean/Hume_Guillotine.lean.
module ZTL.Hume_Guillotine where

open import Prelude.Base
open import Prelude.Level using (Σℓ; _,_; _×ℓ_)

-- A descriptive model: acts and their facts. No normative vocabulary.
record DescModel : Set₁ where
  field
    Act : Set
    Fact : Act → Set
    witness : Act
open DescModel public

-- A normed model: the same descriptive data PLUS an ought-predicate. No field links Fact to Ought.
record NormedModel : Set₁ where
  field
    NAct : Set
    NFact : NAct → Set
    Nwitness : NAct
    Ought : NAct → Set
open NormedModel public

-- THE CONSTRUCTION: any descriptive model extends with ANY ought-assignment whatsoever.
extend : (M : DescModel) → (Act M → Set) → NormedModel
extend M o = record { NAct = Act M ; NFact = Fact M ; Nwitness = witness M ; Ought = o }

-- Descriptive facts survive every normative extension, verbatim.
facts-preserved : (M : DescModel) (o : Act M → Set) (a : Act M) → NFact (extend M o) a ↔ Fact M a
facts-preserved M o a = mk↔ (λ h → h) (λ h → h)

-- NO OUGHT FROM IS: two models of the same descriptions disagree on every contingent ought-sentence.
-- Stated on the two extensions of M themselves, the facts-identity in the statement (2026-12-02, with the Lean twin).
ought-underdetermined : (M : DescModel) →
  Σ (Act M) (Ought (extend M (λ _ → ⊤))) ×ℓ ¬ Σ (Act M) (Ought (extend M (λ _ → ⊥)))
    ×ℓ ((o : Act M → Set) (a : Act M) → NFact (extend M o) a ↔ Fact M a)
ought-underdetermined M = (witness M , tt) , (λ p → Prelude.Base.snd p) , (λ o a → mk↔ (λ h → h) (λ h → h))

-- THE BRIDGE, AND ONLY THE BRIDGE: with a premise mentioning ought, bare modus ponens.
bridge-delivers : (N : NormedModel) → ((a : NAct N) → NFact N a → Ought N a) → (a : NAct N) → NFact N a → Ought N a
bridge-delivers N bridge a h = bridge a h

-- And the bridge is NECESSARY: the same facts coexist with the opposite norms.
bridge-necessary : (M : DescModel) →
  ((a : Act M) → Ought (extend M (λ _ → ⊤)) a) ×ℓ ((a : Act M) → ¬ Ought (extend M (λ _ → ⊥)) a)
bridge-necessary M = (λ _ → tt) , (λ _ h → h)
