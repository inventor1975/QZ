-- ZTL.Cogito_Conservativity — no subject from thinking. Any thinking model extends with ANY ownership assignment, the
-- witnessed occurrence intact: a model where the witnessed thinking is owned and one where NOTHING is owned
-- (Lichtenberg: es denkt, nobody is home) — "ergo sum" is not entailed. "Sensus est, ergo EST" (the curator's
-- emendation) IS a theorem: the witness itself delivers that something occurs. Add the bridge "all thinking has a
-- bearer" and the sum follows by modus ponens; without it the ownerless world is a model.
-- Twin of ../ZTL/lean/Cogito_Conservativity.lean.
module ZTL.Cogito_Conservativity where

open import Prelude.Base
open import Prelude.Level using (Σℓ; _,_; _×ℓ_)

record ThoughtModel : Set₁ where
  field
    Event : Set
    Thinking : Event → Set
    witness : Event
    witness-thinks : Thinking witness
open ThoughtModel public

record BearerModel : Set₁ where
  field
    BEvent : Set
    BThinking : BEvent → Set
    Bwitness : BEvent
    Bwitness-thinks : BThinking Bwitness
    Owned : BEvent → Set
open BearerModel public

-- THE CONSTRUCTION: any thinking model extends with ANY ownership assignment.
extend : (M : ThoughtModel) → (Event M → Set) → BearerModel
extend M o = record { BEvent = Event M ; BThinking = Thinking M ; Bwitness = witness M ; Bwitness-thinks = witness-thinks M ; Owned = o }

thinking-preserved : (M : ThoughtModel) (o : Event M → Set) (e : Event M) → BThinking (extend M o) e ↔ Thinking M e
thinking-preserved M o e = mk↔ (λ h → h) (λ h → h)

-- NO SUBJECT FROM THINKING.
-- Stated on the two extensions of M themselves (2026-12-02, with the Lean twin).
bearer-underdetermined : (M : ThoughtModel) →
  Owned (extend M (λ _ → ⊤)) (witness M) ×ℓ ¬ Σ (Event M) (Owned (extend M (λ _ → ⊥)))
    ×ℓ ((o : Event M → Set) (e : Event M) → BThinking (extend M o) e ↔ Thinking M e)
bearer-underdetermined M = tt , (λ p → Prelude.Base.snd p) , (λ o e → mk↔ (λ h → h) (λ h → h))

-- SENSUS EST, ERGO EST: from a witnessed occurrence the existence of SOMETHING follows internally.
occurrence-exists : (M : ThoughtModel) → Σ (Event M) (Thinking M)
occurrence-exists M = witness M , witness-thinks M

-- THE BRIDGE, AND ONLY THE BRIDGE.
bridge-delivers : (N : BearerModel) → ((e : BEvent N) → BThinking N e → Owned N e) → Owned N (Bwitness N)
bridge-delivers N bridge = bridge (Bwitness N) (Bwitness-thinks N)

-- And the bridge is NECESSARY.
bridge-necessary : (M : ThoughtModel) →
  ((e : Event M) → Owned (extend M (λ _ → ⊤)) e) ×ℓ ((e : Event M) → ¬ Owned (extend M (λ _ → ⊥)) e)
bridge-necessary M = (λ _ → tt) , (λ _ h → h)
