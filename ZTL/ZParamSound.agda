-- ZTL.ZParamSound — the γ/δ rules, and where their soundness splits. Three of the four quantifier rules are sound
-- with no assumption at all (here: plain Agda, --safe, no postulate); the fourth, F:∀xφ → N:φ(c*), needs ¬∀ → ∃¬ —
-- the same bridge ZTL itself refuses (¬∀yP ⊭ ∃y¬P). Per-point decidability does not rescue it: the obstruction is
-- the survey of an arbitrary domain. What δ₂ gives without the classical step is only that the universal is refuted
-- (delta-all-constructive). NOT claimed: that no choice-free proof of the fourth rule exists — OPEN.
-- The universal is a SPECIFICATION (IsAll), not a computation. Twin of ../ZTL/lean/ZParamSound.lean.
module ZTL.ZParamSound where

open import Prelude.Base
open import ZTL.Values

IsAll IsEx : {α : Set} → (α → V) → V → Set
IsAll {α} φ v = ((v ≡ T) ↔ ((d : α) → φ d ≡ T)) × ((v ≡ T) ⊎ (v ≡ F))
IsEx {α} φ v = ((v ≡ T) ↔ Σ α (λ d → φ d ≡ T)) × ((v ≡ T) ⊎ (v ≡ F))

FT : ¬ (F ≡ T)
FT ()

-- γ₁ sound: T:∀xφ → T:φ(c), for every parameter c.
gamma-all : {α : Set} (φ : α → V) (v : V) → IsAll φ v → v ≡ T → (c : α) → φ c ≡ T
gamma-all φ v h hv c = to (fst h) hv c

-- γ₂ sound: F:∃xφ → N:φ(c) — the weak sign; ¬∃ → ∀¬ is constructive.
gamma-ex : {α : Set} (φ : α → V) (v : V) → IsEx φ v → v ≡ F → (c : α) → ¬ (φ c ≡ T)
gamma-ex φ v h hv c hc = FT (trans (sym hv) (from (fst h) (c , hc)))

-- δ₁ sound: T:∃xφ → T:φ(c*) — the fresh parameter is interpreted as the witness.
delta-ex : {α : Set} (φ : α → V) (v : V) → IsEx φ v → v ≡ T → Σ α (λ d → φ d ≡ T)
delta-ex φ v h hv = to (fst h) hv

-- What δ₂ gives WITHOUT the classical step, and it is strictly weaker: the premise refutes the universal.
delta-all-constructive : {α : Set} (φ : α → V) (v : V) → IsAll φ v → v ≡ F → ¬ ((d : α) → φ d ≡ T)
delta-all-constructive φ v h hv hall = FT (trans (sym hv) (from (fst h) hall))

-- THREE OF THE FOUR RULES ARE SOUND WITH NO ASSUMPTION.
gamma-delta-sound-three : {α : Set} (φ : α → V) (v : V) (c : α) →
  (IsAll φ v → v ≡ T → φ c ≡ T) × (IsEx φ v → v ≡ F → ¬ (φ c ≡ T)) ×
  (IsEx φ v → v ≡ T → Σ _ (λ d → φ d ≡ T)) × (IsAll φ v → v ≡ F → ¬ ((d : _) → φ d ≡ T))
gamma-delta-sound-three φ v c =
  (λ h hv → gamma-all φ v h hv c) , (λ h hv → gamma-ex φ v h hv c) , (λ h hv → delta-ex φ v h hv) , (λ h hv → delta-all-constructive φ v h hv)
