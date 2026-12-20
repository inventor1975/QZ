-- ZTL.Theoremocracy — a theorem is not argued with; its premises are. Twin of ../ZTL/lean/Theoremocracy.lean
-- (2026-12-04; the curator: «теоремократия ... с теоремой не спорят»). The norm is a postulate; proved here is its
-- logical core:
--   1. no-refutation      from P follows ¬¬P: a refutation of a held statement gives ⊥;
--   2. argue-the-premise  from A → B follows ¬B → ¬A (with A = A₁ × A₂: the premises taken together, not a named one);
--   3. premise-left-open  no general rule takes an implication to its premise, nor to the premise's denial.
-- Not proved, open to argument: the premises; whether the statement says what its words say; whether one accepts the
-- checker and its foundation; whether the theorem applies to the case at hand.
module ZTL.Theoremocracy where

open import Prelude.Base

no-refutation : {P : Set} → P → ¬ ¬ P
no-refutation proof refutation = refutation proof

argue-the-premise : {A B : Set} → (A → B) → ¬ B → ¬ A
argue-the-premise thm notB a = notB (thm a)

-- the universal statements live one universe up (Set₁), so their denial is written as a map to ⊥
premise-left-open : (((A B : Set) → (A → B) → A) → ⊥) ×₁ (((A B : Set) → (A → B) → ¬ A) → ⊥)
premise-left-open = (λ h → h ⊥ ⊤ (λ _ → tt)) ,₁ (λ h → h ⊤ ⊤ (λ _ → tt) tt)
