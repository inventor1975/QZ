-- ZTL.Facts — quantifiers on finite domains and paradox dynamics, every fact by running the decision.
-- Twin of ../ZTL/lean/Facts.lean (Logik2, 2026-11-28). Domain 2: ∀ = zand, ∃ = zor.
-- CHANGED: carousel-period4 states the pair equation as two equations (no Dec instance for ≡ on V × V needed).
module ZTL.Facts where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Decide using (decide)

-- Quantifiers, domain 2
ui-law-dom2 : (p₁ p₂ : V) → zimp (zand p₁ p₂) p₁ ≡ T
ui-law-dom2 = decide

eg-law-dom2-needs-ground : ¬ ((p₁ p₂ : V) → zimp p₁ (zor p₁ p₂) ≡ T)
eg-law-dom2-needs-ground = decide

allnot-notex-dom2 : (p₁ p₂ : V) → zand (znot p₁) (znot p₂) ≡ T → znot (zor p₁ p₂) ≡ T
allnot-notex-dom2 = decide

notex-allnot-dom2-needs-ground : ¬ ((p₁ p₂ : V) → znot (zor p₁ p₂) ≡ T → zand (znot p₁) (znot p₂) ≡ T)
notex-allnot-dom2-needs-ground = decide

notall-exnot-dom2-needs-ground : ¬ ((p₁ p₂ : V) → znot (zand p₁ p₂) ≡ T → zor (znot p₁) (znot p₂) ≡ T)
notall-exnot-dom2-needs-ground = decide

qlem-dom2-needs-ground : ¬ ((p₁ p₂ : V) → zand (zor p₁ (znot p₁)) (zor p₂ (znot p₂)) ≡ T)
qlem-dom2-needs-ground = decide

drinker-dom2-needs-ground : ¬ ((p₁ p₂ : V) → zor (zimp p₁ (zand p₁ p₂)) (zimp p₂ (zand p₁ p₂)) ≡ T)
drinker-dom2-needs-ground = decide

-- Dynamics: oscillations and fixed points
liar-period2 : (v : V) → (v ≡ T) ⊎ (v ≡ F) → (znot (znot v) ≡ v) × ¬ (znot v ≡ v)
liar-period2 = decide

carousel-no-fp : (a b : V) → ¬ ((b ≡ a) × (znot a ≡ b))
carousel-no-fp = decide

carousel-period4 : (a b : V) → (a ≡ T) ⊎ (a ≡ F) → (b ≡ T) ⊎ (b ≡ F) → (znot (znot a) ≡ a) × (znot (znot b) ≡ b)
carousel-period4 = decide

curry-homeless : (v : V) → ¬ (zimp v F ≡ v)
curry-homeless = decide

odd3-no-model : (a b c : V) → ¬ ((a ≡ b) × (b ≡ c) × (c ≡ znot a))
odd3-no-model = decide

even2-has-model : Σ V (λ a → Σ V (λ b → (a ≡ znot b) × (b ≡ znot a)))
even2-has-model = T , F , refl , refl

yablo3-unique : (a b c : V) → ((a ≡ zand (znot b) (znot c)) × (b ≡ znot c) × (c ≡ T)) ↔ ((a ≡ F) × (b ≡ F) × (c ≡ T))
yablo3-unique = decide

crocodile-deal-void : zxnor Z Z ≡ F
crocodile-deal-void = refl

passport-even2 : (a b : V) → (a ≡ T) ⊎ (a ≡ F) → (b ≡ T) ⊎ (b ≡ F) →
                 ((a ≡ znot b) × (b ≡ znot a)) ↔ (((a ≡ T) × (b ≡ F)) ⊎ ((a ≡ F) × (b ≡ T)))
passport-even2 = decide
