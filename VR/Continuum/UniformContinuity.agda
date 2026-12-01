-- VR.Continuum.UniformContinuity — Continuity + FanTheorem (both carried) give uniform continuity on the Cantor space.
-- Twin of ../VR/VRCycle/VR/Continuum/UniformContinuity.lean.
module VR.Continuum.UniformContinuity where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Continuum.ListCore
open import VR.Continuum.Branch

length-take : (α : Branch) (n : ℕ) → length (take' α n) ≡ n
length-take α n = trans (length-map' α (range n)) (length-range' n)

take-le-eq : {α β : Branch} {m N : ℕ} → m ≤ N → take' α N ≡ take' β N → take' α m ≡ take' β m
take-le-eq {N = zero} z≤n h = h
take-le-eq {α} {β} {m} {suc N} hmN h with ≤-split hmN
... | inl refl = h
... | inr (s≤s q) = take-le-eq q (append-singleton-inj-left (take' α N) (take' β N) (trans (sym (take-succ α N)) (trans h (take-succ β N))))

uniform-continuity : Continuity → FanTheorem → (F : Branch → ℕ) → Σ ℕ (λ N → (α β : Branch) → take' α N ≡ take' β N → F α ≡ F β)
uniform-continuity hC hF F = fst fan , λ α β hαβ → fin α β hαβ (snd fan α)
  where
  B : List Bool → Set
  B s = (β γ : Branch) → Through β s → Through γ s → F β ≡ F γ
  hbar : (α : Branch) → Meets α B
  hbar α = fst (hC F α) , λ β γ hβ hγ →
    trans (sym (snd (hC F α) β (sym (trans (cong (take' β) (sym (length-take α (fst (hC F α))))) hβ))))
          (snd (hC F α) γ (sym (trans (cong (take' γ) (sym (length-take α (fst (hC F α))))) hγ)))
  fan = hF B hbar
  fin : (α β : Branch) → take' α (fst fan) ≡ take' β (fst fan) → Σ ℕ (λ n → (n ≤ fst fan) × B (take' α n)) → F α ≡ F β
  fin α β hαβ (m , hmN , hmem) =
    hmem α β (cong (take' α) (length-take α m)) (trans (cong (take' β) (length-take α m)) (sym (take-le-eq hmN hαβ)))
