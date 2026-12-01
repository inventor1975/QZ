-- VR.Continuum.Branch — the becoming register: a branch is an infinite Bool-sequence (a choice sequence's course);
-- its performed segments are finite. Brouwer's principles are CARRIED as hypotheses (types), never assumed.
-- Twin of ../VR/VRCycle/VR/Continuum/Branch.lean.
-- ∃ IS Σ HERE (a stated difference): Lean's Continuity / FanTheorem are ∃ in Prop; in Agda they are Σ — the
-- modulus is DATA, so the carried hypotheses are the stronger "with a modulus function" forms. From memory,
-- unverified here: the Σ-form of continuity is inconsistent with function extensionality in Martin-Löf type theory
-- (Escardó–Xu, TLCA 2015). This twin has no funext and never assumes the hypotheses; a theorem "Continuity → P" is
-- read, as in Lean, as conditional on a classically false principle (VRClassical refutes it there).
module VR.Continuum.Branch where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred
open import VR.Continuum.ListCore

Branch : Set
Branch = ℕ → Bool

-- The performed segment of length n.
take' : Branch → ℕ → List Bool
take' α n = map α (range n)

Through : Branch → List Bool → Set
Through α s = take' α (length s) ≡ s

Meets : Branch → Pred (List Bool) → Set
Meets α B = Σ ℕ (λ n → B (take' α n))

-- (from Cover.lean) one extra performed bit extends the segment.
take-succ : (α : Branch) (n : ℕ) → take' α (suc n) ≡ take' α n ++ (α n ∷ [])
take-succ α n = map-append' α (range n) (n ∷ [])

-- Branches are not enumerable: the diagonal.
branches-not-enumerable : ¬ Σ (ℕ → Branch) (λ e → (b : Branch) → Σ ℕ (λ k → e k ≡ b))
branches-not-enumerable (e , he) with he (λ n → not (e n n))
... | k , hk = no-fix (e k k) (cong (λ f → f k) hk)
  where
  no-fix : (b : Bool) → ¬ (b ≡ not b)
  no-fix true ()
  no-fix false ()

-- Brouwer's continuity (WC-N) — a hypothesis, classically false.
Continuity : Set
Continuity = (F : Branch → ℕ) (α : Branch) → Σ ℕ (λ n → (β : Branch) → take' α n ≡ take' β n → F α ≡ F β)

-- The fan theorem — a hypothesis.
FanTheorem : Set₁
FanTheorem = (B : Pred (List Bool)) → ((α : Branch) → Meets α B) →
             Σ ℕ (λ N → (α : Branch) → Σ ℕ (λ n → (n ≤ N) × B (take' α n)))
