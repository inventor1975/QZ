-- VR.Continuum.BarSound — soundness of bars, given bar induction (carried as a hypothesis): every branch meets a bar.
-- SUPERSEDED 2026-12-17 (Logik2): soundness is free — VR.Continuum.BarFree.bar-sound-free, no hypothesis (the postulated
-- local' was removed from VR.Topology.FormalTopology; under it BarInduction was refutable, so this held vacuously).
-- Twin of ../VR/VRCycle/VR/Continuum/BarSound.lean.
module VR.Continuum.BarSound where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred
open import VR.Continuum.ListCore
open import VR.Continuum.Spread
open import VR.Continuum.Branch
open import VR.Topology.FormalTopology

BarInduction : Set₁
BarInduction = (B : Pred (List Bool)) (Q : List Bool → Set) → ((s : List Bool) → B s → Q s) →
  ((s : List Bool) → Q (s ++ (false ∷ [])) → Q (s ++ (true ∷ [])) → Q s) → FormalTopology.cov binarySpread [] B → Q []

through-child : (γ : Branch) (s : List Bool) (b : Bool) → Through γ s → γ (length s) ≡ b → Through γ (s ++ (b ∷ []))
through-child γ s b hγ hb =
  trans (cong (take' γ) (length-append-singleton b s)) (trans (take-succ γ (length s)) (cong₂ _++_ hγ (cong (_∷ []) hb)))

cover-sound : BarInduction → {B : Pred (List Bool)} → IsBar B → (α : Branch) → Meets α B
cover-sound hBI {B} hB α = hBI B Q step₁ step₂ hB α refl
  where
  Q : List Bool → Set
  Q s = (γ : Branch) → Through γ s → Meets γ B
  step₁ : (s : List Bool) → B s → Q s
  step₁ s hs γ hγ = length s , subst B (sym hγ) hs
  step₂ : (s : List Bool) → Q (s ++ (false ∷ [])) → Q (s ++ (true ∷ [])) → Q s
  step₂ s hf ht γ hγ with γ (length s) in hb
  ... | false = hf γ (through-child γ s false hγ hb)
  ... | true = ht γ (through-child γ s true hγ hb)
