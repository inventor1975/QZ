-- ZTL.ZNoAxiom — transport, not creation. (1) ZTL-tautologies EXIST: ¬q → ¬q and ¬(p ⊕ p) are T under EVERY valuation,
-- marks included (denial is classical: ¬Z = F). (2) Nothing is derivable from nothing in ANY calculus whose every rule
-- has a premise. Together: a formula true everywhere that no premise-requiring calculus derives from the empty set —
-- truth of that shape must ENTER as a verified premise. That the battery's rules all have premises is MEASURED (the
-- hypothesis), not proved here. Twin of ../ZTL/lean/ZNoAxiom.lean.
module ZTL.ZNoAxiom where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.Formula

guardedId : ℕ → Fm
guardedId q = imp (neg (atom q)) (neg (atom q))

deniedSelfXor : ℕ → Fm
deniedSelfXor p = neg (xor (atom p) (atom p))

imp-self-of-not-Z : (x : V) → zimp (znot x) (znot x) ≡ T
imp-self-of-not-Z T = refl
imp-self-of-not-Z F = refl
imp-self-of-not-Z Z = refl

not-xor-self : (x : V) → znot (zxor x x) ≡ T
not-xor-self T = refl
not-xor-self F = refl
not-xor-self Z = refl

-- THE GUARDED IDENTITY IS TRUE UNDER EVERY VALUATION, marks included.
guardedId-valid : (v : ℕ → V) (q : ℕ) → evalF v (guardedId q) ≡ T
guardedId-valid v q = imp-self-of-not-Z (v q)

deniedSelfXor-valid : (v : ℕ → V) (p : ℕ) → evalF v (deniedSelfXor p) ≡ T
deniedSelfXor-valid v p = not-xor-self (v p)

-- A rule: some premises, one conclusion.
record Rule : Set where
  constructor mkRule
  field
    premises : List Fm
    concl : Fm
open Rule public

NonEmpty : List Fm → Set
NonEmpty [] = ⊥
NonEmpty (_ ∷ _) = ⊤

-- The battery has no axiom rule: every rule demands something.
NoAxiomRule : List Rule → Set
NoAxiomRule rs = (r : Rule) → r ∈ rs → NonEmpty (premises r)

-- Derivability: a premise, or a rule all of whose premises are derivable.
data Derivable (rs : List Rule) (Γ : List Fm) : Fm → Set where
  prem : {φ : Fm} → φ ∈ Γ → Derivable rs Γ φ
  rule : (r : Rule) → r ∈ rs → ((ψ : Fm) → ψ ∈ premises r → Derivable rs Γ ψ) → Derivable rs Γ (concl r)

-- NOTHING IS DERIVABLE FROM NOTHING, for every premise-requiring calculus.
no-creation : (rs : List Rule) → NoAxiomRule rs → (φ : Fm) → ¬ Derivable rs [] φ
no-creation rs h φ (prem ())
no-creation rs h .(concl r) (rule r hr ds) = go (premises r) (h r hr) ds
  where
  go : (ps : List Fm) → NonEmpty ps → ((ψ : Fm) → ψ ∈ ps → Derivable rs [] ψ) → ⊥
  go [] () _
  go (ψ ∷ _) _ ds' = no-creation rs h ψ (ds' ψ here)

-- TRANSPORT, NOT CREATION.
transport-not-creation : (rs : List Rule) → NoAxiomRule rs → (q : ℕ) →
  ((v : ℕ → V) → evalF v (guardedId q) ≡ T) × ¬ Derivable rs [] (guardedId q)
transport-not-creation rs h q = (λ v → guardedId-valid v q) , no-creation rs h (guardedId q)
