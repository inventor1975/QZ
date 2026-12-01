-- VR.Continuum.Cantor — the operational Cantor theorem: performed acts (nodes) are enumerable, branches are not, and
-- no node-indexed family exhausts the branches; the diagonal escapes every enumeration of ℕ → Bool.
-- Twin of ../VR/VRCycle/VR/Continuum/Cantor.lean (∃ as Σ).
module VR.Continuum.Cantor where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Continuum.Spread
open import VR.Continuum.Branch
open import VR.Continuum.Registers

Surj : {A B : Set} → (A → B) → Set
Surj {A} {B} e = (b : B) → Σ A (λ a → e a ≡ b)

operational-register-countable : Σ (ℕ → List Bool) Surj
operational-register-countable = decodeNode , λ s → encodeNode s , decodeNode-encodeNode s

operational-cantor : Σ (ℕ → List Bool) Surj × ¬ Σ (ℕ → Branch) Surj × ¬ Σ (List Bool → Branch) Surj
operational-cantor = operational-register-countable , branches-not-enumerable , no-node-surjection

no-fix : (b : Bool) → ¬ (not b ≡ b)
no-fix true ()
no-fix false ()

diagonal-escapes-enumeration : (e : ℕ → (ℕ → Bool)) → Σ (ℕ → Bool) (λ d → (k : ℕ) → ¬ (d ≡ e k))
diagonal-escapes-enumeration e = (λ n → not (e n n)) , λ k hk → no-fix (e k k) (cong (λ f → f k) hk)

powerset-not-enumerable : ¬ Σ (ℕ → (ℕ → Bool)) Surj
powerset-not-enumerable (e , he) with diagonal-escapes-enumeration e
... | d , hd with he d
...   | k , hk = hd k (sym hk)

powerset-diagonal : ¬ Σ (ℕ → (ℕ → Bool)) Surj × ((e : ℕ → (ℕ → Bool)) → Σ (ℕ → Bool) (λ d → (k : ℕ) → ¬ (d ≡ e k)))
powerset-diagonal = powerset-not-enumerable , diagonal-escapes-enumeration
