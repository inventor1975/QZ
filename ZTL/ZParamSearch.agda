-- ZTL.ZParamSearch — what the search stands on: satisfaction of a branch is about MEMBERSHIP, not order, so rotation
-- (head to the back, how a fair search avoids starving a node) cannot change it. The obstacle recorded in the Lean
-- file stands here too: a sign is a function V → Bool, so closure over such branches is not decidable; the engine
-- (ZParamEngine) works on tagged nodes. Twin of ../ZTL/lean/ZParamSearch.lean.
module ZTL.ZParamSearch where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there; _++_)
open import ZTL.Values
open import ZTL.ZParamSyntax
open import ZTL.ZParamTableau

sat-of-mem-sub : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b c : Branch) →
  ((nd : QNode) → nd ∈ c → nd ∈ b) → satBranch I ρ d b → satBranch I ρ d c
sat-of-mem-sub I ρ d b c h hb nd hnd = hb nd (h nd hnd)

mem-rotate : (x : QNode) (r : Branch) (nd : QNode) → nd ∈ (r ++ (x ∷ [])) → nd ∈ (x ∷ r)
mem-rotate x [] nd here = here
mem-rotate x [] nd (there ())
mem-rotate x (a ∷ r) nd here = there here
mem-rotate x (a ∷ r) nd (there ht) with mem-rotate x r nd ht
... | here = here
... | there hr = there (there hr)

-- ROTATION CANNOT CHANGE SATISFACTION.
sat-rotate : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (x : QNode) (r : Branch) →
  satBranch I ρ d (x ∷ r) → satBranch I ρ d (r ++ (x ∷ []))
sat-rotate I ρ d x r h = sat-of-mem-sub I ρ d (x ∷ r) (r ++ (x ∷ [])) (mem-rotate x r) h
