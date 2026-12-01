-- ZTL.AuditRest — the Lean theorems of ZBackward and ZPlan that the 28.11 coverage audit found without any Agda twin
-- (not merely without a row): list membership lemmas, the family lemmas fam_empty_none and guaranteed_has_possible
-- (the latter at the level of families, stronger than ZBackward.agda's per-mask guaranteed-possible), and the plan
-- equations decided_earned / decided_refuted / opt_settled / opt_open.
-- Twins of ../ZTL/lean/ZBackward.lean and ../ZTL/lean/ZPlan.lean (Logik2, 2026-11-28).
module ZTL.AuditRest where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; ≤-refl)
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (rd; earnedR; refutedR)
open import ZTL.ZBackward using (masks; fam; fam-sound; exists-minimal; pop; sub; possibleB; guaranteedB; guaranteed-possible)
open import ZTL.ZPlan using (decided; opt; step; least)

-- ── ZBackward: lists ──

mem-append-l : {A : Set} {x : A} {l₁ : List A} (l₂ : List A) → x ∈ l₁ → x ∈ (l₁ ++ l₂)
mem-append-l l₂ here = here
mem-append-l l₂ (there h) = there (mem-append-l l₂ h)

mem-append-r : {A : Set} {x : A} (l₁ : List A) {l₂ : List A} → x ∈ l₂ → x ∈ (l₁ ++ l₂)
mem-append-r [] h = h
mem-append-r (_ ∷ l₁) h = there (mem-append-r l₁ h)

mem-map-of : {A B : Set} (f : A → B) {x : A} {l : List A} → x ∈ l → f x ∈ map f l
mem-map-of f here = here
mem-map-of f (there h) = there (mem-map-of f h)

mem-map-inv : {A B : Set} (f : A → B) {y : B} (l : List A) → y ∈ map f l → Σ A (λ x → (x ∈ l) × (f x ≡ y))
mem-map-inv f (x ∷ l) here = x , here , refl
mem-map-inv f (x ∷ l) (there h) with mem-map-inv f l h
... | z , hz , e = z , there hz , e

mem-append-inv : {A : Set} {x : A} (l₁ l₂ : List A) → x ∈ (l₁ ++ l₂) → (x ∈ l₁) ⊎ (x ∈ l₂)
mem-append-inv [] l₂ h = inr h
mem-append-inv (_ ∷ l₁) l₂ here = inl here
mem-append-inv (_ ∷ l₁) l₂ (there h) with mem-append-inv l₁ l₂ h
... | inl h1 = inl (there h1)
... | inr h2 = inr h2

add-cancel : (k : ℕ) {a b : ℕ} → k + a ≡ k + b → a ≡ b
add-cancel zero h = h
add-cancel (suc k) h = add-cancel k (suc-inj h)

-- ── ZBackward: families ──

fam-empty-none : (P : List Bool → Bool) (n : ℕ) → fam P n ≡ [] → (s : List Bool) → s ∈ masks n → P s ≡ false
fam-empty-none P n h s hs = go (P s) refl
  where
  go : (b : Bool) → P s ≡ b → P s ≡ false
  go false e = e
  go true e with exists-minimal P n (pop s) s ≤-refl hs e
  ... | t , ht , _ = ⊥-elim (nil (subst (λ l → t ∈ l) h ht))
    where
    subst : {X : Set} (Q : X → Set) {a b : X} → a ≡ b → Q a → Q b
    subst Q refl q = q
    nil : ¬ (t ∈ [])
    nil ()

guaranteed-has-possible : (hits : List (Maybe Bool) → Bool) (n : ℕ) (s : List Bool) → s ∈ fam (guaranteedB hits) n →
  Σ (List Bool) (λ t → (t ∈ fam (possibleB hits) n) × (sub t s ≡ true))
guaranteed-has-possible hits n s h =
  exists-minimal (possibleB hits) n (pop s) s ≤-refl (fst (fam-sound (guaranteedB hits) n s h))
    (guaranteed-possible hits s (fst (snd (fam-sound (guaranteedB hits) n s h))))

-- ── ZPlan: the plan equations ──

decided-earned : {φ : Fm} {v : ℕ → V} → earnedR v φ → decided φ v ≡ true
decided-earned {φ} {v} h rewrite h = refl

or-true-r : (a : Bool) → (a || true) ≡ true
or-true-r true = refl
or-true-r false = refl

decided-refuted : {φ : Fm} {v : ℕ → V} → refutedR v φ → decided φ v ≡ true
decided-refuted {φ} {v} h rewrite h = or-true-r (not (snd (rd v φ)))

opt-settled : (cost : ℕ → ℕ) (φ : Fm) (k : ℕ) (ds : List ℕ) (v : ℕ → V) → decided φ v ≡ true → opt cost φ (suc k) ds v ≡ 0
opt-settled cost φ k ds v h rewrite h = refl

opt-open : (cost : ℕ → ℕ) (φ : Fm) (k : ℕ) (ds : List ℕ) (v : ℕ → V) → decided φ v ≡ false →
           opt cost φ (suc k) ds v ≡ least (step cost φ (opt cost φ k) ds v) ds
opt-open cost φ k ds v h rewrite h = refl
