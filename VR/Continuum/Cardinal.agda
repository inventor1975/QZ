-- VR.Continuum.Cardinal — cardinal comparisons in the operational register: ℕ injects into branches, branches are not
-- enumerable (Cantor's ladder), and branches are PRODUCTIVE: every enumeration is escaped by a given branch.
-- Twin of ../VR/VRCycle/VR/Continuum/Cardinal.lean (∃ as Σ).
module VR.Continuum.Cardinal where

open import Prelude.Base
open import Prelude.Nat
open import VR.Continuum.Branch

Injective : {A B : Set} → (A → B) → Set
Injective {A} f = {a b : A} → f a ≡ f b → a ≡ b

OpInj : Set → Set → Set
OpInj A B = Σ (A → B) Injective

beq : ℕ → ℕ → Bool
beq zero zero = true
beq zero (suc b) = false
beq (suc a) zero = false
beq (suc a) (suc b) = beq a b

beq-self : (a : ℕ) → beq a a ≡ true
beq-self zero = refl
beq-self (suc a) = beq-self a

eq-of-beq : {a b : ℕ} → beq a b ≡ true → a ≡ b
eq-of-beq {zero} {zero} _ = refl
eq-of-beq {zero} {suc b} ()
eq-of-beq {suc a} {zero} ()
eq-of-beq {suc a} {suc b} h = cong suc (eq-of-beq h)

natIntoBranch : OpInj ℕ Branch
natIntoBranch = (λ n k → beq k n) , inj
  where
  inj : Injective (λ n k → beq k n)
  inj {m} {n} h = eq-of-beq (trans (sym (cong (λ g → g m) h)) (beq-self m))

no-fix : (b : Bool) → ¬ (b ≡ not b)
no-fix true ()
no-fix false ()

cantor-ladder : (A : Set) → ¬ Σ (A → (A → Bool)) (λ f → (g : A → Bool) → Σ A (λ a → f a ≡ g))
cantor-ladder A (f , hf) with hf (λ x → not (f x x))
... | a , ha = no-fix (f a a) (cong (λ g → g a) ha)

nat-strictly-below-branch : Σ (ℕ → Branch) Injective × ¬ Σ (ℕ → Branch) (λ e → (b : Branch) → Σ ℕ (λ k → e k ≡ b))
nat-strictly-below-branch = natIntoBranch , branches-not-enumerable

escape : (ℕ → Branch) → Branch
escape e n = not (e n n)

escape-escapes : (e : ℕ → Branch) (k : ℕ) → ¬ (escape e ≡ e k)
escape-escapes e k h = no-fix (e k k) (sym (cong (λ g → g k) h))

-- Productive: every enumeration is escaped by a GIVEN branch.
branches-productive : (e : ℕ → Branch) → Σ Branch (λ β → (k : ℕ) → ¬ (β ≡ e k))
branches-productive e = escape e , escape-escapes e
