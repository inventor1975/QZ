-- VR.Continuum.Choice — choice in the operational continuum: dependent choice by a rule is a construction; a
-- symmetric selector does not exist; Russell's socks have no blind equivariant rule, shoes have one; selectors are
-- not enumerable; anonymous deterministic twins never break symmetry. Twin of ../VR/VRCycle/VR/Continuum/Choice.lean.
module VR.Continuum.Choice where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred using (ExistsUnique)
open import VR.Continuum.ListCore
open import VR.Continuum.Branch
open import VR.Continuum.Model

dcPrefix : (List Bool → Bool) → ℕ → List Bool
dcPrefix f zero = []
dcPrefix f (suc n) = dcPrefix f n ++ (f (dcPrefix f n) ∷ [])

-- The branch determined by the rule f: its n-th bit is f of the length-n segment.
dcSeq : (List Bool → Bool) → Branch
dcSeq f n = f (dcPrefix f n)

take-dcSeq : (f : List Bool → Bool) (n : ℕ) → take' (dcSeq f) n ≡ dcPrefix f n
take-dcSeq f zero = refl
take-dcSeq f (suc k) = trans (take-succ (dcSeq f) k) (cong (_++ (dcSeq f k ∷ [])) (take-dcSeq f k))

-- Dependent choice by a rule: a construction, no axiom.
operational-dependent-choice : (f : List Bool → Bool) → Σ Branch (λ α → (n : ℕ) → α n ≡ f (take' α n))
operational-dependent-choice f = dcSeq f , λ n → cong f (sym (take-dcSeq f n))

operational-choice-available :
  ((f : List Bool → Bool) → Σ Branch (λ α → (n : ℕ) → α n ≡ f (take' α n))) ×
  ((F : NbhdFun) (α : Branch) → Σ ℕ (λ n → (β : Branch) → take' α n ≡ take' β n → eval F α ≡ eval F β))
operational-choice-available = operational-dependent-choice , continuity-of-nbhd

swapAt : ℕ → (ℕ → Bool) → ℕ → Bool
swapAt k c n with n ≟ℕ k
... | yes _ = not (c n)
... | no _ = c n

swapAt-self : (k : ℕ) (c : ℕ → Bool) → swapAt k c k ≡ not (c k)
swapAt-self k c with k ≟ℕ k
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

no-fix : (b : Bool) → ¬ (not b ≡ b)
no-fix true ()
no-fix false ()

-- No selection is invariant under swapping every pair from some point on.
no-symmetric-selector : ¬ Σ (ℕ → Bool) (λ c → Σ ℕ (λ N → (k : ℕ) → N ≤ k → swapAt k c ≡ c))
no-symmetric-selector (c , N , h) = no-fix (c N) (trans (sym (swapAt-self N c)) (cong (λ f → f N) (h N ≤-refl)))

Labelling : Set
Labelling = ℕ → Bool

Selector : Set
Selector = Labelling → ℕ → Bool

-- The swap is a symmetry: renaming the two elements of pair k carries the pick with them.
Equivariant : Selector → Set
Equivariant s = (l : Labelling) (k : ℕ) → s (swapAt k l) k ≡ not (s l k)

-- Socks: the rule cannot read the labelling (there is nothing to read).
Blind : Selector → Set
Blind s = (l l' : Labelling) (k : ℕ) → s l k ≡ s l' k

socks-no-rule : ¬ Σ Selector (λ s → Blind s × Equivariant s)
socks-no-rule (s , hblind , hequi) =
  no-fix (s (λ _ → false) 0) (trans (sym (hequi (λ _ → false) 0)) (hblind (swapAt 0 (λ _ → false)) (λ _ → false) 0))

-- Shoes: the mark is there, and "take the marked one" reads it.
leftShoe : Selector
leftShoe l k = l k

shoes-rule-exists : Equivariant leftShoe
shoes-rule-exists l k = swapAt-self k l

shoes-not-blind : ¬ Blind leftShoe
shoes-not-blind h = true≢false (h (λ _ → true) (λ _ → false) 0)

actSelector : Branch → ℕ → Bool
actSelector β = β

selectors-not-enumerable : ¬ Σ (ℕ → (ℕ → Bool)) (λ e → (b : ℕ → Bool) → Σ ℕ (λ k → e k ≡ b))
selectors-not-enumerable = branches-not-enumerable

-- Twins: anonymous symmetry cannot break.
netStep : {S : Set} {m : ℕ} → (S → S → S → S) → (Fin m → Fin m) → (Fin m → Fin m) → (Fin m → S) → Fin m → S
netStep f L R c i = f (c (L i)) (c i) (c (R i))

netRun : {S : Set} {m : ℕ} → (S → S → S → S) → (Fin m → Fin m) → (Fin m → Fin m) → S → ℕ → Fin m → S
netRun f L R s0 zero = λ _ → s0
netRun f L R s0 (suc t) = netStep f L R (netRun f L R s0 t)

cong₃ : {A B C D : Set} (f : A → B → C → D) {a a' : A} {b b' : B} {c c' : C} → a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
cong₃ f refl refl refl = refl

-- Deterministic twins never break (the folklore core of Angluin 1980).
twins-never-break : {S : Set} {m : ℕ} (f : S → S → S → S) (L R : Fin m → Fin m) (s0 : S) (t : ℕ) (i j : Fin m) →
  netRun f L R s0 t i ≡ netRun f L R s0 t j
twins-never-break f L R s0 zero i j = refl
twins-never-break f L R s0 (suc t) i j =
  cong₃ f (twins-never-break f L R s0 t (L i) (L j)) (twins-never-break f L R s0 t i j) (twins-never-break f L R s0 t (R i) (R j))

no-unique-leader : {S : Set} {m : ℕ} (f : S → S → S → S) (L R : Fin m → Fin m) (s0 : S) (P : S → Set) (i j : Fin m) →
  ¬ (i ≡ j) → (t : ℕ) → ¬ ExistsUnique (λ k → P (netRun f L R s0 t k))
no-unique-leader f L R s0 P i j hij t (k , hk , huniq) = hij (trans (huniq i hi) (sym (huniq j hj)))
  where
  hi = subst P (twins-never-break f L R s0 t k i) hk
  hj = subst P (twins-never-break f L R s0 t k j) hk
