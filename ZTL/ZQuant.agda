-- ZTL.ZQuant — quantifier tableaux over finite domains. Over a finite domain the ZTL quantifiers are strict folds:
-- ∀ = "all instances strictly T, else F" (a conj-fold), ∃ = "some instance strictly T, else F" (a disj-fold); a
-- singleton collapses to the J_T guard φ∧φ. The n-ary signed quantifier rules are theorems about the folds, and the
-- finite-domain quantifier tableau is the certified engine run on unfolded sequents. Twin of ../ZTL/lean/ZQuant.lean.
module ZTL.ZQuant where

open import Prelude.Base
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover
open import ZTL.TableauCert

allF exF : Fm → List Fm → Fm
allF φ [] = conj φ φ
allF φ (ψ ∷ l) = conj φ (allF ψ l)
exF φ [] = conj φ φ
exF φ (ψ ∷ l) = disj φ (exF ψ l)

allInstT anyInstN anyInstT allInstN : (ℕ → V) → Fm → List Fm → Set
allInstT v φ [] = evalF v φ ≡ T
allInstT v φ (ψ ∷ l) = (evalF v φ ≡ T) × allInstT v ψ l
anyInstN v φ [] = FZ (evalF v φ)
anyInstN v φ (ψ ∷ l) = FZ (evalF v φ) ⊎ anyInstN v ψ l
anyInstT v φ [] = evalF v φ ≡ T
anyInstT v φ (ψ ∷ l) = (evalF v φ ≡ T) ⊎ anyInstT v ψ l
allInstN v φ [] = FZ (evalF v φ)
allInstN v φ (ψ ∷ l) = FZ (evalF v φ) × allInstN v ψ l

------------------------------------------------------------------------
-- The singleton collapse: both quantifiers are the J_T guard

jTT : (a : V) → (zand a a ≡ T) ↔ (a ≡ T)
jTT T = mk↔ (λ _ → refl) (λ _ → refl)
jTT F = mk↔ (λ ()) (λ ())
jTT Z = mk↔ (λ ()) (λ ())

jTF : (a : V) → (zand a a ≡ F) ↔ FZ a
jTF T = mk↔ (λ ()) (λ { (inl ()) ; (inr ()) })
jTF F = mk↔ (λ _ → inl refl) (λ _ → refl)
jTF Z = mk↔ (λ _ → inr refl) (λ _ → refl)

iffR : {A : Set} → A ↔ A
iffR = mk↔ (λ a → a) (λ a → a)

iff-trans : {A B C : Set} → A ↔ B → B ↔ C → A ↔ C
iff-trans p q = mk↔ (λ a → to q (to p a)) (λ c → from p (from q c))

------------------------------------------------------------------------
-- Preimage coverage of the n-ary quantifier rules

-- T:∀ — all instances strictly T.
cover-allF-T : (v : ℕ → V) (l : List Fm) (φ : Fm) → (evalF v (allF φ l) ≡ T) ↔ allInstT v φ l
cover-allF-T v [] φ = jTT (evalF v φ)
cover-allF-T v (ψ ∷ l) φ = iff-trans (and-T _ _) (andCongr iffR (cover-allF-T v l ψ))

-- Greediness extends: quantified formulas are classical.
allF-classical : (v : ℕ → V) (φ : Fm) (l : List Fm) → (evalF v (allF φ l) ≡ T) ⊎ (evalF v (allF φ l) ≡ F)
allF-classical v φ [] = lift2-classical _&&_ (evalF v φ) (evalF v φ)
allF-classical v φ (ψ ∷ l) = lift2-classical _&&_ (evalF v φ) (evalF v (allF ψ l))

exF-classical : (v : ℕ → V) (φ : Fm) (l : List Fm) → (evalF v (exF φ l) ≡ T) ⊎ (evalF v (exF φ l) ≡ F)
exF-classical v φ [] = lift2-classical _&&_ (evalF v φ) (evalF v φ)
exF-classical v φ (ψ ∷ l) = lift2-classical _||_ (evalF v φ) (evalF v (exF ψ l))

-- For a classical value the weak sign N collapses to strict F.
nz-of-classical : {b : V} → (b ≡ T) ⊎ (b ≡ F) → FZ b ↔ (b ≡ F)
nz-of-classical (inl refl) = mk↔ (λ { (inl ()) ; (inr ()) }) inl
nz-of-classical (inr refl) = mk↔ (λ _ → refl) inl

-- F:∀ — some instance is non-T.
cover-allF-F : (v : ℕ → V) (l : List Fm) (φ : Fm) → (evalF v (allF φ l) ≡ F) ↔ anyInstN v φ l
cover-allF-F v [] φ = jTF (evalF v φ)
cover-allF-F v (ψ ∷ l) φ =
  iff-trans (and-F _ _) (orCongr iffR (iff-trans (nz-of-classical (allF-classical v ψ l)) (cover-allF-F v l ψ)))

-- T:∃ — some instance strictly T.
cover-exF-T : (v : ℕ → V) (l : List Fm) (φ : Fm) → (evalF v (exF φ l) ≡ T) ↔ anyInstT v φ l
cover-exF-T v [] φ = jTT (evalF v φ)
cover-exF-T v (ψ ∷ l) φ = iff-trans (or-T _ _) (orCongr iffR (cover-exF-T v l ψ))

-- F:∃ — all instances non-T.
cover-exF-F : (v : ℕ → V) (l : List Fm) (φ : Fm) → (evalF v (exF φ l) ≡ F) ↔ allInstN v φ l
cover-exF-F v [] φ = jTF (evalF v φ)
cover-exF-F v (ψ ∷ l) φ =
  iff-trans (or-F _ _) (andCongr iffR (iff-trans (nz-of-classical (exF-classical v ψ l)) (cover-exF-F v l ψ)))

------------------------------------------------------------------------
-- UI / EG over the whole language

-- UI: an earned universal spends freely on every instance.
ui-mem : (v : ℕ → V) (l : List Fm) (φ ψ : Fm) → evalF v (allF φ l) ≡ T → (ψ ≡ φ) ⊎ (ψ ∈ l) → evalF v ψ ≡ T
ui-mem v [] φ .φ h (inl refl) = to (jTT _) h
ui-mem v [] φ ψ h (inr ())
ui-mem v (χ ∷ l) φ .φ h (inl refl) = fst (to (and-T (evalF v φ) (evalF v (allF χ l))) h)
ui-mem v (χ ∷ l) φ .χ h (inr here) = ui-mem v l χ χ (snd (to (and-T (evalF v φ) (evalF v (allF χ l))) h)) (inl refl)
ui-mem v (χ ∷ l) φ ψ h (inr (there hm)) = ui-mem v l χ ψ (snd (to (and-T (evalF v φ) (evalF v (allF χ l))) h)) (inr hm)

-- EG as a rule: a strict witness earns the existential.
eg-mem : (v : ℕ → V) (l : List Fm) (φ ψ : Fm) → (ψ ≡ φ) ⊎ (ψ ∈ l) → evalF v ψ ≡ T → evalF v (exF φ l) ≡ T
eg-mem v [] φ .φ (inl refl) h = from (jTT _) h
eg-mem v [] φ ψ (inr ()) h
eg-mem v (χ ∷ l) φ .φ (inl refl) h = from (or-T (evalF v φ) (evalF v (exF χ l))) (inl h)
eg-mem v (χ ∷ l) φ .χ (inr here) h = from (or-T (evalF v φ) (evalF v (exF χ l))) (inr (eg-mem v l χ χ (inl refl) h))
eg-mem v (χ ∷ l) φ ψ (inr (there hm)) h = from (or-T (evalF v φ) (evalF v (exF χ l))) (inr (eg-mem v l χ ψ (inr hm) h))

------------------------------------------------------------------------
-- The battery, run through the certified engine (domain 2): P = atoms 0/1, Q = atoms 2/3.

allP exP allNotP allPQ : Fm
allP = allF (atom 0) (atom 1 ∷ [])
exP = exF (atom 0) (atom 1 ∷ [])
allNotP = allF (neg (atom 0)) (neg (atom 1) ∷ [])
allPQ = allF (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3) ∷ [])

-- UI rule: ∀P ⊢ P(a₁).
tab-ui : tproves (allP ∷ []) (atom 0) ≡ true
tab-ui = refl
-- EG rule: P(a₁) ⊢ ∃P.
tab-eg : tproves (atom 0 ∷ []) exP ≡ true
tab-eg = refl
-- EG law fails: ⊬ P(a₁) → ∃P.
tab-eg-law-needs-ground : tproves [] (imp (atom 0) exP) ≡ false
tab-eg-law-needs-ground = refl
-- ∀¬ ⊢ ¬∃.
tab-allnot-notex : tproves (allNotP ∷ []) (neg exP) ≡ true
tab-allnot-notex = refl
-- ¬∃ ⊬ ∀¬ (Z hides under negation).
tab-notex-allnot-needs-ground : tproves (neg exP ∷ []) allNotP ≡ false
tab-notex-allnot-needs-ground = refl
-- Quantified LEM fails: ⊬ ∀y(P ∨ ¬P).
tab-qlem-needs-ground : tproves [] (allF (disj (atom 0) (neg (atom 0))) (disj (atom 1) (neg (atom 1)) ∷ [])) ≡ false
tab-qlem-needs-ground = refl
-- The drinker fails: ⊬ ∃y(P(y) → ∀zP(z)).
tab-drinker-needs-ground : tproves [] (exF (imp (atom 0) allP) (imp (atom 1) allP ∷ [])) ≡ false
tab-drinker-needs-ground = refl
-- ∀-distribution: ∀(P∧Q) ⊢ ∀P.
tab-distrib : tproves (allPQ ∷ []) allP ≡ true
tab-distrib = refl
