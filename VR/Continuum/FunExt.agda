-- VR.Continuum.FunExt — function extensionality on UNVERIFIED points, licensed by continuity (the propext line,
-- direction A, 2026-11-25). A verified point of depth N is `cut α N`: α's first N bits, then nothing claimed.
-- Twin of ../VR/VRCycle/VR/Continuum/FunExt.lean. Not new mathematics (density of the verified points; Berger 1990,
-- Escardó 2007); new is the reading — continuity is what makes ZTL's refused funext safe on unverified input.
module VR.Continuum.FunExt where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Continuum.Branch
open import VR.Continuum.UniformContinuity
open import VR.Continuum.Model

ltb : ℕ → ℕ → Bool
ltb m zero = false
ltb zero (suc n) = true
ltb (suc m) (suc n) = ltb m n

ltb-true : {i N : ℕ} → suc i ≤ N → ltb i N ≡ true
ltb-true {zero} {suc N} _ = refl
ltb-true {suc i} {suc N} (s≤s h) = ltb-true h

-- The verified point of depth N under α.
cut : Branch → ℕ → Branch
cut α N i = if ltb i N then α i else false

cut-below : (α : Branch) {N i : ℕ} → suc i ≤ N → cut α N i ≡ α i
cut-below α {N} {i} h rewrite ltb-true {i} {N} h = refl

take-of-agree : {α β : Branch} (n : ℕ) → ((i : ℕ) → suc i ≤ n → α i ≡ β i) → take' α n ≡ take' β n
take-of-agree zero h = refl
take-of-agree {α} {β} (suc n) h =
  trans (take-succ α n) (trans (cong₂ _++_ (take-of-agree n (λ i hi → h i (≤-trans hi ≤-suc))) (cong (_∷ []) (h n ≤-refl))) (sym (take-succ β n)))

take-cut : (α : Branch) {N n : ℕ} → n ≤ N → take' (cut α N) n ≡ take' α n
take-cut α {N} {n} h = take-of-agree n (λ i hi → cut-below α (≤-trans hi h))

-- Funext on unverified points, licensed by continuity (operational register): no hypothesis.
nbhd-funext : (F G : NbhdFun) → ((α : Branch) (N : ℕ) → eval F (cut α N) ≡ eval G (cut α N)) → (α : Branch) → eval F α ≡ eval G α
nbhd-funext F G h α = trans eF (trans (h α (n1 + n2)) (sym eG))
  where
  n1 n2 : ℕ
  n1 = fst (continuity-of-nbhd F α)
  n2 = fst (continuity-of-nbhd G α)
  eF : eval F α ≡ eval F (cut α (n1 + n2))
  eF = snd (continuity-of-nbhd F α) (cut α (n1 + n2)) (sym (take-cut α (≤-+-r n1 n2)))
  eG : eval G α ≡ eval G (cut α (n1 + n2))
  eG = snd (continuity-of-nbhd G α) (cut α (n1 + n2)) (sym (take-cut α (≤-+-l n1 n2)))

-- The same for any functions, under Continuity carried as a hypothesis.
continuity-funext : Continuity → (F G : Branch → ℕ) → ((α : Branch) (N : ℕ) → F (cut α N) ≡ G (cut α N)) → (α : Branch) → F α ≡ G α
continuity-funext hC F G h α = trans eF (trans (h α (n1 + n2)) (sym eG))
  where
  n1 n2 : ℕ
  n1 = fst (hC F α)
  n2 = fst (hC G α)
  eF : F α ≡ F (cut α (n1 + n2))
  eF = snd (hC F α) (cut α (n1 + n2)) (sym (take-cut α (≤-+-r n1 n2)))
  eG : G α ≡ G (cut α (n1 + n2))
  eG = snd (hC G α) (cut α (n1 + n2)) (sym (take-cut α (≤-+-l n1 n2)))

-- A finite check decides identity, under Continuity and FanTheorem (carried).
funext-finite-check : Continuity → FanTheorem → (F G : Branch → ℕ) →
  Σ ℕ (λ M → ((α : Branch) → F α ≡ G α) ↔ ((α : Branch) → F (cut α M) ≡ G (cut α M)))
funext-finite-check hC hF F G = (NF + NG) , mk↔ (λ h α → h (cut α (NF + NG))) bwd
  where
  NF NG : ℕ
  NF = fst (uniform-continuity hC hF F)
  NG = fst (uniform-continuity hC hF G)
  bwd : ((α : Branch) → F (cut α (NF + NG)) ≡ G (cut α (NF + NG))) → (α : Branch) → F α ≡ G α
  bwd h α = trans (snd (uniform-continuity hC hF F) α (cut α (NF + NG)) (sym (take-cut α (≤-+-r NF NG))))
             (trans (h α) (sym (snd (uniform-continuity hC hF G) α (cut α (NF + NG)) (sym (take-cut α (≤-+-l NF NG))))))
