-- ZTL.ZYablo — Yablo, and where exactly the wall is. (1) The INFINITE system admits no verdict assignment
-- (yablo-greedy-homeless) — the infinite instrument the caveat asked for. (2) It is never determined by the stable step:
-- every sentence has two completions on which its definition differs (the liar's diagnosis, invisible at any finite
-- stage). (3) EVERY finite truncation is grounded, with exactly one model: the last sentence true, all others false —
-- the positive control showing GreedyAdmissible is refuted by Yablo's infinity, not by its wording. The classical step
-- ¬∀ → ∃¬ is AVOIDED: from "every j > i is F" it already follows that every j > i+1 is F. Assumed, as stated in the Lean
-- file: bivalence of the sentences (written into GreedyAdmissible) and the reading of "sⱼ is false" as v j = F.
-- Twin of ../ZTL/lean/ZYablo.lean (i < j is suc i ≤ j).
module ZTL.ZYablo where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; suc≰; ≤-split)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb; eqb-refl)

-- Admissibility in the VERDICT register.
GreedyAdmissible : (ℕ → V) → Set
GreedyAdmissible v = (i : ℕ) → ((v i ≡ T) ⊎ (v i ≡ F)) × ((v i ≡ T) ↔ ((j : ℕ) → suc i ≤ j → v j ≡ F))

TF : ¬ (T ≡ F)
TF ()

-- No sentence can be true — found by STEPPING ONE PLACE, not by extracting a counterexample.
no-true-sentence : (v : ℕ → V) → GreedyAdmissible v → (i : ℕ) → ¬ (v i ≡ T)
no-true-sentence v h i hi = TF (trans (sym hT) hF)
  where
  hlater : (j : ℕ) → suc i ≤ j → v j ≡ F
  hlater = to (snd (h i)) hi
  hT : v (suc i) ≡ T
  hT = from (snd (h (suc i))) (λ j hj → hlater j (≤-trans ≤-suc hj))
  hF : v (suc i) ≡ F
  hF = hlater (suc i) ≤-refl

-- YABLO IS HOMELESS.
yablo-greedy-homeless : ¬ Σ (ℕ → V) GreedyAdmissible
yablo-greedy-homeless (v , h) = no-true-sentence v h 0 (from (snd (h 0)) allF)
  where
  allF : (j : ℕ) → suc 0 ≤ j → v j ≡ F
  allF j _ with fst (h j)
  ... | inl hT = ⊥-elim (no-true-sentence v h j hT)
  ... | inr hF = hF

-- Sentence i's definition under a completion (one classical value per sentence).
yabloVal : (ℕ → Bool) → ℕ → Set
yabloVal c i = (j : ℕ) → suc i ≤ j → c j ≡ false

beq-self : (k : ℕ) → eqb k k ≡ true
beq-self = eqb-refl

-- YABLO STAYS IN THE SOLVER'S PHASE: two completions on which sentence i's definition differs.
yablo-never-determined : (i : ℕ) → yabloVal (λ _ → false) i × ¬ yabloVal (λ j → eqb j (suc i)) i
yablo-never-determined i = (λ _ _ → refl) , (λ h → true≢false (trans (sym (beq-self (suc i))) (h (suc i) ≤-refl)))

------------------------------------------------------------------------
-- Every finite truncation is grounded — for every n

TruncAdmissible : ℕ → (ℕ → V) → Set
TruncAdmissible k v = (i : ℕ) → suc i ≤ k → ((v i ≡ T) ⊎ (v i ≡ F)) × ((v i ≡ T) ↔ ((j : ℕ) → suc i ≤ j → suc j ≤ k → v j ≡ F))

-- The model: the LAST sentence true, every earlier one false.
truncModel : ℕ → ℕ → V
truncModel k i = if eqb (suc i) k then T else F

natBeq-refl : (m : ℕ) → eqb m m ≡ true
natBeq-refl = eqb-refl

truncModel-last : (k : ℕ) → truncModel (suc k) k ≡ T
truncModel-last k rewrite eqb-refl k = refl

natBeq-false-of-ne : (a b : ℕ) → suc a ≤ b → eqb a b ≡ false
natBeq-false-of-ne zero zero ()
natBeq-false-of-ne zero (suc _) _ = refl
natBeq-false-of-ne (suc _) zero ()
natBeq-false-of-ne (suc a) (suc b) (s≤s h) = natBeq-false-of-ne a b h

truncModel-earlier : (k i : ℕ) → suc (suc i) ≤ k → truncModel k i ≡ F
truncModel-earlier k i h rewrite natBeq-false-of-ne (suc i) k h = refl

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s h) = h

-- THE UNIQUE MODEL, AT EVERY n.
trunc-unique : (k : ℕ) (v : ℕ → V) → TruncAdmissible (suc k) v → (i : ℕ) → suc i ≤ suc k → v i ≡ truncModel (suc k) i
trunc-unique k v h i hi with ≤-split (unsuc hi)
... | inl refl = trans hlast (sym (truncModel-last i))
  where
  hlast : v i ≡ T
  hlast = from (snd (h i ≤-refl)) (λ j hj hjn → ⊥-elim (suc≰ (≤-trans hj (unsuc hjn))))
... | inr hlt = trans hF (sym (truncModel-earlier (suc k) i (s≤s hlt)))
  where
  hlast : v k ≡ T
  hlast = from (snd (h k ≤-refl)) (λ j hj hjn → ⊥-elim (suc≰ (≤-trans hj (unsuc hjn))))
  hnotT : ¬ (v i ≡ T)
  hnotT hT = TF (trans (sym hlast) (to (snd (h i (≤-trans hlt ≤-suc))) hT k hlt ≤-refl))
  hF : v i ≡ F
  hF with fst (h i (≤-trans hlt ≤-suc))
  ... | inl hT = ⊥-elim (hnotT hT)
  ... | inr e = e

-- THE MODEL EXISTS, AT EVERY n — the half trunc-unique leaves open (Lean: ZYablo.trunc_exists, 28.11).
trunc-exists : (k : ℕ) → TruncAdmissible (suc k) (truncModel (suc k))
trunc-exists k i hi with ≤-split (unsuc hi)
... | inl refl = inl (truncModel-last i) , mk↔ (λ _ j hj hjn → ⊥-elim (suc≰ (≤-trans hj (unsuc hjn)))) (λ _ → truncModel-last i)
... | inr hlt = inr hF , mk↔ (λ hT → ⊥-elim (TF (trans (sym hT) hF)))
                             (λ hall → ⊥-elim (TF (trans (sym (truncModel-last k)) (hall k hlt ≤-refl))))
  where
  hF : truncModel (suc k) i ≡ F
  hF = truncModel-earlier (suc k) i (s≤s hlt)

-- EVERY FINITE TRUNCATION IS GROUNDED, WITH EXACTLY ONE MODEL (Lean: ZYablo.trunc_grounded).
trunc-grounded : (k : ℕ) → TruncAdmissible (suc k) (truncModel (suc k))
               × ((v : ℕ → V) → TruncAdmissible (suc k) v → (i : ℕ) → suc i ≤ suc k → v i ≡ truncModel (suc k) i)
trunc-grounded k = trunc-exists k , trunc-unique k
