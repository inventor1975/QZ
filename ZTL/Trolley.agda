-- ZTL.Trolley — the trolley problem (Foot 1967; Thomson 1976, 1985): the two bridges (counting: Fewer → Ought; doing:
-- Kills → ¬Ought) are a REFUTED PAIR on an act that is Fewer and Kills, each alone satisfiable; if the norm reads only the
-- count, SWITCH and FOOTBRIDGE (same counts) cannot be split; a norm reading Means does split them and is not a function
-- of the count; and if letting die counts as killing, the doing bridge leaves no permitted option. Scope: the model is
-- ours. Twin of ../ZTL/lean/Trolley.lean.
module ZTL.Trolley where

open import Prelude.Base

record Case : Set₁ where
  field
    Act : Set
    deaths : Act → ℕ
    Fewer Kills Means Ought : Act → Set
open Case public

-- THE REFUTED PAIR.
bridges-refuted-pair : (C : Case) → ((a : Act C) → Fewer C a → Ought C a) → ((a : Act C) → Kills C a → ¬ Ought C a) →
  (a : Act C) → Fewer C a → Kills C a → ⊥
bridges-refuted-pair C counting doing a hf hk = doing a hk (counting a hf)

-- The SWITCH case, one act (the lever): fewer deaths, and it kills.
switchWith : Set → Case
switchWith o = record { Act = ⊤ ; deaths = λ _ → 1 ; Fewer = λ _ → ⊤ ; Kills = λ _ → ⊤ ; Means = λ _ → ⊥ ; Ought = λ _ → o }

-- Each bridge ALONE is satisfiable on the same facts.
counting-alone-holds : ((a : ⊤) → Fewer (switchWith ⊤) a → Ought (switchWith ⊤) a) × Fewer (switchWith ⊤) tt × Kills (switchWith ⊤) tt
counting-alone-holds = (λ _ _ → tt) , tt , tt

doing-alone-holds : ((a : ⊤) → Kills (switchWith ⊥) a → ¬ Ought (switchWith ⊥) a) × Fewer (switchWith ⊥) tt × Kills (switchWith ⊥) tt
doing-alone-holds = (λ _ _ h → h) , tt , tt

-- THE COUNT CANNOT SPLIT.
count-cannot-split : (A : Set) (deaths' : A → ℕ) (Ought' : A → Set) → ((a b : A) → deaths' a ≡ deaths' b → Ought' a ↔ Ought' b) →
  (sw fb : A) → deaths' sw ≡ deaths' fb → ¬ (Ought' sw × ¬ Ought' fb)
count-cannot-split A deaths' Ought' counting-only sw fb same (hs , hn) = hn (to (counting-only sw fb same) hs)

-- Two acts with the same count: the lever (false) and the push (true).
leverOrPush : Bool → ℕ
leverOrPush _ = 1

usesMeans : Bool → Set
usesMeans b = b ≡ true

meansNorm : Bool → Set
meansNorm b = ¬ usesMeans b

-- THE MEANS SPLITS.
means-splits : (leverOrPush false ≡ leverOrPush true) × meansNorm false × ¬ meansNorm true
means-splits = refl , (λ ()) , (λ h → h refl)

-- And that norm does NOT read only the count.
means-norm-not-counting : ¬ ((a b : Bool) → leverOrPush a ≡ leverOrPush b → meansNorm a ↔ meansNorm b)
means-norm-not-counting h = to (h false true refl) (fst (snd means-splits)) refl

-- TRAGIC: if every option kills, the doing bridge forbids every option.
tragic-no-permitted : (C : Case) → ((a : Act C) → Kills C a → ¬ Ought C a) → ((a : Act C) → Kills C a) → ¬ Σ (Act C) (Ought C)
tragic-no-permitted C doing every (a , h) = doing a (every a) h
