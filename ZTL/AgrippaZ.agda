-- ZTL.AgrippaZ — the count of readings, read in ZTL's own terms: the futures of a verdict. Z lives on atoms; a verdict
-- is T or F. The count of readings shows not in the verdict but in its FUTURE: the admissible futures of x are the
-- cleanings of the marks that respect every support on x's chain — exactly the readings, carried into ZTL's values.
-- The verdict on x is the formula x ∧ ⊤. Both sides are compared in ONE state, before anything is cleaned: a chain
-- reaching a ground ⇒ an admissible future exists and all agree (earned); two readings ⇒ two futures disagree (on
-- credit); no reading ⇒ no future. Honest size: a translation of ZTL.Agrippa's forced-one, even-two, odd-zero.
-- Twin of ../ZTL/lean/AgrippaZ.lean.
module ZTL.AgrippaZ where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZTime using (Marking)
open import ZTL.Agrippa using (Sys; Reading; path; ground; forced-one; nullary; dogma; dogma-two; liar; liar-zero)

-- A classical value as a ZTL value.
emb : Bool → V
emb true = T
emb false = F

-- An admissible future of x: a mark-free marking that IS a reading of x's chain, carried into ZTL's values.
Admissible : Sys → ℕ → Marking → Set
Admissible J x c = Σ (ℕ → Bool) (λ v → Reading J x v × ((n : ℕ) → c n ≡ emb (v n)))

-- The verdict on x as a formula: x ∧ ⊤ — T or F, never Z.
verdictOn : ℕ → Fm
verdictOn x = conj (atom x) top

verdict-emb : (c : Marking) (x : ℕ) (b : Bool) → c x ≡ emb b → evalF c (verdictOn x) ≡ emb b
verdict-emb c x true h = trans (cong (λ t → zand t T) h) refl
verdict-emb c x false h = trans (cong (λ t → zand t T) h) refl

emb-inj : {a b : Bool} → emb a ≡ emb b → a ≡ b
emb-inj {true} {true} _ = refl
emb-inj {false} {false} _ = refl
emb-inj {true} {false} ()
emb-inj {false} {true} ()

-- EARNED: the chain reaches a ground — an admissible future exists, and every admissible future gives x's verdict the
-- same value.
forced-futures-agree : (J : Sys) (x a : ℕ) (b : Bool) → J (path J x a) ≡ ground b →
  Σ Marking (λ c → Admissible J x c) ×
  ((c c' : Marking) → Admissible J x c → Admissible J x c' → evalF c (verdictOn x) ≡ evalF c' (verdictOn x))
forced-futures-agree J x a b hg with forced-one J x a b hg
... | (v₀ , hv₀) , huniq = ((λ n → emb (v₀ n)) , v₀ , hv₀ , (λ _ → refl)) , agree
  where
  agree : (c c' : Marking) → Admissible J x c → Admissible J x c' → evalF c (verdictOn x) ≡ evalF c' (verdictOn x)
  agree c c' (v , hv , hc) (w , hw , hc') =
    trans (verdict-emb c x (v x) (hc x)) (trans (cong emb (huniq v w hv hw)) (sym (verdict-emb c' x (w x) (hc' x))))

-- ON CREDIT: two readings that disagree — two admissible futures give x's verdict opposite values.
two-readings-futures-split : (J : Sys) (x : ℕ) {v w : ℕ → Bool} → Reading J x v → Reading J x w → ¬ (v x ≡ w x) →
  Σ Marking (λ c → Σ Marking (λ c' → Admissible J x c × Admissible J x c' × ¬ (evalF c (verdictOn x) ≡ evalF c' (verdictOn x))))
two-readings-futures-split J x {v} {w} hv hw hne =
  (λ n → emb (v n)) , (λ n → emb (w n)) , (v , hv , λ _ → refl) , (w , hw , λ _ → refl) ,
  λ h → hne (emb-inj (trans (sym (verdict-emb (λ n → emb (v n)) x (v x) refl)) (trans h (verdict-emb (λ n → emb (w n)) x (w x) refl))))

-- NO READING = NO FUTURE: the paradox has no admissible future at all.
paradox-no-future : (J : Sys) (x : ℕ) → ¬ Σ (ℕ → Bool) (λ v → Reading J x v) → (c : Marking) → ¬ Admissible J x c
paradox-no-future J x h c (v , hv , _) = h (v , hv)

-- The three, on ZTL.Agrippa's own examples: the nullary is earned, the dogma is on credit, the liar has no future.
nullary-earned : Σ Marking (λ c → Admissible nullary 1 c) ×
  ((c c' : Marking) → Admissible nullary 1 c → Admissible nullary 1 c' → evalF c (verdictOn 1) ≡ evalF c' (verdictOn 1))
nullary-earned = forced-futures-agree nullary 1 1 true refl

dogma-on-credit : Σ Marking (λ c → Σ Marking (λ c' → Admissible dogma 1 c × Admissible dogma 1 c' ×
  ¬ (evalF c (verdictOn 1) ≡ evalF c' (verdictOn 1))))
dogma-on-credit with dogma-two
... | v , w , hv , hw , hne = two-readings-futures-split dogma 1 {v} {w} hv hw hne

liar-no-future : (c : Marking) → ¬ Admissible liar 0 c
liar-no-future = paradox-no-future liar 0 liar-zero
