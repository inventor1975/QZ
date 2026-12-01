-- ZTL.ZEpsilon — Hilbert's ε read in ZTL: an ideal element is a stable unchecked pick, and what is earned of it is
-- exactly what an ε-free statement says. The finite face, on a list X: Admissible X P e (e is in X and obeys the
-- critical axiom P(t) → P(ε)); eps-iff-exists (P(ε) for every admissible ε exactly when some element has P — for a
-- computable P the witness is FOUND by a search, not posited, no excluded middle); eps-which-open (what ε is, beyond
-- P, is not earned); eps-needs-stable (two uses denote one element only if the pick is read stably — the judge's IF
-- STABLE). NOT here: the epsilon theorems themselves (Hilbert–Bernays 1939, about derivations); this is their semantic
-- shadow on a finite domain. Twin of ../ZTL/lean/ZEpsilon.lean.
module ZTL.ZEpsilon where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)

-- The critical axiom, read as a constraint on the pick.
Admissible : {A : Set} → List A → (A → Bool) → A → Set
Admissible X P e = (e ∈ X) × (Σ _ (λ a → (a ∈ X) × (P a ≡ true)) → P e ≡ true)

-- A search: the first element of the list with P, if any.
private
  sel : {A : Set} → Bool → A → Maybe A → Maybe A
  sel true a _ = just a
  sel false _ r = r

search : {A : Set} → (A → Bool) → List A → Maybe A
search P [] = nothing
search P (a ∷ t) = sel (P a) a (search P t)

search-some : {A : Set} (P : A → Bool) (X : List A) (a : A) → search P X ≡ just a → (a ∈ X) × (P a ≡ true)
search-some P [] a ()
search-some P (x ∷ t) a h = go (P x) refl h
  where
  go : (b : Bool) → P x ≡ b → sel b x (search P t) ≡ just a → (a ∈ x ∷ t) × (P a ≡ true)
  go true e refl = here , e
  go false e h' with search-some P t a h'
  ... | m , p = there m , p

search-none : {A : Set} (P : A → Bool) (X : List A) → search P X ≡ nothing → (a : A) → a ∈ X → P a ≡ false
search-none P [] _ a ()
search-none P (x ∷ t) h a m = go (P x) refl h m
  where
  go : (b : Bool) → P x ≡ b → sel b x (search P t) ≡ nothing → a ∈ x ∷ t → P a ≡ false
  go true e () _
  go false e h' here = e
  go false e h' (there m') = search-none P t h' a m'

private
  case-search : {A : Set} (P : A → Bool) (X : List A) →
                Σ A (λ a → search P X ≡ just a) ⊎ (search P X ≡ nothing)
  case-search P X with search P X
  ... | just a = inl (a , refl)
  ... | nothing = inr refl

-- P(ε) for every admissible ε exactly when a witness exists — found by search, on a non-empty list.
eps-iff-exists : {A : Set} (X : List A) (P : A → Bool) (x0 : A) → x0 ∈ X →
                 ((e : A) → Admissible X P e → P e ≡ true) ↔ Σ A (λ a → (a ∈ X) × (P a ≡ true))
eps-iff-exists X P x0 h0 = mk↔ to' (λ hex e he → snd he hex)
  where
  to' : ((e : _) → Admissible X P e → P e ≡ true) → Σ _ (λ a → (a ∈ X) × (P a ≡ true))
  to' h with case-search P X
  ... | inl (a , hs) = a , search-some P X a hs
  ... | inr hs = ⊥-elim (true≢false (trans (sym hx0) (hall x0 h0)))
    where
    hall = search-none P X hs
    hx0 : P x0 ≡ true
    hx0 = h x0 (h0 , λ w → ⊥-elim (true≢false (trans (sym (snd (snd w))) (hall (fst w) (fst (snd w))))))

-- Two elements, 0 and 1, both with P.
two : List ℕ
two = 0 ∷ 1 ∷ []

mem0 : 0 ∈ two
mem0 = here

mem1 : 1 ∈ two
mem1 = there here

private
  eqN : ℕ → ℕ → Bool
  eqN zero zero = true
  eqN zero (suc n) = false
  eqN (suc m) zero = false
  eqN (suc m) (suc n) = eqN m n

-- Both 0 and 1 are admissible for P = "anything": the critical axiom does not fix which.
eps-which-open : Admissible two (λ _ → true) 0 × Admissible two (λ _ → true) 1 × (eqN 0 0 ≡ true) × (eqN 1 0 ≡ false)
eps-which-open = (mem0 , λ _ → refl) , ((mem1 , λ _ → refl) , (refl , refl))

-- Two uses of one ε, read independently, can be two different admissible picks.
eps-needs-stable : Σ ℕ (λ e₁ → Σ ℕ (λ e₂ →
                     Admissible two (λ _ → true) e₁ × Admissible two (λ _ → true) e₂ × ¬ (e₁ ≡ e₂)))
eps-needs-stable = 0 , (1 , ((mem0 , λ _ → refl) , ((mem1 , λ _ → refl) , λ ())))
