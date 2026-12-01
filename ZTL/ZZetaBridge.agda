-- ZTL.ZZetaBridge — a dirty atom's STABILITY = a summation method's INVARIANCE. ZTL (ZDirty): a verdict EARNED IF
-- STABLE is true in every completion — one value of the atom at all its occurrences. Analysis: σ is invariant under a
-- transformation T of series when σ (T a) = σ a. A derivation mentions "S" at occurrences i, occurrence i denoting
-- T i a; a method reads occurrence i as σ (T i a).
-- * stable-iff-invariant — the method's reading is a stable completion iff σ is invariant under every transformation
--   the derivation uses (relative to a reference occurrence).
-- * leading-zero-forces — reading S also as 0 + S, an additive method made stable gives σ(1 + 1 + 1 + …) = 0; ζ gives
--   it −1/2, so ζ cannot make that S stable (0 + 1 + 2 + … = 5/12 against −1/12).
-- * not-stable-of-ones — the contrapositive, the form the judge needs.
-- The ZTL side MIRRORS ZDirty's definition (this atom is a number), it does not import it. Twin of
-- ../ZTL/lean/ZZetaBridge.lean; shift0 / nat1 / ones / nat1-split are ZZeta's (Lean repeats them).
module ZTL.ZZetaBridge where

open import Prelude.Base
open import Prelude.Nat using (Fin; fzero; fsuc)
open import ZTL.ZZeta using (shift0; nat1; ones; nat1-split)

------------------------------------------------------------------------
-- The ZTL side: occurrences, readings, stable completions

-- A reading of an atom's k occurrences: a value at each (the dirty reading: each occurrence on its own).
Reading : Set → ℕ → Set
Reading G k = Fin k → G

-- A STABLE completion: one value at every occurrence.
Stable : {G : Set} {k : ℕ} → Reading G k → Set
Stable {k = k} ρ = (i j : Fin k) → ρ i ≡ ρ j

------------------------------------------------------------------------
-- The analyst's side: a method reads each occurrence's series

methodReading : {G : Set} {k : ℕ} → ((ℕ → ℕ) → G) → (Fin k → (ℕ → ℕ) → (ℕ → ℕ)) → (ℕ → ℕ) → Reading G k
methodReading σ T a i = σ (T i a)

Invariant : {G : Set} {k : ℕ} → ((ℕ → ℕ) → G) → (Fin k → (ℕ → ℕ) → (ℕ → ℕ)) → (ℕ → ℕ) → Fin k → Set
Invariant {k = k} σ T a r = (i : Fin k) → σ (T i a) ≡ σ (T r a)

-- THE BRIDGE.
stable-iff-invariant : {G : Set} {k : ℕ} (σ : (ℕ → ℕ) → G) (T : Fin k → (ℕ → ℕ) → (ℕ → ℕ)) (a : ℕ → ℕ) (r : Fin k) →
                       Stable (methodReading σ T a) ↔ Invariant σ T a r
stable-iff-invariant σ T a r = mk↔ (λ h i → h i r) (λ h i j → trans (h i) (sym (h j)))

------------------------------------------------------------------------
-- The leading zero

-- A derivation reading "S" as S and as 0 + S: two occurrences, the identity and the leading zero.
idOrShift : Fin 2 → (ℕ → ℕ) → (ℕ → ℕ)
idOrShift fzero = λ a → a
idOrShift (fsuc _) = shift0

leading-zero-forces : {G : Set} (add : G → G → G) (zer : G) (cancel : (x y : G) → add x y ≡ y → x ≡ zer)
    (σ : (ℕ → ℕ) → G) → σ nat1 ≡ add (σ ones) (σ (shift0 nat1)) →
    Stable (methodReading σ idOrShift nat1) → σ ones ≡ zer
leading-zero-forces add zer cancel σ hadd hst =
  cancel (σ ones) (σ nat1) (sym (trans hadd (cong (add (σ ones)) (hst (fsuc fzero) fzero))))

-- Contrapositive: an additive method with σ(1 + 1 + 1 + …) ≠ 0 (ζ: −1/2) cannot read S and 0 + S as one value.
not-stable-of-ones : {G : Set} (add : G → G → G) (zer : G) (cancel : (x y : G) → add x y ≡ y → x ≡ zer)
    (σ : (ℕ → ℕ) → G) → σ nat1 ≡ add (σ ones) (σ (shift0 nat1)) → ¬ (σ ones ≡ zer) →
    ¬ Stable (methodReading σ idOrShift nat1)
not-stable-of-ones add zer cancel σ hadd hones hst = hones (leading-zero-forces add zer cancel σ hadd hst)
