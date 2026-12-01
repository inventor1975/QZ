-- ZTL.Plato_Equality — the Phaedo argument for the Form of Equality (74a–75b). P2 (deficiency) is a dilemma: universal it
-- is absurd; restricted it says the magnitude map is injective — and even that needs decidable identity on sensibles, the
-- exactness it denies them — and it fails outright where magnitudes are discrete. P4 (no abstraction) is false wherever
-- deviation is measurable: the standard is the ZERO of the deviation, decided, not recollected. C (the Forms package OM,
-- SP, NI, U) is inconsistent (the Third Man), and the contradiction sits at NI — separation: drop NI and the self-grounding
-- fixed point is a model; drop U and the model is an unending tower that never grounds.
-- Twin of ../ZTL/lean/Plato_Equality.lean.
module ZTL.Plato_Equality where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s)

------------------------------------------------------------------------
-- Part I. The deficiency premise is a dilemma

deficiency-universal-absurd : {S : Set} (eq : S → S → Set) → ((x : S) → eq x x) → (x : S) → ((a b : S) → ¬ eq a b) → ⊥
deficiency-universal-absurd eq rfl' x h = h x x (rfl' x)

Deficiency : {S M : Set} → (S → M) → Set
Deficiency {S} m = (x y : S) → ¬ (x ≡ y) → ¬ (m x ≡ m y)

injective-imp-deficiency : {S M : Set} (m : S → M) → ((x y : S) → m x ≡ m y → x ≡ y) → Deficiency m
injective-imp-deficiency m inj x y hxy hm = hxy (inj x y hm)

-- The converse holds only if identity on sensibles is already decidable.
deficiency-imp-injective : {S M : Set} (m : S → M) → ((x y : S) → (x ≡ y) ⊎ ¬ (x ≡ y)) → Deficiency m → (x y : S) → m x ≡ m y → x ≡ y
deficiency-imp-injective m dec h x y hm with dec x y
... | inl he = he
... | inr hne = ⊥-elim (h x y hne hm)

-- False as soon as magnitudes are discrete and fewer than the things measured.
deficiency-fails-discrete : ¬ Deficiency {Bool} {ℕ} (λ _ → 0)
deficiency-fails-discrete h = h true false (λ ()) refl

------------------------------------------------------------------------
-- Part II. The standard is the zero of the deviation

Approx : {M : Set} → (M → M → ℕ) → ℕ → M → M → Set
Approx d ε a b = d a b ≤ ε

le-zero-eq : {k : ℕ} → k ≤ 0 → k ≡ 0
le-zero-eq z≤n = refl

-- Exact equality is Approx at tolerance 0: the limit case is inside the family, not above it.
exact-is-approx-zero : {M : Set} (d : M → M → ℕ) → ((a b : M) → d a b ≡ 0 → a ≡ b) → ((a : M) → d a a ≡ 0) → (a b : M) →
  Approx d 0 a b ↔ (a ≡ b)
exact-is-approx-zero d sep rfl' a b = mk↔ (λ h → sep a b (le-zero-eq h)) (λ { refl → le-of-eq (rfl' a) })
  where
  le-of-eq : {k : ℕ} → k ≡ 0 → k ≤ 0
  le-of-eq refl = z≤n

-- P4 REFUTED: the standard is definable from the deviation data alone.
standard-from-deviation : {M : Set} (d : M → M → ℕ) → ((a b : M) → d a b ≡ 0 → a ≡ b) → ((a : M) → d a a ≡ 0) → (a b : M) →
  (a ≡ b) ↔ (d a b ≡ 0)
standard-from-deviation d sep rfl' a b = mk↔ (λ { refl → rfl' a }) (sep a b)

-- In the discrete case the standard is decidable: one comparison.
standard-decidable : (a b : ℕ) → Dec (a ≡ b)
standard-decidable = _≟ℕ_

------------------------------------------------------------------------
-- Part III. What the conclusion buys: the Forms package is inconsistent

record Forms : Set₁ where
  field
    D : Set
    Bears : D → Set
    f : D → D
    witness : D
    bears-witness : Bears witness
    SP : (x : D) → Bears x → Bears (f x)
    NI : (x : D) → Bears x → ¬ (f x ≡ x)
    U : (x y : D) → Bears x → Bears y → f x ≡ f y

-- THE THIRD MAN: the four premises are jointly inconsistent.
third-man : Forms → ⊥
third-man P = NI (f witness) (SP _ bears-witness) (sym (U _ _ bears-witness (SP _ bears-witness)))
  where open Forms P

-- Drop NI: consistent — the fixed point, the Form its own Form.
record Forms-noNI : Set₁ where
  field
    D : Set
    Bears : D → Set
    f : D → D
    witness : D
    bears-witness : Bears witness
    SP : (x : D) → Bears x → Bears (f x)
    U : (x y : D) → Bears x → Bears y → f x ≡ f y

selfGrounding : Forms-noNI
selfGrounding = record { D = ⊤ ; Bears = λ _ → ⊤ ; f = λ x → x ; witness = tt ; bears-witness = tt ; SP = λ _ _ → tt ; U = λ _ _ _ _ → refl }

-- Drop U: also consistent — but the model is an unending tower of Forms.
record Forms-noU : Set₁ where
  field
    D : Set
    Bears : D → Set
    f : D → D
    witness : D
    bears-witness : Bears witness
    SP : (x : D) → Bears x → Bears (f x)
    NI : (x : D) → Bears x → ¬ (f x ≡ x)

suc-ne-self : (k : ℕ) → ¬ (suc k ≡ k)
suc-ne-self zero ()
suc-ne-self (suc k) h = suc-ne-self k (cong pred h)
  where
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc j) = j

tower : Forms-noU
tower = record { D = ℕ ; Bears = λ _ → ⊤ ; f = suc ; witness = 0 ; bears-witness = tt ; SP = λ _ _ → tt ; NI = λ k _ → suc-ne-self k }

------------------------------------------------------------------------
-- Part IV. The tower never grounds

iter : {D : Set} → (D → D) → ℕ → D → D
iter f zero x = x
iter f (suc k) x = f (iter f k x)

no-grounded-regress : {D : Set} (f : D → D) → ((x : D) → ¬ (f x ≡ x)) → (x : D) (k : ℕ) → ¬ (iter f k x ≡ iter f (suc k) x)
no-grounded-regress f NI x k h = NI (iter f k x) (sym h)
