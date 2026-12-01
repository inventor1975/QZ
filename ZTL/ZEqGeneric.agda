-- ZTL.ZEqGeneric — the POSITIVE half of zero-trust identity, for an ARBITRARY domain with decidable equality and ANY
-- choice of marked references: an earned equality is genuine identity; substitution through it is congruence; equality
-- is never earned through a mark; reflexivity holds exactly on grounded references; indiscernibility forces identity
-- among grounded references (given a separating family). The failures belong to domains that HAVE marks and stay in
-- the witness files. Twin of ../ZTL/lean/ZEqGeneric.lean (Lean's [DecidableEq α] → an explicit _≟_).
module ZTL.ZEqGeneric where

open import Prelude.Base
open import ZTL.Values

module Generic {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) where

  decV : {P : Set} → Dec P → V → V → V
  decV (yes _) a b = a
  decV (no _) a b = b

  -- Zero-trust identity: Z wherever either side is dirty; otherwise the underlying equality decides.
  eqG : (A → Bool) → A → A → V
  eqG marked a b = if marked a || marked b then Z else decV (a ≟ b) T F

  TZ : ¬ (Z ≡ T)
  TZ ()
  FT : ¬ (F ≡ T)
  FT ()

  -- If the verdict is T, the two references really are the same object.
  eq-forces-same : (marked : A → Bool) (a b : A) → eqG marked a b ≡ T → a ≡ b
  eq-forces-same marked a b h with marked a || marked b
  ... | true = ⊥-elim (TZ h)
  ... | false with a ≟ b
  ...   | yes e = e
  ...   | no _ = ⊥-elim (FT h)

  -- Leibniz substitution is congruence — salva veritate.
  leibniz-congr : (marked : A → Bool) (f : A → V) (a b : A) → eqG marked a b ≡ T → f a ≡ f b
  leibniz-congr marked f a b h = cong f (eq-forces-same marked a b h)

  or-true : (x y : Bool) → (x ≡ true) ⊎ (y ≡ true) → (x || y) ≡ true
  or-true true y _ = refl
  or-true false y (inl ())
  or-true false y (inr h) = h

  -- Equality is never earned through a mark: no laundering.
  no-laundering : (marked : A → Bool) (a b : A) → (marked a ≡ true) ⊎ (marked b ≡ true) → ¬ (eqG marked a b ≡ T)
  no-laundering marked a b h hT with marked a || marked b | or-true (marked a) (marked b) h
  ... | true | _ = TZ hT
  ... | false | ()

  or-self : (x : Bool) → (x || x) ≡ x
  or-self true = refl
  or-self false = refl

  -- Reflexivity is EARNED, not free: it holds exactly where the reference is verified.
  refl-iff-grounded : (marked : A → Bool) (a : A) → (eqG marked a a ≡ T) ↔ (marked a ≡ false)
  refl-iff-grounded marked a with marked a
  ... | true = mk↔ (λ h → ⊥-elim (TZ h)) (λ ())
  ... | false with a ≟ a
  ...   | yes _ = mk↔ (λ _ → refl) (λ _ → refl)
  ...   | no ne = ⊥-elim (ne refl)

  -- On a marked reference self-identity is Z — on credit, not false.
  refl-marked : (marked : A → Bool) (a : A) → marked a ≡ true → eqG marked a a ≡ Z
  refl-marked marked a h rewrite h = refl

  -- Among verified references, agreeing on a separating family forces an earned identity.
  indiscernible-grounded-identical : (marked : A → Bool) (P : A → A → V) →
    ((x y : A) → marked x ≡ false → marked y ≡ false → P x x ≡ P x y → x ≡ y) →
    (a b : A) → marked a ≡ false → marked b ≡ false → P a a ≡ P a b → eqG marked a b ≡ T
  indiscernible-grounded-identical marked P sep a b ha hb h with sep a b ha hb h
  ... | refl rewrite ha with a ≟ a
  ...   | yes _ = refl
  ...   | no ne = ⊥-elim (ne refl)

open Generic public
