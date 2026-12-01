-- Prelude.Int — a minimal ℤ (pos n = n, negsuc n = −(n+1)): +, −, ×, decidable equality. Our own; no stdlib.
module Prelude.Int where

open import Prelude.Base
open import Prelude.Nat

data ℤ : Set where
  pos : ℕ → ℤ
  negsuc : ℕ → ℤ

-- m − n on naturals
_⊖_ : ℕ → ℕ → ℤ
zero ⊖ zero = pos zero
zero ⊖ suc n = negsuc n
suc m ⊖ zero = pos (suc m)
suc m ⊖ suc n = m ⊖ n

infixl 6 _+ℤ_ _-ℤ_
_+ℤ_ : ℤ → ℤ → ℤ
pos m +ℤ pos n = pos (m + n)
pos m +ℤ negsuc n = m ⊖ suc n
negsuc m +ℤ pos n = n ⊖ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m + n))

-ℤ_ : ℤ → ℤ
-ℤ pos zero = pos zero
-ℤ pos (suc n) = negsuc n
-ℤ negsuc n = pos (suc n)

_-ℤ_ : ℤ → ℤ → ℤ
a -ℤ b = a +ℤ (-ℤ b)

infixl 7 _*ℤ_
_*ℤ_ : ℤ → ℤ → ℤ
pos m *ℤ pos n = pos (m * n)
pos m *ℤ negsuc n = -ℤ pos (m * suc n)
negsuc m *ℤ pos n = -ℤ pos (suc m * n)
negsuc m *ℤ negsuc n = pos (suc m * suc n)

neg-neg : (a : ℤ) → -ℤ (-ℤ a) ≡ a
neg-neg (pos zero) = refl
neg-neg (pos (suc n)) = refl
neg-neg (negsuc n) = refl

pos-inj : {m n : ℕ} → pos m ≡ pos n → m ≡ n
pos-inj refl = refl

negsuc-inj : {m n : ℕ} → negsuc m ≡ negsuc n → m ≡ n
negsuc-inj refl = refl

_≟ℤ_ : (a b : ℤ) → Dec (a ≡ b)
pos m ≟ℤ pos n with m ≟ℕ n
... | yes refl = yes refl
... | no ne = no (λ e → ne (pos-inj e))
pos m ≟ℤ negsuc n = no (λ ())
negsuc m ≟ℤ pos n = no (λ ())
negsuc m ≟ℤ negsuc n with m ≟ℕ n
... | yes refl = yes refl
... | no ne = no (λ e → ne (negsuc-inj e))

-- The order on ℤ (added 2026-11-28 for ZTL.ZNum): negsuc below pos; within a sign, the order of ℕ (reversed for negsuc).
-- Lean's Int.lt a b is (a + 1) ≤ b; the same here.
infix 4 _≤ℤ_ _<ℤ_
data _≤ℤ_ : ℤ → ℤ → Set where
  -≤- : {m n : ℕ} → n ≤ m → negsuc m ≤ℤ negsuc n
  -≤+ : {m n : ℕ} → negsuc m ≤ℤ pos n
  +≤+ : {m n : ℕ} → m ≤ n → pos m ≤ℤ pos n

_<ℤ_ : ℤ → ℤ → Set
a <ℤ b = (a +ℤ pos 1) ≤ℤ b
