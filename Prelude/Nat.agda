-- Prelude.Nat — addition, order, min on ℕ, and the lemmas the twin needs. Our own; no stdlib.
module Prelude.Nat where

open import Prelude.Base

infixl 6 _+_
_+_ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

+-zero : (m : ℕ) → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : {n : ℕ} → zero ≤ n
  s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

≤-refl : {n : ℕ} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : {l m n : ℕ} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n _ = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-suc : {n : ℕ} → n ≤ suc n
≤-suc {zero} = z≤n
≤-suc {suc n} = s≤s ≤-suc

≤-pred : {n m : ℕ} → suc n ≤ m → n ≤ m
≤-pred {n} {suc m} (s≤s p) = ≤-trans p ≤-suc

suc≰ : {n : ℕ} → ¬ (suc n ≤ n)
suc≰ {suc n} (s≤s p) = suc≰ p

min : ℕ → ℕ → ℕ
min zero n = zero
min (suc m) zero = zero
min (suc m) (suc n) = suc (min m n)

min-le-1 : (n : ℕ) → min n 1 ≤ 1
min-le-1 zero = z≤n
min-le-1 (suc n) = s≤s (min-r0 n)
  where
  min-r0 : (m : ℕ) → min m zero ≤ zero
  min-r0 zero = z≤n
  min-r0 (suc m) = z≤n

infixl 7 _*_
_*_ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

+-assoc : (a b c : ℕ) → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-left-comm : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)
+-left-comm a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

*-zero : (m : ℕ) → m * zero ≡ zero
*-zero zero = refl
*-zero (suc m) = *-zero m

*-suc : (m n : ℕ) → m * suc n ≡ m + m * n
*-suc zero n = refl
*-suc (suc m) n = cong suc (trans (cong (n +_) (*-suc m n)) (+-left-comm n m (m * n)))

infixr 8 _^_
_^_ : ℕ → ℕ → ℕ
m ^ zero = 1
m ^ suc n = (m ^ n) * m

-- k ≤ n splits into k = n or k < n.
≤-split : {k n : ℕ} → k ≤ n → (k ≡ n) ⊎ (suc k ≤ n)
≤-split {zero} {zero} z≤n = inl refl
≤-split {zero} {suc n} z≤n = inr (s≤s z≤n)
≤-split (s≤s p) with ≤-split p
... | inl e = inl (cong suc e)
... | inr q = inr (s≤s q)

≤-+-r : (m n : ℕ) → m ≤ m + n
≤-+-r zero n = z≤n
≤-+-r (suc m) n = s≤s (≤-+-r m n)

≤-+-l : (m n : ℕ) → n ≤ m + n
≤-+-l m n = subst (λ t → n ≤ t) (+-comm n m) (≤-+-r n m)

data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc : {n : ℕ} → Fin n → Fin (suc n)
