-- Prelude.NatRing — ℕ as a commutative semiring, and the monotonicity of + and ×. Our own; no stdlib. These were
-- written again and again as private helpers (+-mono in ZZeta, ZMajority, ZSwarmBounds; interchange, *-distribˡ,
-- *-comm …); they are the laws the ring normaliser (Prelude.Ring) stands on.
module Prelude.NatRing where

open import Prelude.Base
open import Prelude.Nat

*-one : (n : ℕ) → n * 1 ≡ n
*-one zero = refl
*-one (suc n) = cong suc (*-one n)

one-* : (n : ℕ) → 1 * n ≡ n
one-* n = +-zero n

*-comm : (m n : ℕ) → m * n ≡ n * m
*-comm zero n = sym (*-zero n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

-- (a + b) + (c + e) = (a + c) + (b + e)
interchange : (a b c e : ℕ) → (a + b) + (c + e) ≡ (a + c) + (b + e)
interchange a b c e =
  trans (+-assoc a b (c + e)) (trans (cong (a +_) (+-left-comm b c e)) (sym (+-assoc a c (b + e))))

*-distribˡ : (c a b : ℕ) → c * (a + b) ≡ c * a + c * b
*-distribˡ zero a b = refl
*-distribˡ (suc c) a b = trans (cong ((a + b) +_) (*-distribˡ c a b)) (interchange a b (c * a) (c * b))

*-distribʳ : (a b c : ℕ) → (a + b) * c ≡ a * c + b * c
*-distribʳ zero b c = refl
*-distribʳ (suc a) b c = trans (cong (c +_) (*-distribʳ a b c)) (sym (+-assoc c (a * c) (b * c)))

*-assoc : (a b c : ℕ) → (a * b) * c ≡ a * (b * c)
*-assoc zero b c = refl
*-assoc (suc a) b c = trans (*-distribʳ b (a * b) c) (cong (b * c +_) (*-assoc a b c))

+-mono : {a b c e : ℕ} → a ≤ b → c ≤ e → a + c ≤ b + e
+-mono {b = b} {e = e} z≤n q = ≤-trans q (≤-+-l b e)
+-mono (s≤s p) q = s≤s (+-mono p q)

*-mono : {a b c e : ℕ} → a ≤ b → c ≤ e → a * c ≤ b * e
*-mono {e = e} z≤n q = z≤n
*-mono (s≤s p) q = +-mono q (*-mono p q)

*-mono-l : (k : ℕ) {a b : ℕ} → a ≤ b → k * a ≤ k * b
*-mono-l k p = *-mono (≤-refl {k}) p
