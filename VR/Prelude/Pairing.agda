-- VR.Prelude.Pairing — a constructive pairing of ℕ: unpair walks the Cantor diagonals step by step; pair m n =
-- tri (m + n) + m; unpair (pair m n) = (m , n). Replaces the private bit-interleaving pair/unpair (with fuel) of
-- ../VR/VRCycle/VR/Topology/Continuous.lean: a different encoding, the same use (enumerating ℕ × ℕ).
module VR.Prelude.Pairing where

open import Prelude.Base
open import Prelude.Nat

next : ℕ × ℕ → ℕ × ℕ
next (m , zero) = zero , suc m
next (m , suc n) = suc m , n

unpair : ℕ → ℕ × ℕ
unpair zero = 0 , 0
unpair (suc k) = next (unpair k)

tri : ℕ → ℕ
tri zero = 0
tri (suc s) = tri s + suc s

pair : ℕ → ℕ → ℕ
pair m n = tri (m + n) + m

walk : (s m n : ℕ) → m + n ≡ s → unpair (tri s + m) ≡ (m , n)
walk zero zero zero _ = refl
walk zero zero (suc n) ()
walk zero (suc m) n ()
walk (suc s) zero n e rewrite +-zero (tri s + suc s) | +-suc (tri s) s | walk s s zero (+-zero s) = cong (zero ,_) (sym e)
walk (suc s) (suc m) n e rewrite +-suc (tri s + suc s) m | walk (suc s) m (suc n) (trans (+-suc m n) e) = refl

unpair-pair : (m n : ℕ) → unpair (pair m n) ≡ (m , n)
unpair-pair m n = walk (m + n) m n refl
