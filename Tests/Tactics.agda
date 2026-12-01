-- Tests.Tactics — regression tests for our own tactics (Prelude.Decide / ZTL.Decide, Prelude.Ring / RingTactic).
-- Each line is a claim the tactic must prove; Everything.agda imports this file, so the guard runs them.
-- (That they REJECT false claims was checked by hand, 26.11: a wrong decide leaves an unsolved ⊥, a wrong ring
-- shows the differing normal forms.)
module Tests.Tactics where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.RingTactic
open import ZTL.Values
open import ZTL.Decide
open import ZTL.ZAlgebra using (jT; dEq; eimp)
open import ZTL.ZMajority using (maj3)

p1 : (x : V) → (jT x ≡ T) ↔ (x ≡ T)
p1 = decide

p2 : (a b : V) → (eimp a b ≡ T) ↔ (a ≡ T → b ≡ T)
p2 = decide

p3 : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zand a b) (zand c d) ≡ T
p3 = decide

p4 : (a b c : V) → maj3 a b c ≡ F → ((a ≡ F) × (b ≡ F)) ⊎ ((a ≡ F) × (c ≡ F)) ⊎ ((b ≡ F) × (c ≡ F))
p4 = decide

p5 : ¬ ((a b : V) → ((a ≡ T) ↔ (b ≡ T)) → a ≡ b)
p5 = refute

p6 : ¬ ((x : V) → zor x (znot x) ≡ T)
p6 = refute


inter : (a b c e : ℕ) → (a + b) + (c + e) ≡ (a + c) + (b + e)
inter a b c e = ring

sq : (x : ℕ) → (x + 3) * (x + 3) ≡ x * x + 6 * x + 9
sq x = ring

sucs : (x y : ℕ) → suc x * suc y ≡ x * y + x + y + 1
sucs x y = ring

-- an atom that is not a variable: f applied
atoms : (f : ℕ → ℕ) (n : ℕ) → f n + f n * 2 ≡ 3 * f n
atoms f n = ring

le : (a b : ℕ) → a * b ≤ (a + 1) * (b + 2)
le a b = ring≤

le2 : (s n : ℕ) → suc n ≤ s + suc n
le2 s n = ring≤

-- a quantifier whose body stops depending on the variable (the arrow instance is INCOHERENT, the quantifier wins)
const-body : (x y : Bool) → (x && not x && y) ≡ false
const-body = decide
