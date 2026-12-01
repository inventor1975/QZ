-- ZTL.ZProv — provenance: the greedy connectives have no additive and no multiplicative unit (the obstruction to a
-- semiring embedding), and retracting a source only lowers trust.
-- Twin of ../ZTL/lean/ZProv.lean (Logik2, 2026-11-28). Nat.beq is eqb.
module ZTL.ZProv where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Decide using (decide)
open import ZTL.ContextClosure using (eqb; eqb-refl)

data Prov : Set where
  var : ℕ → Prov
  pzero : Prov
  pone : Prov
  add : Prov → Prov → Prov
  mul : Prov → Prov → Prov

Trust : Set
Trust = ℕ → V

greedy-no-additive-unit : (e : V) → ¬ ((a : V) → zor e a ≡ a)
greedy-no-additive-unit = decide

greedy-no-multiplicative-unit : (e : V) → ¬ ((a : V) → zand e a ≡ a)
greedy-no-multiplicative-unit = decide

greedy-obstruction : (zor F Z ≡ F) × (zand T Z ≡ F)
greedy-obstruction = refl , refl

retract : Trust → ℕ → Trust
retract τ x n = if eqb n x then F else τ n

natBeq-refl : (n : ℕ) → eqb n n ≡ true
natBeq-refl = eqb-refl

trustLe : V → V → Bool
trustLe T T = true
trustLe T F = false
trustLe T Z = false
trustLe F T = true
trustLe F F = true
trustLe F Z = true
trustLe Z T = true
trustLe Z F = false
trustLe Z Z = true

trustLe-refl : (a : V) → trustLe a a ≡ true
trustLe-refl T = refl
trustLe-refl F = refl
trustLe-refl Z = refl

trustLe-F : (a : V) → trustLe F a ≡ true
trustLe-F T = refl
trustLe-F F = refl
trustLe-F Z = refl

retract-le : (τ : Trust) (x n : ℕ) → trustLe (retract τ x n) (τ n) ≡ true
retract-le τ x n with eqb n x
... | true = trustLe-F (τ n)
... | false = trustLe-refl (τ n)

evG : Trust → Prov → V
evG τ (var n) = τ n
evG τ pzero = F
evG τ pone = T
evG τ (add p q) = zor (evG τ p) (evG τ q)
evG τ (mul p q) = zand (evG τ p) (evG τ q)
