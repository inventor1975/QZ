-- VR.Numbers.IntegersCR — integer pairs as a commutative ring WITH cancellation up to intEq (IntExpr.cr), and the
-- ring identities between pairs-as-atoms that need m + (−m) = 0 (Lean's int_ring). Twin of the IntExpr.cr part of
-- ../VR/VRCycle/VR/Numbers/IntegersOp.lean, and of intPos_numeral_succ (IntegersOrd.lean).
module VR.Numbers.IntegersCR where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm

intcr : CR IntExpr
intcr = record { csr = intcsr ; add-neg = iadd-ineg }

open CRN intcr using (numeral; eq-of-normC)
open Norm intcsr renaming (eval to evalI)

-- int_ring: pairs as atoms, with cancellation.
int-ring : (env : ℕ → IntExpr) (e₁ e₂ : PE) → cancelP (normC e₁) ≡ cancelP (normC e₂) → intEq (evalI env e₁) (evalI env e₂)
int-ring = eq-of-normC

-- A check that needs cancellation: (x + y) + (−x) ≈ y.
cancel-example : (x y : IntExpr) → intEq (iadd (iadd x y) (ineg x)) y
cancel-example x y = int-ring (envOf zeroI (x ∷ y ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) refl

intPos-numeral-succ : (c : ℕ) → intPos (numeral (suc c))
intPos-numeral-succ zero = intPos-respects oneI (iadd oneI zeroI) (intEq-symm (iadd oneI zeroI) oneI (iadd-zero oneI)) intPos-one
intPos-numeral-succ (suc c) = intPos-add oneI (numeral (suc c)) intPos-one (intPos-numeral-succ c)

-- Chains of intEq. intEq unfolds to an equation of VR numbers and is not invertible, so Agda cannot infer the
-- middle pairs from proofs; the Chain record keeps them visible in its type (the fix for Agda's trap 2).
record Chain (x y : IntExpr) : Set where
  constructor ch
  field prf : intEq x y
open Chain public

infix 1 beginᵢ_
infixr 2 _≈⟨_⟩_
infix 3 _∎ᵢ

beginᵢ_ : {x y : IntExpr} → Chain x y → intEq x y
beginᵢ c = prf c

_≈⟨_⟩_ : (x : IntExpr) {y z : IntExpr} → intEq x y → Chain y z → Chain x z
_≈⟨_⟩_ x {y} {z} p (ch q) = ch (intEq-trans x y z p q)

_∎ᵢ : (x : IntExpr) → Chain x x
x ∎ᵢ = ch (intEq-refl x)

imul-congr-left : (e e' f : IntExpr) → intEq e e' → intEq (imul e f) (imul e' f)
imul-congr-left e e' f h = imul-respects e e' f f h (intEq-refl f)

imul-congr-right : (e f f' : IntExpr) → intEq f f' → intEq (imul e f) (imul e f')
imul-congr-right e f f' h = imul-respects e e f f' (intEq-refl e) h

iadd-congr : (e e' f f' : IntExpr) → intEq e e' → intEq f f' → intEq (iadd e f) (iadd e' f')
iadd-congr = iadd-respects

-- Environment of up to eight integer pairs.
envI : List IntExpr → ℕ → IntExpr
envI = envOf zeroI
