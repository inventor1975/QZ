-- VR.Apparatus.ModeA — Mode A: an operation stays in the operational register and lifts at zero cost — to the
-- subtype Σ T P (predicate wrapping) or through the quotient (reference semantics). Twin of
-- ../VR/VRCycle/VR/Apparatus/ModeA.lean (namespaces PredicateOperationality / ReferenceOperationality → modules
-- PredOp / RefOp). The quotient is the explicit structure of VR.Apparatus.Reference; Lean's definitional
-- computation rule `Quotient.lift f h ⟦a⟧ = f a` is its field lift-β.
module VR.Apparatus.ModeA where

open import Prelude.Base
open import Prelude.Level using (Σℓ; _,_; fst; snd)
open import VR.Apparatus.Reference

module PredOp {a p : Level} {T : Set a} {P : T → Set p} where
  -- f preserves P.
  IsModeAOp : (T → T) → Set (a ⊔ p)
  IsModeAOp f = (x : T) → P x → P (f x)

  IsModeAOp₂ : (T → T → T) → Set (a ⊔ p)
  IsModeAOp₂ f = (x y : T) → P x → P y → P (f x y)

  -- The lift IS the pair constructor: staying in the register is free.
  modeA-liftFn : {f : T → T} → IsModeAOp f → Σℓ T P → Σℓ T P
  modeA-liftFn {f} hf (x , hx) = f x , hf x hx

  modeA-lift : {f : T → T} (hf : IsModeAOp f) (x : Σℓ T P) → fst (modeA-liftFn hf x) ≡ f (fst x)
  modeA-lift hf x = refl

  modeA-liftFn₂ : {f : T → T → T} → IsModeAOp₂ f → Σℓ T P → Σℓ T P → Σℓ T P
  modeA-liftFn₂ {f} hf (x , hx) (y , hy) = f x y , hf x y hx hy

  modeA-lift₂ : {f : T → T → T} (hf : IsModeAOp₂ f) (x y : Σℓ T P) → fst (modeA-liftFn₂ hf x y) ≡ f (fst x) (fst y)
  modeA-lift₂ hf x y = refl

  -- Mode A endomorphisms compose.
  IsModeAOp-compose : {f g : T → T} → IsModeAOp f → IsModeAOp g → IsModeAOp (λ x → g (f x))
  IsModeAOp-compose {f} hf hg x hx = hg (f x) (hf x hx)

module RefOp {Q : Set} {S : Setoid Q} (QS : Quotient S) where
  -- A map into the quotient is Mode A if it respects the equivalence (the well-definedness condition of lift).
  IsModeAOp : (Q → Carrier QS) → Set
  IsModeAOp f = (a b : Q) → _≈_ S a b → f a ≡ f b

  modeA-liftFn : {f : Q → Carrier QS} → IsModeAOp f → Carrier QS → Carrier QS
  modeA-liftFn {f} hf = lift QS f hf

  -- Computation rule (Lean: rfl; here the quotient's lift-β).
  modeA-lift : {f : Q → Carrier QS} (hf : IsModeAOp f) (a : Q) → modeA-liftFn hf (mk QS a) ≡ f a
  modeA-lift {f} hf a = lift-β QS f hf a

  -- Mode A operations compose (through the lifted map).
  IsModeAOp-compose : {f g : Q → Carrier QS} → IsModeAOp f → (hg : IsModeAOp g) → IsModeAOp (λ a → modeA-liftFn hg (f a))
  IsModeAOp-compose hf hg a b hab = cong (modeA-liftFn hg) (hf a b hab)
