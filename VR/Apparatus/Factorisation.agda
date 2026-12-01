-- VR.Apparatus.Factorisation — operand-not-operation: f a is operational when f agrees AT a with some globally
-- operational g. Twin of ../VR/VRCycle/VR/Apparatus/Factorisation.lean.
module VR.Apparatus.Factorisation where

open import Prelude.Base using (_≡_; refl; sym)
open import Prelude.Level
open import VR.Apparatus.ModeB

substℓ : {a b : Level} {A : Set a} (P : A → Set b) {x y : A} → x ≡ y → P x → P y
substℓ P refl p = p

module _ {a b pa pb : Level} {A : Set a} {B : Set b} where
  Factorisable : (A → Set pa) → (B → Set pb) → (A → B) → A → Set (a ⊔ b ⊔ pa ⊔ pb)
  Factorisable PA PB f x = Σℓ (A → B) (λ g → ((y : A) → PA y → PB (g y)) ×ℓ (f x ≡ g x))

  -- The operand determines operationality.
  operand-determines-operational : {PA : A → Set pa} {PB : B → Set pb} (f : A → B) (x : A) → PA x → Factorisable PA PB f x → PB (f x)
  operand-determines-operational {PB = PB} f x hx (g , hg , e) = substℓ PB (sym e) (hg x hx)

  factorisable-implies-isModeBOp : {w : Level} {PA : A → Set pa} {PB : B → Set pb} {f : A → B} {W : A → Set w} →
    ((x : A) → W x → Factorisable PA PB f x) → IsModeBOp PA PB W f
  factorisable-implies-isModeBOp {PA = PA} {PB} {f} hw x hx hwx = operand-determines-operational {PA = PA} {PB} f x hx (hw x hwx)

  -- W = Factorisable PA PB f is itself a Mode B witness.
  IsModeBOp-of-factorisable : {PA : A → Set pa} {PB : B → Set pb} {f : A → B} → IsModeBOp PA PB (Factorisable PA PB f) f
  IsModeBOp-of-factorisable {PA} {PB} {f} = factorisable-implies-isModeBOp {PA = PA} {PB} {f} {Factorisable PA PB f} (λ _ h → h)

  Factorisable-lift : {PA : A → Set pa} {PB : B → Set pb} {f : A → B} → Σℓ A (λ x → PA x ×ℓ Factorisable PA PB f x) → Σℓ B PB
  Factorisable-lift {PA} {PB} {f} = IsModeBOp-lift {PA = PA} {PB} {Factorisable PA PB f} {f} (IsModeBOp-of-factorisable {PA = PA} {PB} {f})

  Factorisable-lift-val : {PA : A → Set pa} {PB : B → Set pb} {f : A → B} (x : Σℓ A (λ x → PA x ×ℓ Factorisable PA PB f x)) →
    fst (Factorisable-lift {PA = PA} {PB} {f} x) ≡ f (fst x)
  Factorisable-lift-val x = refl
