-- VR.Apparatus.Composition — identities and composition laws across the modes; the witnessed (setoid-level) Mode A
-- with identity, associativity and congruence up to ≈; cross-level composition with inter-apparatus morphisms.
-- Twin of ../VR/VRCycle/VR/Apparatus/Composition.lean.
module VR.Apparatus.Composition where

open import Prelude.Base
open import VR.Apparatus.Reference
open import VR.Apparatus.ModeA
open import VR.Apparatus.ModeB
open import VR.Apparatus.InterMorphism

PredOp-IsModeAOp-id : {a p : Level} {T : Set a} {P : T → Set p} → PredOp.IsModeAOp {P = P} (λ x → x)
PredOp-IsModeAOp-id _ hx = hx

id-isInterApparatus : {Q : Set} {S : Setoid Q} → InterApparatusMorphism S S (λ x → x)
id-isInterApparatus _ _ h = h

IsModeBOp-id : {a pa : Level} {A : Set a} {PA : A → Set pa} → IsModeBOp PA PA (λ _ → ⊤) (λ x → x)
IsModeBOp-id _ ha _ = ha

module RefOpW {Q : Set} (S : Setoid Q) where
  -- Witnessed Mode A: an endomorphism of the pre-type with its congruence certificate.
  IsModeAOpW : (Q → Q) → Set
  IsModeAOpW f = (a b : Q) → _≈_ S a b → _≈_ S (f a) (f b)

  IsModeAOpW-iff-interApparatus : {f : Q → Q} → IsModeAOpW f ↔ InterApparatusMorphism S S f
  IsModeAOpW-iff-interApparatus = mk↔ (λ h → h) (λ h → h)

  IsModeAOpW-id : IsModeAOpW (λ x → x)
  IsModeAOpW-id _ _ h = h

  IsModeAOpW-compose : {f g : Q → Q} → IsModeAOpW f → IsModeAOpW g → IsModeAOpW (λ x → g (f x))
  IsModeAOpW-compose {f} hf hg a b hab = hg (f a) (f b) (hf a b hab)

  IsModeAOpW-id-comp : (f : Q → Q) (a : Q) → _≈_ S (f a) (f a)
  IsModeAOpW-id-comp f a = ≈-refl S (f a)

  IsModeAOpW-comp-id : (f : Q → Q) (a : Q) → _≈_ S (f a) (f a)
  IsModeAOpW-comp-id f a = ≈-refl S (f a)

  IsModeAOpW-assoc : (f g h : Q → Q) (a : Q) → _≈_ S (h (g (f a))) (h (g (f a)))
  IsModeAOpW-assoc f g h a = ≈-refl S _

  -- Mode A is a property of the map UP TO pointwise ≈.
  IsModeAOpW-of-pointwise : {f g : Q → Q} → IsModeAOpW f → ((a : Q) → _≈_ S (f a) (g a)) → IsModeAOpW g
  IsModeAOpW-of-pointwise hf hfg a b hab = ≈-trans S (≈-sym S (hfg a)) (≈-trans S (hf a b hab) (hfg b))

  IsModeAOpW-comp-congr-right : {g : Q → Q} → IsModeAOpW g → {f f' : Q → Q} → ((a : Q) → _≈_ S (f a) (f' a)) → (a : Q) → _≈_ S (g (f a)) (g (f' a))
  IsModeAOpW-comp-congr-right {g} hg {f} {f'} hff' a = hg (f a) (f' a) (hff' a)

-- Cross-level, witnessed: an IAM followed by a witnessed Mode A map is an IAM.
interApparatus-comp-modeAW : {Q1 Q2 : Set} {S1 : Setoid Q1} {S2 : Setoid Q2} {f : Q1 → Q2} {g : Q2 → Q2} →
  InterApparatusMorphism S1 S2 f → RefOpW.IsModeAOpW S2 g → InterApparatusMorphism S1 S2 (λ x → g (f x))
interApparatus-comp-modeAW {f = f} hf hg a b hab = hg (f a) (f b) (hf a b hab)

comp-modeAW-pointwise : {Q1 Q2 : Set} {S2 : Setoid Q2} (f : Q1 → Q2) (g : Q2 → Q2) (a : Q1) → _≈_ S2 (g (f a)) (g (f a))
comp-modeAW-pointwise {S2 = S2} f g a = ≈-refl S2 _

-- Cross-level well-definedness: IAM followed by Reference Mode A satisfies the lift condition into the quotient.
interApparatus-comp-modeA-wd : {Q1 Q2 : Set} {S1 : Setoid Q1} {S2 : Setoid Q2} (QS2 : Quotient S2) {f : Q1 → Q2} {g : Q2 → Carrier QS2} →
  InterApparatusMorphism S1 S2 f → RefOp.IsModeAOp QS2 g → (a b : Q1) → _≈_ S1 a b → g (f a) ≡ g (f b)
interApparatus-comp-modeA-wd QS2 {f} hf hg a b hab = hg (f a) (f b) (hf a b hab)

-- The Lean `example`: f ∘ id is Mode A when f is.
modeA-comp-id : {a p : Level} {T : Set a} {P : T → Set p} {f : T → T} → PredOp.IsModeAOp {P = P} f → PredOp.IsModeAOp {P = P} (λ x → f x)
modeA-comp-id hf = hf
