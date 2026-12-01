-- VR.Apparatus.ModeB — Mode B: a (possibly classically built) f is operationally evaluable on operands carrying a
-- witness W; Mode A is the case W = ⊤; Mode B maps compose with accumulating witnesses.
-- Twin of ../VR/VRCycle/VR/Apparatus/ModeB.lean.
module VR.Apparatus.ModeB where

open import Prelude.Base using (⊤; tt; _≡_; refl)
open import Prelude.Level
open import VR.Apparatus.ModeA

module _ {a b pa pb w : Level} {A : Set a} {B : Set b} where
  IsModeBOp : (A → Set pa) → (B → Set pb) → (A → Set w) → (A → B) → Set (a ⊔ pa ⊔ pb ⊔ w)
  IsModeBOp PA PB W f = (x : A) → PA x → W x → PB (f x)

  -- Mode B lift: from W-enriched operational operands to operational results.
  IsModeBOp-lift : {PA : A → Set pa} {PB : B → Set pb} {W : A → Set w} {f : A → B} → IsModeBOp PA PB W f →
    Σℓ A (λ x → PA x ×ℓ W x) → Σℓ B PB
  IsModeBOp-lift {f = f} hf (x , hx , hw) = f x , hf x hx hw

  IsModeBOp-lift-val : {PA : A → Set pa} {PB : B → Set pb} {W : A → Set w} {f : A → B} (hf : IsModeBOp PA PB W f)
    (x : Σℓ A (λ x → PA x ×ℓ W x)) → fst (IsModeBOp-lift {PA = PA} {PB} {W} {f} hf x) ≡ f (fst x)
  IsModeBOp-lift-val hf x = refl

-- Mode A is Mode B with the trivial witness.
IsModeAOp-iff-IsModeBOp : {t p : Level} {T : Set t} {P : T → Set p} {f : T → T} →
  PredOp.IsModeAOp {P = P} f ↔ℓ IsModeBOp P P (λ _ → ⊤) f
IsModeAOp-iff-IsModeBOp = mk↔ℓ (λ h x hx _ → h x hx) (λ h x hx → h x hx tt)

IsModeAOp-toModeBOp : {t p : Level} {T : Set t} {P : T → Set p} {f : T → T} → PredOp.IsModeAOp {P = P} f → IsModeBOp P P (λ _ → ⊤) f
IsModeAOp-toModeBOp {P = P} {f} hf = to (IsModeAOp-iff-IsModeBOp {P = P} {f}) hf

-- Mode B operations compose; the witness accumulates.
IsModeBOp-compose : {a b c pa pb pc wa wb : Level} {A : Set a} {B : Set b} {C : Set c} {PA : A → Set pa} {PB : B → Set pb} {PC : C → Set pc}
  {WA : A → Set wa} {WB : B → Set wb} {f : A → B} {g : B → C} → IsModeBOp PA PB WA f → IsModeBOp PB PC WB g →
  IsModeBOp PA PC (λ x → WA x ×ℓ WB (f x)) (λ x → g (f x))
IsModeBOp-compose {f = f} hf hg x hx (hw1 , hw2) = hg (f x) (hf x hx hw1) hw2
