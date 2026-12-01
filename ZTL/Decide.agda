-- ZTL.Decide — the Dec instances for the values T/F/Z, so that Prelude.Decide's `decide` proves any claim built from
-- ≡ on V, the connectives, and ∀ / ∃ over V (and Bool). This is the Agda twin of Lean's `by decide` over V: the claim
-- is proved by running the decision, and a wrong claim does not type-check.
module ZTL.Decide where

open import Prelude.Base
open import Prelude.Decide public
open import ZTL.Values

_≟V_ : (a b : V) → Dec (a ≡ b)
T ≟V T = yes refl
T ≟V F = no (λ ())
T ≟V Z = no (λ ())
F ≟V T = no (λ ())
F ≟V F = yes refl
F ≟V Z = no (λ ())
Z ≟V T = no (λ ())
Z ≟V F = no (λ ())
Z ≟V Z = yes refl

dec-∀V : {P : V → Set} → Dec (P T) → Dec (P F) → Dec (P Z) → Dec ((x : V) → P x)
dec-∀V (yes pT) (yes pF) (yes pZ) = yes λ { T → pT ; F → pF ; Z → pZ }
dec-∀V (no n) _ _ = no (λ h → n (h T))
dec-∀V (yes _) (no n) _ = no (λ h → n (h F))
dec-∀V (yes _) (yes _) (no n) = no (λ h → n (h Z))

dec-∃V : {P : V → Set} → Dec (P T) → Dec (P F) → Dec (P Z) → Dec (Σ V P)
dec-∃V (yes p) _ _ = yes (T , p)
dec-∃V (no _) (yes p) _ = yes (F , p)
dec-∃V (no _) (no _) (yes p) = yes (Z , p)
dec-∃V (no nT) (no nF) (no nZ) = no λ { (T , p) → nT p ; (F , p) → nF p ; (Z , p) → nZ p }

instance
  i-≡V : {a b : V} → Dec (a ≡ b)
  i-≡V {a} {b} = a ≟V b

  i-∀V : {P : V → Set} {{_ : Dec (P T)}} {{_ : Dec (P F)}} {{_ : Dec (P Z)}} → Dec ((x : V) → P x)
  i-∀V {{dT}} {{dF}} {{dZ}} = dec-∀V dT dF dZ

  i-∃V : {P : V → Set} {{_ : Dec (P T)}} {{_ : Dec (P F)}} {{_ : Dec (P Z)}} → Dec (Σ V P)
  i-∃V {{dT}} {{dF}} {{dZ}} = dec-∃V dT dF dZ
