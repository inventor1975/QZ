-- ZTL.Cover — when a connective's value is T (or F): the cover lemmas of ../ZTL/lean/ZTL.lean (cover_*_T, used by
-- the metatheory). Lean proves them by `decide`; here by enumerating the nine cells.
module ZTL.Cover where

open import Prelude.Base
open import ZTL.Values

not-T-to : (a : V) → znot a ≡ T → a ≡ F
not-T-to T ()
not-T-to F _ = refl
not-T-to Z ()

not-T-from : {a : V} → a ≡ F → znot a ≡ T
not-T-from refl = refl

and-T-split : (a b : V) → zand a b ≡ T → (a ≡ T) × (b ≡ T)
and-T-split T T _ = refl , refl
and-T-split T F ()
and-T-split T Z ()
and-T-split F T ()
and-T-split F F ()
and-T-split F Z ()
and-T-split Z T ()
and-T-split Z F ()
and-T-split Z Z ()

and-T-intro : {a b : V} → a ≡ T → b ≡ T → zand a b ≡ T
and-T-intro refl refl = refl

or-T-split : (a b : V) → zor a b ≡ T → (a ≡ T) ⊎ (b ≡ T)
or-T-split T _ _ = inl refl
or-T-split F T _ = inr refl
or-T-split F F ()
or-T-split F Z ()
or-T-split Z T _ = inr refl
or-T-split Z F ()
or-T-split Z Z ()

or-T-l : {a : V} (b : V) → a ≡ T → zor a b ≡ T
or-T-l T refl = refl
or-T-l F refl = refl
or-T-l Z refl = refl

or-T-r : (a : V) {b : V} → b ≡ T → zor a b ≡ T
or-T-r T refl = refl
or-T-r F refl = refl
or-T-r Z refl = refl

imp-T-split : (a b : V) → zimp a b ≡ T → (a ≡ F) ⊎ (b ≡ T)
imp-T-split F _ _ = inl refl
imp-T-split T T _ = inr refl
imp-T-split T F ()
imp-T-split T Z ()
imp-T-split Z T _ = inr refl
imp-T-split Z F ()
imp-T-split Z Z ()

imp-T-l : {a : V} (b : V) → a ≡ F → zimp a b ≡ T
imp-T-l T refl = refl
imp-T-l F refl = refl
imp-T-l Z refl = refl

imp-T-r : (a : V) {b : V} → b ≡ T → zimp a b ≡ T
imp-T-r T refl = refl
imp-T-r F refl = refl
imp-T-r Z refl = refl

------------------------------------------------------------------------
-- The ↔ forms (Lean: cover_*_T / cover_*_F), and the definitional laws of → ⊕ ↔ through ∨ ∧ ¬.

FZ : V → Set
FZ a = (a ≡ F) ⊎ (a ≡ Z)

not-T : (a : V) → (znot a ≡ T) ↔ (a ≡ F)
not-T a = mk↔ (not-T-to a) not-T-from

not-F : (a : V) → (znot a ≡ F) ↔ ((a ≡ T) ⊎ (a ≡ Z))
not-F T = mk↔ (λ _ → inl refl) (λ _ → refl)
not-F F = mk↔ (λ ()) (λ { (inl ()) ; (inr ()) })
not-F Z = mk↔ (λ _ → inr refl) (λ _ → refl)

and-T : (a b : V) → (zand a b ≡ T) ↔ ((a ≡ T) × (b ≡ T))
and-T a b = mk↔ (and-T-split a b) (λ { (x , y) → and-T-intro x y })

or-T : (a b : V) → (zor a b ≡ T) ↔ ((a ≡ T) ⊎ (b ≡ T))
or-T a b = mk↔ (or-T-split a b) (λ { (inl x) → or-T-l b x ; (inr y) → or-T-r a y })

noFZT : ¬ FZ T
noFZT (inl ())
noFZT (inr ())

and-F : (a b : V) → (zand a b ≡ F) ↔ (FZ a ⊎ FZ b)
and-F T T = mk↔ (λ ()) (λ { (inl h) → ⊥-elim (noFZT h) ; (inr h) → ⊥-elim (noFZT h) })
and-F T F = mk↔ (λ _ → inr (inl refl)) (λ _ → refl)
and-F T Z = mk↔ (λ _ → inr (inr refl)) (λ _ → refl)
and-F F b = mk↔ (λ _ → inl (inl refl)) (λ _ → fl b)
  where
  fl : (b : V) → zand F b ≡ F
  fl T = refl
  fl F = refl
  fl Z = refl
and-F Z b = mk↔ (λ _ → inl (inr refl)) (λ _ → fl b)
  where
  fl : (b : V) → zand Z b ≡ F
  fl T = refl
  fl F = refl
  fl Z = refl

or-F : (a b : V) → (zor a b ≡ F) ↔ (FZ a × FZ b)
or-F T b = mk↔ (λ h → ⊥-elim (tf b h)) (λ h → ⊥-elim (noFZT (fst h)))
  where
  tf : (b : V) → ¬ (zor T b ≡ F)
  tf T ()
  tf F ()
  tf Z ()
or-F F T = mk↔ (λ ()) (λ h → ⊥-elim (noFZT (snd h)))
or-F F F = mk↔ (λ _ → inl refl , inl refl) (λ _ → refl)
or-F F Z = mk↔ (λ _ → inl refl , inr refl) (λ _ → refl)
or-F Z T = mk↔ (λ ()) (λ h → ⊥-elim (noFZT (snd h)))
or-F Z F = mk↔ (λ _ → inr refl , inl refl) (λ _ → refl)
or-F Z Z = mk↔ (λ _ → inr refl , inr refl) (λ _ → refl)

-- imp-def is ZTL.Values.imp-def.
xor-def : (p q : V) → zxor p q ≡ zor (zand p (znot q)) (zand (znot p) q)
xor-def = enum₂ zxor (λ p q → zor (zand p (znot q)) (zand (znot p) q)) refl

xnor-def : (p q : V) → zxnor p q ≡ zor (zand p q) (zand (znot p) (znot q))
xnor-def = enum₂ zxnor (λ p q → zor (zand p q) (zand (znot p) (znot q))) refl
