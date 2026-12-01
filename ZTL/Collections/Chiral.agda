-- ZTL.Collections.Chiral — chirality as identity RELATIVE TO PROBES. Twin of ../ZTL/lean/ZChiral.lean.
--   T  the same construction (the same figure);  F  a probe in the family gives different readings (a witness);
--   Z  neither: different constructions, no probe in the family tells them apart.
-- Enantiomers: Z under distances, F under orientation; mirror twice: T; a collinear figure stays Z.
-- The verdict only sharpens under more probes: Z → F, never revoked (against VR N12 Levels.revoked).
-- Neighbours: Kant 1768 (incongruent counterparts), Kelvin 1904, Black 1952.
module ZTL.Collections.Chiral where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import Prelude.Int
open import ZTL.Values

-- A labelled triangle: three points with integer coordinates.
data Fig : Set where
  fig : (ax ay bx by cx cy : ℤ) → Fig

axOf ayOf bxOf byOf cxOf cyOf : Fig → ℤ
axOf (fig a _ _ _ _ _) = a
ayOf (fig _ a _ _ _ _) = a
bxOf (fig _ _ a _ _ _) = a
byOf (fig _ _ _ a _ _) = a
cxOf (fig _ _ _ _ a _) = a
cyOf (fig _ _ _ _ _ a) = a

_≟F_ : (f g : Fig) → Dec (f ≡ g)
fig a b c d e h ≟F fig a' b' c' d' e' h' with a ≟ℤ a'
... | no ne = no (λ q → ne (cong axOf q))
... | yes refl with b ≟ℤ b'
...   | no ne = no (λ q → ne (cong ayOf q))
...   | yes refl with c ≟ℤ c'
...     | no ne = no (λ q → ne (cong bxOf q))
...     | yes refl with d ≟ℤ d'
...       | no ne = no (λ q → ne (cong byOf q))
...       | yes refl with e ≟ℤ e'
...         | no ne = no (λ q → ne (cong cxOf q))
...         | yes refl with h ≟ℤ h'
...           | no ne = no (λ q → ne (cong cyOf q))
...           | yes refl = yes refl

-- The mirror image in the y-axis.
mirror : Fig → Fig
mirror (fig a b c d e h) = fig (-ℤ a) b (-ℤ c) d (-ℤ e) h

Probe : Set
Probe = Fig → ℤ

sq : ℤ → ℤ
sq x = x *ℤ x

dAB dBC dCA orient : Probe
dAB f = sq (axOf f -ℤ bxOf f) +ℤ sq (ayOf f -ℤ byOf f)
dBC f = sq (bxOf f -ℤ cxOf f) +ℤ sq (byOf f -ℤ cyOf f)
dCA f = sq (cxOf f -ℤ axOf f) +ℤ sq (cyOf f -ℤ ayOf f)
-- Orientation: the cross product (B − A) × (C − A); its sign is the handedness.
orient f = (bxOf f -ℤ axOf f) *ℤ (cyOf f -ℤ ayOf f) -ℤ (byOf f -ℤ ayOf f) *ℤ (cxOf f -ℤ axOf f)

achiral chiral : List Probe
achiral = dAB ∷ dBC ∷ dCA ∷ []
chiral = achiral ++ (orient ∷ [])

decB : {P : Set} → Dec P → Bool → Bool → Bool
decB (yes _) a b = a
decB (no _) a b = b

-- Some probe in the family gives different readings (a witness).
differs : List Probe → Fig → Fig → Bool
differs [] f g = false
differs (p ∷ ps) f g = decB (p f ≟ℤ p g) (differs ps f g) true

decV : {P : Set} → Dec P → V → V → V
decV (yes _) a b = a
decV (no _) a b = b

-- The identity verdict relative to a probe family.
idv : List Probe → Fig → Fig → V
idv P f g = decV (f ≟F g) T (if differs P f g then F else Z)

------------------------------------------------------------------------
-- The verdict only sharpens — general

differs-append : (P Q : List Probe) (f g : Fig) → differs P f g ≡ true → differs (P ++ Q) f g ≡ true
differs-append [] Q f g ()
differs-append (p ∷ ps) Q f g h with p f ≟ℤ p g
... | yes _ = differs-append ps Q f g h
... | no _ = refl

-- A witnessed difference stays witnessed under more probes.
sharpen-F : (P Q : List Probe) (f g : Fig) → idv P f g ≡ F → idv (P ++ Q) f g ≡ F
sharpen-F P Q f g h with f ≟F g
... | yes _ = ⊥-elim (diff T F refl h)
... | no _ with differs P f g in eq
...   | true rewrite differs-append P Q f g eq = refl
...   | false = ⊥-elim (diff Z F refl h)

-- Sameness of construction does not depend on the probes.
sharpen-T : (P Q : List Probe) (f g : Fig) → idv P f g ≡ T → idv Q f g ≡ T
sharpen-T P Q f g h with f ≟F g
... | yes _ = refl
... | no _ with differs P f g
...   | true = ⊥-elim (diff F T refl h)
...   | false = ⊥-elim (diff Z T refl h)

-- Z never becomes T by more probes: probes can only witness a difference.
sharpen-Z-not-T : (P Q : List Probe) (f g : Fig) → idv P f g ≡ Z → ¬ (idv (P ++ Q) f g ≡ T)
sharpen-Z-not-T P Q f g h hT = diff Z T refl (trans (sym h) (sharpen-T (P ++ Q) P f g hT))

------------------------------------------------------------------------
-- The geometry, on concrete figures

-- A scalene right triangle: A = (0,0), B = (2,0), C = (0,1).
t0 : Fig
t0 = fig (pos 0) (pos 0) (pos 2) (pos 0) (pos 0) (pos 1)

-- Three collinear points.
line0 : Fig
line0 = fig (pos 0) (pos 0) (pos 1) (pos 0) (pos 3) (pos 0)

enantiomers-same-distances : (dAB (mirror t0) ≡ dAB t0) × (dBC (mirror t0) ≡ dBC t0) ×
                             (dCA (mirror t0) ≡ dCA t0) × ¬ (mirror t0 ≡ t0)
enantiomers-same-distances = refl , refl , refl , (λ q → neq (cong bxOf q))
  where
  neq : ¬ (negsuc 1 ≡ pos 2)
  neq ()

enantiomers-Z-achiral : idv achiral t0 (mirror t0) ≡ Z
enantiomers-Z-achiral = refl

-- The chiral probe witnesses the difference: identity F. Orientation +2 against −2.
enantiomers-F-chiral : (idv chiral t0 (mirror t0) ≡ F) × (orient t0 ≡ pos 2) × (orient (mirror t0) ≡ negsuc 1)
enantiomers-F-chiral = refl , refl , refl

-- A collinear figure: orientation 0 on both sides — even the chiral probe leaves Z.
collinear-Z-chiral : idv chiral line0 (mirror line0) ≡ Z
collinear-Z-chiral = refl

mirror-twice-T : idv chiral t0 (mirror (mirror t0)) ≡ T
mirror-twice-T = refl

-- Mirror twice is the identity on every figure.
mirror-mirror : (f : Fig) → mirror (mirror f) ≡ f
mirror-mirror (fig a b c d e h) rewrite neg-neg a | neg-neg c | neg-neg e = refl
