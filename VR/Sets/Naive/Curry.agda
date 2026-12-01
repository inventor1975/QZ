-- VR.Sets.Naive.Curry — Stage N14: path 1 ("Weber inside ZTL"), first milestone. No three-valued truth-functional
-- conditional that is classical on clean values and validates Z → Z supports naive comprehension (Curry sets C₁, C₂).
-- Path 1 must leave three-valued truth-functionality. Twin of ../VR/VRCycle/VR/SetsNaive/Curry.lean (namespace Cur).
-- Constructors prefixed c (cvar cabs cbot cmem cimp).
module VR.Sets.Naive.Curry where

open import Prelude.Base
open import ZTL.Values using (V; T; F; Z; zimp; zor; znot)

-- The value equations admit no simultaneous solution.
curry-two : (f : V → V → V) → f T F ≡ F → f F F ≡ T → f F T ≡ T → f Z Z ≡ T →
  (v w : V) → v ≡ f v F → w ≡ f w (f w F) → ⊥
curry-two f hTF hFF hFT hZZ T w hv hw with trans hv hTF
... | ()
curry-two f hTF hFF hFT hZZ F w hv hw with trans hv hFF
... | ()
curry-two f hTF hFF hFT hZZ Z T hv hw with trans hw (trans (cong (f T) hTF) hTF)
... | ()
curry-two f hTF hFF hFT hZZ Z F hv hw with trans hw (trans (cong (f F) hFF) hFT)
... | ()
curry-two f hTF hFF hFT hZZ Z Z hv hw with trans hw (trans (cong (f Z) (sym hv)) hZZ)
... | ()

data CTm : Set
data CFm : Set
data CTm where
  cvar : ℕ → CTm
  cabs : CFm → CTm
data CFm where
  cbot : CFm
  cmem : CTm → CTm → CFm
  cimp : CFm → CFm → CFm

ctsubst : ℕ → CTm → CTm → CTm
cfsubst : ℕ → CTm → CFm → CFm
ctsubst k c (cvar n) with n ≟ℕ k
... | yes _ = c
... | no _ = cvar n
ctsubst k c (cabs φ) = cabs (cfsubst (suc k) c φ)
cfsubst k c cbot = cbot
cfsubst k c (cmem a b) = cmem (ctsubst k c a) (ctsubst k c b)
cfsubst k c (cimp φ ψ) = cimp (cfsubst k c φ) (cfsubst k c ψ)

-- A compositional, TRANSPARENT valuation for a truth-functional conditional f.
record Transparent (f : V → V → V) : Set where
  field
    val : CFm → V
    bot : val cbot ≡ F
    imp : (φ ψ : CFm) → val (cimp φ ψ) ≡ f (val φ) (val ψ)
    comp : (a : CTm) (φ : CFm) → val (cmem a (cabs φ)) ≡ val (cfsubst 0 a φ)
open Transparent public

cx0 : CTm
cx0 = cvar 0

C1 C2 : CTm
C1 = cabs (cimp (cmem cx0 cx0) cbot)                         -- {x : x∈x → ⊥}
C2 = cabs (cimp (cmem cx0 cx0) (cimp (cmem cx0 cx0) cbot))   -- {x : x∈x → (x∈x → ⊥)}

-- NO THREE-VALUED MODEL: no conditional classical on clean values and validating Z → Z supports naive comprehension.
no-transparent : (f : V → V → V) → f T F ≡ F → f F F ≡ T → f F T ≡ T → f Z Z ≡ T → Transparent f → ⊥
no-transparent f hTF hFF hFT hZZ M = curry-two f hTF hFF hFT hZZ _ _ h1 h2
  where
  X1 = val M (cmem C1 C1)
  X2 = val M (cmem C2 C2)
  h1 : X1 ≡ f X1 F
  h1 = trans (comp M C1 (cimp (cmem cx0 cx0) cbot)) (trans (imp M (cmem C1 C1) cbot) (cong (f X1) (bot M)))
  h2 : X2 ≡ f X2 (f X2 F)
  h2 = trans (comp M C2 (cimp (cmem cx0 cx0) (cimp (cmem cx0 cx0) cbot)))
         (trans (imp M (cmem C2 C2) (cimp (cmem C2 C2) cbot)) (cong (f X2) (trans (imp M (cmem C2 C2) cbot) (cong (f X2) (bot M)))))

-- The K3 material conditional escapes (Z → Z ≠ T) — and pays with p → p failing at the mark (N10).
k3-escapes : (zimp Z Z ≡ F) × (zor (znot Z) Z ≡ F)
k3-escapes = refl , refl
