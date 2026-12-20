-- VR.Numbers.RealsBrouwer3 — Brouwer on the CUBE, approximately, by Sperner in 3D (2026-12-19, stage S2 of ZTL
-- addendum 52, 3e411c9). Twin of ../VR/VRCycle/VR/Numbers/RealsBrouwer3.lean.
--   a 3D act mapping the cube into itself: for every k the computed rational point afp3 k is moved by ≤ ε_k
--   shrink towards the centre; four labels from the signs of the displacement meet the cube's boundary (UF3.boundary3)
--   in a fully labelled tetrahedron the label-0 vertex is nearly fixed                         (UF3.tet-near)
--   the box found by Sperner3 gives it, for any indices                                        (UF3.pick-near)
--   back to the map                                                                            (UF3.brouwer3)
-- Not claimed: an exact fixed point (addendum 50: already 2D exact costs LLPO); dimension ≥ 4; f with real values.
-- Linear steps are checked Farkas certificates (generated from tools/gen/RealsBrouwer3.agda.in by tools/gen/vrgen.py).
-- --safe --without-K.
module VR.Numbers.RealsBrouwer3 where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.RealsProductUC using (qeps-le-one)
open import VR.Numbers.Sperner3 using (L4; a0; a1; a2; a3; full4; module Grid3)
open import VR.Numbers.RealsBrouwer2 using (dbool; dbool-true; dbool-false; qleB; le-of-not; gp; gp-mono; gp-unit; gp-pow;
  sign-lo; sign-hi; unshrink; total-eps; close-sub)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── labels ───────────────────────────────────────────────────────────────────────────────────────────────────────
-- The vertex labelled 0 among four, by the labels of the first three.
pick4 : {A : Set} → L4 → L4 → L4 → A → A → A → A → A
pick4 a0 a0 a0 P Q R S = P
pick4 a0 a0 a1 P Q R S = P
pick4 a0 a0 a2 P Q R S = P
pick4 a0 a0 a3 P Q R S = P
pick4 a0 a1 a0 P Q R S = P
pick4 a0 a1 a1 P Q R S = P
pick4 a0 a1 a2 P Q R S = P
pick4 a0 a1 a3 P Q R S = P
pick4 a0 a2 a0 P Q R S = P
pick4 a0 a2 a1 P Q R S = P
pick4 a0 a2 a2 P Q R S = P
pick4 a0 a2 a3 P Q R S = P
pick4 a0 a3 a0 P Q R S = P
pick4 a0 a3 a1 P Q R S = P
pick4 a0 a3 a2 P Q R S = P
pick4 a0 a3 a3 P Q R S = P
pick4 a1 a0 a0 P Q R S = Q
pick4 a1 a0 a1 P Q R S = Q
pick4 a1 a0 a2 P Q R S = Q
pick4 a1 a0 a3 P Q R S = Q
pick4 a1 a1 a0 P Q R S = R
pick4 a1 a1 a1 P Q R S = S
pick4 a1 a1 a2 P Q R S = S
pick4 a1 a1 a3 P Q R S = S
pick4 a1 a2 a0 P Q R S = R
pick4 a1 a2 a1 P Q R S = S
pick4 a1 a2 a2 P Q R S = S
pick4 a1 a2 a3 P Q R S = S
pick4 a1 a3 a0 P Q R S = R
pick4 a1 a3 a1 P Q R S = S
pick4 a1 a3 a2 P Q R S = S
pick4 a1 a3 a3 P Q R S = S
pick4 a2 a0 a0 P Q R S = Q
pick4 a2 a0 a1 P Q R S = Q
pick4 a2 a0 a2 P Q R S = Q
pick4 a2 a0 a3 P Q R S = Q
pick4 a2 a1 a0 P Q R S = R
pick4 a2 a1 a1 P Q R S = S
pick4 a2 a1 a2 P Q R S = S
pick4 a2 a1 a3 P Q R S = S
pick4 a2 a2 a0 P Q R S = R
pick4 a2 a2 a1 P Q R S = S
pick4 a2 a2 a2 P Q R S = S
pick4 a2 a2 a3 P Q R S = S
pick4 a2 a3 a0 P Q R S = R
pick4 a2 a3 a1 P Q R S = S
pick4 a2 a3 a2 P Q R S = S
pick4 a2 a3 a3 P Q R S = S
pick4 a3 a0 a0 P Q R S = Q
pick4 a3 a0 a1 P Q R S = Q
pick4 a3 a0 a2 P Q R S = Q
pick4 a3 a0 a3 P Q R S = Q
pick4 a3 a1 a0 P Q R S = R
pick4 a3 a1 a1 P Q R S = S
pick4 a3 a1 a2 P Q R S = S
pick4 a3 a1 a3 P Q R S = S
pick4 a3 a2 a0 P Q R S = R
pick4 a3 a2 a1 P Q R S = S
pick4 a3 a2 a2 P Q R S = S
pick4 a3 a2 a3 P Q R S = S
pick4 a3 a3 a0 P Q R S = R
pick4 a3 a3 a1 P Q R S = S
pick4 a3 a3 a2 P Q R S = S
pick4 a3 a3 a3 P Q R S = S

pick4-map : {A B : Set} (g : A → B) (a b c : L4) (P Q R S : A) → g (pick4 a b c P Q R S) ≡ pick4 a b c (g P) (g Q) (g R) (g S)
pick4-map g a0 a0 a0 P Q R S = refl
pick4-map g a0 a0 a1 P Q R S = refl
pick4-map g a0 a0 a2 P Q R S = refl
pick4-map g a0 a0 a3 P Q R S = refl
pick4-map g a0 a1 a0 P Q R S = refl
pick4-map g a0 a1 a1 P Q R S = refl
pick4-map g a0 a1 a2 P Q R S = refl
pick4-map g a0 a1 a3 P Q R S = refl
pick4-map g a0 a2 a0 P Q R S = refl
pick4-map g a0 a2 a1 P Q R S = refl
pick4-map g a0 a2 a2 P Q R S = refl
pick4-map g a0 a2 a3 P Q R S = refl
pick4-map g a0 a3 a0 P Q R S = refl
pick4-map g a0 a3 a1 P Q R S = refl
pick4-map g a0 a3 a2 P Q R S = refl
pick4-map g a0 a3 a3 P Q R S = refl
pick4-map g a1 a0 a0 P Q R S = refl
pick4-map g a1 a0 a1 P Q R S = refl
pick4-map g a1 a0 a2 P Q R S = refl
pick4-map g a1 a0 a3 P Q R S = refl
pick4-map g a1 a1 a0 P Q R S = refl
pick4-map g a1 a1 a1 P Q R S = refl
pick4-map g a1 a1 a2 P Q R S = refl
pick4-map g a1 a1 a3 P Q R S = refl
pick4-map g a1 a2 a0 P Q R S = refl
pick4-map g a1 a2 a1 P Q R S = refl
pick4-map g a1 a2 a2 P Q R S = refl
pick4-map g a1 a2 a3 P Q R S = refl
pick4-map g a1 a3 a0 P Q R S = refl
pick4-map g a1 a3 a1 P Q R S = refl
pick4-map g a1 a3 a2 P Q R S = refl
pick4-map g a1 a3 a3 P Q R S = refl
pick4-map g a2 a0 a0 P Q R S = refl
pick4-map g a2 a0 a1 P Q R S = refl
pick4-map g a2 a0 a2 P Q R S = refl
pick4-map g a2 a0 a3 P Q R S = refl
pick4-map g a2 a1 a0 P Q R S = refl
pick4-map g a2 a1 a1 P Q R S = refl
pick4-map g a2 a1 a2 P Q R S = refl
pick4-map g a2 a1 a3 P Q R S = refl
pick4-map g a2 a2 a0 P Q R S = refl
pick4-map g a2 a2 a1 P Q R S = refl
pick4-map g a2 a2 a2 P Q R S = refl
pick4-map g a2 a2 a3 P Q R S = refl
pick4-map g a2 a3 a0 P Q R S = refl
pick4-map g a2 a3 a1 P Q R S = refl
pick4-map g a2 a3 a2 P Q R S = refl
pick4-map g a2 a3 a3 P Q R S = refl
pick4-map g a3 a0 a0 P Q R S = refl
pick4-map g a3 a0 a1 P Q R S = refl
pick4-map g a3 a0 a2 P Q R S = refl
pick4-map g a3 a0 a3 P Q R S = refl
pick4-map g a3 a1 a0 P Q R S = refl
pick4-map g a3 a1 a1 P Q R S = refl
pick4-map g a3 a1 a2 P Q R S = refl
pick4-map g a3 a1 a3 P Q R S = refl
pick4-map g a3 a2 a0 P Q R S = refl
pick4-map g a3 a2 a1 P Q R S = refl
pick4-map g a3 a2 a2 P Q R S = refl
pick4-map g a3 a2 a3 P Q R S = refl
pick4-map g a3 a3 a0 P Q R S = refl
pick4-map g a3 a3 a1 P Q R S = refl
pick4-map g a3 a3 a2 P Q R S = refl
pick4-map g a3 a3 a3 P Q R S = refl

pick4-mem : {A : Set} (a b c : L4) (P Q R S : A) →
  (pick4 a b c P Q R S ≡ P) ⊎ ((pick4 a b c P Q R S ≡ Q) ⊎ ((pick4 a b c P Q R S ≡ R) ⊎ (pick4 a b c P Q R S ≡ S)))
pick4-mem a0 a0 a0 P Q R S = inl refl
pick4-mem a0 a0 a1 P Q R S = inl refl
pick4-mem a0 a0 a2 P Q R S = inl refl
pick4-mem a0 a0 a3 P Q R S = inl refl
pick4-mem a0 a1 a0 P Q R S = inl refl
pick4-mem a0 a1 a1 P Q R S = inl refl
pick4-mem a0 a1 a2 P Q R S = inl refl
pick4-mem a0 a1 a3 P Q R S = inl refl
pick4-mem a0 a2 a0 P Q R S = inl refl
pick4-mem a0 a2 a1 P Q R S = inl refl
pick4-mem a0 a2 a2 P Q R S = inl refl
pick4-mem a0 a2 a3 P Q R S = inl refl
pick4-mem a0 a3 a0 P Q R S = inl refl
pick4-mem a0 a3 a1 P Q R S = inl refl
pick4-mem a0 a3 a2 P Q R S = inl refl
pick4-mem a0 a3 a3 P Q R S = inl refl
pick4-mem a1 a0 a0 P Q R S = inr (inl refl)
pick4-mem a1 a0 a1 P Q R S = inr (inl refl)
pick4-mem a1 a0 a2 P Q R S = inr (inl refl)
pick4-mem a1 a0 a3 P Q R S = inr (inl refl)
pick4-mem a1 a1 a0 P Q R S = inr (inr (inl refl))
pick4-mem a1 a1 a1 P Q R S = inr (inr (inr refl))
pick4-mem a1 a1 a2 P Q R S = inr (inr (inr refl))
pick4-mem a1 a1 a3 P Q R S = inr (inr (inr refl))
pick4-mem a1 a2 a0 P Q R S = inr (inr (inl refl))
pick4-mem a1 a2 a1 P Q R S = inr (inr (inr refl))
pick4-mem a1 a2 a2 P Q R S = inr (inr (inr refl))
pick4-mem a1 a2 a3 P Q R S = inr (inr (inr refl))
pick4-mem a1 a3 a0 P Q R S = inr (inr (inl refl))
pick4-mem a1 a3 a1 P Q R S = inr (inr (inr refl))
pick4-mem a1 a3 a2 P Q R S = inr (inr (inr refl))
pick4-mem a1 a3 a3 P Q R S = inr (inr (inr refl))
pick4-mem a2 a0 a0 P Q R S = inr (inl refl)
pick4-mem a2 a0 a1 P Q R S = inr (inl refl)
pick4-mem a2 a0 a2 P Q R S = inr (inl refl)
pick4-mem a2 a0 a3 P Q R S = inr (inl refl)
pick4-mem a2 a1 a0 P Q R S = inr (inr (inl refl))
pick4-mem a2 a1 a1 P Q R S = inr (inr (inr refl))
pick4-mem a2 a1 a2 P Q R S = inr (inr (inr refl))
pick4-mem a2 a1 a3 P Q R S = inr (inr (inr refl))
pick4-mem a2 a2 a0 P Q R S = inr (inr (inl refl))
pick4-mem a2 a2 a1 P Q R S = inr (inr (inr refl))
pick4-mem a2 a2 a2 P Q R S = inr (inr (inr refl))
pick4-mem a2 a2 a3 P Q R S = inr (inr (inr refl))
pick4-mem a2 a3 a0 P Q R S = inr (inr (inl refl))
pick4-mem a2 a3 a1 P Q R S = inr (inr (inr refl))
pick4-mem a2 a3 a2 P Q R S = inr (inr (inr refl))
pick4-mem a2 a3 a3 P Q R S = inr (inr (inr refl))
pick4-mem a3 a0 a0 P Q R S = inr (inl refl)
pick4-mem a3 a0 a1 P Q R S = inr (inl refl)
pick4-mem a3 a0 a2 P Q R S = inr (inl refl)
pick4-mem a3 a0 a3 P Q R S = inr (inl refl)
pick4-mem a3 a1 a0 P Q R S = inr (inr (inl refl))
pick4-mem a3 a1 a1 P Q R S = inr (inr (inr refl))
pick4-mem a3 a1 a2 P Q R S = inr (inr (inr refl))
pick4-mem a3 a1 a3 P Q R S = inr (inr (inr refl))
pick4-mem a3 a2 a0 P Q R S = inr (inr (inl refl))
pick4-mem a3 a2 a1 P Q R S = inr (inr (inr refl))
pick4-mem a3 a2 a2 P Q R S = inr (inr (inr refl))
pick4-mem a3 a2 a3 P Q R S = inr (inr (inr refl))
pick4-mem a3 a3 a0 P Q R S = inr (inr (inl refl))
pick4-mem a3 a3 a1 P Q R S = inr (inr (inr refl))
pick4-mem a3 a3 a2 P Q R S = inr (inr (inr refl))
pick4-mem a3 a3 a3 P Q R S = inr (inr (inr refl))

-- The label t occurs among four.
Has : L4 → L4 → L4 → L4 → L4 → Set
Has t a b c d = (a ≡ t) ⊎ ((b ≡ t) ⊎ ((c ≡ t) ⊎ (d ≡ t)))

-- In a fully labelled tetrahedron the picked label is 0, and labels 1, 2, 3 occur.
full4-pick : (a b c d : L4) → full4 a b c d ≡ true →
  (pick4 a b c a b c d ≡ a0) × Has a1 a b c d × Has a2 a b c d × Has a3 a b c d
full4-pick a0 a0 a0 a0 ()
full4-pick a0 a0 a0 a1 ()
full4-pick a0 a0 a0 a2 ()
full4-pick a0 a0 a0 a3 ()
full4-pick a0 a0 a1 a0 ()
full4-pick a0 a0 a1 a1 ()
full4-pick a0 a0 a1 a2 ()
full4-pick a0 a0 a1 a3 ()
full4-pick a0 a0 a2 a0 ()
full4-pick a0 a0 a2 a1 ()
full4-pick a0 a0 a2 a2 ()
full4-pick a0 a0 a2 a3 ()
full4-pick a0 a0 a3 a0 ()
full4-pick a0 a0 a3 a1 ()
full4-pick a0 a0 a3 a2 ()
full4-pick a0 a0 a3 a3 ()
full4-pick a0 a1 a0 a0 ()
full4-pick a0 a1 a0 a1 ()
full4-pick a0 a1 a0 a2 ()
full4-pick a0 a1 a0 a3 ()
full4-pick a0 a1 a1 a0 ()
full4-pick a0 a1 a1 a1 ()
full4-pick a0 a1 a1 a2 ()
full4-pick a0 a1 a1 a3 ()
full4-pick a0 a1 a2 a0 ()
full4-pick a0 a1 a2 a1 ()
full4-pick a0 a1 a2 a2 ()
full4-pick a0 a1 a2 a3 refl = refl , inr (inl refl) , inr (inr (inl refl)) , inr (inr (inr refl))
full4-pick a0 a1 a3 a0 ()
full4-pick a0 a1 a3 a1 ()
full4-pick a0 a1 a3 a2 refl = refl , inr (inl refl) , inr (inr (inr refl)) , inr (inr (inl refl))
full4-pick a0 a1 a3 a3 ()
full4-pick a0 a2 a0 a0 ()
full4-pick a0 a2 a0 a1 ()
full4-pick a0 a2 a0 a2 ()
full4-pick a0 a2 a0 a3 ()
full4-pick a0 a2 a1 a0 ()
full4-pick a0 a2 a1 a1 ()
full4-pick a0 a2 a1 a2 ()
full4-pick a0 a2 a1 a3 refl = refl , inr (inr (inl refl)) , inr (inl refl) , inr (inr (inr refl))
full4-pick a0 a2 a2 a0 ()
full4-pick a0 a2 a2 a1 ()
full4-pick a0 a2 a2 a2 ()
full4-pick a0 a2 a2 a3 ()
full4-pick a0 a2 a3 a0 ()
full4-pick a0 a2 a3 a1 refl = refl , inr (inr (inr refl)) , inr (inl refl) , inr (inr (inl refl))
full4-pick a0 a2 a3 a2 ()
full4-pick a0 a2 a3 a3 ()
full4-pick a0 a3 a0 a0 ()
full4-pick a0 a3 a0 a1 ()
full4-pick a0 a3 a0 a2 ()
full4-pick a0 a3 a0 a3 ()
full4-pick a0 a3 a1 a0 ()
full4-pick a0 a3 a1 a1 ()
full4-pick a0 a3 a1 a2 refl = refl , inr (inr (inl refl)) , inr (inr (inr refl)) , inr (inl refl)
full4-pick a0 a3 a1 a3 ()
full4-pick a0 a3 a2 a0 ()
full4-pick a0 a3 a2 a1 refl = refl , inr (inr (inr refl)) , inr (inr (inl refl)) , inr (inl refl)
full4-pick a0 a3 a2 a2 ()
full4-pick a0 a3 a2 a3 ()
full4-pick a0 a3 a3 a0 ()
full4-pick a0 a3 a3 a1 ()
full4-pick a0 a3 a3 a2 ()
full4-pick a0 a3 a3 a3 ()
full4-pick a1 a0 a0 a0 ()
full4-pick a1 a0 a0 a1 ()
full4-pick a1 a0 a0 a2 ()
full4-pick a1 a0 a0 a3 ()
full4-pick a1 a0 a1 a0 ()
full4-pick a1 a0 a1 a1 ()
full4-pick a1 a0 a1 a2 ()
full4-pick a1 a0 a1 a3 ()
full4-pick a1 a0 a2 a0 ()
full4-pick a1 a0 a2 a1 ()
full4-pick a1 a0 a2 a2 ()
full4-pick a1 a0 a2 a3 refl = refl , inl refl , inr (inr (inl refl)) , inr (inr (inr refl))
full4-pick a1 a0 a3 a0 ()
full4-pick a1 a0 a3 a1 ()
full4-pick a1 a0 a3 a2 refl = refl , inl refl , inr (inr (inr refl)) , inr (inr (inl refl))
full4-pick a1 a0 a3 a3 ()
full4-pick a1 a1 a0 a0 ()
full4-pick a1 a1 a0 a1 ()
full4-pick a1 a1 a0 a2 ()
full4-pick a1 a1 a0 a3 ()
full4-pick a1 a1 a1 a0 ()
full4-pick a1 a1 a1 a1 ()
full4-pick a1 a1 a1 a2 ()
full4-pick a1 a1 a1 a3 ()
full4-pick a1 a1 a2 a0 ()
full4-pick a1 a1 a2 a1 ()
full4-pick a1 a1 a2 a2 ()
full4-pick a1 a1 a2 a3 ()
full4-pick a1 a1 a3 a0 ()
full4-pick a1 a1 a3 a1 ()
full4-pick a1 a1 a3 a2 ()
full4-pick a1 a1 a3 a3 ()
full4-pick a1 a2 a0 a0 ()
full4-pick a1 a2 a0 a1 ()
full4-pick a1 a2 a0 a2 ()
full4-pick a1 a2 a0 a3 refl = refl , inl refl , inr (inl refl) , inr (inr (inr refl))
full4-pick a1 a2 a1 a0 ()
full4-pick a1 a2 a1 a1 ()
full4-pick a1 a2 a1 a2 ()
full4-pick a1 a2 a1 a3 ()
full4-pick a1 a2 a2 a0 ()
full4-pick a1 a2 a2 a1 ()
full4-pick a1 a2 a2 a2 ()
full4-pick a1 a2 a2 a3 ()
full4-pick a1 a2 a3 a0 refl = refl , inl refl , inr (inl refl) , inr (inr (inl refl))
full4-pick a1 a2 a3 a1 ()
full4-pick a1 a2 a3 a2 ()
full4-pick a1 a2 a3 a3 ()
full4-pick a1 a3 a0 a0 ()
full4-pick a1 a3 a0 a1 ()
full4-pick a1 a3 a0 a2 refl = refl , inl refl , inr (inr (inr refl)) , inr (inl refl)
full4-pick a1 a3 a0 a3 ()
full4-pick a1 a3 a1 a0 ()
full4-pick a1 a3 a1 a1 ()
full4-pick a1 a3 a1 a2 ()
full4-pick a1 a3 a1 a3 ()
full4-pick a1 a3 a2 a0 refl = refl , inl refl , inr (inr (inl refl)) , inr (inl refl)
full4-pick a1 a3 a2 a1 ()
full4-pick a1 a3 a2 a2 ()
full4-pick a1 a3 a2 a3 ()
full4-pick a1 a3 a3 a0 ()
full4-pick a1 a3 a3 a1 ()
full4-pick a1 a3 a3 a2 ()
full4-pick a1 a3 a3 a3 ()
full4-pick a2 a0 a0 a0 ()
full4-pick a2 a0 a0 a1 ()
full4-pick a2 a0 a0 a2 ()
full4-pick a2 a0 a0 a3 ()
full4-pick a2 a0 a1 a0 ()
full4-pick a2 a0 a1 a1 ()
full4-pick a2 a0 a1 a2 ()
full4-pick a2 a0 a1 a3 refl = refl , inr (inr (inl refl)) , inl refl , inr (inr (inr refl))
full4-pick a2 a0 a2 a0 ()
full4-pick a2 a0 a2 a1 ()
full4-pick a2 a0 a2 a2 ()
full4-pick a2 a0 a2 a3 ()
full4-pick a2 a0 a3 a0 ()
full4-pick a2 a0 a3 a1 refl = refl , inr (inr (inr refl)) , inl refl , inr (inr (inl refl))
full4-pick a2 a0 a3 a2 ()
full4-pick a2 a0 a3 a3 ()
full4-pick a2 a1 a0 a0 ()
full4-pick a2 a1 a0 a1 ()
full4-pick a2 a1 a0 a2 ()
full4-pick a2 a1 a0 a3 refl = refl , inr (inl refl) , inl refl , inr (inr (inr refl))
full4-pick a2 a1 a1 a0 ()
full4-pick a2 a1 a1 a1 ()
full4-pick a2 a1 a1 a2 ()
full4-pick a2 a1 a1 a3 ()
full4-pick a2 a1 a2 a0 ()
full4-pick a2 a1 a2 a1 ()
full4-pick a2 a1 a2 a2 ()
full4-pick a2 a1 a2 a3 ()
full4-pick a2 a1 a3 a0 refl = refl , inr (inl refl) , inl refl , inr (inr (inl refl))
full4-pick a2 a1 a3 a1 ()
full4-pick a2 a1 a3 a2 ()
full4-pick a2 a1 a3 a3 ()
full4-pick a2 a2 a0 a0 ()
full4-pick a2 a2 a0 a1 ()
full4-pick a2 a2 a0 a2 ()
full4-pick a2 a2 a0 a3 ()
full4-pick a2 a2 a1 a0 ()
full4-pick a2 a2 a1 a1 ()
full4-pick a2 a2 a1 a2 ()
full4-pick a2 a2 a1 a3 ()
full4-pick a2 a2 a2 a0 ()
full4-pick a2 a2 a2 a1 ()
full4-pick a2 a2 a2 a2 ()
full4-pick a2 a2 a2 a3 ()
full4-pick a2 a2 a3 a0 ()
full4-pick a2 a2 a3 a1 ()
full4-pick a2 a2 a3 a2 ()
full4-pick a2 a2 a3 a3 ()
full4-pick a2 a3 a0 a0 ()
full4-pick a2 a3 a0 a1 refl = refl , inr (inr (inr refl)) , inl refl , inr (inl refl)
full4-pick a2 a3 a0 a2 ()
full4-pick a2 a3 a0 a3 ()
full4-pick a2 a3 a1 a0 refl = refl , inr (inr (inl refl)) , inl refl , inr (inl refl)
full4-pick a2 a3 a1 a1 ()
full4-pick a2 a3 a1 a2 ()
full4-pick a2 a3 a1 a3 ()
full4-pick a2 a3 a2 a0 ()
full4-pick a2 a3 a2 a1 ()
full4-pick a2 a3 a2 a2 ()
full4-pick a2 a3 a2 a3 ()
full4-pick a2 a3 a3 a0 ()
full4-pick a2 a3 a3 a1 ()
full4-pick a2 a3 a3 a2 ()
full4-pick a2 a3 a3 a3 ()
full4-pick a3 a0 a0 a0 ()
full4-pick a3 a0 a0 a1 ()
full4-pick a3 a0 a0 a2 ()
full4-pick a3 a0 a0 a3 ()
full4-pick a3 a0 a1 a0 ()
full4-pick a3 a0 a1 a1 ()
full4-pick a3 a0 a1 a2 refl = refl , inr (inr (inl refl)) , inr (inr (inr refl)) , inl refl
full4-pick a3 a0 a1 a3 ()
full4-pick a3 a0 a2 a0 ()
full4-pick a3 a0 a2 a1 refl = refl , inr (inr (inr refl)) , inr (inr (inl refl)) , inl refl
full4-pick a3 a0 a2 a2 ()
full4-pick a3 a0 a2 a3 ()
full4-pick a3 a0 a3 a0 ()
full4-pick a3 a0 a3 a1 ()
full4-pick a3 a0 a3 a2 ()
full4-pick a3 a0 a3 a3 ()
full4-pick a3 a1 a0 a0 ()
full4-pick a3 a1 a0 a1 ()
full4-pick a3 a1 a0 a2 refl = refl , inr (inl refl) , inr (inr (inr refl)) , inl refl
full4-pick a3 a1 a0 a3 ()
full4-pick a3 a1 a1 a0 ()
full4-pick a3 a1 a1 a1 ()
full4-pick a3 a1 a1 a2 ()
full4-pick a3 a1 a1 a3 ()
full4-pick a3 a1 a2 a0 refl = refl , inr (inl refl) , inr (inr (inl refl)) , inl refl
full4-pick a3 a1 a2 a1 ()
full4-pick a3 a1 a2 a2 ()
full4-pick a3 a1 a2 a3 ()
full4-pick a3 a1 a3 a0 ()
full4-pick a3 a1 a3 a1 ()
full4-pick a3 a1 a3 a2 ()
full4-pick a3 a1 a3 a3 ()
full4-pick a3 a2 a0 a0 ()
full4-pick a3 a2 a0 a1 refl = refl , inr (inr (inr refl)) , inr (inl refl) , inl refl
full4-pick a3 a2 a0 a2 ()
full4-pick a3 a2 a0 a3 ()
full4-pick a3 a2 a1 a0 refl = refl , inr (inr (inl refl)) , inr (inl refl) , inl refl
full4-pick a3 a2 a1 a1 ()
full4-pick a3 a2 a1 a2 ()
full4-pick a3 a2 a1 a3 ()
full4-pick a3 a2 a2 a0 ()
full4-pick a3 a2 a2 a1 ()
full4-pick a3 a2 a2 a2 ()
full4-pick a3 a2 a2 a3 ()
full4-pick a3 a2 a3 a0 ()
full4-pick a3 a2 a3 a1 ()
full4-pick a3 a2 a3 a2 ()
full4-pick a3 a2 a3 a3 ()
full4-pick a3 a3 a0 a0 ()
full4-pick a3 a3 a0 a1 ()
full4-pick a3 a3 a0 a2 ()
full4-pick a3 a3 a0 a3 ()
full4-pick a3 a3 a1 a0 ()
full4-pick a3 a3 a1 a1 ()
full4-pick a3 a3 a1 a2 ()
full4-pick a3 a3 a1 a3 ()
full4-pick a3 a3 a2 a0 ()
full4-pick a3 a3 a2 a1 ()
full4-pick a3 a3 a2 a2 ()
full4-pick a3 a3 a2 a3 ()
full4-pick a3 a3 a3 a0 ()
full4-pick a3 a3 a3 a1 ()
full4-pick a3 a3 a3 a2 ()
full4-pick a3 a3 a3 a3 ()

-- 3 if d3 < 0; else 2 if d2 < 0; else 1 if d1 < 0; else 0.
lab4 : Bool → Bool → Bool → L4
lab4 true true true = a0
lab4 true true false = a3
lab4 true false true = a2
lab4 true false false = a3
lab4 false true true = a1
lab4 false true false = a3
lab4 false false true = a2
lab4 false false false = a3

lab4-a0 : (b1 b2 b3 : Bool) → lab4 b1 b2 b3 ≡ a0 → (b1 ≡ true) × (b2 ≡ true) × (b3 ≡ true)
lab4-a0 true true true refl = refl , refl , refl
lab4-a0 true true false ()
lab4-a0 true false true ()
lab4-a0 true false false ()
lab4-a0 false true true ()
lab4-a0 false true false ()
lab4-a0 false false true ()
lab4-a0 false false false ()

lab4-a1 : (b1 b2 b3 : Bool) → lab4 b1 b2 b3 ≡ a1 → b1 ≡ false
lab4-a1 true true true ()
lab4-a1 true true false ()
lab4-a1 true false true ()
lab4-a1 true false false ()
lab4-a1 false true true refl = refl
lab4-a1 false true false ()
lab4-a1 false false true ()
lab4-a1 false false false ()

lab4-a2 : (b1 b2 b3 : Bool) → lab4 b1 b2 b3 ≡ a2 → b2 ≡ false
lab4-a2 true true true ()
lab4-a2 true true false ()
lab4-a2 true false true refl = refl
lab4-a2 true false false ()
lab4-a2 false true true ()
lab4-a2 false true false ()
lab4-a2 false false true refl = refl
lab4-a2 false false false ()

lab4-a3 : (b1 b2 b3 : Bool) → lab4 b1 b2 b3 ≡ a3 → b3 ≡ false
lab4-a3 true true true ()
lab4-a3 true true false refl = refl
lab4-a3 true false true ()
lab4-a3 true false false refl = refl
lab4-a3 false true true ()
lab4-a3 false true false refl = refl
lab4-a3 false false true ()
lab4-a3 false false false refl = refl

lab4-ne-a3 : (b1 b2 b3 : Bool) → b3 ≡ true → ¬ (lab4 b1 b2 b3 ≡ a3)
lab4-ne-a3 true true true refl ()
lab4-ne-a3 true true false () _
lab4-ne-a3 true false true refl ()
lab4-ne-a3 true false false () _
lab4-ne-a3 false true true refl ()
lab4-ne-a3 false true false () _
lab4-ne-a3 false false true refl ()
lab4-ne-a3 false false false () _

lab4-ne-a2 : (b1 b2 b3 : Bool) → b2 ≡ true → ¬ (lab4 b1 b2 b3 ≡ a2)
lab4-ne-a2 true true true refl ()
lab4-ne-a2 true true false refl ()
lab4-ne-a2 true false true () _
lab4-ne-a2 true false false () _
lab4-ne-a2 false true true refl ()
lab4-ne-a2 false true false refl ()
lab4-ne-a2 false false true () _
lab4-ne-a2 false false false () _

lab4-ne-a1 : (b1 b2 b3 : Bool) → b1 ≡ true → ¬ (lab4 b1 b2 b3 ≡ a1)
lab4-ne-a1 true true true refl ()
lab4-ne-a1 true true false refl ()
lab4-ne-a1 true false true refl ()
lab4-ne-a1 true false false refl ()
lab4-ne-a1 false true true () _
lab4-ne-a1 false true false () _
lab4-ne-a1 false false true () _
lab4-ne-a1 false false false () _

lab4-ne-a0 : (b1 b2 b3 : Bool) → b1 ≡ false → ¬ (lab4 b1 b2 b3 ≡ a0)
lab4-ne-a0 true true true () _
lab4-ne-a0 true true false () _
lab4-ne-a0 true false true () _
lab4-ne-a0 true false false () _
lab4-ne-a0 false true true refl ()
lab4-ne-a0 false true false refl ()
lab4-ne-a0 false false true refl ()
lab4-ne-a0 false false false refl ()

lab4-ne-a0' : (b1 b2 b3 : Bool) → b2 ≡ false → ¬ (lab4 b1 b2 b3 ≡ a0)
lab4-ne-a0' true true true () _
lab4-ne-a0' true true false () _
lab4-ne-a0' true false true refl ()
lab4-ne-a0' true false false refl ()
lab4-ne-a0' false true true () _
lab4-ne-a0' false true false () _
lab4-ne-a0' false false true refl ()
lab4-ne-a0' false false false refl ()

lab4-ne-a1' : (b1 b2 b3 : Bool) → b2 ≡ false → ¬ (lab4 b1 b2 b3 ≡ a1)
lab4-ne-a1' true true true () _
lab4-ne-a1' true true false () _
lab4-ne-a1' true false true refl ()
lab4-ne-a1' true false false refl ()
lab4-ne-a1' false true true () _
lab4-ne-a1' false true false () _
lab4-ne-a1' false false true refl ()
lab4-ne-a1' false false false refl ()

lab4-eq-a3 : (b1 b2 b3 : Bool) → b3 ≡ false → lab4 b1 b2 b3 ≡ a3
lab4-eq-a3 true true true ()
lab4-eq-a3 true true false refl = refl
lab4-eq-a3 true false true ()
lab4-eq-a3 true false false refl = refl
lab4-eq-a3 false true true ()
lab4-eq-a3 false true false refl = refl
lab4-eq-a3 false false true ()
lab4-eq-a3 false false false refl = refl

-- ── points, the shrink, one component's oscillation ─────────────────────────────────────────────────────────────
P3 : Set
P3 = QExpr × QExpr × QExpr

X1 X2 X3 : P3 → QExpr
X1 p = fst p
X2 p = fst (snd p)
X3 p = snd (snd p)

-- The shrunk displacement of a value A at coordinate u.
shr : ℕ → QExpr → QExpr → QExpr
shr s A u = qsub (qadd (qsub A (qmul (qeps s) A)) (qeps (suc s))) u

-- Two coordinates in one grid interval are within its step.
box-close : (m i : ℕ) (u w : QExpr) → qle (gp m i) u → qle u (gp m (suc i)) → qle (gp m i) w → qle w (gp m (suc i)) →
  qclose u w (qeps m)
box-close m i u w u1 u2 w1 w2 =
  (lin (envR ((u) ∷ (w) ∷ (gp m i) ∷ (qeps m) ∷ [])) (((atom 0) , (padd (atom 2) (atom 3))) ∷ ((atom 2) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 3) ((u2) , (w1) , tt) refl) ,
  (lin (envR ((u) ∷ (w) ∷ (gp m i) ∷ (qeps m) ∷ [])) (((atom 2) , (atom 0)) ∷ ((atom 1) , (padd (atom 2) (atom 3))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 3)) (padd (atom 0) (pneg (atom 1))) ((u1) , (w2) , tt) refl)

-- Values within ek, coordinates within em ⇒ shrunk displacements within 2ek + em.
osc-one : (s : ℕ) (A A' u w ek em : QExpr) → qclose A A' ek → qclose u w em →
  qclose (shr s A u) (shr s A' w) (qadd (qadd ek ek) em)
osc-one s A A' u w ek em (g1 , g2) (c1 , c2) =
  (lin (envR ((A) ∷ (A') ∷ (u) ∷ (w) ∷ (ek) ∷ (em) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (pmul pone (atom 4))) , (padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero))) ∷ ((pneg (atom 5)) , (padd (atom 2) (pneg (atom 3)))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) (padd (padd (atom 4) (atom 4)) (atom 5)) ((g1) , (m12) , (c2) , tt) refl) ,
  (lin (envR ((A) ∷ (A') ∷ (u) ∷ (w) ∷ (ek) ∷ (em) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) (((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero)) , (pmul pone (atom 4))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 4) (atom 4)) (atom 5))) (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) ((g2) , (m11) , (c1) , tt) refl)
  where
  ea = qeps-nonneg s
  eb = qeps-le-one s
  he : qclose (qeps s) qzero qone
  he = (lin (envR ((qeps s) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) pone ((eb) , tt) refl) , (lin (envR ((qeps s) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 (pneg pone) (padd (atom 0) (pneg pzero)) ((ea) , tt) refl)
  mm : qclose (qmul (qeps s) (qsub A A')) qzero (qmul qone ek)
  mm = qmul-abs-bound (qeps s) (qsub A A') qone ek he (close-sub A A' ek (g1 , g2))
  m11 : qle (qsub (qmul (qeps s) (qsub A A')) qzero) (qmul qone ek)
  m11 = fst mm
  m12 : qle (qneg (qmul qone ek)) (qsub (qmul (qeps s) (qsub A A')) qzero)
  m12 = snd mm

-- ── choosing among the six tetrahedra ───────────────────────────────────────────────────────────────────────────
sel6 : Bool → Bool → Bool → Bool → Bool → P3 → P3 → P3 → P3 → P3 → P3 → P3
sel6 true t2 t3 t4 t5 x1 x2 x3 x4 x5 x6 = x1
sel6 false true t3 t4 t5 x1 x2 x3 x4 x5 x6 = x2
sel6 false false true t4 t5 x1 x2 x3 x4 x5 x6 = x3
sel6 false false false true t5 x1 x2 x3 x4 x5 x6 = x4
sel6 false false false false true x1 x2 x3 x4 x5 x6 = x5
sel6 false false false false false x1 x2 x3 x4 x5 x6 = x6

Or6 : Bool → Bool → Bool → Bool → Bool → Bool → Set
Or6 t1 t2 t3 t4 t5 t6 = (t1 ≡ true) ⊎ ((t2 ≡ true) ⊎ ((t3 ≡ true) ⊎ ((t4 ≡ true) ⊎ ((t5 ≡ true) ⊎ (t6 ≡ true)))))

only6 : (t6 : Bool) → Or6 false false false false false t6 → t6 ≡ true
only6 t6 (inl ())
only6 t6 (inr (inl ()))
only6 t6 (inr (inr (inl ())))
only6 t6 (inr (inr (inr (inl ()))))
only6 t6 (inr (inr (inr (inr (inl ())))))
only6 t6 (inr (inr (inr (inr (inr e))))) = e

sel6-P : (Bp : P3 → Set) (t1 t2 t3 t4 t5 t6 : Bool) (x1 x2 x3 x4 x5 x6 : P3) → Or6 t1 t2 t3 t4 t5 t6 →
  (t1 ≡ true → Bp x1) → (t2 ≡ true → Bp x2) → (t3 ≡ true → Bp x3) → (t4 ≡ true → Bp x4) → (t5 ≡ true → Bp x5) →
  (t6 ≡ true → Bp x6) → Bp (sel6 t1 t2 t3 t4 t5 x1 x2 x3 x4 x5 x6)
sel6-P Bp true t2 t3 t4 t5 t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f1 refl
sel6-P Bp false true t3 t4 t5 t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f2 refl
sel6-P Bp false false true t4 t5 t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f3 refl
sel6-P Bp false false false true t5 t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f4 refl
sel6-P Bp false false false false true t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f5 refl
sel6-P Bp false false false false false t6 x1 x2 x3 x4 x5 x6 h f1 f2 f3 f4 f5 f6 = f6 (only6 t6 h)

-- ── a 3D act ─────────────────────────────────────────────────────────────────────────────────────────────────────
record UCFun3 : Set where
  field
    f1 f2 f3 : QExpr → QExpr → QExpr → QExpr
    ω : ℕ → ℕ
    hω : (k : ℕ) (x y z x' y' z' : QExpr) → inUnit x → inUnit y → inUnit z → inUnit x' → inUnit y' → inUnit z' →
      qclose x x' (qeps (ω k)) → qclose y y' (qeps (ω k)) → qclose z z' (qeps (ω k)) →
      qclose (f1 x y z) (f1 x' y' z') (qeps k) × qclose (f2 x y z) (f2 x' y' z') (qeps k) × qclose (f3 x y z) (f3 x' y' z') (qeps k)

module UF3 (F : UCFun3) where
  open UCFun3 F

  d1 d2 d3 : ℕ → P3 → QExpr
  d1 s p = shr s (f1 (X1 p) (X2 p) (X3 p)) (X1 p)
  d2 s p = shr s (f2 (X1 p) (X2 p) (X3 p)) (X2 p)
  d3 s p = shr s (f3 (X1 p) (X2 p) (X3 p)) (X3 p)

  lab : ℕ → P3 → L4
  lab s p = lab4 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) (qleB qzero (d3 s p))

  lab-a0 : (s : ℕ) (p : P3) → lab s p ≡ a0 → qle qzero (d1 s p) × qle qzero (d2 s p) × qle qzero (d3 s p)
  lab-a0 s p e = dbool-true (qle-dec qzero (d1 s p)) (fst r) , dbool-true (qle-dec qzero (d2 s p)) (fst (snd r)) ,
      dbool-true (qle-dec qzero (d3 s p)) (snd (snd r))
    where
    r = lab4-a0 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) (qleB qzero (d3 s p)) e

  lab-a1 : (s : ℕ) (p : P3) → lab s p ≡ a1 → qle (d1 s p) qzero
  lab-a1 s p e = le-of-not qzero (d1 s p) (dbool-false (qle-dec qzero (d1 s p))
    (lab4-a1 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) (qleB qzero (d3 s p)) e))

  lab-a2 : (s : ℕ) (p : P3) → lab s p ≡ a2 → qle (d2 s p) qzero
  lab-a2 s p e = le-of-not qzero (d2 s p) (dbool-false (qle-dec qzero (d2 s p))
    (lab4-a2 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) (qleB qzero (d3 s p)) e))

  lab-a3 : (s : ℕ) (p : P3) → lab s p ≡ a3 → qle (d3 s p) qzero
  lab-a3 s p e = le-of-not qzero (d3 s p) (dbool-false (qle-dec qzero (d3 s p))
    (lab4-a3 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) (qleB qzero (d3 s p)) e))

  pt : ℕ → ℕ → ℕ → ℕ → P3
  pt m a b c = gp m a , gp m b , gp m c

  Lg : ℕ → ℕ → ℕ → ℕ → ℕ → L4
  Lg s m i j k = lab s (pt m i j k)

  HMap : Set
  HMap = (x y z : QExpr) → inUnit x → inUnit y → inUnit z → inUnit (f1 x y z) × inUnit (f2 x y z) × inUnit (f3 x y z)

  -- The cube's boundary conditions hold for the labels of the shrunk displacement.
  boundary3 : HMap → (s m : ℕ) → Grid3.Boundary3 (Lg s m) (2 ^ m)
  boundary3 hmap s m = record
    { x0 = λ j k hj hk → lab4-ne-a1 (B1 0 j k) (B2 0 j k) (B3 0 j k) (lo1 j k hj hk)
    ; xn = λ j k hj hk → lab4-ne-a0 (B1 N j k) (B2 N j k) (B3 N j k) (hi1 j k hj hk)
    ; y0 = λ i k hi hk → lab4-ne-a2 (B1 i 0 k) (B2 i 0 k) (B3 i 0 k) (lo2 i k hi hk)
    ; yn0 = λ i k hi hk → lab4-ne-a0' (B1 i N k) (B2 i N k) (B3 i N k) (hi2 i k hi hk)
    ; yn1 = λ i k hi hk → lab4-ne-a1' (B1 i N k) (B2 i N k) (B3 i N k) (hi2 i k hi hk)
    ; z0 = λ i j hi hj → lab4-ne-a3 (B1 i j 0) (B2 i j 0) (B3 i j 0) (lo3 i j hi hj)
    ; zn = λ i j hi hj → lab4-eq-a3 (B1 i j N) (B2 i j N) (B3 i j N) (hi3 i j hi hj)
    }
    where
    N : ℕ
    N = 2 ^ m
    u : (i : ℕ) → i ≤ N → inUnit (gp m i)
    u i h = gp-unit m i h
    o : qEq (gp m N) qone
    o = gp-pow m
    B1 B2 B3 : ℕ → ℕ → ℕ → Bool
    B1 i j k = qleB qzero (d1 s (pt m i j k))
    B2 i j k = qleB qzero (d2 s (pt m i j k))
    B3 i j k = qleB qzero (d3 s (pt m i j k))
    H : (i j k : ℕ) → i ≤ N → j ≤ N → k ≤ N →
      inUnit (f1 (gp m i) (gp m j) (gp m k)) × inUnit (f2 (gp m i) (gp m j) (gp m k)) × inUnit (f3 (gp m i) (gp m j) (gp m k))
    H i j k hi hj hk = hmap (gp m i) (gp m j) (gp m k) (u i hi) (u j hj) (u k hk)
    lo1 : (j k : ℕ) → j ≤ N → k ≤ N → B1 0 j k ≡ true
    lo1 j k hj hk = sign-lo s (f1 (gp m 0) (gp m j) (gp m k)) (gp m 0) (fst (H 0 j k z≤n hj hk)) (qEq-refl qzero)
    hi1 : (j k : ℕ) → j ≤ N → k ≤ N → B1 N j k ≡ false
    hi1 j k hj hk = sign-hi s (f1 (gp m N) (gp m j) (gp m k)) (gp m N) (fst (H N j k ≤-refl hj hk)) o
    lo2 : (i k : ℕ) → i ≤ N → k ≤ N → B2 i 0 k ≡ true
    lo2 i k hi hk = sign-lo s (f2 (gp m i) (gp m 0) (gp m k)) (gp m 0) (fst (snd (H i 0 k hi z≤n hk))) (qEq-refl qzero)
    hi2 : (i k : ℕ) → i ≤ N → k ≤ N → B2 i N k ≡ false
    hi2 i k hi hk = sign-hi s (f2 (gp m i) (gp m N) (gp m k)) (gp m N) (fst (snd (H i N k hi ≤-refl hk))) o
    lo3 : (i j : ℕ) → i ≤ N → j ≤ N → B3 i j 0 ≡ true
    lo3 i j hi hj = sign-lo s (f3 (gp m i) (gp m j) (gp m 0)) (gp m 0) (snd (snd (H i j 0 hi hj z≤n))) (qEq-refl qzero)
    hi3 : (i j : ℕ) → i ≤ N → j ≤ N → B3 i j N ≡ false
    hi3 i j hi hj = sign-hi s (f3 (gp m i) (gp m j) (gp m N)) (gp m N) (snd (snd (H i j N hi hj ≤-refl))) o

  InBox3 : ℕ → ℕ → ℕ → ℕ → P3 → Set
  InBox3 m i j k p = (qle (gp m i) (X1 p) × qle (X1 p) (gp m (suc i))) × (qle (gp m j) (X2 p) × qle (X2 p) (gp m (suc j))) ×
    (qle (gp m k) (X3 p) × qle (X3 p) (gp m (suc k))) × inUnit (X1 p) × inUnit (X2 p) × inUnit (X3 p)

  -- The displacement oscillates by at most η = 2ε_{k'} + ε_m in a box, when ε_m ≤ ε_{ω k'}.
  osc3 : (s k' m i j k : ℕ) → qle (qeps m) (qeps (ω k')) → (U W : P3) → InBox3 m i j k U → InBox3 m i j k W →
    qclose (d1 s U) (d1 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qclose (d2 s U) (d2 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qclose (d3 s U) (d3 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m))
  osc3 s k' m i j k hm U W ((u1 , u2) , (u3 , u4) , (u5 , u6) , ux , uy , uz) ((w1 , w2) , (w3 , w4) , (w5 , w6) , wx , wy , wz) =
    osc-one s (f1 (X1 U) (X2 U) (X3 U)) (f1 (X1 W) (X2 W) (X3 W)) (X1 U) (X1 W) (qeps k') (qeps m) (fst g) cx ,
    osc-one s (f2 (X1 U) (X2 U) (X3 U)) (f2 (X1 W) (X2 W) (X3 W)) (X2 U) (X2 W) (qeps k') (qeps m) (fst (snd g)) cy ,
    osc-one s (f3 (X1 U) (X2 U) (X3 U)) (f3 (X1 W) (X2 W) (X3 W)) (X3 U) (X3 W) (qeps k') (qeps m) (snd (snd g)) cz
    where
    cx : qclose (X1 U) (X1 W) (qeps m)
    cx = box-close m i (X1 U) (X1 W) u1 u2 w1 w2
    cy : qclose (X2 U) (X2 W) (qeps m)
    cy = box-close m j (X2 U) (X2 W) u3 u4 w3 w4
    cz : qclose (X3 U) (X3 W) (qeps m)
    cz = box-close m k (X3 U) (X3 W) u5 u6 w5 w6
    g : qclose (f1 (X1 U) (X2 U) (X3 U)) (f1 (X1 W) (X2 W) (X3 W)) (qeps k') ×
        qclose (f2 (X1 U) (X2 U) (X3 U)) (f2 (X1 W) (X2 W) (X3 W)) (qeps k') ×
        qclose (f3 (X1 U) (X2 U) (X3 U)) (f3 (X1 W) (X2 W) (X3 W)) (qeps k')
    g = hω k' (X1 U) (X2 U) (X3 U) (X1 W) (X2 W) (X3 W) ux uy uz wx wy wz
      (qclose-mono (X1 U) (X1 W) (qeps m) (qeps (ω k')) cx hm)
      (qclose-mono (X2 U) (X2 W) (qeps m) (qeps (ω k')) cy hm)
      (qclose-mono (X3 U) (X3 W) (qeps m) (qeps (ω k')) cz hm)

  -- A vertex of the tetrahedron with a given property.
  vert4 : (P Q R S : P3) (Bp : P3 → Set) → Bp P → Bp Q → Bp R → Bp S → (V : P3) →
    (V ≡ P) ⊎ ((V ≡ Q) ⊎ ((V ≡ R) ⊎ (V ≡ S))) → Bp V
  vert4 P Q R S Bp bP bQ bR bS V (inl e) = subst Bp (sym e) bP
  vert4 P Q R S Bp bP bQ bR bS V (inr (inl e)) = subst Bp (sym e) bQ
  vert4 P Q R S Bp bP bQ bR bS V (inr (inr (inl e))) = subst Bp (sym e) bR
  vert4 P Q R S Bp bP bQ bR bS V (inr (inr (inr e))) = subst Bp (sym e) bS

  -- A vertex with label t, where the component D is ≤ 0.
  some : (s m i j k : ℕ) (t : L4) (D : P3 → QExpr) → ((p : P3) → lab s p ≡ t → qle (D p) qzero) →
    (P Q R S : P3) → InBox3 m i j k P → InBox3 m i j k Q → InBox3 m i j k R → InBox3 m i j k S →
    Has t (lab s P) (lab s Q) (lab s R) (lab s S) → Σ P3 (λ W → InBox3 m i j k W × qle (D W) qzero)
  some s m i j k t D hD P Q R S hP hQ hR hS (inl e) = P , hP , hD P e
  some s m i j k t D hD P Q R S hP hQ hR hS (inr (inl e)) = Q , hQ , hD Q e
  some s m i j k t D hD P Q R S hP hQ hR hS (inr (inr (inl e))) = R , hR , hD R e
  some s m i j k t D hD P Q R S hP hQ hR hS (inr (inr (inr e))) = S , hS , hD S e

  -- The label-0 vertex of a tetrahedron.
  p4 : ℕ → P3 → P3 → P3 → P3 → P3
  p4 s P Q R S = pick4 (lab s P) (lab s Q) (lab s R) P Q R S

  NearG : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → P3 → Set
  NearG s k' m I J K V = InBox3 m I J K V ×
    qle qzero (d1 s V) × qle (d1 s V) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qle qzero (d2 s V) × qle (d2 s V) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qle qzero (d3 s V) × qle (d3 s V) (qadd (qadd (qeps k') (qeps k')) (qeps m))

  -- In a fully labelled tetrahedron the label-0 vertex is nearly fixed by the shrunk map.
  tet-near : (s k' m i j k : ℕ) → qle (qeps m) (qeps (ω k')) → (P Q R S : P3) →
    InBox3 m i j k P → InBox3 m i j k Q → InBox3 m i j k R → InBox3 m i j k S →
    full4 (lab s P) (lab s Q) (lab s R) (lab s S) ≡ true → NearG s k' m i j k (p4 s P Q R S)
  tet-near s k' m i j k hm P Q R S hP hQ hR hS hfull =
    hV , fst v ,
    (lin (envR ((d1 s V) ∷ (d1 s W1) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o1) , (e1) , tt) refl) ,
    fst (snd v) ,
    (lin (envR ((d2 s V) ∷ (d2 s W2) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o2) , (e2) , tt) refl) ,
    snd (snd v) ,
    (lin (envR ((d3 s V) ∷ (d3 s W3) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o3) , (e3) , tt) refl)
    where
    fp : (pick4 (lab s P) (lab s Q) (lab s R) (lab s P) (lab s Q) (lab s R) (lab s S) ≡ a0) ×
      Has a1 (lab s P) (lab s Q) (lab s R) (lab s S) × Has a2 (lab s P) (lab s Q) (lab s R) (lab s S) ×
      Has a3 (lab s P) (lab s Q) (lab s R) (lab s S)
    fp = full4-pick (lab s P) (lab s Q) (lab s R) (lab s S) hfull
    V : P3
    V = p4 s P Q R S
    hl : lab s V ≡ a0
    hl = trans (pick4-map (lab s) (lab s P) (lab s Q) (lab s R) P Q R S) (fst fp)
    v : qle qzero (d1 s V) × qle qzero (d2 s V) × qle qzero (d3 s V)
    v = lab-a0 s V hl
    hV : InBox3 m i j k V
    hV = vert4 P Q R S (InBox3 m i j k) hP hQ hR hS V (pick4-mem (lab s P) (lab s Q) (lab s R) P Q R S)
    w1 : Σ P3 (λ W → InBox3 m i j k W × qle (d1 s W) qzero)
    w1 = some s m i j k a1 (d1 s) (lab-a1 s) P Q R S hP hQ hR hS (fst (snd fp))
    w2 : Σ P3 (λ W → InBox3 m i j k W × qle (d2 s W) qzero)
    w2 = some s m i j k a2 (d2 s) (lab-a2 s) P Q R S hP hQ hR hS (fst (snd (snd fp)))
    w3 : Σ P3 (λ W → InBox3 m i j k W × qle (d3 s W) qzero)
    w3 = some s m i j k a3 (d3 s) (lab-a3 s) P Q R S hP hQ hR hS (snd (snd (snd fp)))
    W1 W2 W3 : P3
    W1 = fst w1
    W2 = fst w2
    W3 = fst w3
    e1 : qle (d1 s W1) qzero
    e1 = snd (snd w1)
    e2 : qle (d2 s W2) qzero
    e2 = snd (snd w2)
    e3 : qle (d3 s W3) qzero
    e3 = snd (snd w3)
    o1 : qle (qsub (d1 s V) (d1 s W1)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o1 = fst (fst (osc3 s k' m i j k hm V W1 hV (fst (snd w1))))
    o2 : qle (qsub (d2 s V) (d2 s W2)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o2 = fst (fst (snd (osc3 s k' m i j k hm V W2 hV (fst (snd w2)))))
    o3 : qle (qsub (d3 s V) (d3 s W3)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o3 = fst (snd (snd (osc3 s k' m i j k hm V W3 hV (fst (snd w3)))))

  -- The nearly fixed point from the box (I, J, K): the label-0 vertex of the first fully labelled Kuhn tetrahedron.
  pickCube : ℕ → ℕ → ℕ → ℕ → ℕ → P3
  pickCube s m I J K = sel6 (Grid3.tXYZ (Lg s m) I J K) (Grid3.tXZY (Lg s m) I J K) (Grid3.tYXZ (Lg s m) I J K) (Grid3.tYZX (Lg s m) I J K) (Grid3.tZXY (Lg s m) I J K)
    (p4 s (pt m I J K) (pt m (suc I) J K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)))
    (p4 s (pt m I J K) (pt m (suc I) J K) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)))
    (p4 s (pt m I J K) (pt m I (suc J) K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)))
    (p4 s (pt m I J K) (pt m I (suc J) K) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)))
    (p4 s (pt m I J K) (pt m I J (suc K)) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)))
    (p4 s (pt m I J K) (pt m I J (suc K)) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)))

  -- A box (I, J, K) of the grid with a fully labelled tetrahedron gives a nearly fixed point (any indices).
  pick-near : (s k' m I J K : ℕ) → qle (qeps m) (qeps (ω k')) → suc I ≤ 2 ^ m → suc J ≤ 2 ^ m → suc K ≤ 2 ^ m →
    Grid3.Six (Lg s m) I J K → NearG s k' m I J K (pickCube s m I J K)
  pick-near s k' m I J K hm hI hJ hK hf =
    sel6-P (NearG s k' m I J K) (Grid3.tXYZ (Lg s m) I J K) (Grid3.tXZY (Lg s m) I J K) (Grid3.tYXZ (Lg s m) I J K) (Grid3.tYZX (Lg s m) I J K) (Grid3.tZXY (Lg s m) I J K) (Grid3.tZYX (Lg s m) I J K)
      (p4 s (pt m I J K) (pt m (suc I) J K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)))
      (p4 s (pt m I J K) (pt m (suc I) J K) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)))
      (p4 s (pt m I J K) (pt m I (suc J) K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)))
      (p4 s (pt m I J K) (pt m I (suc J) K) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)))
      (p4 s (pt m I J K) (pt m I J (suc K)) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)))
      (p4 s (pt m I J K) (pt m I J (suc K)) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)))
      hf
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m (suc I) J K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)) v000 v100 v110 v111 e)
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m (suc I) J K) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)) v000 v100 v101 v111 e)
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m I (suc J) K) (pt m (suc I) (suc J) K) (pt m (suc I) (suc J) (suc K)) v000 v010 v110 v111 e)
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m I (suc J) K) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)) v000 v010 v011 v111 e)
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m I J (suc K)) (pt m (suc I) J (suc K)) (pt m (suc I) (suc J) (suc K)) v000 v001 v101 v111 e)
      (λ e → tet-near s k' m I J K hm (pt m I J K) (pt m I J (suc K)) (pt m I (suc J) (suc K)) (pt m (suc I) (suc J) (suc K)) v000 v001 v011 v111 e)
    where
    box : (a b c : ℕ) → a ≤ 2 ^ m → b ≤ 2 ^ m → c ≤ 2 ^ m → I ≤ a → a ≤ suc I → J ≤ b → b ≤ suc J → K ≤ c → c ≤ suc K →
      InBox3 m I J K (pt m a b c)
    box a b c ha hb hc p1 p2 q1 q2 r1 r2 =
      (gp-mono m I a p1 , gp-mono m a (suc I) p2) , (gp-mono m J b q1 , gp-mono m b (suc J) q2) ,
      (gp-mono m K c r1 , gp-mono m c (suc K) r2) , gp-unit m a ha , gp-unit m b hb , gp-unit m c hc
    v000 : InBox3 m I J K (pt m I J K)
    v000 = box I J K (≤-pred hI) (≤-pred hJ) (≤-pred hK) ≤-refl ≤-suc ≤-refl ≤-suc ≤-refl ≤-suc
    v001 : InBox3 m I J K (pt m I J (suc K))
    v001 = box I J (suc K) (≤-pred hI) (≤-pred hJ) hK ≤-refl ≤-suc ≤-refl ≤-suc ≤-suc ≤-refl
    v010 : InBox3 m I J K (pt m I (suc J) K)
    v010 = box I (suc J) K (≤-pred hI) hJ (≤-pred hK) ≤-refl ≤-suc ≤-suc ≤-refl ≤-refl ≤-suc
    v011 : InBox3 m I J K (pt m I (suc J) (suc K))
    v011 = box I (suc J) (suc K) (≤-pred hI) hJ hK ≤-refl ≤-suc ≤-suc ≤-refl ≤-suc ≤-refl
    v100 : InBox3 m I J K (pt m (suc I) J K)
    v100 = box (suc I) J K hI (≤-pred hJ) (≤-pred hK) ≤-suc ≤-refl ≤-refl ≤-suc ≤-refl ≤-suc
    v101 : InBox3 m I J K (pt m (suc I) J (suc K))
    v101 = box (suc I) J (suc K) hI (≤-pred hJ) hK ≤-suc ≤-refl ≤-refl ≤-suc ≤-suc ≤-refl
    v110 : InBox3 m I J K (pt m (suc I) (suc J) K)
    v110 = box (suc I) (suc J) K hI hJ (≤-pred hK) ≤-suc ≤-refl ≤-suc ≤-refl ≤-refl ≤-suc
    v111 : InBox3 m I J K (pt m (suc I) (suc J) (suc K))
    v111 = box (suc I) (suc J) (suc K) hI hJ hK ≤-suc ≤-refl ≤-suc ≤-refl ≤-suc ≤-refl

  k3 : ℕ → ℕ
  k3 k = suc (suc (suc k))

  mK : ℕ → ℕ
  mK k = k3 k + ω (k3 k)

  cI cJ cK : ℕ → ℕ
  cI k = Grid3.find3I (Lg (suc (suc k)) (mK k)) (2 ^ mK k)
  cJ k = Grid3.find3J (Lg (suc (suc k)) (mK k)) (2 ^ mK k)
  cK k = Grid3.find3K (Lg (suc (suc k)) (mK k)) (2 ^ mK k)

  -- The approximate fixed point, computed.
  afp3 : ℕ → P3
  afp3 k = pickCube (suc (suc k)) (mK k) (cI k) (cJ k) (cK k)

  afp3-near : HMap → (k : ℕ) → NearG (suc (suc k)) (k3 k) (mK k) (cI k) (cJ k) (cK k) (afp3 k)
  afp3-near hmap k = pick-near (suc (suc k)) (k3 k) (mK k) (cI k) (cJ k) (cK k)
      (rc-qeps-anti {ω (k3 k)} {mK k} (≤-+-l (k3 k) (ω (k3 k))))
      (fst sp) (fst (snd sp)) (fst (snd (snd sp))) (snd (snd (snd sp)))
    where
    sp = Grid3.sperner3 (Lg (suc (suc k)) (mK k)) (boundary3 hmap (suc (suc k)) (mK k))

  -- Brouwer on the cube, approximately: the computed rational point afp3 k is moved by ≤ ε_k in each coordinate.
  brouwer3 : HMap → (k : ℕ) →
    inUnit (X1 (afp3 k)) × inUnit (X2 (afp3 k)) × inUnit (X3 (afp3 k)) ×
    qclose (f1 (X1 (afp3 k)) (X2 (afp3 k)) (X3 (afp3 k))) (X1 (afp3 k)) (qeps k) ×
    qclose (f2 (X1 (afp3 k)) (X2 (afp3 k)) (X3 (afp3 k))) (X2 (afp3 k)) (qeps k) ×
    qclose (f3 (X1 (afp3 k)) (X2 (afp3 k)) (X3 (afp3 k))) (X3 (afp3 k)) (qeps k)
  brouwer3 hmap k = x1 , x2 , x3 ,
    unshrink A1 X e e1 eta (qeps k) g1 g2 (qmul-nonneg e A1 z (fst p)) (qmul-le-mul-of-nonneg A1 qone e (snd p) z) h (fst t) (snd t) ,
    unshrink A2 Y e e1 eta (qeps k) b1 b2 (qmul-nonneg e A2 z (fst q)) (qmul-le-mul-of-nonneg A2 qone e (snd q) z) h (fst t) (snd t) ,
    unshrink A3 Z e e1 eta (qeps k) c1 c2 (qmul-nonneg e A3 z (fst r)) (qmul-le-mul-of-nonneg A3 qone e (snd r) z) h (fst t) (snd t)
    where
    nr : NearG (suc (suc k)) (k3 k) (mK k) (cI k) (cJ k) (cK k) (afp3 k)
    nr = afp3-near hmap k
    X Y Z A1 A2 A3 e e1 eta : QExpr
    X = X1 (afp3 k)
    Y = X2 (afp3 k)
    Z = X3 (afp3 k)
    A1 = f1 X Y Z
    A2 = f2 X Y Z
    A3 = f3 X Y Z
    e = qeps (suc (suc k))
    e1 = qeps (k3 k)
    eta = qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))
    z : qle qzero e
    z = qeps-nonneg (suc (suc k))
    h : qEq (qadd e1 e1) e
    h = qeps-succ-add (suc (suc k))
    x1 : inUnit X
    x1 = fst (snd (snd (snd (fst nr))))
    x2 : inUnit Y
    x2 = fst (snd (snd (snd (snd (fst nr)))))
    x3 : inUnit Z
    x3 = snd (snd (snd (snd (snd (fst nr)))))
    g1 : qle qzero (d1 (suc (suc k)) (afp3 k))
    g1 = fst (snd nr)
    g2 : qle (d1 (suc (suc k)) (afp3 k)) eta
    g2 = fst (snd (snd nr))
    b1 : qle qzero (d2 (suc (suc k)) (afp3 k))
    b1 = fst (snd (snd (snd nr)))
    b2 : qle (d2 (suc (suc k)) (afp3 k)) eta
    b2 = fst (snd (snd (snd (snd nr))))
    c1 : qle qzero (d3 (suc (suc k)) (afp3 k))
    c1 = fst (snd (snd (snd (snd (snd nr)))))
    c2 : qle (d3 (suc (suc k)) (afp3 k)) eta
    c2 = snd (snd (snd (snd (snd (snd nr)))))
    p : inUnit A1
    p = fst (hmap X Y Z x1 x2 x3)
    q : inUnit A2
    q = fst (snd (hmap X Y Z x1 x2 x3))
    r : inUnit A3
    r = snd (snd (hmap X Y Z x1 x2 x3))
    t : qle (qadd (qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))) (qeps (k3 k))) (qeps k) × qle (qeps (k3 k)) (qeps k)
    t = total-eps k (qeps (mK k)) (qeps-le-add (k3 k) (ω (k3 k)))

