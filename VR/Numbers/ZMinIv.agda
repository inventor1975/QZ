-- VR.Numbers.ZMinIv — what min MEANS over any constructive ordered field, and its interval reading. Twin of
-- ../ZTL/lean/ZMinIv.lean (2026-11-27). MinLaws: congruent, below both arguments, and the GREATEST such (c ≤ a, c ≤ b
-- give c ≤ min a b). No case split on which argument is smaller (that would decide a ≤ b ∨ b ≤ a, not available on
-- VR's continuum). The reading: min of the lower ends, min of the upper ends — sound from the laws alone.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZMinIv where

open import Prelude.Base
open import VR.Meta.CSRNorm using (CSR)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (D)
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZIv using (Iv; dmin)
import VR.Numbers.ZIv as ZI
import VR.Numbers.ZSinIv as ZS

-- THE READING OF min
ivMin : Iv → Iv → Iv
ivMin I J = dmin (fst I) (fst J) , dmin (snd I) (snd J)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr

  record MinLaws (mn : A → A → A) : Set where
    field
      congr : {a a' b b' : A} → r a a' → r b b' → r (mn a b) (mn a' b')
      le-l : (a b : A) → le (mn a b) a
      le-r : (a b : A) → le (mn a b) b
      glb : {a b c : A} → le c a → le c b → le c (mn a b)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half) where
    -- the endpoint lemmas need no rounding: read with the exact one
    open ZI.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) using (Mem)
    open ZI.Sound.Rounding S half half-spec mul-nonneg LW (λ d → d) (λ d → d) (λ d → le-refl _) (λ d → le-refl _) using (dmin-l; dmin-r)
    open ZS.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) (λ d → le-refl _) (λ d → le-refl _) using (le-dmin)

    -- THE READING OF min IS SOUND
    mem-min : {mn : A → A → A} → MinLaws mn → {x y : A} {I J : Iv} → Mem x I → Mem y J → Mem (mn x y) (ivMin I J)
    mem-min {mn} H {x} {y} {I} {J} hx hy =
      MinLaws.glb H (le-trans (dmin-l (fst I) (fst J)) (fst hx)) (le-trans (dmin-r (fst I) (fst J)) (fst hy)) ,
      le-dmin {snd I} {snd J} {mn x y} (le-trans (MinLaws.le-l H x y) (snd hx)) (le-trans (MinLaws.le-r H x y) (snd hy))

-- min on [1, 2] and [0, 3] reads [0, 2]
private
  open import VR.Numbers.ZNumBin using (dy; bz; dle)
  d : ℕ → D
  d k = dy (bz k 0) 0

example-min : (dle (fst (ivMin (d 1 , d 2) (d 0 , d 3))) (d 0) && dle (d 2) (snd (ivMin (d 1 , d 2) (d 0 , d 3)))) ≡ true
example-min = refl
