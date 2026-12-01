-- VR.Numbers.ZExpLaw — what check_none needs of exp, in TAYLOR form, and what follows. Twin of
-- ../ZTL/lean/ZExpLaw.lean (2026-11-27). The exponential is a function ex on a constructive ordered field (ZField) with
-- laws VR's operational exponential can satisfy — congruence, monotonicity, positivity, strict growth, the reciprocal
-- at DYADIC points, and the partial-sum bounds lo / hi (n!·Tₙ(a) ≤ n!·eᵃ ≤ n!·Tₙ(a) + 2aⁿ when 2a ≤ n + 1; n!·Tₙ is W n a,
-- integer coefficients, no division). From them: REFLECTION eᵃ ≤ eᵇ → a ≤ b. --safe --without-K, no postulates.
-- Written with AI.
module VR.Numbers.ZExpLaw where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (D)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF

-- n!
fact : ℕ → ℕ
fact zero = 1
fact (suc n) = suc n * fact n

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (numeral; eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  module Law (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
             (L : ZF.CFLaws S half) where
    open ZF.CFLaws L
    open NB.Read S half half-spec mul-nonneg using (dv)

    -- aⁿ
    pw : A → ℕ → A
    pw a zero = one
    pw a (suc n) = mul a (pw a n)

    -- n! · Σ_{k<n} aᵏ/k!, by W (n+1) = (n+1)·(W n + aⁿ)
    W : A → ℕ → A
    W a zero = zer
    W a (suc n) = mul (numeral (suc n)) (add (W a n) (pw a n))

    record ExpLaws (ex : A → A) : Set where
      field
        congr : {a b : A} → r a b → r (ex a) (ex b)
        mono : {a b : A} → le a b → le (ex a) (ex b)
        ex-pos : (a : A) → pos (ex a)
        strict : {a b : A} → pos (add b (neg a)) → pos (add (ex b) (neg (ex a)))
        recip : (d : D) → r (mul (ex (dv d)) (ex (neg (dv d)))) one
        lo : (n : ℕ) (d : D) → le zer (dv d) → le (W (dv d) n) (mul (numeral (fact n)) (ex (dv d)))
        hi : (n : ℕ) (d : D) → le zer (dv d) → le (add (dv d) (dv d)) (numeral (suc n)) →
          le (mul (numeral (fact n)) (ex (dv d))) (add (W (dv d) n) (mul (numeral 2) (pw (dv d) n)))

    -- REFLECTION: eᵃ ≤ eᵇ gives a ≤ b
    ex-reflect : {ex : A → A} → ExpLaws ex → {a b : A} → le (ex a) (ex b) → le a b
    ex-reflect {ex} H {a} {b} h = le-of-not-pos {a} {b} λ hp →
      pos-not-le (ExpLaws.strict H {b} {a} hp)
        (lin (envOf zer (ex a ∷ ex b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) pzero (h , tt) refl)
