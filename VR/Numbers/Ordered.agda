-- VR.Numbers.Ordered — integer pairs and pre-rationals as ordered commutative rings (IntExpr.ocr, QExpr.ocr of
-- the Lean files), and linear arithmetic over them by checked Farkas certificates (int_linarith / rat_linarith).
module VR.Numbers.Ordered where

open import Prelude.Base
open import Prelude.Nat
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

open CRN intcr using () renaming (numeral to inumeral)
open CRN qcr using () renaming (numeral to qnum)

intocr : OCR IntExpr
intocr = record
  { cr = intcr ; le = intLe ; lt = intLt ; lt-def = λ a b → mk↔ (λ h → h) (λ h → h)
  ; le-respects = λ {a} {a'} {b} {b'} → intLe-respects a a' b b' ; le-refl = intLe-refl
  ; le-trans = λ {a} {b} {c} → intLe-trans a b c ; le-add-right = λ {a} {b} c → intLe-add-right a b c
  ; zero-le-one = intLe-of-lt zeroI oneI intPos-one
  ; one-pos = λ h → one-ne-zero-I (intLe-antisymm oneI zeroI h (intLe-of-lt zeroI oneI intPos-one))
  ; le-of-smul = λ c {x} h → intLe-of-mul-le-mul-right zeroI x (inumeral (suc c)) (intPos-numeral-succ c)
      (intLe-respects zeroI (imul zeroI (inumeral (suc c))) (imul (inumeral (suc c)) x) (imul x (inumeral (suc c)))
        (intEq-symm (imul zeroI (inumeral (suc c))) zeroI (zero-imul (inumeral (suc c)))) (imul-comm (inumeral (suc c)) x) h) }

qocr : OCR QExpr
qocr = record
  { cr = qcr ; le = qle ; lt = λ a b → qle (qadd a qone) b ; lt-def = λ a b → mk↔ (λ h → h) (λ h → h)
  ; le-respects = λ {a} {a'} {b} {b'} → qle-respects a a' b b' ; le-refl = qle-refl
  ; le-trans = λ {a} {b} {c} → qle-trans a b c ; le-add-right = λ {a} {b} c → qle-add-right a b c
  ; zero-le-one = qle-of-qlt qzero qone qone-pos
  ; one-pos = λ h → snd (to (qlt-iff-le-not-le qzero qone) qone-pos) h
  ; le-of-smul = λ c {x} h → from (qnonneg-iff x)
      (intLe-of-mul-le-mul-right zeroI (num x) (num (qnum (suc c))) (to (qpos-iff (qnum (suc c))) (qnumeral-succ-pos c))
        (intLe-respects zeroI (imul zeroI (num (qnum (suc c)))) (imul (num (qnum (suc c))) (num x)) (imul (num x) (num (qnum (suc c))))
          (intEq-symm (imul zeroI (num (qnum (suc c)))) zeroI (zero-imul (num (qnum (suc c)))))
          (imul-comm (num (qnum (suc c))) (num x)) (to (qnonneg-iff (qmul (qnum (suc c)) x)) h))) }

open OCRN qocr using () renaming (le-of-cert to rat-linarith; false-of-cert to rat-contra)
open OCRN intocr using () renaming (le-of-cert to int-linarith; false-of-cert to int-contra)

-- A check: transitivity by a certificate, a ≤ b, b ≤ c ⊢ a ≤ c with coefficients (1, 1).
lin-test : (a b c : QExpr) → qle a b → qle b c → qle a c
lin-test a b c h1 h2 =
  rat-linarith (envOf qzero (a ∷ b ∷ c ∷ [])) ((atom 0 , atom 1) ∷ (atom 1 , atom 2) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) (h1 , h2 , tt) refl
