-- VR.Meta.OCRNorm — linear arithmetic by a Farkas certificate, checked on the empty axiom list.
-- Twin of the OCR part of ../VR/VRCycle/VR/Meta/CSRNorm.lean (the theorems le_of_cert / false_of_cert behind
-- cr_linarith). Lean also has a meta-program that SEARCHES the certificate (rational linear algebra); here the
-- certificate — the coefficients — is written at the use site, and only its CHECK is a theorem: the combination
-- normalises to a numeral, decided by `refl`.
module VR.Meta.OCRNorm where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm

-- An ordered commutative ring up to r.
record OCR (A : Set) : Set₁ where
  field
    cr : CR A
  open CR cr using (csr)
  open CSR csr
  field
    le lt : A → A → Set
    lt-def : (a b : A) → lt a b ↔ le (add a one) b
    le-respects : {a a' b b' : A} → r a a' → r b b' → le a b → le a' b'
    le-refl : (a : A) → le a a
    le-trans : {a b c : A} → le a b → le b c → le a c
    le-add-right : {a b : A} (c : A) → le a b → le (add a c) (add b c)
    zero-le-one : le zer one
    one-pos : ¬ le one zer
    le-of-smul : (c : ℕ) {x : A} → le zer (mul (CRN.numeral cr (suc c)) x) → le zer x

-- k as a polynomial expression.
natPE : ℕ → PE
natPE zero = pzero
natPE (suc k) = padd pone (natPE k)

-- Σ cᵢ · (Bᵢ − Aᵢ)
combo : List (PE × PE) → List ℕ → PE
combo [] cs = pzero
combo ((A , B) ∷ t) [] = pzero
combo ((A , B) ∷ t) (c ∷ cs) = padd (pmul (natPE c) (padd B (pneg A))) (combo t cs)

module OCRN {A : Set} (S : OCR A) where
  open OCR S
  open CR cr
  open CSR csr
  open Norm csr
  open CRN cr

  ≡→r : {x y : A} → x ≡ y → r x y
  ≡→r {x} e = subst (r x) e (r-refl x)

  sub-nonneg-of-le : {a b : A} → le a b → le zer (add b (neg a))
  sub-nonneg-of-le {a} {b} h = le-respects (add-neg a) (r-refl _) (le-add-right (neg a) h)

  le-of-sub-nonneg : {a b : A} → le zer (add b (neg a)) → le a b
  le-of-sub-nonneg {a} {b} h =
    le-respects (zero-add a) (eq-of-normC (envOf zer (a ∷ b ∷ [])) (padd (padd (atom 1) (pneg (atom 0))) (atom 0)) (atom 1) refl)
      (le-add-right a h)

  nonneg-add : {x y : A} → le zer x → le zer y → le zer (add x y)
  nonneg-add {x} {y} hx hy = le-trans (le-respects (r-refl _) (r-symm (zero-add y)) hy) (le-add-right y hx)

  nonneg-numeral : (n : ℕ) → le zer (numeral n)
  nonneg-numeral zero = le-refl _
  nonneg-numeral (suc n) = nonneg-add zero-le-one (nonneg-numeral n)

  nonneg-smul : (c : ℕ) {x : A} → le zer x → le zer (mul (numeral c) x)
  nonneg-smul zero {x} _ = le-respects (r-refl _) (r-symm (zero-mul x)) (le-refl _)
  nonneg-smul (suc c) {x} hx =
    le-respects (r-refl _) (eq-of-normC (envOf zer (x ∷ numeral c ∷ [])) (padd (atom 0) (pmul (atom 1) (atom 0))) (pmul (padd pone (atom 1)) (atom 0)) refl)
      (nonneg-add hx (nonneg-smul c hx))

  module _ (env : ℕ → A) where

    -- The hypotheses, as pairs of reified sides.
    hypsOK : List (PE × PE) → Set
    hypsOK [] = ⊤
    hypsOK ((P , Q) ∷ t) = le (eval env P) (eval env Q) × hypsOK t

    eval-natPE : (k : ℕ) → eval env (natPE k) ≡ numeral k
    eval-natPE zero = refl
    eval-natPE (suc k) = cong (add one) (eval-natPE k)

    combo-nonneg : (hyps : List (PE × PE)) (cs : List ℕ) → hypsOK hyps → le zer (eval env (combo hyps cs))
    combo-nonneg [] cs _ = le-refl _
    combo-nonneg ((P , Q) ∷ t) [] _ = le-refl _
    combo-nonneg ((P , Q) ∷ t) (c ∷ cs) (h , ht) =
      nonneg-add (le-respects (r-refl _) (mul-congr (≡→r (sym (eval-natPE c))) (r-refl _)) (nonneg-smul c (sub-nonneg-of-le h)))
        (combo-nonneg t cs ht)

    -- The certificate theorem: if (c₀+1)·(R − L) − Σ cᵢ (Bᵢ − Aᵢ) normalises to the numeral k,
    -- then L ≤ R follows from the hypotheses.
    le-of-cert : (hyps : List (PE × PE)) (cs : List ℕ) (c₀ k : ℕ) (L R : PE) → hypsOK hyps →
                 cancelP (normC (padd (pmul (natPE (suc c₀)) (padd R (pneg L))) (pneg (combo hyps cs)))) ≡ cancelP (normC (natPE k)) →
                 le (eval env L) (eval env R)
    le-of-cert hyps cs c₀ k L R hh hcert = le-of-sub-nonneg (le-of-smul c₀ h4)
      where
      D C N₀ Nk : A
      D = add (eval env R) (neg (eval env L))
      C = eval env (combo hyps cs)
      N₀ = numeral (suc c₀)
      Nk = numeral k
      h1 : r (add (mul N₀ D) (neg C)) Nk
      h1 = r-trans (add-congr (mul-congr (≡→r (sym (eval-natPE (suc c₀)))) (r-refl D)) (r-refl _))
             (r-trans (eq-of-normC env (padd (pmul (natPE (suc c₀)) (padd R (pneg L))) (pneg (combo hyps cs))) (natPE k) hcert) (≡→r (eval-natPE k)))
      h2 : le zer (add Nk C)
      h2 = nonneg-add (nonneg-numeral k) (combo-nonneg hyps cs hh)
      h3 : r (add Nk C) (mul N₀ D)
      h3 = r-trans (add-congr (r-symm h1) (r-refl C))
             (eq-of-normC (envOf zer (N₀ ∷ D ∷ C ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pneg (atom 2))) (atom 2)) (pmul (atom 0) (atom 1)) refl)
      h4 : le zer (mul N₀ D)
      h4 = le-respects (r-refl zer) h3 h2

    -- Inconsistent hypotheses: Σ cᵢ (Bᵢ − Aᵢ) + (m+1) ≈ 0 refutes them.
    false-of-cert : (hyps : List (PE × PE)) (cs : List ℕ) (m : ℕ) → hypsOK hyps →
                    cancelP (normC (padd (combo hyps cs) (natPE (suc m)))) ≡ cancelP (normC pzero) → ⊥
    false-of-cert hyps cs m hh hcert = one-pos h5
      where
      C Nm : A
      C = eval env (combo hyps cs)
      Nm = numeral (suc m)
      h1 : r (add C Nm) zer
      h1 = r-trans (add-congr (r-refl C) (≡→r (sym (eval-natPE (suc m))))) (eq-of-normC env (padd (combo hyps cs) (natPE (suc m))) pzero hcert)
      h3 : le Nm (add C Nm)
      h3 = le-respects (zero-add Nm) (r-refl _) (le-add-right Nm (combo-nonneg hyps cs hh))
      h4 : le one Nm
      h4 = le-respects (zero-add one) (add-comm (numeral m) one) (le-add-right one (nonneg-numeral m))
      h5 : le one zer
      h5 = le-respects (r-refl one) h1 (le-trans h4 h3)
