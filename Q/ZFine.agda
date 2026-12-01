-- Q.ZFine — Fine's theorem in correlator form, read in ZTL: CHSH is exactly the boundary of "if stable". Twin of
-- ../ZTL/lean/ZFine.lean (Logik2, 2026-11-30; the curator: «Давай Файна, словами сначала» → «Да, делай»).
-- --safe --without-K, no postulates. Written with AI (Logik2).
--   local-iff-mixture   a box is 1/8 of a mixture of stable readings of total weight 8  ⟺  Σ|d_k| ≤ 4
--   mixture-of-local    (⇐) the weights by a formula: |d_k| ± d_k on ±h_k, the rest on h1 and −h1
--   local-of-mixture    (⇒) every stable reading lies on one axis (Σ|d_k| = 4); |·| is subadditive
--   local-iff-chsh      Σ|d_k| ≤ 4  ⟺  |E(x,y)| ≤ 1 for the four  ∧  the eight CHSH inequalities
--   fine                a mixture of stable readings  ⟺  Cube ∧ CHSH
-- For every ordered field (Q.OF). Differences from Lean, said: the ring identities are `eq-of-normC` (VR.Meta.CRNorm)
-- where Lean has `cr_ring`; ↔ is Prelude's record _↔_; ∃ is Σ. NOT CLAIMED: Fine's full theorem with marginals.
module Q.ZFine where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF

-- a box: the four correlators E(0,0) E(0,1) E(1,0) E(1,1)
record Box (α : Set) : Set where
  constructor box
  field
    e00 e01 e10 e11 : α
open Box public

-- a stable reading: one answer per question, true = +1
record Reading : Set where
  constructor rd
  field
    a0 a1 b0 b1 : Bool
open Reading public

module _ {α : Set} where
module Fine {α : Set} (F : OF α) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  -- the ring identities (generated from the same formulas as the Lean twin)
  dv-TTTT-1 : (add (add (mul one one) (mul one one)) (add (mul one one) (mul one one))) ≡ (add (add one one) (add one one))
  dv-TTTT-1 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone pone)) (padd (pmul pone pone) (pmul pone pone))) (padd (padd pone pone) (padd pone pone)) refl
  dv-TTTT-2 : (add (add (mul one one) (mul one one)) (add (neg (mul one one)) (neg (mul one one)))) ≡ zer
  dv-TTTT-2 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone pone)) (padd (pneg (pmul pone pone)) (pneg (pmul pone pone)))) pzero refl
  dv-TTTT-3 : (add (add (mul one one) (neg (mul one one))) (add (mul one one) (neg (mul one one)))) ≡ zer
  dv-TTTT-3 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone pone))) (padd (pmul pone pone) (pneg (pmul pone pone)))) pzero refl
  dv-TTTT-4 : (add (add (mul one one) (neg (mul one one))) (add (neg (mul one one)) (mul one one))) ≡ zer
  dv-TTTT-4 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone pone))) (padd (pneg (pmul pone pone)) (pmul pone pone))) pzero refl
  dv-TTTF-1 : (add (add (mul one one) (mul one (neg one))) (add (mul one one) (mul one (neg one)))) ≡ zer
  dv-TTTF-1 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone (pneg pone))) (padd (pmul pone pone) (pmul pone (pneg pone)))) pzero refl
  dv-TTTF-2 : (add (add (mul one one) (mul one (neg one))) (add (neg (mul one one)) (neg (mul one (neg one))))) ≡ zer
  dv-TTTF-2 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone (pneg pone))) (padd (pneg (pmul pone pone)) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-TTTF-3 : (add (add (mul one one) (neg (mul one (neg one)))) (add (mul one one) (neg (mul one (neg one))))) ≡ (add (add one one) (add one one))
  dv-TTTF-3 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone (pneg pone)))) (padd (pmul pone pone) (pneg (pmul pone (pneg pone))))) (padd (padd pone pone) (padd pone pone)) refl
  dv-TTTF-4 : (add (add (mul one one) (neg (mul one (neg one)))) (add (neg (mul one one)) (mul one (neg one)))) ≡ zer
  dv-TTTF-4 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone (pneg pone)))) (padd (pneg (pmul pone pone)) (pmul pone (pneg pone)))) pzero refl
  dv-TTFT-1 : (add (add (mul one (neg one)) (mul one one)) (add (mul one (neg one)) (mul one one))) ≡ zer
  dv-TTFT-1 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone pone)) (padd (pmul pone (pneg pone)) (pmul pone pone))) pzero refl
  dv-TTFT-2 : (add (add (mul one (neg one)) (mul one one)) (add (neg (mul one (neg one))) (neg (mul one one)))) ≡ zer
  dv-TTFT-2 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone pone)) (padd (pneg (pmul pone (pneg pone))) (pneg (pmul pone pone)))) pzero refl
  dv-TTFT-3 : (add (add (mul one (neg one)) (neg (mul one one))) (add (mul one (neg one)) (neg (mul one one)))) ≡ (neg (add (add one one) (add one one)))
  dv-TTFT-3 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone pone))) (padd (pmul pone (pneg pone)) (pneg (pmul pone pone)))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-TTFT-4 : (add (add (mul one (neg one)) (neg (mul one one))) (add (neg (mul one (neg one))) (mul one one))) ≡ zer
  dv-TTFT-4 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone pone))) (padd (pneg (pmul pone (pneg pone))) (pmul pone pone))) pzero refl
  dv-TTFF-1 : (add (add (mul one (neg one)) (mul one (neg one))) (add (mul one (neg one)) (mul one (neg one)))) ≡ (neg (add (add one one) (add one one)))
  dv-TTFF-1 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone (pneg pone))) (padd (pmul pone (pneg pone)) (pmul pone (pneg pone)))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-TTFF-2 : (add (add (mul one (neg one)) (mul one (neg one))) (add (neg (mul one (neg one))) (neg (mul one (neg one))))) ≡ zer
  dv-TTFF-2 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone (pneg pone))) (padd (pneg (pmul pone (pneg pone))) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-TTFF-3 : (add (add (mul one (neg one)) (neg (mul one (neg one)))) (add (mul one (neg one)) (neg (mul one (neg one))))) ≡ zer
  dv-TTFF-3 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone)))) (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-TTFF-4 : (add (add (mul one (neg one)) (neg (mul one (neg one)))) (add (neg (mul one (neg one))) (mul one (neg one)))) ≡ zer
  dv-TTFF-4 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone)))) (padd (pneg (pmul pone (pneg pone))) (pmul pone (pneg pone)))) pzero refl
  dv-TFTT-1 : (add (add (mul one one) (mul one one)) (add (mul (neg one) one) (mul (neg one) one))) ≡ zer
  dv-TFTT-1 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone pone)) (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone))) pzero refl
  dv-TFTT-2 : (add (add (mul one one) (mul one one)) (add (neg (mul (neg one) one)) (neg (mul (neg one) one)))) ≡ (add (add one one) (add one one))
  dv-TFTT-2 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone pone)) (padd (pneg (pmul (pneg pone) pone)) (pneg (pmul (pneg pone) pone)))) (padd (padd pone pone) (padd pone pone)) refl
  dv-TFTT-3 : (add (add (mul one one) (neg (mul one one))) (add (mul (neg one) one) (neg (mul (neg one) one)))) ≡ zer
  dv-TFTT-3 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone pone))) (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-TFTT-4 : (add (add (mul one one) (neg (mul one one))) (add (neg (mul (neg one) one)) (mul (neg one) one))) ≡ zer
  dv-TFTT-4 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone pone))) (padd (pneg (pmul (pneg pone) pone)) (pmul (pneg pone) pone))) pzero refl
  dv-TFTF-1 : (add (add (mul one one) (mul one (neg one))) (add (mul (neg one) one) (mul (neg one) (neg one)))) ≡ zer
  dv-TFTF-1 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone (pneg pone))) (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone)))) pzero refl
  dv-TFTF-2 : (add (add (mul one one) (mul one (neg one))) (add (neg (mul (neg one) one)) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-TFTF-2 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pmul pone (pneg pone))) (padd (pneg (pmul (pneg pone) pone)) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-TFTF-3 : (add (add (mul one one) (neg (mul one (neg one)))) (add (mul (neg one) one) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-TFTF-3 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone (pneg pone)))) (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-TFTF-4 : (add (add (mul one one) (neg (mul one (neg one)))) (add (neg (mul (neg one) one)) (mul (neg one) (neg one)))) ≡ (add (add one one) (add one one))
  dv-TFTF-4 = eq-of-normC (E []) (padd (padd (pmul pone pone) (pneg (pmul pone (pneg pone)))) (padd (pneg (pmul (pneg pone) pone)) (pmul (pneg pone) (pneg pone)))) (padd (padd pone pone) (padd pone pone)) refl
  dv-TFFT-1 : (add (add (mul one (neg one)) (mul one one)) (add (mul (neg one) (neg one)) (mul (neg one) one))) ≡ zer
  dv-TFFT-1 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone pone)) (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone))) pzero refl
  dv-TFFT-2 : (add (add (mul one (neg one)) (mul one one)) (add (neg (mul (neg one) (neg one))) (neg (mul (neg one) one)))) ≡ zer
  dv-TFFT-2 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone pone)) (padd (pneg (pmul (pneg pone) (pneg pone))) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-TFFT-3 : (add (add (mul one (neg one)) (neg (mul one one))) (add (mul (neg one) (neg one)) (neg (mul (neg one) one)))) ≡ zer
  dv-TFFT-3 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone pone))) (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-TFFT-4 : (add (add (mul one (neg one)) (neg (mul one one))) (add (neg (mul (neg one) (neg one))) (mul (neg one) one))) ≡ (neg (add (add one one) (add one one)))
  dv-TFFT-4 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone pone))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pmul (pneg pone) pone))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-TFFF-1 : (add (add (mul one (neg one)) (mul one (neg one))) (add (mul (neg one) (neg one)) (mul (neg one) (neg one)))) ≡ zer
  dv-TFFF-1 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone (pneg pone))) (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone)))) pzero refl
  dv-TFFF-2 : (add (add (mul one (neg one)) (mul one (neg one))) (add (neg (mul (neg one) (neg one))) (neg (mul (neg one) (neg one))))) ≡ (neg (add (add one one) (add one one)))
  dv-TFFF-2 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pmul pone (pneg pone))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pneg (pmul (pneg pone) (pneg pone))))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-TFFF-3 : (add (add (mul one (neg one)) (neg (mul one (neg one)))) (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-TFFF-3 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone)))) (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-TFFF-4 : (add (add (mul one (neg one)) (neg (mul one (neg one)))) (add (neg (mul (neg one) (neg one))) (mul (neg one) (neg one)))) ≡ zer
  dv-TFFF-4 = eq-of-normC (E []) (padd (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone)))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pmul (pneg pone) (pneg pone)))) pzero refl
  dv-FTTT-1 : (add (add (mul (neg one) one) (mul (neg one) one)) (add (mul one one) (mul one one))) ≡ zer
  dv-FTTT-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone)) (padd (pmul pone pone) (pmul pone pone))) pzero refl
  dv-FTTT-2 : (add (add (mul (neg one) one) (mul (neg one) one)) (add (neg (mul one one)) (neg (mul one one)))) ≡ (neg (add (add one one) (add one one)))
  dv-FTTT-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone)) (padd (pneg (pmul pone pone)) (pneg (pmul pone pone)))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-FTTT-3 : (add (add (mul (neg one) one) (neg (mul (neg one) one))) (add (mul one one) (neg (mul one one)))) ≡ zer
  dv-FTTT-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone))) (padd (pmul pone pone) (pneg (pmul pone pone)))) pzero refl
  dv-FTTT-4 : (add (add (mul (neg one) one) (neg (mul (neg one) one))) (add (neg (mul one one)) (mul one one))) ≡ zer
  dv-FTTT-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone))) (padd (pneg (pmul pone pone)) (pmul pone pone))) pzero refl
  dv-FTTF-1 : (add (add (mul (neg one) one) (mul (neg one) (neg one))) (add (mul one one) (mul one (neg one)))) ≡ zer
  dv-FTTF-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone))) (padd (pmul pone pone) (pmul pone (pneg pone)))) pzero refl
  dv-FTTF-2 : (add (add (mul (neg one) one) (mul (neg one) (neg one))) (add (neg (mul one one)) (neg (mul one (neg one))))) ≡ zer
  dv-FTTF-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone))) (padd (pneg (pmul pone pone)) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-FTTF-3 : (add (add (mul (neg one) one) (neg (mul (neg one) (neg one)))) (add (mul one one) (neg (mul one (neg one))))) ≡ zer
  dv-FTTF-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pmul pone pone) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-FTTF-4 : (add (add (mul (neg one) one) (neg (mul (neg one) (neg one)))) (add (neg (mul one one)) (mul one (neg one)))) ≡ (neg (add (add one one) (add one one)))
  dv-FTTF-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pneg (pmul pone pone)) (pmul pone (pneg pone)))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-FTFT-1 : (add (add (mul (neg one) (neg one)) (mul (neg one) one)) (add (mul one (neg one)) (mul one one))) ≡ zer
  dv-FTFT-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone)) (padd (pmul pone (pneg pone)) (pmul pone pone))) pzero refl
  dv-FTFT-2 : (add (add (mul (neg one) (neg one)) (mul (neg one) one)) (add (neg (mul one (neg one))) (neg (mul one one)))) ≡ zer
  dv-FTFT-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone)) (padd (pneg (pmul pone (pneg pone))) (pneg (pmul pone pone)))) pzero refl
  dv-FTFT-3 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) one))) (add (mul one (neg one)) (neg (mul one one)))) ≡ zer
  dv-FTFT-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone))) (padd (pmul pone (pneg pone)) (pneg (pmul pone pone)))) pzero refl
  dv-FTFT-4 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) one))) (add (neg (mul one (neg one))) (mul one one))) ≡ (add (add one one) (add one one))
  dv-FTFT-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone))) (padd (pneg (pmul pone (pneg pone))) (pmul pone pone))) (padd (padd pone pone) (padd pone pone)) refl
  dv-FTFF-1 : (add (add (mul (neg one) (neg one)) (mul (neg one) (neg one))) (add (mul one (neg one)) (mul one (neg one)))) ≡ zer
  dv-FTFF-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone))) (padd (pmul pone (pneg pone)) (pmul pone (pneg pone)))) pzero refl
  dv-FTFF-2 : (add (add (mul (neg one) (neg one)) (mul (neg one) (neg one))) (add (neg (mul one (neg one))) (neg (mul one (neg one))))) ≡ (add (add one one) (add one one))
  dv-FTFF-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone))) (padd (pneg (pmul pone (pneg pone))) (pneg (pmul pone (pneg pone))))) (padd (padd pone pone) (padd pone pone)) refl
  dv-FTFF-3 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one)))) (add (mul one (neg one)) (neg (mul one (neg one))))) ≡ zer
  dv-FTFF-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pmul pone (pneg pone)) (pneg (pmul pone (pneg pone))))) pzero refl
  dv-FTFF-4 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one)))) (add (neg (mul one (neg one))) (mul one (neg one)))) ≡ zer
  dv-FTFF-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pneg (pmul pone (pneg pone))) (pmul pone (pneg pone)))) pzero refl
  dv-FFTT-1 : (add (add (mul (neg one) one) (mul (neg one) one)) (add (mul (neg one) one) (mul (neg one) one))) ≡ (neg (add (add one one) (add one one)))
  dv-FFTT-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone)) (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-FFTT-2 : (add (add (mul (neg one) one) (mul (neg one) one)) (add (neg (mul (neg one) one)) (neg (mul (neg one) one)))) ≡ zer
  dv-FFTT-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) pone)) (padd (pneg (pmul (pneg pone) pone)) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-FFTT-3 : (add (add (mul (neg one) one) (neg (mul (neg one) one))) (add (mul (neg one) one) (neg (mul (neg one) one)))) ≡ zer
  dv-FFTT-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone))) (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-FFTT-4 : (add (add (mul (neg one) one) (neg (mul (neg one) one))) (add (neg (mul (neg one) one)) (mul (neg one) one))) ≡ zer
  dv-FFTT-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) pone))) (padd (pneg (pmul (pneg pone) pone)) (pmul (pneg pone) pone))) pzero refl
  dv-FFTF-1 : (add (add (mul (neg one) one) (mul (neg one) (neg one))) (add (mul (neg one) one) (mul (neg one) (neg one)))) ≡ zer
  dv-FFTF-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone))) (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone)))) pzero refl
  dv-FFTF-2 : (add (add (mul (neg one) one) (mul (neg one) (neg one))) (add (neg (mul (neg one) one)) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-FFTF-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pmul (pneg pone) (pneg pone))) (padd (pneg (pmul (pneg pone) pone)) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-FFTF-3 : (add (add (mul (neg one) one) (neg (mul (neg one) (neg one)))) (add (mul (neg one) one) (neg (mul (neg one) (neg one))))) ≡ (neg (add (add one one) (add one one)))
  dv-FFTF-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone))))) (pneg (padd (padd pone pone) (padd pone pone))) refl
  dv-FFTF-4 : (add (add (mul (neg one) one) (neg (mul (neg one) (neg one)))) (add (neg (mul (neg one) one)) (mul (neg one) (neg one)))) ≡ zer
  dv-FFTF-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) pone) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pneg (pmul (pneg pone) pone)) (pmul (pneg pone) (pneg pone)))) pzero refl
  dv-FFFT-1 : (add (add (mul (neg one) (neg one)) (mul (neg one) one)) (add (mul (neg one) (neg one)) (mul (neg one) one))) ≡ zer
  dv-FFFT-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone)) (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone))) pzero refl
  dv-FFFT-2 : (add (add (mul (neg one) (neg one)) (mul (neg one) one)) (add (neg (mul (neg one) (neg one))) (neg (mul (neg one) one)))) ≡ zer
  dv-FFFT-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) pone)) (padd (pneg (pmul (pneg pone) (pneg pone))) (pneg (pmul (pneg pone) pone)))) pzero refl
  dv-FFFT-3 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) one))) (add (mul (neg one) (neg one)) (neg (mul (neg one) one)))) ≡ (add (add one one) (add one one))
  dv-FFFT-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone))) (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone)))) (padd (padd pone pone) (padd pone pone)) refl
  dv-FFFT-4 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) one))) (add (neg (mul (neg one) (neg one))) (mul (neg one) one))) ≡ zer
  dv-FFFT-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) pone))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pmul (pneg pone) pone))) pzero refl
  dv-FFFF-1 : (add (add (mul (neg one) (neg one)) (mul (neg one) (neg one))) (add (mul (neg one) (neg one)) (mul (neg one) (neg one)))) ≡ (add (add one one) (add one one))
  dv-FFFF-1 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone))) (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone)))) (padd (padd pone pone) (padd pone pone)) refl
  dv-FFFF-2 : (add (add (mul (neg one) (neg one)) (mul (neg one) (neg one))) (add (neg (mul (neg one) (neg one))) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-FFFF-2 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pmul (pneg pone) (pneg pone))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-FFFF-3 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one)))) (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one))))) ≡ zer
  dv-FFFF-3 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone))))) pzero refl
  dv-FFFF-4 : (add (add (mul (neg one) (neg one)) (neg (mul (neg one) (neg one)))) (add (neg (mul (neg one) (neg one))) (mul (neg one) (neg one)))) ≡ zer
  dv-FFFF-4 = eq-of-normC (E []) (padd (padd (pmul (pneg pone) (pneg pone)) (pneg (pmul (pneg pone) (pneg pone)))) (padd (pneg (pmul (pneg pone) (pneg pone))) (pmul (pneg pone) (pneg pone)))) pzero refl
  dlin-1 : (w c00 c01 c10 c11 x00 x01 x10 x11 : α) → (add (add (add (mul w c00) x00) (add (mul w c01) x01)) (add (add (mul w c10) x10) (add (mul w c11) x11))) ≡ (add (mul w (add (add c00 c01) (add c10 c11))) (add (add x00 x01) (add x10 x11)))
  dlin-1 w c00 c01 c10 c11 x00 x01 x10 x11 = eq-of-normC (E (w ∷ c00 ∷ c01 ∷ c10 ∷ c11 ∷ x00 ∷ x01 ∷ x10 ∷ x11 ∷ [])) (padd (padd (padd (pmul (atom 0) (atom 1)) (atom 5)) (padd (pmul (atom 0) (atom 2)) (atom 6))) (padd (padd (pmul (atom 0) (atom 3)) (atom 7)) (padd (pmul (atom 0) (atom 4)) (atom 8)))) (padd (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (padd (atom 5) (atom 6)) (padd (atom 7) (atom 8)))) refl
  dlin-2 : (w c00 c01 c10 c11 x00 x01 x10 x11 : α) → (add (add (add (mul w c00) x00) (add (mul w c01) x01)) (add (neg (add (mul w c10) x10)) (neg (add (mul w c11) x11)))) ≡ (add (mul w (add (add c00 c01) (add (neg c10) (neg c11)))) (add (add x00 x01) (add (neg x10) (neg x11))))
  dlin-2 w c00 c01 c10 c11 x00 x01 x10 x11 = eq-of-normC (E (w ∷ c00 ∷ c01 ∷ c10 ∷ c11 ∷ x00 ∷ x01 ∷ x10 ∷ x11 ∷ [])) (padd (padd (padd (pmul (atom 0) (atom 1)) (atom 5)) (padd (pmul (atom 0) (atom 2)) (atom 6))) (padd (pneg (padd (pmul (atom 0) (atom 3)) (atom 7))) (pneg (padd (pmul (atom 0) (atom 4)) (atom 8))))) (padd (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (pneg (atom 3)) (pneg (atom 4))))) (padd (padd (atom 5) (atom 6)) (padd (pneg (atom 7)) (pneg (atom 8))))) refl
  dlin-3 : (w c00 c01 c10 c11 x00 x01 x10 x11 : α) → (add (add (add (mul w c00) x00) (neg (add (mul w c01) x01))) (add (add (mul w c10) x10) (neg (add (mul w c11) x11)))) ≡ (add (mul w (add (add c00 (neg c01)) (add c10 (neg c11)))) (add (add x00 (neg x01)) (add x10 (neg x11))))
  dlin-3 w c00 c01 c10 c11 x00 x01 x10 x11 = eq-of-normC (E (w ∷ c00 ∷ c01 ∷ c10 ∷ c11 ∷ x00 ∷ x01 ∷ x10 ∷ x11 ∷ [])) (padd (padd (padd (pmul (atom 0) (atom 1)) (atom 5)) (pneg (padd (pmul (atom 0) (atom 2)) (atom 6)))) (padd (padd (pmul (atom 0) (atom 3)) (atom 7)) (pneg (padd (pmul (atom 0) (atom 4)) (atom 8))))) (padd (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4))))) (padd (padd (atom 5) (pneg (atom 6))) (padd (atom 7) (pneg (atom 8))))) refl
  dlin-4 : (w c00 c01 c10 c11 x00 x01 x10 x11 : α) → (add (add (add (mul w c00) x00) (neg (add (mul w c01) x01))) (add (neg (add (mul w c10) x10)) (add (mul w c11) x11))) ≡ (add (mul w (add (add c00 (neg c01)) (add (neg c10) c11))) (add (add x00 (neg x01)) (add (neg x10) x11)))
  dlin-4 w c00 c01 c10 c11 x00 x01 x10 x11 = eq-of-normC (E (w ∷ c00 ∷ c01 ∷ c10 ∷ c11 ∷ x00 ∷ x01 ∷ x10 ∷ x11 ∷ [])) (padd (padd (padd (pmul (atom 0) (atom 1)) (atom 5)) (pneg (padd (pmul (atom 0) (atom 2)) (atom 6)))) (padd (pneg (padd (pmul (atom 0) (atom 3)) (atom 7))) (padd (pmul (atom 0) (atom 4)) (atom 8)))) (padd (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 2))) (padd (pneg (atom 3)) (atom 4)))) (padd (padd (atom 5) (pneg (atom 6))) (padd (pneg (atom 7)) (atom 8)))) refl
  wtot : (e00 e01 e10 e11 p1 p2 p3 p4 : α) → (add (add p1 (add (add e00 e01) (add e10 e11))) (add (add p1 (neg (add (add e00 e01) (add e10 e11)))) (add (add p2 (add (add e00 e01) (add (neg e10) (neg e11)))) (add (add p2 (neg (add (add e00 e01) (add (neg e10) (neg e11))))) (add (add p3 (add (add e00 (neg e01)) (add e10 (neg e11)))) (add (add p3 (neg (add (add e00 (neg e01)) (add e10 (neg e11))))) (add (add p4 (add (add e00 (neg e01)) (add (neg e10) e11))) (add (add p4 (neg (add (add e00 (neg e01)) (add (neg e10) e11)))) (add (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (add (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) zer)))))))))) ≡ (add (add (add one one) (add one one)) (add (add one one) (add one one)))
  wtot e00 e01 e10 e11 p1 p2 p3 p4 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ p1 ∷ p2 ∷ p3 ∷ p4 ∷ [])) (padd (padd (atom 4) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (padd (padd (atom 4) (pneg (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))))) (padd (padd (atom 5) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) (padd (padd (atom 5) (pneg (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (padd (atom 6) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (padd (padd (atom 6) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))))) (padd (padd (atom 7) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) (padd (padd (atom 7) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3))))) (padd (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (padd (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) pzero)))))))))) (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) refl
  wmix00 : (e00 e01 e10 e11 p1 p2 p3 p4 : α) → (add (mul (add p1 (add (add e00 e01) (add e10 e11))) (mul one one)) (add (mul (add p1 (neg (add (add e00 e01) (add e10 e11)))) (mul (neg one) one)) (add (mul (add p2 (add (add e00 e01) (add (neg e10) (neg e11)))) (mul one one)) (add (mul (add p2 (neg (add (add e00 e01) (add (neg e10) (neg e11))))) (mul (neg one) one)) (add (mul (add p3 (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one one)) (add (mul (add p3 (neg (add (add e00 (neg e01)) (add e10 (neg e11))))) (mul (neg one) one)) (add (mul (add p4 (add (add e00 (neg e01)) (add (neg e10) e11))) (mul one one)) (add (mul (add p4 (neg (add (add e00 (neg e01)) (add (neg e10) e11)))) (mul (neg one) one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul one one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul (neg one) one)) zer)))))))))) ≡ (mul (add (add (add one one) (add one one)) (add (add one one) (add one one))) e00)
  wmix00 e00 e01 e10 e11 p1 p2 p3 p4 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ p1 ∷ p2 ∷ p3 ∷ p4 ∷ [])) (padd (pmul (padd (atom 4) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone pone)) (padd (pmul (padd (atom 4) (pneg (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) (pmul pone pone)) (padd (pmul (padd (atom 5) (pneg (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 6) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone pone)) (padd (pmul (padd (atom 6) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 7) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) (pmul pone pone)) (padd (pmul (padd (atom 7) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul pone pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul (pneg pone) pone)) pzero)))))))))) (pmul (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) (atom 0)) refl
  wmix01 : (e00 e01 e10 e11 p1 p2 p3 p4 : α) → (add (mul (add p1 (add (add e00 e01) (add e10 e11))) (mul one one)) (add (mul (add p1 (neg (add (add e00 e01) (add e10 e11)))) (mul (neg one) one)) (add (mul (add p2 (add (add e00 e01) (add (neg e10) (neg e11)))) (mul one one)) (add (mul (add p2 (neg (add (add e00 e01) (add (neg e10) (neg e11))))) (mul (neg one) one)) (add (mul (add p3 (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (neg one))) (add (mul (add p3 (neg (add (add e00 (neg e01)) (add e10 (neg e11))))) (mul (neg one) (neg one))) (add (mul (add p4 (add (add e00 (neg e01)) (add (neg e10) e11))) (mul one (neg one))) (add (mul (add p4 (neg (add (add e00 (neg e01)) (add (neg e10) e11)))) (mul (neg one) (neg one))) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul one one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul (neg one) one)) zer)))))))))) ≡ (mul (add (add (add one one) (add one one)) (add (add one one) (add one one))) e01)
  wmix01 e00 e01 e10 e11 p1 p2 p3 p4 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ p1 ∷ p2 ∷ p3 ∷ p4 ∷ [])) (padd (pmul (padd (atom 4) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone pone)) (padd (pmul (padd (atom 4) (pneg (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) (pmul pone pone)) (padd (pmul (padd (atom 5) (pneg (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 6) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (pneg pone))) (padd (pmul (padd (atom 6) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))))) (pmul (pneg pone) (pneg pone))) (padd (pmul (padd (atom 7) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) (pmul pone (pneg pone))) (padd (pmul (padd (atom 7) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3))))) (pmul (pneg pone) (pneg pone))) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul pone pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul (pneg pone) pone)) pzero)))))))))) (pmul (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) (atom 1)) refl
  wmix10 : (e00 e01 e10 e11 p1 p2 p3 p4 : α) → (add (mul (add p1 (add (add e00 e01) (add e10 e11))) (mul one one)) (add (mul (add p1 (neg (add (add e00 e01) (add e10 e11)))) (mul (neg one) one)) (add (mul (add p2 (add (add e00 e01) (add (neg e10) (neg e11)))) (mul (neg one) one)) (add (mul (add p2 (neg (add (add e00 e01) (add (neg e10) (neg e11))))) (mul one one)) (add (mul (add p3 (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one one)) (add (mul (add p3 (neg (add (add e00 (neg e01)) (add e10 (neg e11))))) (mul (neg one) one)) (add (mul (add p4 (add (add e00 (neg e01)) (add (neg e10) e11))) (mul (neg one) one)) (add (mul (add p4 (neg (add (add e00 (neg e01)) (add (neg e10) e11)))) (mul one one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul one one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul (neg one) one)) zer)))))))))) ≡ (mul (add (add (add one one) (add one one)) (add (add one one) (add one one))) e10)
  wmix10 e00 e01 e10 e11 p1 p2 p3 p4 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ p1 ∷ p2 ∷ p3 ∷ p4 ∷ [])) (padd (pmul (padd (atom 4) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone pone)) (padd (pmul (padd (atom 4) (pneg (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (pneg (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (pmul pone pone)) (padd (pmul (padd (atom 6) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone pone)) (padd (pmul (padd (atom 6) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 7) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 7) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3))))) (pmul pone pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul pone pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul (pneg pone) pone)) pzero)))))))))) (pmul (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) (atom 2)) refl
  wmix11 : (e00 e01 e10 e11 p1 p2 p3 p4 : α) → (add (mul (add p1 (add (add e00 e01) (add e10 e11))) (mul one one)) (add (mul (add p1 (neg (add (add e00 e01) (add e10 e11)))) (mul (neg one) one)) (add (mul (add p2 (add (add e00 e01) (add (neg e10) (neg e11)))) (mul (neg one) one)) (add (mul (add p2 (neg (add (add e00 e01) (add (neg e10) (neg e11))))) (mul one one)) (add (mul (add p3 (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (neg one))) (add (mul (add p3 (neg (add (add e00 (neg e01)) (add e10 (neg e11))))) (mul (neg one) (neg one))) (add (mul (add p4 (add (add e00 (neg e01)) (add (neg e10) e11))) (mul (neg one) (neg one))) (add (mul (add p4 (neg (add (add e00 (neg e01)) (add (neg e10) e11)))) (mul one (neg one))) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul one one)) (add (mul (add (add (add one one) (add one one)) (neg (add (add p1 p2) (add p3 p4)))) (mul (neg one) one)) zer)))))))))) ≡ (mul (add (add (add one one) (add one one)) (add (add one one) (add one one))) e11)
  wmix11 e00 e01 e10 e11 p1 p2 p3 p4 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ p1 ∷ p2 ∷ p3 ∷ p4 ∷ [])) (padd (pmul (padd (atom 4) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone pone)) (padd (pmul (padd (atom 4) (pneg (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) (pmul (pneg pone) pone)) (padd (pmul (padd (atom 5) (pneg (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (pmul pone pone)) (padd (pmul (padd (atom 6) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (pneg pone))) (padd (pmul (padd (atom 6) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))))) (pmul (pneg pone) (pneg pone))) (padd (pmul (padd (atom 7) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) (pmul (pneg pone) (pneg pone))) (padd (pmul (padd (atom 7) (pneg (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3))))) (pmul pone (pneg pone))) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul pone pone)) (padd (pmul (padd (padd (padd pone pone) (padd pone pone)) (pneg (padd (padd (atom 4) (atom 5)) (padd (atom 6) (atom 7))))) (pmul (pneg pone) pone)) pzero)))))))))) (pmul (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) (atom 3)) refl
  s16-TTTT : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) e00)
  s16-TTTT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (atom 0)) refl
  s16-TTTF : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add e00 e01) (add e10 (neg e11))))
  s16-TTTF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (pneg (atom 3))))) refl
  s16-TTFT : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add e00 e01) (add (neg e10) e11)))
  s16-TTFT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (atom 3)))) refl
  s16-TTFF : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) e01)
  s16-TTFF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (atom 1)) refl
  s16-TFTT : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add e00 (neg e01)) (add e10 e11)))
  s16-TFTT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (atom 3)))) refl
  s16-TFTF : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) e10)
  s16-TFTF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (atom 2)) refl
  s16-TFFT : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) e11)
  s16-TFFT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (atom 3)) refl
  s16-TFFF : (e00 e01 e10 e11 : α) → (add (add (mul one (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add (neg e00) e01) (add e10 e11)))
  s16-TFFF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul pone (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (pneg (atom 0)) (atom 1)) (padd (atom 2) (atom 3)))) refl
  s16-FTTT : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add e00 (neg e01)) (add (neg e10) (neg e11))))
  s16-FTTT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (pneg (atom 3))))) refl
  s16-FTTF : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) (neg e11))
  s16-FTTF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (pneg (atom 3))) refl
  s16-FTFT : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) (neg e10))
  s16-FTFT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (pneg (atom 2))) refl
  s16-FTFF : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul one (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add (neg e00) e01) (add (neg e10) (neg e11))))
  s16-FTFF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul pone (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (pneg (atom 0)) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3))))) refl
  s16-FFTT : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) (neg e01))
  s16-FFTT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (pneg (atom 1))) refl
  s16-FFTF : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul one (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add (neg e00) (neg e01)) (add e10 (neg e11))))
  s16-FFTF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (pneg (atom 0)) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) refl
  s16-FFFT : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul one (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add one one) (add (add (neg e00) (neg e01)) (add (neg e10) e11)))
  s16-FFFT e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul pone (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd pone pone) (padd (padd (pneg (atom 0)) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))) refl
  s16-FFFF : (e00 e01 e10 e11 : α) → (add (add (mul (neg one) (add (add e00 e01) (add e10 e11))) (mul (neg one) (add (add e00 e01) (add (neg e10) (neg e11))))) (add (mul (neg one) (add (add e00 (neg e01)) (add e10 (neg e11)))) (mul (neg one) (add (add e00 (neg e01)) (add (neg e10) e11))))) ≡ (mul (add (add one one) (add one one)) (neg e00))
  s16-FFFF e00 e01 e10 e11 = eq-of-normC (E (e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))) (pmul (pneg pone) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 2)) (pneg (atom 3)))))) (padd (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3))))) (pmul (pneg pone) (padd (padd (atom 0) (pneg (atom 1))) (padd (pneg (atom 2)) (atom 3)))))) (pmul (padd (padd pone pone) (padd pone pone)) (pneg (atom 0))) refl
  dzero-1 : (add (add zer zer) (add zer zer)) ≡ zer
  dzero-1 = eq-of-normC (E []) (padd (padd pzero pzero) (padd pzero pzero)) pzero refl
  dscale-1 : (c e00 e01 e10 e11 : α) → (add (add (mul c e00) (mul c e01)) (add (mul c e10) (mul c e11))) ≡ (mul c (add (add e00 e01) (add e10 e11)))
  dscale-1 c e00 e01 e10 e11 = eq-of-normC (E (c ∷ e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (padd (pmul (atom 0) (atom 3)) (pmul (atom 0) (atom 4)))) (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) refl
  dzero-2 : (add (add zer zer) (add (neg zer) (neg zer))) ≡ zer
  dzero-2 = eq-of-normC (E []) (padd (padd pzero pzero) (padd (pneg pzero) (pneg pzero))) pzero refl
  dscale-2 : (c e00 e01 e10 e11 : α) → (add (add (mul c e00) (mul c e01)) (add (neg (mul c e10)) (neg (mul c e11)))) ≡ (mul c (add (add e00 e01) (add (neg e10) (neg e11))))
  dscale-2 c e00 e01 e10 e11 = eq-of-normC (E (c ∷ e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (padd (pneg (pmul (atom 0) (atom 3))) (pneg (pmul (atom 0) (atom 4))))) (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (pneg (atom 3)) (pneg (atom 4))))) refl
  dzero-3 : (add (add zer (neg zer)) (add zer (neg zer))) ≡ zer
  dzero-3 = eq-of-normC (E []) (padd (padd pzero (pneg pzero)) (padd pzero (pneg pzero))) pzero refl
  dscale-3 : (c e00 e01 e10 e11 : α) → (add (add (mul c e00) (neg (mul c e01))) (add (mul c e10) (neg (mul c e11)))) ≡ (mul c (add (add e00 (neg e01)) (add e10 (neg e11))))
  dscale-3 c e00 e01 e10 e11 = eq-of-normC (E (c ∷ e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) (padd (pmul (atom 0) (atom 3)) (pneg (pmul (atom 0) (atom 4))))) (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4))))) refl
  dzero-4 : (add (add zer (neg zer)) (add (neg zer) zer)) ≡ zer
  dzero-4 = eq-of-normC (E []) (padd (padd pzero (pneg pzero)) (padd (pneg pzero) pzero)) pzero refl
  dscale-4 : (c e00 e01 e10 e11 : α) → (add (add (mul c e00) (neg (mul c e01))) (add (neg (mul c e10)) (mul c e11))) ≡ (mul c (add (add e00 (neg e01)) (add (neg e10) e11)))
  dscale-4 c e00 e01 e10 e11 = eq-of-normC (E (c ∷ e00 ∷ e01 ∷ e10 ∷ e11 ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) (padd (pneg (pmul (atom 0) (atom 3))) (pmul (atom 0) (atom 4)))) (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 2))) (padd (pneg (atom 3)) (atom 4)))) refl
  sum-1 : (x : α) → (add (add x zer) (add zer zer)) ≡ x
  sum-1 x = eq-of-normC (E (x ∷ [])) (padd (padd (atom 0) pzero) (padd pzero pzero)) (atom 0) refl
  sum-2 : (x : α) → (add (add zer x) (add zer zer)) ≡ x
  sum-2 x = eq-of-normC (E (x ∷ [])) (padd (padd pzero (atom 0)) (padd pzero pzero)) (atom 0) refl
  sum-3 : (x : α) → (add (add zer zer) (add x zer)) ≡ x
  sum-3 x = eq-of-normC (E (x ∷ [])) (padd (padd pzero pzero) (padd (atom 0) pzero)) (atom 0) refl
  sum-4 : (x : α) → (add (add zer zer) (add zer x)) ≡ x
  sum-4 x = eq-of-normC (E (x ∷ [])) (padd (padd pzero pzero) (padd pzero (atom 0))) (atom 0) refl
  regroup : (w a1 a2 a3 a4 b1 b2 b3 b4 : α) → (add (add (add (mul w a1) b1) (add (mul w a2) b2)) (add (add (mul w a3) b3) (add (mul w a4) b4))) ≡ (add (mul w (add (add a1 a2) (add a3 a4))) (add (add b1 b2) (add b3 b4)))
  regroup w a1 a2 a3 a4 b1 b2 b3 b4 = eq-of-normC (E (w ∷ a1 ∷ a2 ∷ a3 ∷ a4 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ [])) (padd (padd (padd (pmul (atom 0) (atom 1)) (atom 5)) (padd (pmul (atom 0) (atom 2)) (atom 6))) (padd (padd (pmul (atom 0) (atom 3)) (atom 7)) (padd (pmul (atom 0) (atom 4)) (atom 8)))) (padd (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (padd (atom 5) (atom 6)) (padd (atom 7) (atom 8)))) refl
  fourmix : (w f t : α) → (add (mul w f) (mul f t)) ≡ (mul f (add w t))
  fourmix w f t = eq-of-normC (E (w ∷ f ∷ t ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 1) (atom 2))) (pmul (atom 1) (padd (atom 0) (atom 2))) refl
  four-x : (x : α) → (mul (add (add one one) (add one one)) x) ≡ (add (add x x) (add x x))
  four-x x = eq-of-normC (E (x ∷ [])) (pmul (padd (padd pone pone) (padd pone pone)) (atom 0)) (padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0))) refl
  two-x : (x : α) → (mul (add one one) x) ≡ (add x x)
  two-x x = eq-of-normC (E (x ∷ [])) (pmul (padd pone pone) (atom 0)) (padd (atom 0) (atom 0)) refl
  eight-x : (x : α) → (mul (add (add (add one one) (add one one)) (add (add one one) (add one one))) x) ≡ (add (add (add x x) (add x x)) (add (add x x) (add x x)))
  eight-x x = eq-of-normC (E (x ∷ [])) (pmul (padd (padd (padd pone pone) (padd pone pone)) (padd (padd pone pone) (padd pone pone))) (atom 0)) (padd (padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0))) (padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0)))) refl
  sum4c : (c a1 a2 a3 a4 : α) → (add (add (mul c a1) (mul c a2)) (add (mul c a3) (mul c a4))) ≡ (mul c (add (add a1 a2) (add a3 a4)))
  sum4c c a1 a2 a3 a4 = eq-of-normC (E (c ∷ a1 ∷ a2 ∷ a3 ∷ a4 ∷ [])) (padd (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (padd (pmul (atom 0) (atom 3)) (pmul (atom 0) (atom 4)))) (pmul (atom 0) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) refl
  one-mul' : (x : α) → (mul one x) ≡ x
  one-mul' x = eq-of-normC (E (x ∷ [])) (pmul pone (atom 0)) (atom 0) refl
  negone-mul : (x : α) → (mul (neg one) x) ≡ (neg x)
  negone-mul x = eq-of-normC (E (x ∷ [])) (pmul (pneg pone) (atom 0)) (pneg (atom 0)) refl
  zero-add' : (x : α) → (add zer x) ≡ x
  zero-add' x = eq-of-normC (E (x ∷ [])) (padd pzero (atom 0)) (atom 0) refl
  zzzz : (add (add zer zer) (add zer zer)) ≡ zer
  zzzz = eq-of-normC (E []) (padd (padd pzero pzero) (padd pzero pzero)) pzero refl
  negx-x : (x : α) → (add (neg x) x) ≡ zer
  negx-x x = eq-of-normC (E (x ∷ [])) (padd (pneg (atom 0)) (atom 0)) pzero refl

  -- ===== the definitions =====
  sg : Bool → α
  sg true = one
  sg false = neg one

  c00 c01 c10 c11 : Reading → α
  c00 r = mul (sg (a0 r)) (sg (b0 r))
  c01 r = mul (sg (a0 r)) (sg (b1 r))
  c10 r = mul (sg (a1 r)) (sg (b0 r))
  c11 r = mul (sg (a1 r)) (sg (b1 r))

  two four eight : α
  two = add one one
  four = add (add one one) (add one one)
  eight = add four four

  d1 d2 d3 d4 : α → α → α → α → α
  d1 x00 x01 x10 x11 = add (add x00 x01) (add x10 x11)
  d2 x00 x01 x10 x11 = add (add x00 x01) (add (neg x10) (neg x11))
  d3 x00 x01 x10 x11 = add (add x00 (neg x01)) (add x10 (neg x11))
  d4 x00 x01 x10 x11 = add (add x00 (neg x01)) (add (neg x10) x11)

  absSum : Box α → α
  absSum E = add (add (abs (d1 (e00 E) (e01 E) (e10 E) (e11 E))) (abs (d2 (e00 E) (e01 E) (e10 E) (e11 E)))) (add (abs (d3 (e00 E) (e01 E) (e10 E) (e11 E))) (abs (d4 (e00 E) (e01 E) (e10 E) (e11 E))))

  Local : Box α → Set
  Local E = le (absSum E) four

  mixc : (Reading → α) → List (α × Reading) → α
  mixc c [] = zer
  mixc c ((w , r) ∷ m) = add (mul w (c r)) (mixc c m)

  tot : List (α × Reading) → α
  tot [] = zer
  tot ((w , _) ∷ m) = add w (tot m)

  NonNeg : List (α × Reading) → Set
  NonNeg [] = ⊤
  NonNeg ((w , _) ∷ m) = le zer w × NonNeg m

  mix : List (α × Reading) → Box α
  mix m = box (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)

  corrBox : Reading → Box α
  corrBox r = box (c00 r) (c01 r) (c10 r) (c11 r)

  -- ===== small facts of the order =====
  zero-le-one : le zer one
  zero-le-one = subst (le zer) (mul-one one) (sq-nonneg one)

  zero-le-two : le zer two
  zero-le-two = subst (λ t → le t two) (add-zero zer) (add-le-add zero-le-one zero-le-one)

  zero-le-four : le zer four
  zero-le-four = subst (λ t → le t four) (add-zero zer) (add-le-add zero-le-two zero-le-two)

  zero-le-eight : le zer eight
  zero-le-eight = subst (λ t → le t eight) (add-zero zer) (add-le-add zero-le-four zero-le-four)

  abs-four : abs four ≡ four
  abs-four = abs-of-nonneg zero-le-four

  abs-nfour : abs (neg four) ≡ four
  abs-nfour = trans (abs-neg four) abs-four

  le-abs : (x : α) → le x (abs x)
  le-abs x with le-total zer x
  ... | inl h = subst (le x) (sym (abs-of-nonneg h)) (le-refl x)
  ... | inr h = le-trans h (abs-nonneg x)

  neg-le-abs : (x : α) → le (neg x) (abs x)
  neg-le-abs x = subst (le (neg x)) (abs-neg x) (le-abs (neg x))

  add-abs-nonneg : (x : α) → le zer (add (abs x) x)
  add-abs-nonneg x = subst (λ t → le t (add (abs x) x)) (negx-x x) (add-le-add (neg-le-abs x) (le-refl x))

  sub-abs-nonneg : (x : α) → le zer (add (abs x) (neg x))
  sub-abs-nonneg x = subst (λ t → le t (add (abs x) (neg x))) (add-neg x) (add-le-add (le-abs x) (le-refl (neg x)))

  sg-le-abs : (s : Bool) (x : α) → le (mul (sg s) x) (abs x)
  sg-le-abs true x = subst (λ t → le t (abs x)) (sym (one-mul' x)) (le-abs x)
  sg-le-abs false x = subst (λ t → le t (abs x)) (sym (negone-mul x)) (neg-le-abs x)

  neg-nonneg-of-nonpos : {x : α} → le x zer → le zer (neg x)
  neg-nonneg-of-nonpos {x} h = subst (λ t → le t (neg x)) (add-neg x) (subst (le (add x (neg x))) (zero-add' (neg x)) (add-le-add h (le-refl (neg x))))

  abs-eq-sg : (x : α) → Σ Bool (λ s → abs x ≡ mul (sg s) x)
  abs-eq-sg x with le-total zer x
  ... | inl h = true , trans (abs-of-nonneg h) (sym (one-mul' x))
  ... | inr h = false , trans (sym (abs-neg x)) (trans (abs-of-nonneg (neg-nonneg-of-nonpos h)) (sym (negone-mul x)))

  -- ===== every stable reading lies on one axis: Σ|d_k| = 4 =====
  absc : (r : Reading) → absSum (corrBox r) ≡ four
  absc (rd true true true true) = trans (cong₂ add (cong₂ add (cong abs dv-TTTT-1) (cong abs dv-TTTT-2)) (cong₂ add (cong abs dv-TTTT-3) (cong abs dv-TTTT-4)))
    (trans (cong₂ add (cong₂ add abs-four abs-zero) (cong₂ add abs-zero abs-zero)) (sum-1 four))
  absc (rd true true true false) = trans (cong₂ add (cong₂ add (cong abs dv-TTTF-1) (cong abs dv-TTTF-2)) (cong₂ add (cong abs dv-TTTF-3) (cong abs dv-TTTF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-four abs-zero)) (sum-3 four))
  absc (rd true true false true) = trans (cong₂ add (cong₂ add (cong abs dv-TTFT-1) (cong abs dv-TTFT-2)) (cong₂ add (cong abs dv-TTFT-3) (cong abs dv-TTFT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-nfour abs-zero)) (sum-3 four))
  absc (rd true true false false) = trans (cong₂ add (cong₂ add (cong abs dv-TTFF-1) (cong abs dv-TTFF-2)) (cong₂ add (cong abs dv-TTFF-3) (cong abs dv-TTFF-4)))
    (trans (cong₂ add (cong₂ add abs-nfour abs-zero) (cong₂ add abs-zero abs-zero)) (sum-1 four))
  absc (rd true false true true) = trans (cong₂ add (cong₂ add (cong abs dv-TFTT-1) (cong abs dv-TFTT-2)) (cong₂ add (cong abs dv-TFTT-3) (cong abs dv-TFTT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-four) (cong₂ add abs-zero abs-zero)) (sum-2 four))
  absc (rd true false true false) = trans (cong₂ add (cong₂ add (cong abs dv-TFTF-1) (cong abs dv-TFTF-2)) (cong₂ add (cong abs dv-TFTF-3) (cong abs dv-TFTF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-zero abs-four)) (sum-4 four))
  absc (rd true false false true) = trans (cong₂ add (cong₂ add (cong abs dv-TFFT-1) (cong abs dv-TFFT-2)) (cong₂ add (cong abs dv-TFFT-3) (cong abs dv-TFFT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-zero abs-nfour)) (sum-4 four))
  absc (rd true false false false) = trans (cong₂ add (cong₂ add (cong abs dv-TFFF-1) (cong abs dv-TFFF-2)) (cong₂ add (cong abs dv-TFFF-3) (cong abs dv-TFFF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-nfour) (cong₂ add abs-zero abs-zero)) (sum-2 four))
  absc (rd false true true true) = trans (cong₂ add (cong₂ add (cong abs dv-FTTT-1) (cong abs dv-FTTT-2)) (cong₂ add (cong abs dv-FTTT-3) (cong abs dv-FTTT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-nfour) (cong₂ add abs-zero abs-zero)) (sum-2 four))
  absc (rd false true true false) = trans (cong₂ add (cong₂ add (cong abs dv-FTTF-1) (cong abs dv-FTTF-2)) (cong₂ add (cong abs dv-FTTF-3) (cong abs dv-FTTF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-zero abs-nfour)) (sum-4 four))
  absc (rd false true false true) = trans (cong₂ add (cong₂ add (cong abs dv-FTFT-1) (cong abs dv-FTFT-2)) (cong₂ add (cong abs dv-FTFT-3) (cong abs dv-FTFT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-zero abs-four)) (sum-4 four))
  absc (rd false true false false) = trans (cong₂ add (cong₂ add (cong abs dv-FTFF-1) (cong abs dv-FTFF-2)) (cong₂ add (cong abs dv-FTFF-3) (cong abs dv-FTFF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-four) (cong₂ add abs-zero abs-zero)) (sum-2 four))
  absc (rd false false true true) = trans (cong₂ add (cong₂ add (cong abs dv-FFTT-1) (cong abs dv-FFTT-2)) (cong₂ add (cong abs dv-FFTT-3) (cong abs dv-FFTT-4)))
    (trans (cong₂ add (cong₂ add abs-nfour abs-zero) (cong₂ add abs-zero abs-zero)) (sum-1 four))
  absc (rd false false true false) = trans (cong₂ add (cong₂ add (cong abs dv-FFTF-1) (cong abs dv-FFTF-2)) (cong₂ add (cong abs dv-FFTF-3) (cong abs dv-FFTF-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-nfour abs-zero)) (sum-3 four))
  absc (rd false false false true) = trans (cong₂ add (cong₂ add (cong abs dv-FFFT-1) (cong abs dv-FFFT-2)) (cong₂ add (cong abs dv-FFFT-3) (cong abs dv-FFFT-4)))
    (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-four abs-zero)) (sum-3 four))
  absc (rd false false false false) = trans (cong₂ add (cong₂ add (cong abs dv-FFFF-1) (cong abs dv-FFFF-2)) (cong₂ add (cong abs dv-FFFF-3) (cong abs dv-FFFF-4)))
    (trans (cong₂ add (cong₂ add abs-four abs-zero) (cong₂ add abs-zero abs-zero)) (sum-1 four))

  -- ===== (⇐) the mixture, by a formula =====
  p1 p2 p3 p4 rest : Box α → α
  p1 E = abs (d1 (e00 E) (e01 E) (e10 E) (e11 E))
  p2 E = abs (d2 (e00 E) (e01 E) (e10 E) (e11 E))
  p3 E = abs (d3 (e00 E) (e01 E) (e10 E) (e11 E))
  p4 E = abs (d4 (e00 E) (e01 E) (e10 E) (e11 E))
  rest E = add four (neg (absSum E))

  wts : Box α → List (α × Reading)
  wts E = (add (p1 E) (d1 (e00 E) (e01 E) (e10 E) (e11 E)) , rd true true true true) ∷ (add (p1 E) (neg (d1 (e00 E) (e01 E) (e10 E) (e11 E))) , rd false false true true) ∷
          (add (p2 E) (d2 (e00 E) (e01 E) (e10 E) (e11 E)) , rd true false true true) ∷ (add (p2 E) (neg (d2 (e00 E) (e01 E) (e10 E) (e11 E))) , rd false true true true) ∷
          (add (p3 E) (d3 (e00 E) (e01 E) (e10 E) (e11 E)) , rd true true true false) ∷ (add (p3 E) (neg (d3 (e00 E) (e01 E) (e10 E) (e11 E))) , rd false false true false) ∷
          (add (p4 E) (d4 (e00 E) (e01 E) (e10 E) (e11 E)) , rd true false true false) ∷ (add (p4 E) (neg (d4 (e00 E) (e01 E) (e10 E) (e11 E))) , rd false true true false) ∷
          (rest E , rd true true true true) ∷ (rest E , rd false false true true) ∷ []

  rest-nonneg : (E : Box α) → Local E → le zer (rest E)
  rest-nonneg E h = subst (λ t → le t (rest E)) (add-neg (absSum E)) (add-le-add h (le-refl (neg (absSum E))))

  wts-nonneg : (E : Box α) → Local E → NonNeg (wts E)
  wts-nonneg E h = add-abs-nonneg _ , sub-abs-nonneg _ , add-abs-nonneg _ , sub-abs-nonneg _ ,
    add-abs-nonneg _ , sub-abs-nonneg _ , add-abs-nonneg _ , sub-abs-nonneg _ , rest-nonneg E h , rest-nonneg E h , tt

  Mixture : Box α → Set
  Mixture E = Σ (List (α × Reading)) (λ m → NonNeg m × (tot m ≡ eight) × (mixc c00 m ≡ mul eight (e00 E)) ×
    (mixc c01 m ≡ mul eight (e01 E)) × (mixc c10 m ≡ mul eight (e10 E)) × (mixc c11 m ≡ mul eight (e11 E)))

  mixture-of-local : (E : Box α) → Local E → Mixture E
  mixture-of-local E h = wts E , wts-nonneg E h ,
    wtot (e00 E) (e01 E) (e10 E) (e11 E) (p1 E) (p2 E) (p3 E) (p4 E) ,
    wmix00 (e00 E) (e01 E) (e10 E) (e11 E) (p1 E) (p2 E) (p3 E) (p4 E) ,
    wmix01 (e00 E) (e01 E) (e10 E) (e11 E) (p1 E) (p2 E) (p3 E) (p4 E) ,
    wmix10 (e00 E) (e01 E) (e10 E) (e11 E) (p1 E) (p2 E) (p3 E) (p4 E) ,
    wmix11 (e00 E) (e01 E) (e10 E) (e11 E) (p1 E) (p2 E) (p3 E) (p4 E)

  -- ===== (⇒) every mixture of stable readings is local =====
  abs-step : {w x y : α} → le zer w → le (abs (add (mul w x) y)) (add (mul w (abs x)) (abs y))
  abs-step {w} {x} {y} hw = subst (λ t → le (abs (add (mul w x) y)) (add t (abs y)))
    (trans (abs-mul w x) (cong (λ t → mul t (abs x)) (abs-of-nonneg hw))) (abs-add (mul w x) y)

  stepk : (w x y z : α) → z ≡ add (mul w x) y → le zer w → le (abs z) (add (mul w (abs x)) (abs y))
  stepk w x y z e hw = subst (λ t → le (abs t) (add (mul w (abs x)) (abs y))) (sym e) (abs-step hw)

  local-of-mixture : (m : List (α × Reading)) → NonNeg m → le (absSum (mix m)) (mul four (tot m))
  local-of-mixture [] _ = subst (λ t → le t (mul four zer)) base (subst (le zer) (sym (mul-zero four)) (le-refl zer))
    where
    base : zer ≡ absSum (mix [])
    base = sym (trans (cong₂ add (cong₂ add (cong abs dzero-1) (cong abs dzero-2)) (cong₂ add (cong abs dzero-3) (cong abs dzero-4)))
      (trans (cong₂ add (cong₂ add abs-zero abs-zero) (cong₂ add abs-zero abs-zero)) zzzz))
  local-of-mixture ((w , r) ∷ m) (hw , hm) = le-trans hsum' hstep
    where
    s1 = stepk w (d1 (c00 r) (c01 r) (c10 r) (c11 r)) (d1 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) (d1 (mixc c00 ((w , r) ∷ m)) (mixc c01 ((w , r) ∷ m)) (mixc c10 ((w , r) ∷ m)) (mixc c11 ((w , r) ∷ m))) (dlin-1 w (c00 r) (c01 r) (c10 r) (c11 r) (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) hw
    s2 = stepk w (d2 (c00 r) (c01 r) (c10 r) (c11 r)) (d2 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) (d2 (mixc c00 ((w , r) ∷ m)) (mixc c01 ((w , r) ∷ m)) (mixc c10 ((w , r) ∷ m)) (mixc c11 ((w , r) ∷ m))) (dlin-2 w (c00 r) (c01 r) (c10 r) (c11 r) (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) hw
    s3 = stepk w (d3 (c00 r) (c01 r) (c10 r) (c11 r)) (d3 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) (d3 (mixc c00 ((w , r) ∷ m)) (mixc c01 ((w , r) ∷ m)) (mixc c10 ((w , r) ∷ m)) (mixc c11 ((w , r) ∷ m))) (dlin-3 w (c00 r) (c01 r) (c10 r) (c11 r) (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) hw
    s4 = stepk w (d4 (c00 r) (c01 r) (c10 r) (c11 r)) (d4 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) (d4 (mixc c00 ((w , r) ∷ m)) (mixc c01 ((w , r) ∷ m)) (mixc c10 ((w , r) ∷ m)) (mixc c11 ((w , r) ∷ m))) (dlin-4 w (c00 r) (c01 r) (c10 r) (c11 r) (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)) hw
    hsum = add-le-add (add-le-add s1 s2) (add-le-add s3 s4)
    hreg : add (add (add (mul w (abs (d1 (c00 r) (c01 r) (c10 r) (c11 r)))) (abs (d1 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)))) (add (mul w (abs (d2 (c00 r) (c01 r) (c10 r) (c11 r)))) (abs (d2 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)))))
               (add (add (mul w (abs (d3 (c00 r) (c01 r) (c10 r) (c11 r)))) (abs (d3 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)))) (add (mul w (abs (d4 (c00 r) (c01 r) (c10 r) (c11 r)))) (abs (d4 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m)))))
           ≡ add (mul w four) (absSum (mix m))
    hreg = trans (regroup w (abs (d1 (c00 r) (c01 r) (c10 r) (c11 r))) (abs (d2 (c00 r) (c01 r) (c10 r) (c11 r))) (abs (d3 (c00 r) (c01 r) (c10 r) (c11 r))) (abs (d4 (c00 r) (c01 r) (c10 r) (c11 r))) (abs (d1 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m))) (abs (d2 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m))) (abs (d3 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m))) (abs (d4 (mixc c00 m) (mixc c01 m) (mixc c10 m) (mixc c11 m))))
      (cong (λ t → add (mul w t) (absSum (mix m))) (absc r))
    hsum' = subst (le (absSum (mix ((w , r) ∷ m)))) hreg hsum
    hstep = subst (le (add (mul w four) (absSum (mix m)))) (fourmix w four (tot m)) (add-le-add (le-refl (mul w four)) (local-of-mixture m hm))

  box-cong : {a a' b b' c c' d d' : α} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → box a b c d ≡ box a' b' c' d'
  box-cong refl refl refl refl = refl

  le-of-eight : {x y : α} → le (mul eight x) (mul eight y) → le x y
  le-of-eight {x} {y} h = le-of-double (le-of-double (le-of-double (subst (λ t → le t _) (eight-x x) (subst (le (mul eight x)) (eight-x y) h))))

  absm8 : (x : α) → abs (mul eight x) ≡ mul eight (abs x)
  absm8 x = trans (abs-mul eight x) (cong (λ t → mul t (abs x)) (abs-of-nonneg zero-le-eight))

  scale8 : (E : Box α) → absSum (box (mul eight (e00 E)) (mul eight (e01 E)) (mul eight (e10 E)) (mul eight (e11 E))) ≡ mul eight (absSum E)
  scale8 E = trans (cong₂ add (cong₂ add (cong abs (dscale-1 eight (e00 E) (e01 E) (e10 E) (e11 E))) (cong abs (dscale-2 eight (e00 E) (e01 E) (e10 E) (e11 E))))
                              (cong₂ add (cong abs (dscale-3 eight (e00 E) (e01 E) (e10 E) (e11 E))) (cong abs (dscale-4 eight (e00 E) (e01 E) (e10 E) (e11 E)))))
    (trans (cong₂ add (cong₂ add (absm8 (d1 (e00 E) (e01 E) (e10 E) (e11 E))) (absm8 (d2 (e00 E) (e01 E) (e10 E) (e11 E)))) (cong₂ add (absm8 (d3 (e00 E) (e01 E) (e10 E) (e11 E))) (absm8 (d4 (e00 E) (e01 E) (e10 E) (e11 E)))))
      (sum4c eight (abs (d1 (e00 E) (e01 E) (e10 E) (e11 E))) (abs (d2 (e00 E) (e01 E) (e10 E) (e11 E))) (abs (d3 (e00 E) (e01 E) (e10 E) (e11 E))) (abs (d4 (e00 E) (e01 E) (e10 E) (e11 E)))))

  local-of-mixture' : (E : Box α) → Mixture E → Local E
  local-of-mixture' E (m , hm , ht , h00 , h01 , h10 , h11) = le-of-eight h3
    where
    h1 = subst (λ t → le (absSum (mix m)) (mul four t)) ht (local-of-mixture m hm)
    hs : absSum (mix m) ≡ mul eight (absSum E)
    hs = trans (cong absSum (box-cong h00 h01 h10 h11)) (scale8 E)
    h3 = subst (λ t → le t (mul eight four)) hs (subst (le (absSum (mix m))) (mul-comm four eight) h1)

  local-iff-mixture : (E : Box α) → Local E ↔ Mixture E
  local-iff-mixture E = mk↔ (mixture-of-local E) (local-of-mixture' E)

  -- ===== Local ⟺ |E(x,y)| ≤ 1 and the eight CHSH inequalities =====
  Ineq16 : Box α → Set
  Ineq16 E = (s1 s2 s3 s4 : Bool) → le (add (add (mul (sg s1) (d1 (e00 E) (e01 E) (e10 E) (e11 E))) (mul (sg s2) (d2 (e00 E) (e01 E) (e10 E) (e11 E)))) (add (mul (sg s3) (d3 (e00 E) (e01 E) (e10 E) (e11 E))) (mul (sg s4) (d4 (e00 E) (e01 E) (e10 E) (e11 E))))) four

  ineq16-of-local : (E : Box α) → Local E → Ineq16 E
  ineq16-of-local E h s1 s2 s3 s4 = le-trans (add-le-add (add-le-add (sg-le-abs s1 _) (sg-le-abs s2 _)) (add-le-add (sg-le-abs s3 _) (sg-le-abs s4 _))) h

  local-of-ineq16 : (E : Box α) → Ineq16 E → Local E
  local-of-ineq16 E h with abs-eq-sg (d1 (e00 E) (e01 E) (e10 E) (e11 E)) | abs-eq-sg (d2 (e00 E) (e01 E) (e10 E) (e11 E)) | abs-eq-sg (d3 (e00 E) (e01 E) (e10 E) (e11 E)) | abs-eq-sg (d4 (e00 E) (e01 E) (e10 E) (e11 E))
  ... | s1 , q1 | s2 , q2 | s3 , q3 | s4 , q4 = subst (λ t → le t four) (sym (cong₂ add (cong₂ add q1 q2) (cong₂ add q3 q4))) (h s1 s2 s3 s4)

  Cube : Box α → Set
  Cube E = le (e00 E) one ×
    le (neg (e00 E)) one ×
    le (e01 E) one ×
    le (neg (e01 E)) one ×
    le (e10 E) one ×
    le (neg (e10 E)) one ×
    le (e11 E) one ×
    le (neg (e11 E)) one

  CHSH : Box α → Set
  CHSH E = le (add (add (e00 E) (e01 E)) (add (e10 E) (neg (e11 E)))) two ×
    le (add (add (e00 E) (e01 E)) (add (neg (e10 E)) (e11 E))) two ×
    le (add (add (e00 E) (neg (e01 E))) (add (e10 E) (e11 E))) two ×
    le (add (add (neg (e00 E)) (e01 E)) (add (e10 E) (e11 E))) two ×
    le (add (add (neg (e00 E)) (neg (e01 E))) (add (neg (e10 E)) (e11 E))) two ×
    le (add (add (neg (e00 E)) (neg (e01 E))) (add (e10 E) (neg (e11 E)))) two ×
    le (add (add (neg (e00 E)) (e01 E)) (add (neg (e10 E)) (neg (e11 E)))) two ×
    le (add (add (e00 E) (neg (e01 E))) (add (neg (e10 E)) (neg (e11 E)))) two

  cube-chsh-of-ineq16 : (E : Box α) → Ineq16 E → Cube E × CHSH E
  cube-chsh-of-ineq16 E h = (le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-TTTT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e00 E))) (h true true true true))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-FFFF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e00 E)))) (h false false false false))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-TTFF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e01 E))) (h true true false false))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-FFTT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e01 E)))) (h false false true true))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-TFTF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e10 E))) (h true false true false))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-FTFT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e10 E)))) (h false true false true))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-TFFT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e11 E))) (h true false false true))) , le-of-double (le-of-double (subst (λ t → le t four) (trans (s16-FTTF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e11 E)))) (h false true true false)))) , (le-of-double (subst (λ t → le t four) (trans (s16-TTTF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (e01 E)) (add (e10 E) (neg (e11 E)))))) (h true true true false)) , le-of-double (subst (λ t → le t four) (trans (s16-TTFT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (e01 E)) (add (neg (e10 E)) (e11 E))))) (h true true false true)) , le-of-double (subst (λ t → le t four) (trans (s16-TFTT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (neg (e01 E))) (add (e10 E) (e11 E))))) (h true false true true)) , le-of-double (subst (λ t → le t four) (trans (s16-TFFF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (e01 E)) (add (e10 E) (e11 E))))) (h true false false false)) , le-of-double (subst (λ t → le t four) (trans (s16-FFFT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (neg (e01 E))) (add (neg (e10 E)) (e11 E))))) (h false false false true)) , le-of-double (subst (λ t → le t four) (trans (s16-FFTF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (neg (e01 E))) (add (e10 E) (neg (e11 E)))))) (h false false true false)) , le-of-double (subst (λ t → le t four) (trans (s16-FTFF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (e01 E)) (add (neg (e10 E)) (neg (e11 E)))))) (h false true false false)) , le-of-double (subst (λ t → le t four) (trans (s16-FTTT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (neg (e01 E))) (add (neg (e10 E)) (neg (e11 E)))))) (h false true true true)))

  ineq16-of-cube-chsh : (E : Box α) → Cube E × CHSH E → Ineq16 E
  ineq16-of-cube-chsh E (hc , hh) true true true true = subst (λ t → le t four) (sym (trans (s16-TTTT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e00 E)))) (add-le-add (add-le-add (fst hc) (fst hc)) (add-le-add (fst hc) (fst hc)))
  ineq16-of-cube-chsh E (hc , hh) true true true false = subst (λ t → le t four) (sym (trans (s16-TTTF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (e01 E)) (add (e10 E) (neg (e11 E))))))) (add-le-add (fst hh) (fst hh))
  ineq16-of-cube-chsh E (hc , hh) true true false true = subst (λ t → le t four) (sym (trans (s16-TTFT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (e01 E)) (add (neg (e10 E)) (e11 E)))))) (add-le-add (fst (snd hh)) (fst (snd hh)))
  ineq16-of-cube-chsh E (hc , hh) true true false false = subst (λ t → le t four) (sym (trans (s16-TTFF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e01 E)))) (add-le-add (add-le-add (fst (snd (snd hc))) (fst (snd (snd hc)))) (add-le-add (fst (snd (snd hc))) (fst (snd (snd hc)))))
  ineq16-of-cube-chsh E (hc , hh) true false true true = subst (λ t → le t four) (sym (trans (s16-TFTT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (neg (e01 E))) (add (e10 E) (e11 E)))))) (add-le-add (fst (snd (snd hh))) (fst (snd (snd hh))))
  ineq16-of-cube-chsh E (hc , hh) true false true false = subst (λ t → le t four) (sym (trans (s16-TFTF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e10 E)))) (add-le-add (add-le-add (fst (snd (snd (snd (snd hc))))) (fst (snd (snd (snd (snd hc)))))) (add-le-add (fst (snd (snd (snd (snd hc))))) (fst (snd (snd (snd (snd hc)))))))
  ineq16-of-cube-chsh E (hc , hh) true false false true = subst (λ t → le t four) (sym (trans (s16-TFFT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (e11 E)))) (add-le-add (add-le-add (fst (snd (snd (snd (snd (snd (snd hc))))))) (fst (snd (snd (snd (snd (snd (snd hc)))))))) (add-le-add (fst (snd (snd (snd (snd (snd (snd hc))))))) (fst (snd (snd (snd (snd (snd (snd hc)))))))))
  ineq16-of-cube-chsh E (hc , hh) true false false false = subst (λ t → le t four) (sym (trans (s16-TFFF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (e01 E)) (add (e10 E) (e11 E)))))) (add-le-add (fst (snd (snd (snd hh)))) (fst (snd (snd (snd hh)))))
  ineq16-of-cube-chsh E (hc , hh) false true true true = subst (λ t → le t four) (sym (trans (s16-FTTT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (e00 E) (neg (e01 E))) (add (neg (e10 E)) (neg (e11 E))))))) (add-le-add (snd (snd (snd (snd (snd (snd (snd hh))))))) (snd (snd (snd (snd (snd (snd (snd hh))))))))
  ineq16-of-cube-chsh E (hc , hh) false true true false = subst (λ t → le t four) (sym (trans (s16-FTTF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e11 E))))) (add-le-add (add-le-add (snd (snd (snd (snd (snd (snd (snd hc))))))) (snd (snd (snd (snd (snd (snd (snd hc)))))))) (add-le-add (snd (snd (snd (snd (snd (snd (snd hc))))))) (snd (snd (snd (snd (snd (snd (snd hc)))))))))
  ineq16-of-cube-chsh E (hc , hh) false true false true = subst (λ t → le t four) (sym (trans (s16-FTFT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e10 E))))) (add-le-add (add-le-add (fst (snd (snd (snd (snd (snd hc)))))) (fst (snd (snd (snd (snd (snd hc))))))) (add-le-add (fst (snd (snd (snd (snd (snd hc)))))) (fst (snd (snd (snd (snd (snd hc))))))))
  ineq16-of-cube-chsh E (hc , hh) false true false false = subst (λ t → le t four) (sym (trans (s16-FTFF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (e01 E)) (add (neg (e10 E)) (neg (e11 E))))))) (add-le-add (fst (snd (snd (snd (snd (snd (snd hh))))))) (fst (snd (snd (snd (snd (snd (snd hh))))))))
  ineq16-of-cube-chsh E (hc , hh) false false true true = subst (λ t → le t four) (sym (trans (s16-FFTT (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e01 E))))) (add-le-add (add-le-add (fst (snd (snd (snd hc)))) (fst (snd (snd (snd hc))))) (add-le-add (fst (snd (snd (snd hc)))) (fst (snd (snd (snd hc))))))
  ineq16-of-cube-chsh E (hc , hh) false false true false = subst (λ t → le t four) (sym (trans (s16-FFTF (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (neg (e01 E))) (add (e10 E) (neg (e11 E))))))) (add-le-add (fst (snd (snd (snd (snd (snd hh)))))) (fst (snd (snd (snd (snd (snd hh)))))))
  ineq16-of-cube-chsh E (hc , hh) false false false true = subst (λ t → le t four) (sym (trans (s16-FFFT (e00 E) (e01 E) (e10 E) (e11 E)) (two-x (add (add (neg (e00 E)) (neg (e01 E))) (add (neg (e10 E)) (e11 E)))))) (add-le-add (fst (snd (snd (snd (snd hh))))) (fst (snd (snd (snd (snd hh))))))
  ineq16-of-cube-chsh E (hc , hh) false false false false = subst (λ t → le t four) (sym (trans (s16-FFFF (e00 E) (e01 E) (e10 E) (e11 E)) (four-x (neg (e00 E))))) (add-le-add (add-le-add (fst (snd hc)) (fst (snd hc))) (add-le-add (fst (snd hc)) (fst (snd hc))))

  local-iff-chsh : (E : Box α) → Local E ↔ (Cube E × CHSH E)
  local-iff-chsh E = mk↔ (λ h → cube-chsh-of-ineq16 E (ineq16-of-local E h)) (λ h → local-of-ineq16 E (ineq16-of-cube-chsh E h))

  -- FINE'S THEOREM (correlator form) in ZTL's words: a mixture of stable readings ⟺ Cube ∧ CHSH
  fine : (E : Box α) → Mixture E ↔ (Cube E × CHSH E)
  fine E = mk↔ (λ m → to (local-iff-chsh E) (local-of-mixture' E m)) (λ c → mixture-of-local E (from (local-iff-chsh E) c))
