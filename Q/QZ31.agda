-- Q.QZ31 — Peres' criterion for two qubits: a separable state has a positive partial transpose. Twin of
-- ../ZTL/lean/QZ31.lean (Logik2, 2026-12-17). Over any OF; a complex number is a pair (re , im); a two-qubit operator
-- by its entries ⟨ik|ρ|jl⟩. form-pt-prod (P1): for (a a†) ⊗ (b b†), F(v, pt ρ) = conj(W)·W, W = Σ conj(a_j)·b_l·v_jl;
-- form-add, form-smul, form-zero (P2): the witness is linear in the operator; peres (P3): Σ p_m (a_m a_m†) ⊗ (b_m b_m†)
-- with every p_m ≥ 0 gives 0 ≤ Re F(v, pt ρ) for EVERY v; bell-value (P4): F(|01⟩ − |10⟩, pt(2|Φ+⟩⟨Φ+|)) = −2;
-- bell-entangled: with one ≠ zero, no separable mixture agrees with 2|Φ+⟩⟨Φ+| on its sixteen entries.
-- CHANGED from Lean: equality is ≡ on pairs (no CEq; there is no ring of the normaliser between); a qubit value is
-- witnessed by B2 i (b0 : B2 0, b1 : B2 1) instead of i < 2; a term of a mixture is a record (p , a , b), not a tuple.
-- Ring holes filled by tools/gen/agdagen.py from tools/gen/QZ31.agda.in, written by tools/gen/qz31_gen.py from this
-- skeleton. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ31 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF

Cx : Set → Set
Cx α = α × α

-- the two qubit values
data B2 : ℕ → Set where
  b0 : B2 0
  b1 : B2 1

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  cadd : Cx α → Cx α → Cx α
  cadd z w = add (fst z) (fst w) , add (snd z) (snd w)

  cmul : Cx α → Cx α → Cx α
  cmul z w = add (mul (fst z) (fst w)) (neg (mul (snd z) (snd w))) , add (mul (fst z) (snd w)) (mul (snd z) (fst w))

  cj : Cx α → Cx α
  cj z = fst z , neg (snd z)

  csc : α → Cx α → Cx α
  csc c z = mul c (fst z) , mul c (snd z)

  czero : Cx α
  czero = zer , zer

  s2 : (ℕ → ℕ → Cx α) → Cx α
  s2 f = cadd (cadd (f 0 0) (f 0 1)) (cadd (f 1 0) (f 1 1))

  Op : Set
  Op = ℕ → ℕ → ℕ → ℕ → Cx α

  pt : Op → Op
  pt r i k j l = r i l j k

  form : (ℕ → ℕ → Cx α) → Op → Cx α
  form v r = s2 (λ i k → s2 (λ j l → cmul (cmul (cj (v i k)) (r i k j l)) (v j l)))

  prod : (ℕ → Cx α) → (ℕ → Cx α) → Op
  prod a b i k j l = cmul (cmul (a i) (cj (a j))) (cmul (b k) (cj (b l)))

  radd : Op → Op → Op
  radd r s i k j l = cadd (r i k j l) (s i k j l)

  rsc : α → Op → Op
  rsc c r i k j l = csc c (r i k j l)

  rzero : Op
  rzero _ _ _ _ = czero

  record Term : Set where
    constructor term
    field
      wt : α
      va : ℕ → Cx α
      vb' : ℕ → Cx α

  mix : List Term → Op
  mix [] = rzero
  mix (x ∷ L) = radd (rsc (Term.wt x) (prod (Term.va x) (Term.vb' x))) (mix L)

  yv : (ℕ → ℕ → Cx α) → (ℕ → Cx α) → (ℕ → Cx α) → ℕ → ℕ → Cx α
  yv v a b j l = cmul (cmul (cj (a j)) (b l)) (v j l)

  s2-congr : (f g : ℕ → ℕ → Cx α) → ((i k : ℕ) → B2 i → B2 k → f i k ≡ g i k) → s2 f ≡ s2 g
  s2-congr f g h = cong₂ cadd (cong₂ cadd (h 0 0 b0 b0) (h 0 1 b0 b1)) (cong₂ cadd (h 1 0 b1 b0) (h 1 1 b1 b1))

  s22-congr : (f g : ℕ → ℕ → ℕ → ℕ → Cx α) → ((i k j l : ℕ) → B2 i → B2 k → B2 j → B2 l → f i k j l ≡ g i k j l)
    → s2 (λ i k → s2 (λ j l → f i k j l)) ≡ s2 (λ i k → s2 (λ j l → g i k j l))
  s22-congr f g h = s2-congr (λ i k → s2 (λ j l → f i k j l)) (λ i k → s2 (λ j l → g i k j l))
    (λ i k hi hk → s2-congr (λ j l → f i k j l) (λ j l → g i k j l) (λ j l hj hl → h i k j l hi hk hj hl))

  -- P1: one term, then the double sum
  term-fact : (vik vjl ai aj bk bl : Cx α) →
    cmul (cmul (cj vik) (cmul (cmul ai (cj aj)) (cmul bl (cj bk)))) vjl ≡ cmul (cj (cmul (cmul (cj ai) bk) vik)) (cmul (cmul (cj aj) bl) vjl)
  term-fact vik vjl ai aj bk bl = (cong₂ _,_ (eq-of-normC (E ((fst vik) ∷ (snd vik) ∷ (fst vjl) ∷ (snd vjl) ∷ (fst ai) ∷ (snd ai) ∷ (fst aj) ∷ (snd aj) ∷ (fst bk) ∷ (snd bk) ∷ (fst bl) ∷ (snd bl) ∷ [])) (padd (pmul (padd (pmul (atom 0) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))) (pneg (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8))))))) (pneg (pmul (pneg (atom 1)) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))) (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))))))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))) (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))))) (pmul (pneg (atom 1)) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))) (pneg (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))))))) (atom 3)))) (padd (pmul (padd (pmul (padd (pmul (atom 4) (atom 8)) (pneg (pmul (pneg (atom 5)) (atom 9)))) (atom 0)) (pneg (pmul (padd (pmul (atom 4) (atom 9)) (pmul (pneg (atom 5)) (atom 8))) (atom 1)))) (padd (pmul (padd (pmul (atom 6) (atom 10)) (pneg (pmul (pneg (atom 7)) (atom 11)))) (atom 2)) (pneg (pmul (padd (pmul (atom 6) (atom 11)) (pmul (pneg (atom 7)) (atom 10))) (atom 3))))) (pneg (pmul (pneg (padd (pmul (padd (pmul (atom 4) (atom 8)) (pneg (pmul (pneg (atom 5)) (atom 9)))) (atom 1)) (pmul (padd (pmul (atom 4) (atom 9)) (pmul (pneg (atom 5)) (atom 8))) (atom 0)))) (padd (pmul (padd (pmul (atom 6) (atom 10)) (pneg (pmul (pneg (atom 7)) (atom 11)))) (atom 3)) (pmul (padd (pmul (atom 6) (atom 11)) (pmul (pneg (atom 7)) (atom 10))) (atom 2)))))) refl) (eq-of-normC (E ((fst vik) ∷ (snd vik) ∷ (fst vjl) ∷ (snd vjl) ∷ (fst ai) ∷ (snd ai) ∷ (fst aj) ∷ (snd aj) ∷ (fst bk) ∷ (snd bk) ∷ (fst bl) ∷ (snd bl) ∷ [])) (padd (pmul (padd (pmul (atom 0) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))) (pneg (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8))))))) (pneg (pmul (pneg (atom 1)) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))) (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))))))) (atom 3)) (pmul (padd (pmul (atom 0) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))) (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))))) (pmul (pneg (atom 1)) (padd (pmul (padd (pmul (atom 4) (atom 6)) (pneg (pmul (atom 5) (pneg (atom 7))))) (padd (pmul (atom 10) (atom 8)) (pneg (pmul (atom 11) (pneg (atom 9)))))) (pneg (pmul (padd (pmul (atom 4) (pneg (atom 7))) (pmul (atom 5) (atom 6))) (padd (pmul (atom 10) (pneg (atom 9))) (pmul (atom 11) (atom 8)))))))) (atom 2))) (padd (pmul (padd (pmul (padd (pmul (atom 4) (atom 8)) (pneg (pmul (pneg (atom 5)) (atom 9)))) (atom 0)) (pneg (pmul (padd (pmul (atom 4) (atom 9)) (pmul (pneg (atom 5)) (atom 8))) (atom 1)))) (padd (pmul (padd (pmul (atom 6) (atom 10)) (pneg (pmul (pneg (atom 7)) (atom 11)))) (atom 3)) (pmul (padd (pmul (atom 6) (atom 11)) (pmul (pneg (atom 7)) (atom 10))) (atom 2)))) (pmul (pneg (padd (pmul (padd (pmul (atom 4) (atom 8)) (pneg (pmul (pneg (atom 5)) (atom 9)))) (atom 1)) (pmul (padd (pmul (atom 4) (atom 9)) (pmul (pneg (atom 5)) (atom 8))) (atom 0)))) (padd (pmul (padd (pmul (atom 6) (atom 10)) (pneg (pmul (pneg (atom 7)) (atom 11)))) (atom 2)) (pneg (pmul (padd (pmul (atom 6) (atom 11)) (pmul (pneg (atom 7)) (atom 10))) (atom 3)))))) refl))

  sum-fact : (y : ℕ → ℕ → Cx α) → s2 (λ i k → s2 (λ j l → cmul (cj (y i k)) (y j l))) ≡ cmul (cj (s2 y)) (s2 y)
  sum-fact y = (cong₂ _,_ (eq-of-normC (E ((fst (y 0 0)) ∷ (snd (y 0 0)) ∷ (fst (y 0 1)) ∷ (snd (y 0 1)) ∷ (fst (y 1 0)) ∷ (snd (y 1 0)) ∷ (fst (y 1 1)) ∷ (snd (y 1 1)) ∷ [])) (padd (padd (padd (padd (padd (pmul (atom 0) (atom 0)) (pneg (pmul (pneg (atom 1)) (atom 1)))) (padd (pmul (atom 0) (atom 2)) (pneg (pmul (pneg (atom 1)) (atom 3))))) (padd (padd (pmul (atom 0) (atom 4)) (pneg (pmul (pneg (atom 1)) (atom 5)))) (padd (pmul (atom 0) (atom 6)) (pneg (pmul (pneg (atom 1)) (atom 7)))))) (padd (padd (padd (pmul (atom 2) (atom 0)) (pneg (pmul (pneg (atom 3)) (atom 1)))) (padd (pmul (atom 2) (atom 2)) (pneg (pmul (pneg (atom 3)) (atom 3))))) (padd (padd (pmul (atom 2) (atom 4)) (pneg (pmul (pneg (atom 3)) (atom 5)))) (padd (pmul (atom 2) (atom 6)) (pneg (pmul (pneg (atom 3)) (atom 7))))))) (padd (padd (padd (padd (pmul (atom 4) (atom 0)) (pneg (pmul (pneg (atom 5)) (atom 1)))) (padd (pmul (atom 4) (atom 2)) (pneg (pmul (pneg (atom 5)) (atom 3))))) (padd (padd (pmul (atom 4) (atom 4)) (pneg (pmul (pneg (atom 5)) (atom 5)))) (padd (pmul (atom 4) (atom 6)) (pneg (pmul (pneg (atom 5)) (atom 7)))))) (padd (padd (padd (pmul (atom 6) (atom 0)) (pneg (pmul (pneg (atom 7)) (atom 1)))) (padd (pmul (atom 6) (atom 2)) (pneg (pmul (pneg (atom 7)) (atom 3))))) (padd (padd (pmul (atom 6) (atom 4)) (pneg (pmul (pneg (atom 7)) (atom 5)))) (padd (pmul (atom 6) (atom 6)) (pneg (pmul (pneg (atom 7)) (atom 7)))))))) (padd (pmul (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6))) (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6)))) (pneg (pmul (pneg (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7)))) (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7)))))) refl) (eq-of-normC (E ((fst (y 0 0)) ∷ (snd (y 0 0)) ∷ (fst (y 0 1)) ∷ (snd (y 0 1)) ∷ (fst (y 1 0)) ∷ (snd (y 1 0)) ∷ (fst (y 1 1)) ∷ (snd (y 1 1)) ∷ [])) (padd (padd (padd (padd (padd (pmul (atom 0) (atom 1)) (pmul (pneg (atom 1)) (atom 0))) (padd (pmul (atom 0) (atom 3)) (pmul (pneg (atom 1)) (atom 2)))) (padd (padd (pmul (atom 0) (atom 5)) (pmul (pneg (atom 1)) (atom 4))) (padd (pmul (atom 0) (atom 7)) (pmul (pneg (atom 1)) (atom 6))))) (padd (padd (padd (pmul (atom 2) (atom 1)) (pmul (pneg (atom 3)) (atom 0))) (padd (pmul (atom 2) (atom 3)) (pmul (pneg (atom 3)) (atom 2)))) (padd (padd (pmul (atom 2) (atom 5)) (pmul (pneg (atom 3)) (atom 4))) (padd (pmul (atom 2) (atom 7)) (pmul (pneg (atom 3)) (atom 6)))))) (padd (padd (padd (padd (pmul (atom 4) (atom 1)) (pmul (pneg (atom 5)) (atom 0))) (padd (pmul (atom 4) (atom 3)) (pmul (pneg (atom 5)) (atom 2)))) (padd (padd (pmul (atom 4) (atom 5)) (pmul (pneg (atom 5)) (atom 4))) (padd (pmul (atom 4) (atom 7)) (pmul (pneg (atom 5)) (atom 6))))) (padd (padd (padd (pmul (atom 6) (atom 1)) (pmul (pneg (atom 7)) (atom 0))) (padd (pmul (atom 6) (atom 3)) (pmul (pneg (atom 7)) (atom 2)))) (padd (padd (pmul (atom 6) (atom 5)) (pmul (pneg (atom 7)) (atom 4))) (padd (pmul (atom 6) (atom 7)) (pmul (pneg (atom 7)) (atom 6))))))) (padd (pmul (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6))) (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7)))) (pmul (pneg (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7)))) (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6))))) refl))

  form-pt-prod : (v : ℕ → ℕ → Cx α) (a b : ℕ → Cx α) → form v (pt (prod a b)) ≡ cmul (cj (s2 (yv v a b))) (s2 (yv v a b))
  form-pt-prod v a b =
    trans (s22-congr (λ i k j l → cmul (cmul (cj (v i k)) (pt (prod a b) i k j l)) (v j l))
            (λ i k j l → cmul (cj (yv v a b i k)) (yv v a b j l))
            (λ i k j l _ _ _ _ → term-fact (v i k) (v j l) (a i) (a j) (b k) (b l)))
      (sum-fact (yv v a b))

  norm-re : (w : Cx α) → fst (cmul (cj w) w) ≡ add (mul (fst w) (fst w)) (mul (snd w) (snd w))
  norm-re w = (eq-of-normC (E ((fst w) ∷ (snd w) ∷ [])) (padd (pmul (atom 0) (atom 0)) (pneg (pmul (pneg (atom 1)) (atom 1)))) (padd (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) refl)

  -- P2: linearity
  term-add : (x y p q : Cx α) → cmul (cmul (cj x) (cadd p q)) y ≡ cadd (cmul (cmul (cj x) p) y) (cmul (cmul (cj x) q) y)
  term-add x y p q = (cong₂ _,_ (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (padd (pmul (atom 0) (padd (atom 4) (atom 6))) (pneg (pmul (pneg (atom 1)) (padd (atom 5) (atom 7))))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (padd (atom 5) (atom 7))) (pmul (pneg (atom 1)) (padd (atom 4) (atom 6)))) (atom 3)))) (padd (padd (pmul (padd (pmul (atom 0) (atom 4)) (pneg (pmul (pneg (atom 1)) (atom 5)))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (atom 5)) (pmul (pneg (atom 1)) (atom 4))) (atom 3)))) (padd (pmul (padd (pmul (atom 0) (atom 6)) (pneg (pmul (pneg (atom 1)) (atom 7)))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (atom 7)) (pmul (pneg (atom 1)) (atom 6))) (atom 3))))) refl) (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ (fst p) ∷ (snd p) ∷ (fst q) ∷ (snd q) ∷ [])) (padd (pmul (padd (pmul (atom 0) (padd (atom 4) (atom 6))) (pneg (pmul (pneg (atom 1)) (padd (atom 5) (atom 7))))) (atom 3)) (pmul (padd (pmul (atom 0) (padd (atom 5) (atom 7))) (pmul (pneg (atom 1)) (padd (atom 4) (atom 6)))) (atom 2))) (padd (padd (pmul (padd (pmul (atom 0) (atom 4)) (pneg (pmul (pneg (atom 1)) (atom 5)))) (atom 3)) (pmul (padd (pmul (atom 0) (atom 5)) (pmul (pneg (atom 1)) (atom 4))) (atom 2))) (padd (pmul (padd (pmul (atom 0) (atom 6)) (pneg (pmul (pneg (atom 1)) (atom 7)))) (atom 3)) (pmul (padd (pmul (atom 0) (atom 7)) (pmul (pneg (atom 1)) (atom 6))) (atom 2)))) refl))

  term-sc : (x y q : Cx α) (c : α) → cmul (cmul (cj x) (csc c q)) y ≡ csc c (cmul (cmul (cj x) q) y)
  term-sc x y q c = (cong₂ _,_ (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ (fst q) ∷ (snd q) ∷ (c) ∷ [])) (padd (pmul (padd (pmul (atom 0) (pmul (atom 6) (atom 4))) (pneg (pmul (pneg (atom 1)) (pmul (atom 6) (atom 5))))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (pmul (atom 6) (atom 5))) (pmul (pneg (atom 1)) (pmul (atom 6) (atom 4)))) (atom 3)))) (pmul (atom 6) (padd (pmul (padd (pmul (atom 0) (atom 4)) (pneg (pmul (pneg (atom 1)) (atom 5)))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) (atom 5)) (pmul (pneg (atom 1)) (atom 4))) (atom 3))))) refl) (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ (fst q) ∷ (snd q) ∷ (c) ∷ [])) (padd (pmul (padd (pmul (atom 0) (pmul (atom 6) (atom 4))) (pneg (pmul (pneg (atom 1)) (pmul (atom 6) (atom 5))))) (atom 3)) (pmul (padd (pmul (atom 0) (pmul (atom 6) (atom 5))) (pmul (pneg (atom 1)) (pmul (atom 6) (atom 4)))) (atom 2))) (pmul (atom 6) (padd (pmul (padd (pmul (atom 0) (atom 4)) (pneg (pmul (pneg (atom 1)) (atom 5)))) (atom 3)) (pmul (padd (pmul (atom 0) (atom 5)) (pmul (pneg (atom 1)) (atom 4))) (atom 2)))) refl))

  term-zero : (x y : Cx α) → cmul (cmul (cj x) czero) y ≡ czero
  term-zero x y = (cong₂ _,_ (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ [])) (padd (pmul (padd (pmul (atom 0) pzero) (pneg (pmul (pneg (atom 1)) pzero))) (atom 2)) (pneg (pmul (padd (pmul (atom 0) pzero) (pmul (pneg (atom 1)) pzero)) (atom 3)))) pzero refl) (eq-of-normC (E ((fst x) ∷ (snd x) ∷ (fst y) ∷ (snd y) ∷ [])) (padd (pmul (padd (pmul (atom 0) pzero) (pneg (pmul (pneg (atom 1)) pzero))) (atom 3)) (pmul (padd (pmul (atom 0) pzero) (pmul (pneg (atom 1)) pzero)) (atom 2))) pzero refl))

  s2-add : (f g : ℕ → ℕ → Cx α) → s2 (λ i k → cadd (f i k) (g i k)) ≡ cadd (s2 f) (s2 g)
  s2-add f g = (cong₂ _,_ (eq-of-normC (E ((fst (f 0 0)) ∷ (snd (f 0 0)) ∷ (fst (f 0 1)) ∷ (snd (f 0 1)) ∷ (fst (f 1 0)) ∷ (snd (f 1 0)) ∷ (fst (f 1 1)) ∷ (snd (f 1 1)) ∷ (fst (g 0 0)) ∷ (snd (g 0 0)) ∷ (fst (g 0 1)) ∷ (snd (g 0 1)) ∷ (fst (g 1 0)) ∷ (snd (g 1 0)) ∷ (fst (g 1 1)) ∷ (snd (g 1 1)) ∷ [])) (padd (padd (padd (atom 0) (atom 8)) (padd (atom 2) (atom 10))) (padd (padd (atom 4) (atom 12)) (padd (atom 6) (atom 14)))) (padd (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6))) (padd (padd (atom 8) (atom 10)) (padd (atom 12) (atom 14)))) refl) (eq-of-normC (E ((fst (f 0 0)) ∷ (snd (f 0 0)) ∷ (fst (f 0 1)) ∷ (snd (f 0 1)) ∷ (fst (f 1 0)) ∷ (snd (f 1 0)) ∷ (fst (f 1 1)) ∷ (snd (f 1 1)) ∷ (fst (g 0 0)) ∷ (snd (g 0 0)) ∷ (fst (g 0 1)) ∷ (snd (g 0 1)) ∷ (fst (g 1 0)) ∷ (snd (g 1 0)) ∷ (fst (g 1 1)) ∷ (snd (g 1 1)) ∷ [])) (padd (padd (padd (atom 1) (atom 9)) (padd (atom 3) (atom 11))) (padd (padd (atom 5) (atom 13)) (padd (atom 7) (atom 15)))) (padd (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7))) (padd (padd (atom 9) (atom 11)) (padd (atom 13) (atom 15)))) refl))

  s2-sc : (f : ℕ → ℕ → Cx α) (c : α) → s2 (λ i k → csc c (f i k)) ≡ csc c (s2 f)
  s2-sc f c = (cong₂ _,_ (eq-of-normC (E ((fst (f 0 0)) ∷ (snd (f 0 0)) ∷ (fst (f 0 1)) ∷ (snd (f 0 1)) ∷ (fst (f 1 0)) ∷ (snd (f 1 0)) ∷ (fst (f 1 1)) ∷ (snd (f 1 1)) ∷ (c) ∷ [])) (padd (padd (pmul (atom 8) (atom 0)) (pmul (atom 8) (atom 2))) (padd (pmul (atom 8) (atom 4)) (pmul (atom 8) (atom 6)))) (pmul (atom 8) (padd (padd (atom 0) (atom 2)) (padd (atom 4) (atom 6)))) refl) (eq-of-normC (E ((fst (f 0 0)) ∷ (snd (f 0 0)) ∷ (fst (f 0 1)) ∷ (snd (f 0 1)) ∷ (fst (f 1 0)) ∷ (snd (f 1 0)) ∷ (fst (f 1 1)) ∷ (snd (f 1 1)) ∷ (c) ∷ [])) (padd (padd (pmul (atom 8) (atom 1)) (pmul (atom 8) (atom 3))) (padd (pmul (atom 8) (atom 5)) (pmul (atom 8) (atom 7)))) (pmul (atom 8) (padd (padd (atom 1) (atom 3)) (padd (atom 5) (atom 7)))) refl))

  s2-zero : s2 (λ _ _ → czero) ≡ czero
  s2-zero = (cong₂ _,_ (eq-of-normC (E []) (padd (padd pzero pzero) (padd pzero pzero)) pzero refl) (eq-of-normC (E []) (padd (padd pzero pzero) (padd pzero pzero)) pzero refl))

  form-add : (v : ℕ → ℕ → Cx α) (r s : Op) → form v (radd r s) ≡ cadd (form v r) (form v s)
  form-add v r s =
    trans (s22-congr (λ i k j l → cmul (cmul (cj (v i k)) (radd r s i k j l)) (v j l))
            (λ i k j l → cadd (T r i k j l) (T s i k j l))
            (λ i k j l _ _ _ _ → term-add (v i k) (v j l) (r i k j l) (s i k j l)))
      (trans (s2-congr (λ i k → s2 (λ j l → cadd (T r i k j l) (T s i k j l)))
                (λ i k → cadd (s2 (T r i k)) (s2 (T s i k)))
                (λ i k _ _ → s2-add (T r i k) (T s i k)))
        (s2-add (λ i k → s2 (T r i k)) (λ i k → s2 (T s i k))))
    where
    T : Op → ℕ → ℕ → ℕ → ℕ → Cx α
    T t i k j l = cmul (cmul (cj (v i k)) (t i k j l)) (v j l)

  form-smul : (v : ℕ → ℕ → Cx α) (c : α) (r : Op) → form v (rsc c r) ≡ csc c (form v r)
  form-smul v c r =
    trans (s22-congr (λ i k j l → cmul (cmul (cj (v i k)) (rsc c r i k j l)) (v j l))
            (λ i k j l → csc c (T i k j l))
            (λ i k j l _ _ _ _ → term-sc (v i k) (v j l) (r i k j l) c))
      (trans (s2-congr (λ i k → s2 (λ j l → csc c (T i k j l))) (λ i k → csc c (s2 (T i k)))
                (λ i k _ _ → s2-sc (T i k) c))
        (s2-sc (λ i k → s2 (T i k)) c))
    where
    T : ℕ → ℕ → ℕ → ℕ → Cx α
    T i k j l = cmul (cmul (cj (v i k)) (r i k j l)) (v j l)

  form-zero : (v : ℕ → ℕ → Cx α) → form v rzero ≡ czero
  form-zero v =
    trans (s22-congr (λ i k j l → cmul (cmul (cj (v i k)) czero) (v j l)) (λ _ _ _ _ → czero)
            (λ i k j l _ _ _ _ → term-zero (v i k) (v j l)))
      (trans (s2-congr (λ _ _ → s2 (λ _ _ → czero)) (λ _ _ → czero) (λ _ _ _ _ → s2-zero)) s2-zero)

  -- P4: the Bell state
  dg : ℕ → ℕ → α
  dg zero zero = one
  dg zero (suc _) = zer
  dg (suc zero) zero = zer
  dg (suc zero) (suc zero) = one
  dg (suc zero) (suc (suc _)) = zer
  dg (suc (suc _)) _ = zer

  bell2 : Op
  bell2 i k j l = mul (dg i k) (dg j l) , zer

  vbell : ℕ → ℕ → Cx α
  vbell zero zero = zer , zer
  vbell zero (suc zero) = one , zer
  vbell zero (suc (suc _)) = zer , zer
  vbell (suc zero) zero = neg one , zer
  vbell (suc zero) (suc _) = zer , zer
  vbell (suc (suc _)) _ = zer , zer

  bell-value : form vbell (pt bell2) ≡ (neg (add one one) , zer)
  bell-value = (cong₂ _,_ (eq-of-normC (E []) (padd (padd (padd (padd (padd (pmul (padd (pmul pzero (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pone))) pzero))) (padd (pmul (padd (pmul pzero (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pone) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero)))) (padd (padd (pmul (padd (pmul pzero (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) (pneg pone)) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero))) (padd (pmul (padd (pmul pzero (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero))))) (padd (padd (padd (pmul (padd (pmul pone (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero))) (padd (pmul (padd (pmul pone (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pone) (pneg (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero)))) (padd (padd (pmul (padd (pmul pone (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) (pneg pone)) (pneg (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pone pone))) pzero))) (padd (pmul (padd (pmul pone (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero)))))) (padd (padd (padd (padd (pmul (padd (pmul (pneg pone) (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero))) (padd (pmul (padd (pmul (pneg pone) (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pone) (pneg (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pone pone))) pzero)))) (padd (padd (pmul (padd (pmul (pneg pone) (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) (pneg pone)) (pneg (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero))) (padd (pmul (padd (pmul (pneg pone) (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero))))) (padd (padd (padd (pmul (padd (pmul pzero (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero))) (padd (pmul (padd (pmul pzero (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pone) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero)))) (padd (padd (pmul (padd (pmul pzero (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) (pneg pone)) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero))) (padd (pmul (padd (pmul pzero (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pneg (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pone))) pzero))))))) (pneg (padd pone pone)) refl) (eq-of-normC (E []) (padd (padd (padd (padd (padd (pmul (padd (pmul pzero (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pone))) pzero)) (padd (pmul (padd (pmul pzero (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pone))) pone))) (padd (padd (pmul (padd (pmul pzero (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pzero))) (pneg pone))) (padd (pmul (padd (pmul pzero (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero)))) (padd (padd (padd (pmul (padd (pmul pone (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero)) (padd (pmul (padd (pmul pone (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pzero pzero))) pone))) (padd (padd (pmul (padd (pmul pone (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pone pone))) (pneg pone))) (padd (pmul (padd (pmul pone (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pone pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero))))) (padd (padd (padd (padd (pmul (padd (pmul (pneg pone) (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pzero pone))) pzero)) (padd (pmul (padd (pmul (pneg pone) (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pone pone))) pone))) (padd (padd (pmul (padd (pmul (pneg pone) (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pzero pzero))) (pneg pone))) (padd (pmul (padd (pmul (pneg pone) (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul (pneg pone) pzero) (pmul (pneg pzero) (pmul pone pzero))) pzero)))) (padd (padd (padd (pmul (padd (pmul pzero (pmul pzero pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pzero))) pzero)) (padd (pmul (padd (pmul pzero (pmul pone pzero)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pzero))) pone))) (padd (padd (pmul (padd (pmul pzero (pmul pzero pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pzero pone))) (pneg pone))) (padd (pmul (padd (pmul pzero (pmul pone pone)) (pneg (pmul (pneg pzero) pzero))) pzero) (pmul (padd (pmul pzero pzero) (pmul (pneg pzero) (pmul pone pone))) pzero)))))) pzero refl))

  -- the order
  add-nonneg : {a b : α} → le zer a → le zer b → le zer (add a b)
  add-nonneg {a} {b} ha hb = subst (λ t → le t (add a b)) (add-zero zer) (add-le-add ha hb)

  Pos : List Term → Set
  Pos [] = ⊤
  Pos (x ∷ L) = le zer (Term.wt x) × Pos L

  -- P3, PERES' CRITERION
  peres : (v : ℕ → ℕ → Cx α) (L : List Term) → Pos L → le zer (fst (form v (pt (mix L))))
  peres v [] _ = subst (le zer) (sym (cong fst (form-zero v))) (le-refl zer)
  peres v (x ∷ L) (hp , hL) = subst (le zer) (sym e) (add-nonneg (mul-nonneg hp hw) (peres v L hL))
    where
    pa pb : ℕ → Cx α
    pa = Term.va x
    pb = Term.vb' x
    e : fst (form v (pt (mix (x ∷ L)))) ≡ add (mul (Term.wt x) (fst (form v (pt (prod pa pb))))) (fst (form v (pt (mix L))))
    e = trans (cong fst (form-add v (rsc (Term.wt x) (pt (prod pa pb))) (pt (mix L))))
              (cong (λ t → add t (fst (form v (pt (mix L))))) (cong fst (form-smul v (Term.wt x) (pt (prod pa pb)))))
    hw : le zer (fst (form v (pt (prod pa pb))))
    hw = subst (le zer) (sym (trans (cong fst (form-pt-prod v pa pb)) (norm-re (s2 (yv v pa pb)))))
           (add-nonneg (sq-nonneg _) (sq-nonneg _))

  Same : Op → Op → Set
  Same r s = (i k j l : ℕ) → B2 i → B2 k → B2 j → B2 l → r i k j l ≡ s i k j l

  form-same : (v : ℕ → ℕ → Cx α) {r s : Op} → Same r s → form v r ≡ form v s
  form-same v {r} {s} h =
    s22-congr (λ i k j l → cmul (cmul (cj (v i k)) (r i k j l)) (v j l)) (λ i k j l → cmul (cmul (cj (v i k)) (s i k j l)) (v j l))
      (λ i k j l hi hk hj hl → cong (λ t → cmul (cmul (cj (v i k)) t) (v j l)) (h i k j l hi hk hj hl))

  same-pt : {r s : Op} → Same r s → Same (pt r) (pt s)
  same-pt h i k j l hi hk hj hl = h i l j k hi hl hj hk

  neg-two-not-nonneg : ¬ (one ≡ zer) → le zer (neg (add one one)) → ⊥
  neg-two-not-nonneg h01 h = h01 (le-antisymm (le-trans t2 t1) h1)
    where
    h1 : le zer one
    h1 = subst (le zer) (mul-one one) (sq-nonneg one)
    t1 : le (add one one) zer
    t1 = subst (λ t → le t zer) (add-zero (add one one))
           (subst (λ t → le (add (add one one) zer) t) (add-neg (add one one)) (add-le-add (le-refl (add one one)) h))
    t2 : le one (add one one)
    t2 = subst (λ t → le t (add one one)) (add-zero one) (add-le-add (le-refl one) h1)

  -- |Φ+⟩⟨Φ+| IS ENTANGLED
  bell-entangled : ¬ (one ≡ zer) → (L : List Term) → Pos L → Same bell2 (mix L) → ⊥
  bell-entangled h01 L hp hs =
    neg-two-not-nonneg h01
      (subst (le zer) (trans (sym (cong fst (form-same vbell (same-pt hs)))) (cong fst bell-value)) (peres vbell L hp))
