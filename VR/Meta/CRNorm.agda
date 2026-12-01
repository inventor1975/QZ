-- VR.Meta.CRNorm — the normaliser WITH cancellation (m + (−m) = 0): monomials with an integer coefficient p − q,
-- common copies cancelled. Twin of the CR part of ../VR/VRCycle/VR/Meta/CSRNorm.lean (cr_ring).
-- The ring identities inside its own soundness proof are closed by the CSR normaliser (eq-of-norm), as Lean's file
-- closes them by csr_ring.
module VR.Meta.CRNorm where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Meta.CSRNorm

record CR (A : Set) : Set₁ where
  field
    csr : CSR A
    add-neg : (a : A) → CSR.r csr (CSR.add csr a (CSR.neg csr a)) (CSR.zer csr)

-- A monomial with an integer coefficient p − q.
CMono : Set
CMono = List ℕ × (ℕ × ℕ)

insertC : CMono → List CMono → List CMono
insertC m [] = m ∷ []
insertC (a , p , q) ((a' , p' , q') ∷ rest) with a ≟L a'
... | yes _ = (a , p + p' , q + q') ∷ rest
... | no _ = if leA a a' then ((a , p , q) ∷ (a' , p' , q') ∷ rest) else ((a' , p' , q') ∷ insertC (a , p , q) rest)

addCP : List CMono → List CMono → List CMono
addCP [] q = q
addCP (m ∷ p) q = insertC m (addCP p q)

mulCM : CMono → CMono → CMono
mulCM (a , p₁ , q₁) (b , p₂ , q₂) = mergeA a b , (p₁ * p₂ + q₁ * q₂) , (p₁ * q₂ + q₁ * p₂)

mulCMP : CMono → List CMono → List CMono
mulCMP m [] = []
mulCMP m (m' ∷ q) = insertC (mulCM m m') (mulCMP m q)

mulCP : List CMono → List CMono → List CMono
mulCP [] q = []
mulCP (m ∷ p) q = addCP (mulCMP m q) (mulCP p q)

negCP : List CMono → List CMono
negCP [] = []
negCP ((a , p , q) ∷ rest) = (a , q , p) ∷ negCP rest

-- Cancel common copies.
cancel : ℕ → ℕ → ℕ × ℕ
cancel zero q = zero , q
cancel (suc p) zero = suc p , zero
cancel (suc p) (suc q) = cancel p q

cancelOne : List ℕ → ℕ × ℕ → List CMono → List CMono
cancelOne a (zero , zero) rest = rest
cancelOne a (zero , suc q) rest = (a , zero , suc q) ∷ rest
cancelOne a (suc p , q) rest = (a , suc p , q) ∷ rest

cancelP : List CMono → List CMono
cancelP [] = []
cancelP ((a , p , q) ∷ rest) = cancelOne a (cancel p q) (cancelP rest)

normC : PE → List CMono
normC (atom i) = ((i ∷ []) , 1 , 0) ∷ []
normC pzero = []
normC pone = ([] , 1 , 0) ∷ []
normC (padd p q) = addCP (normC p) (normC q)
normC (pmul p q) = mulCP (normC p) (normC q)
normC (pneg p) = negCP (normC p)

module CRN {A : Set} (S : CR A) where
  open CR S
  open CSR csr
  open Norm csr

  -- n copies of one.
  numeral : ℕ → A
  numeral zero = zer
  numeral (suc n) = add one (numeral n)

  numeral-add : (a b : ℕ) → r (numeral (a + b)) (add (numeral a) (numeral b))
  numeral-add zero b = r-symm (zero-add _)
  numeral-add (suc a) b = r-trans (add-congr (r-refl one) (numeral-add a b)) (r-symm (add-assoc one (numeral a) (numeral b)))

  numeral-mul : (a b : ℕ) → r (numeral (a * b)) (mul (numeral a) (numeral b))
  numeral-mul zero b = r-symm (zero-mul _)
  numeral-mul (suc a) b =
    r-trans (numeral-add b (a * b))
      (r-trans (add-congr (r-symm (one-mul (numeral b))) (numeral-mul a b)) (r-symm (add-mul one (numeral a) (numeral b))))

  module _ (env : ℕ → A) where

    evalCM : CMono → A
    evalCM m = add (mul (numeral (fst (snd m))) (evalA env (fst m))) (neg (mul (numeral (snd (snd m))) (evalA env (fst m))))

    evalCP : List CMono → A
    evalCP [] = zer
    evalCP (m ∷ p) = add (evalCM m) (evalCP p)

    e5 : A → A → A → A → A → ℕ → A
    e5 u v w x y = envOf zer (u ∷ v ∷ w ∷ x ∷ y ∷ [])

    evalCM-merge : (a : List ℕ) (p₁ q₁ p₂ q₂ : ℕ) →
                   r (evalCM (a , p₁ + p₂ , q₁ + q₂)) (add (evalCM (a , p₁ , q₁)) (evalCM (a , p₂ , q₂)))
    evalCM-merge a p₁ q₁ p₂ q₂ =
      r-trans (add-congr (mul-congr (numeral-add p₁ p₂) (r-refl _)) (neg-congr (mul-congr (numeral-add q₁ q₂) (r-refl _))))
        (eq-of-norm (e5 (numeral p₁) (numeral p₂) (numeral q₁) (numeral q₂) (evalA env a))
          (padd (pmul (padd (atom 0) (atom 1)) (atom 4)) (pneg (pmul (padd (atom 2) (atom 3)) (atom 4))))
          (padd (padd (pmul (atom 0) (atom 4)) (pneg (pmul (atom 2) (atom 4)))) (padd (pmul (atom 1) (atom 4)) (pneg (pmul (atom 3) (atom 4)))))
          refl)

    insertC-sound : (m : CMono) (p : List CMono) → r (evalCP (insertC m p)) (add (evalCM m) (evalCP p))
    insertC-sound m [] = r-refl _
    insertC-sound (a , pm , qm) ((a' , pm' , qm') ∷ p) with a ≟L a'
    ... | yes refl = r-trans (add-congr (evalCM-merge a pm qm pm' qm') (r-refl _)) (add-assoc _ _ _)
    ... | no _ with leA a a'
    ...   | true = r-refl _
    ...   | false = r-trans (add-congr (r-refl _) (insertC-sound (a , pm , qm) p)) (add-left-comm _ _ _)

    addCP-sound : (p q : List CMono) → r (evalCP (addCP p q)) (add (evalCP p) (evalCP q))
    addCP-sound [] q = r-symm (zero-add _)
    addCP-sound (m ∷ p) q =
      r-trans (insertC-sound m (addCP p q)) (r-trans (add-congr (r-refl _) (addCP-sound p q)) (r-symm (add-assoc _ _ _)))

    mulCM-sound : (m n : CMono) → r (evalCM (mulCM m n)) (mul (evalCM m) (evalCM n))
    mulCM-sound (a , p₁ , q₁) (b , p₂ , q₂) =
      r-trans (add-congr (mul-congr (numeral-add (p₁ * p₂) (q₁ * q₂)) (mergeA-sound env a b))
                         (neg-congr (mul-congr (numeral-add (p₁ * q₂) (q₁ * p₂)) (mergeA-sound env a b))))
        (r-trans (add-congr (mul-congr (add-congr (numeral-mul p₁ p₂) (numeral-mul q₁ q₂)) (r-refl _))
                            (neg-congr (mul-congr (add-congr (numeral-mul p₁ q₂) (numeral-mul q₁ p₂)) (r-refl _))))
          (eq-of-norm (envOf zer (numeral p₁ ∷ numeral p₂ ∷ numeral q₁ ∷ numeral q₂ ∷ evalA env a ∷ evalA env b ∷ []))
            (padd (pmul (padd (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3))) (pmul (atom 4) (atom 5)))
                  (pneg (pmul (padd (pmul (atom 0) (atom 3)) (pmul (atom 2) (atom 1))) (pmul (atom 4) (atom 5)))))
            (pmul (padd (pmul (atom 0) (atom 4)) (pneg (pmul (atom 2) (atom 4))))
                  (padd (pmul (atom 1) (atom 5)) (pneg (pmul (atom 3) (atom 5)))))
            refl))

    mulCMP-sound : (m : CMono) (q : List CMono) → r (evalCP (mulCMP m q)) (mul (evalCM m) (evalCP q))
    mulCMP-sound m [] = r-symm (mul-zero _)
    mulCMP-sound m (m' ∷ q) =
      r-trans (insertC-sound (mulCM m m') (mulCMP m q))
        (r-trans (add-congr (mulCM-sound m m') (mulCMP-sound m q)) (r-symm (mul-add _ _ _)))

    mulCP-sound : (p q : List CMono) → r (evalCP (mulCP p q)) (mul (evalCP p) (evalCP q))
    mulCP-sound [] q = r-symm (zero-mul _)
    mulCP-sound (m ∷ p) q =
      r-trans (addCP-sound (mulCMP m q) (mulCP p q))
        (r-trans (add-congr (mulCMP-sound m q) (mulCP-sound p q)) (r-symm (add-mul _ _ _)))

    negCM-sound : (a : List ℕ) (p q : ℕ) → r (evalCM (a , q , p)) (neg (evalCM (a , p , q)))
    negCM-sound a p q =
      eq-of-norm (e5 (numeral p) (numeral q) (evalA env a) zer zer)
        (padd (pmul (atom 1) (atom 2)) (pneg (pmul (atom 0) (atom 2))))
        (pneg (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 2))))) refl

    negCP-sound : (p : List CMono) → r (evalCP (negCP p)) (neg (evalCP p))
    negCP-sound [] = r-symm neg-zero
    negCP-sound ((a , p , q) ∷ rest) = r-trans (add-congr (negCM-sound a p q) (negCP-sound rest)) (r-symm (neg-add _ _))

    cancel-sound : (a : List ℕ) (p q : ℕ) → r (evalCM (a , cancel p q)) (evalCM (a , p , q))
    cancel-sound a zero q = r-refl _
    cancel-sound a (suc p) zero = r-refl _
    cancel-sound a (suc p) (suc q) = r-trans (cancel-sound a p q) (r-symm (r-trans h1 (r-trans (add-congr (r-refl _) (add-neg _)) (add-zero _))))
      where
      h1 : r (evalCM (a , suc p , suc q)) (add (evalCM (a , p , q)) (add (evalA env a) (neg (evalA env a))))
      h1 = eq-of-norm (e5 (numeral p) (numeral q) (evalA env a) zer zer)
             (padd (pmul (padd pone (atom 0)) (atom 2)) (pneg (pmul (padd pone (atom 1)) (atom 2))))
             (padd (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 2)))) (padd (atom 2) (pneg (atom 2)))) refl

    evalCM-zero : (a : List ℕ) → r (evalCM (a , 0 , 0)) zer
    evalCM-zero a = eq-of-norm (e5 (evalA env a) zer zer zer zer) (padd (pmul pzero (atom 0)) (pneg (pmul pzero (atom 0)))) pzero refl

    cancelOne-sound : (a : List ℕ) (pq : ℕ × ℕ) (R rest : List CMono) {X : A} →
                      r (evalCM (a , pq)) X → r (evalCP R) (evalCP rest) → r (evalCP (cancelOne a pq R)) (add X (evalCP rest))
    cancelOne-sound a (zero , zero) R rest hc hR =
      r-trans hR (r-trans (r-symm (zero-add _)) (add-congr (r-trans (r-symm (evalCM-zero a)) hc) (r-refl _)))
    cancelOne-sound a (zero , suc q) R rest hc hR = add-congr hc hR
    cancelOne-sound a (suc p , q) R rest hc hR = add-congr hc hR

    cancelP-sound : (p : List CMono) → r (evalCP (cancelP p)) (evalCP p)
    cancelP-sound [] = r-refl _
    cancelP-sound ((a , p , q) ∷ rest) = cancelOne-sound a (cancel p q) (cancelP rest) rest (cancel-sound a p q) (cancelP-sound rest)

    normC-sound : (e : PE) → r (evalCP (normC e)) (eval env e)
    normC-sound (atom i) =
      eq-of-norm (envOf zer (env i ∷ []))
        (padd (padd (pmul (padd pone pzero) (pmul (atom 0) pone)) (pneg (pmul pzero (pmul (atom 0) pone)))) pzero) (atom 0) refl
    normC-sound pzero = r-refl _
    normC-sound pone = eq-of-norm (λ _ → zer) (padd (padd (pmul (padd pone pzero) pone) (pneg (pmul pzero pone))) pzero) pone refl
    normC-sound (padd p q) = r-trans (addCP-sound (normC p) (normC q)) (add-congr (normC-sound p) (normC-sound q))
    normC-sound (pmul p q) = r-trans (mulCP-sound (normC p) (normC q)) (mul-congr (normC-sound p) (normC-sound q))
    normC-sound (pneg p) = r-trans (negCP-sound (normC p)) (neg-congr (normC-sound p))

    -- The instrument's theorem, with cancellation.
    eq-of-normC : (e₁ e₂ : PE) → cancelP (normC e₁) ≡ cancelP (normC e₂) → r (eval env e₁) (eval env e₂)
    eq-of-normC e₁ e₂ h =
      r-trans (r-symm (r-trans (cancelP-sound (normC e₁)) (normC-sound e₁)))
        (subst (λ t → r (evalCP t) (eval env e₂)) (sym h) (r-trans (cancelP-sound (normC e₂)) (normC-sound e₂)))
