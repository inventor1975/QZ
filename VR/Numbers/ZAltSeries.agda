-- VR.Numbers.ZAltSeries — the bracket zseries.point returns: an alternating series with non-growing terms. Twin of
-- ../ZTL/lean/ZAltSeries.lean (2026-11-27), over any ordered commutative ring (OCR; Lean states it over VR's
-- pre-rationals, an instance). --safe --without-K, no postulates.
-- Ported: nest, btw-self, alt-bracket, ratio-decreasing. Not ported: limit_in_bracket (VR's reals' rle).
module VR.Numbers.ZAltSeries where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; +-suc; +-zero)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

module _ {A : Set} (S : OCR A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)

  sumTo : (ℕ → A) → ℕ → A
  sumTo t zero = zer
  sumTo t (suc m) = add (sumTo t m) (t m)

  AltStep : A → A → Set
  AltStep d e = (le zer d → le e zer × le (neg e) d) × (le d zer → le zer e × le e (neg d))

  Btw : A → A → A → Set
  Btw x u d = (le zer d → le u x × le x (add u d)) × (le d zer → le (add u d) x × le x u)

  e2 : A → A → ℕ → A
  e2 a b = envOf a (a ∷ b ∷ [])
  e3 : A → A → A → ℕ → A
  e3 a b c = envOf a (a ∷ b ∷ c ∷ [])

  nest : {x u d e : A} → AltStep d e → Btw x (add u d) e → Btw x u d
  nest {x} {u} {d} {e} (s1 , s2) (h1 , h2) = pos , negc
    where
    pos : le zer d → le u x × le x (add u d)
    pos hd with s1 hd
    ... | (he , hed) with h2 he
    ...   | (b1 , b2) = le-trans lu b1 , b2
      where
      -- −e ≤ d ⇒ u ≤ (u + d) + e
      lu : le u (add (add u d) e)
      lu = le-respects (eq-of-normC (e3 u d e) (padd (pneg (atom 2)) (padd (atom 0) (atom 2))) (atom 0) refl)
                       (eq-of-normC (e3 u d e) (padd (atom 1) (padd (atom 0) (atom 2))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl)
             (le-add-right (add u e) hed)
    negc : le d zer → le (add u d) x × le x u
    negc hd with s2 hd
    ... | (he , hed) with h1 he
    ...   | (b1 , b2) = b1 , le-trans b2 lu
      where
      -- e ≤ −d ⇒ (u + d) + e ≤ u
      lu : le (add (add u d) e) u
      lu = le-respects (eq-of-normC (e3 u d e) (padd (atom 2) (padd (atom 0) (atom 1))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl)
                       (eq-of-normC (e3 u d e) (padd (pneg (atom 1)) (padd (atom 0) (atom 1))) (atom 0) refl)
             (le-add-right (add u d) hed)

  btw-self : (u d : A) → Btw (add u d) u d
  btw-self u d = (λ hd → le-respects (zero-add' u) (r-refl _) (le-add-right' hd) , le-refl _)
               , (λ hd → le-refl _ , le-respects (r-refl _) (zero-add' u) (le-add-right' hd))
    where
    zero-add' : (y : A) → r (add y zer) y
    zero-add' y = r-trans (add-comm y zer) (zero-add y)
    -- 0 ≤ d ⇒ u + 0 ≤ u + d, and d ≤ 0 ⇒ u + d ≤ u + 0
    le-add-right' : {a b : A} → le a b → le (add u a) (add u b)
    le-add-right' {a} {b} h = le-respects (add-comm a u) (add-comm b u) (le-add-right u h)

  -- THE BRACKET: AltStep from k on ⇒ every S_{k+1+j} lies between S_k and S_{k+1}
  alt-bracket : (t : ℕ → A) (k : ℕ) → ((j : ℕ) → k ≤ j → AltStep (t j) (t (suc j))) →
    (j : ℕ) → Btw (sumTo t (suc (k + j))) (sumTo t k) (t k)
  alt-bracket t k h j = key j k ≤-refl
    where
    key : (j n : ℕ) → k ≤ n → Btw (sumTo t (suc (n + j))) (sumTo t n) (t n)
    key zero n _ rewrite +-zero n = btw-self (sumTo t n) (t n)
    key (suc j) n hn rewrite +-suc n j = nest (h n hn) (key j (suc n) (≤-trans hn ≤-suc))

  -- the terms do not grow: a_{j+1} ≈ a_j·ρ_j, ρ non-increasing from k, ρ_k ≤ 1 (mul-le: a law of the instance)
  ratio-decreasing : (mul-le : {c a b : A} → le zer c → le a b → le (mul c a) (mul c b))
    (a ρ : ℕ → A) (k : ℕ) → ((j : ℕ) → le zer (a j)) → ((j : ℕ) → r (a (suc j)) (mul (a j) (ρ j))) →
    ((j : ℕ) → k ≤ j → le (ρ (suc j)) (ρ j)) → le (ρ k) one → (j : ℕ) → k ≤ j → le (a (suc j)) (a j)
  ratio-decreasing mul-le a ρ k ha hrec hdec hk j hj = go j hj
    where
    up : (d : ℕ) → le (ρ (k + d)) one
    up zero rewrite +-zero k = hk
    up (suc d) rewrite +-suc k d = le-trans (hdec (k + d) (≤-+ k d)) (up d)
      where
      ≤-+ : (m n : ℕ) → m ≤ m + n
      ≤-+ zero n = z≤n
      ≤-+ (suc m) n = s≤s (≤-+ m n)
    split : {m n : ℕ} → m ≤ n → Σ ℕ (λ d → n ≡ m + d)
    split {zero} {n} z≤n = n , refl
    split {suc m} {suc n} (s≤s h) with split h
    ... | d , e = d , cong suc e
    go : (j : ℕ) → k ≤ j → le (a (suc j)) (a j)
    go j hj with split hj
    ... | d , refl = le-respects (r-symm (hrec (k + d))) (mul-one' (a (k + d))) (mul-le (ha (k + d)) (up d))
      where
      mul-one' : (y : A) → r (mul y one) y
      mul-one' y = r-trans (mul-comm y one) (one-mul y)
