-- VR.Numbers.ZMonoTaylor — a derivative of one sign makes the function monotone, from Taylor's bound alone. Twin of
-- ../ZTL/lean/ZMonoTaylor.lean (2026-11-27), over any ordered commutative ring with the monotone product as a law
-- (mul-le). Lean's exists_step (Archimedes, by the inverse on VR's pre-rationals) is a HYPOTHESIS here (an instance
-- supplies it); step-up, chain-up and mono-up / mono-up-right are proved from it. --safe --without-K, no postulates.
module VR.Numbers.ZMonoTaylor where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

module _ {A : Set} (S : OCR A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC; numeral)
  open OCRN S using (sub-nonneg-of-le; le-of-sub-nonneg; nonneg-add)

  module Mono (mul-le : {c a b : A} → le zer c → le a b → le (mul c a) (mul c b))
              (f g : A → A) (Q m a b : A) where

    sub : A → A → A
    sub u v = add u (neg v)

    TaylorLow : Set
    TaylorLow = (x y : A) → le a x → le x b → le a y → le y b →
      le (neg (mul Q (mul (sub y x) (sub y x)))) (sub (sub (f y) (f x)) (mul (g x) (sub y x)))

    DerivFloor : Set
    DerivFloor = (x : A) → le a x → le x b → le m (g x)

    E : List A → ℕ → A
    E l = envOf zer l

    step-up : TaylorLow → DerivFloor → {x y : A} → le a x → le x b → le a y → le y b → le x y →
      le (mul Q (sub y x)) m → le (f x) (f y)
    step-up hT hD {x} {y} hax hxb hay hyb hxy hs = le-of-sub-nonneg chain
      where
      d = sub y x
      hd : le zer d
      hd = sub-nonneg-of-le hxy
      h1 = hT x y hax hxb hay hyb
      h2 : le (mul d m) (mul d (g x))
      h2 = mul-le hd (hD x hax hxb)
      h3 : le (mul d (mul Q d)) (mul d m)
      h3 = mul-le hd hs
      env = E (f x ∷ f y ∷ g x ∷ Q ∷ m ∷ d ∷ [])
      -- 0 ≤ d·m − d·(Q d)
      c0 : le zer (add (mul d m) (neg (mul d (mul Q d))))
      c0 = sub-nonneg-of-le h3
      -- d·m − d·(Q d) ≤ d·g(x) − Q d²
      c1 : le (add (mul d m) (neg (mul d (mul Q d)))) (add (mul (g x) d) (neg (mul Q (mul d d))))
      c1 = le-respects (r-refl _)
             (eq-of-normC env (padd (pmul (atom 5) (atom 2)) (pneg (pmul (atom 5) (pmul (atom 3) (atom 5)))))
                              (padd (pmul (atom 2) (atom 5)) (pneg (pmul (atom 3) (pmul (atom 5) (atom 5))))) refl)
             (le-add-right (neg (mul d (mul Q d))) h2)
      -- g(x)·d − Q d² ≤ f y − f x   (from h1: −Q d² ≤ (f y − f x) − g(x) d)
      c2 : le (add (mul (g x) d) (neg (mul Q (mul d d)))) (sub (f y) (f x))
      c2 = le-respects
             (eq-of-normC env (padd (pneg (pmul (atom 3) (pmul (atom 5) (atom 5)))) (pmul (atom 2) (atom 5)))
                              (padd (pmul (atom 2) (atom 5)) (pneg (pmul (atom 3) (pmul (atom 5) (atom 5))))) refl)
             (eq-of-normC env (padd (padd (padd (atom 1) (pneg (atom 0))) (pneg (pmul (atom 2) (atom 5)))) (pmul (atom 2) (atom 5)))
                              (padd (atom 1) (pneg (atom 0))) refl)
             (le-add-right (mul (g x) d) h1)
      chain : le zer (sub (f y) (f x))
      chain = le-trans c0 (le-trans c1 c2)

    -- equal steps h from a: the points a + n·h
    pt : A → ℕ → A
    pt h n = add a (mul (numeral n) h)

    chain-up : TaylorLow → DerivFloor → (h : A) → le zer h → le (mul Q h) m →
      (n : ℕ) → le (pt h n) b → le (f (pt h zero)) (f (pt h n))
    chain-up hT hD h hh hQh zero _ = le-refl _
    chain-up hT hD h hh hQh (suc n) hb = le-trans ih (step-up hT hD han hb' han1 hb hnn hs)
      where
      env = E (a ∷ numeral n ∷ h ∷ [])
      hnn : le (pt h n) (pt h (suc n))
      hnn = le-respects (eq-of-normC env (padd (padd (atom 0) (pmul (atom 1) (atom 2))) pzero) (padd (atom 0) (pmul (atom 1) (atom 2))) refl)
                        (eq-of-normC env (padd (padd (atom 0) (pmul (atom 1) (atom 2))) (atom 2)) (padd (atom 0) (pmul (padd pone (atom 1)) (atom 2))) refl)
              (le-respects (add-comm _ _) (add-comm _ _) (le-add-right (pt h n) hh))
      hb' : le (pt h n) b
      hb' = le-trans hnn hb
      ih = chain-up hT hD h hh hQh n hb'
      han : le a (pt h n)
      han = le-respects (eq-of-normC env (padd pzero (atom 0)) (atom 0) refl) (add-comm (mul (numeral n) h) a)
              (le-add-right a (mul-nonneg-num n))
        where
        mul-nonneg-num : (k : ℕ) → le zer (mul (numeral k) h)
        mul-nonneg-num k = le-respects (eq-of-normC (E (numeral k ∷ [])) (pmul (atom 0) pzero) pzero refl) (r-refl _)
                             (mul-le (OCRN.nonneg-numeral S k) hh)
      han1 : le a (pt h (suc n))
      han1 = le-trans han hnn
      hs : le (mul Q (sub (pt h (suc n)) (pt h n))) m
      hs = le-respects (mul-congr (r-refl Q) (eq-of-normC env (atom 2)
              (padd (padd (atom 0) (pmul (padd pone (atom 1)) (atom 2))) (pneg (padd (atom 0) (pmul (atom 1) (atom 2))))) refl)) (r-refl m) hQh

    -- MONOTONE, given the Archimedean step (the instance's): f(a) ≤ f(x) for every x in [a, b]
    mono-up : (f-respects : {u v : A} → r u v → r (f u) (f v)) → TaylorLow → DerivFloor →
      (exists-step : (x : A) → le a x → Σ ℕ (λ n → Σ A (λ h → r (mul (numeral n) h) (sub x a) × (le zer h × le (mul Q h) m)))) →
      {x : A} → le a x → le x b → le (f a) (f x)
    mono-up fr hT hD es {x} hax hxb with es x hax
    ... | n , (h , (hnh , (hh , hQh))) =
      le-respects (fr e0) (fr ex) (chain-up hT hD h hh hQh n (le-respects (r-symm ex) (r-refl _) hxb))
      where
      ex : r (pt h n) x
      ex = r-trans (add-congr (r-refl a) hnh)
             (eq-of-normC (E (a ∷ x ∷ [])) (padd (atom 0) (padd (atom 1) (pneg (atom 0)))) (atom 1) refl)
      e0 : r (pt h zero) a
      e0 = eq-of-normC (E (a ∷ h ∷ [])) (padd (atom 0) (pmul pzero (atom 1))) (atom 0) refl

  -- …and f(x) ≤ f(b): the same on [x, b] (the hypotheses restrict). Together: f([a, b]) ⊂ [f(a), f(b)].
  mono-up-right : (mul-le : {c a b : A} → le zer c → le a b → le (mul c a) (mul c b)) (f g : A → A) (Q m a b : A) →
    (f-respects : {u v : A} → r u v → r (f u) (f v)) → Mono.TaylorLow mul-le f g Q m a b → Mono.DerivFloor mul-le f g Q m a b →
    (exists-step : (x' y : A) → le x' y → Σ ℕ (λ n → Σ A (λ h → r (mul (numeral n) h) (add y (neg x')) × (le zer h × le (mul Q h) m)))) →
    {x : A} → le a x → le x b → le (f x) (f b)
  mono-up-right mul-le f g Q m a b fr hT hD es {x} hax hxb =
    Mono.mono-up mul-le f g Q m x b fr hT' hD' (λ y hy → es x y hy) hxb (le-refl b)
    where
    hT' : Mono.TaylorLow mul-le f g Q m x b
    hT' u v hu hub hv hvb = hT u v (le-trans hax hu) hub (le-trans hax hv) hvb
    hD' : Mono.DerivFloor mul-le f g Q m x b
    hD' u hu hub = hD u (le-trans hax hu) hub
