-- VR.Numbers.ZQuad — znumsolve._parabola_pieces: one unknown under a quadratic constraint. Twin of
-- ../ZTL/lean/ZQuad.lean (2026-11-27), core part. Over VR's ordered commutative ring (OCR); under VR/ by the layer
-- rule. --safe --without-K, no postulates.
--
-- CHANGED ENCODING: Agda's ring normaliser (VR.Meta.CSRNorm) has no cancellation m + (−m) = 0, so the discriminant
-- d = p² − 4qc is kept on the other side: the completed square reads  4q·f(x) + p² = t² + 4qc  (t = 2qx + p), and
-- "t² ≤ d" reads  t² + 4qc ≤ p²  — the same statements, moved across.
module VR.Numbers.ZQuad where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

module _ {A : Set} (S : OCR A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open Norm csr using (eval; eq-of-norm)

  two four : A
  two = add one one
  four = add two two

  form : A → A → A → A → A
  form q p c x = add (add (mul q (mul x x)) (mul p x)) c

  tee : A → A → A → A
  tee q p x = add (mul two (mul q x)) p

  env4 : A → A → A → A → ℕ → A
  env4 q p c x = envOf x (q ∷ p ∷ c ∷ x ∷ [])

  -- THE IDENTITY, cancellation-free: 4q·f(x) + p² = (2qx + p)² + 4q·c
  completed-square : (q p c x : A) →
    r (add (mul four (mul q (form q p c x))) (mul p p)) (add (mul (tee q p x) (tee q p x)) (mul four (mul q c)))
  completed-square q p c x = eq-of-norm (env4 q p c x)
    (padd (pmul P4 (pmul Q (padd (padd (pmul Q (pmul X X)) (pmul P X)) C))) (pmul P P))
    (padd (pmul T T) (pmul P4 (pmul Q C))) refl
    where
    Q = atom 0 ; P = atom 1 ; C = atom 2 ; X = atom 3
    P2 = padd pone pone
    P4 = padd P2 P2
    T = padd (pmul P2 (pmul Q X)) P

  open OCRN S using (sub-nonneg-of-le; le-of-sub-nonneg; nonneg-add)

  four-nonneg : le zer four
  four-nonneg = nonneg-add (nonneg-add zero-le-one zero-le-one) (nonneg-add zero-le-one zero-le-one)

  -- q ≥ 0, f ≤ 0 ⇒ 4q·f ≤ 0   (mul-nonneg: the product of non-negatives, a law of the instance)
  four-q-f-nonpos : (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) (q fv : A) →
    le zer q → le fv zer → le (mul four (mul q fv)) zer
  four-q-f-nonpos mn q fv hq hf = le-of-sub-nonneg (le-respects (r-refl _) e hp)
    where
    hnf : le zer (neg fv)
    hnf = le-respects (r-refl _) (zero-add-neg fv) (sub-nonneg-of-le hf)
      where
      zero-add-neg : (y : A) → r (add zer (neg y)) (neg y)
      zero-add-neg y = zero-add (neg y)
    hp : le zer (mul four (mul q (neg fv)))
    hp = mn four-nonneg (mn hq hnf)
    -- 4q(−f) ≈ 0 + (−(4qf))
    e : r (mul four (mul q (neg fv))) (add zer (neg (mul four (mul q fv))))
    e = r-trans (eq-of-norm (envOf fv (four ∷ q ∷ fv ∷ []))
                  (pmul (atom 0) (pmul (atom 1) (pneg (atom 2)))) (pneg (pmul (atom 0) (pmul (atom 1) (atom 2)))) refl)
                (r-symm (zero-add _))

  -- INSIDE: q ≥ 0, f(x) ≤ 0 ⇒ t² + 4qc ≤ p²   (t² ≤ d, moved across)
  quad-le-pos : (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) (q p c x : A) →
    le zer q → le (form q p c x) zer → le (add (mul (tee q p x) (tee q p x)) (mul four (mul q c))) (mul p p)
  quad-le-pos mn q p c x hq hf =
    le-respects (completed-square q p c x) (zero-add (mul p p))
      (le-add-right (mul p p) (four-q-f-nonpos mn q (form q p c x) hq hf))

  -- q ≤ 0, f ≤ 0 ⇒ 0 ≤ 4q·f
  four-q-f-nonneg : (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) (q fv : A) →
    le q zer → le fv zer → le zer (mul four (mul q fv))
  four-q-f-nonneg mn q fv hq hf = le-respects (r-refl zer) e (mn four-nonneg (mn (negnn hq) (negnn hf)))
    where
    negnn : {y : A} → le y zer → le zer (neg y)
    negnn {y} h = le-respects (r-refl _) (zero-add (neg y)) (sub-nonneg-of-le h)
    e : r (mul four (mul (neg q) (neg fv))) (mul four (mul q fv))
    e = eq-of-norm (envOf fv (four ∷ q ∷ fv ∷ []))
          (pmul (atom 0) (pmul (pneg (atom 1)) (pneg (atom 2)))) (pmul (atom 0) (pmul (atom 1) (atom 2))) refl

  -- OUTSIDE: q ≤ 0, f(x) ≤ 0 ⇒ p² ≤ t² + 4qc   (d ≤ t², moved across)
  quad-le-neg : (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) (q p c x : A) →
    le q zer → le (form q p c x) zer → le (mul p p) (add (mul (tee q p x) (tee q p x)) (mul four (mul q c)))
  quad-le-neg mn q p c x hq hf =
    le-respects (zero-add (mul p p)) (completed-square q p c x)
      (le-add-right (mul p p) (four-q-f-nonneg mn q (form q p c x) hq hf))

  -- ON A ROOT: f(x) ≈ 0 ⇒ t² + 4qc ≈ p²
  quad-eq : (q p c x : A) → r (form q p c x) zer → r (add (mul (tee q p x) (tee q p x)) (mul four (mul q c))) (mul p p)
  quad-eq q p c x hf =
    r-trans (r-symm (completed-square q p c x))
      (r-trans (add-congr (r-trans (mul-congr (r-refl four) (mul-congr (r-refl q) hf))
                          (r-trans (mul-congr (r-refl four) (mz q)) (mz four))) (r-refl (mul p p)))
               (zero-add (mul p p)))
    where
    mz : (a : A) → r (mul a zer) zer
    mz a = r-trans (mul-comm a zer) (zero-mul a)

  -- ── with the order of a FIELD, as named laws (ℚ's): totality, products of non-negatives, the square cancels ──
  module Field (le-total : (a b : A) → le a b ⊎ le b a)
               (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (sq-cancel : {u v : A} → le zer u → le zer v → le (mul u u) (mul v v) → le u v) where
    open CRN cr using (eq-of-normC)

    neg-nonpos : {s : A} → le zer s → le (neg s) zer
    neg-nonpos {s} h = le-respects (zero-add (neg s)) (CR.add-neg cr s) (le-add-right (neg s) h)

    abs-le-of-sq-le : {u v : A} → le zer v → le (mul u u) (mul v v) → le (neg v) u × le u v
    abs-le-of-sq-le {u} {v} hv h with le-total zer u
    ... | inl hu = le-trans (neg-nonpos hv) hu , sq-cancel hu hv h
    ... | inr hu = le-respects e1 e2 (le-add-right (add u (neg v)) hle) , le-trans hu hv
      where
      hnu : le zer (neg u)
      hnu = le-respects (r-refl _) (zero-add (neg u)) (sub-nonneg-of-le hu)
      hsq : le (mul (neg u) (neg u)) (mul v v)
      hsq = le-respects (eq-of-norm (envOf u (u ∷ [])) (pmul (atom 0) (atom 0)) (pmul (pneg (atom 0)) (pneg (atom 0))) refl)
              (r-refl _) h
      hle : le (neg u) v
      hle = sq-cancel hnu hv hsq
      e1 : r (add (neg u) (add u (neg v))) (neg v)
      e1 = eq-of-normC (envOf u (u ∷ v ∷ [])) (padd (pneg (atom 0)) (padd (atom 0) (pneg (atom 1)))) (pneg (atom 1)) refl
      e2 : r (add v (add u (neg v))) u
      e2 = eq-of-normC (envOf u (u ∷ v ∷ [])) (padd (atom 1) (padd (atom 0) (pneg (atom 1)))) (atom 0) refl

    -- THE PIECE (inside): q ≥ 0, f(x) ≤ 0, a clamp s ≥ 0 with d ≤ s² (moved across: p² ≤ s² + 4qc) ⇒ −s ≤ t ≤ s
    quad-piece-pos : (q p c x s : A) → le zer q → le (form q p c x) zer → le zer s →
      le (mul p p) (add (mul s s) (mul four (mul q c))) → le (neg s) (tee q p x) × le (tee q p x) s
    quad-piece-pos q p c x s hq hf hs hd = abs-le-of-sq-le hs hts
      where
      h1 : le (add (mul (tee q p x) (tee q p x)) (mul four (mul q c))) (add (mul s s) (mul four (mul q c)))
      h1 = le-trans (quad-le-pos mul-nonneg q p c x hq hf) hd
      K = mul four (mul q c)
      hts : le (mul (tee q p x) (tee q p x)) (mul s s)
      hts = le-respects (eq-of-normC (envOf s (mul (tee q p x) (tee q p x) ∷ K ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 1))) (atom 0) refl)
                        (eq-of-normC (envOf s (mul s s ∷ K ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 1))) (atom 0) refl)
              (le-add-right (neg K) h1)

    -- THE SIGN OF p + q·√d (QSqrt.sign, opposite signs): p ≥ 0, q ≤ 0, s ≥ 0, s² ≈ d, q²·d ≤ p² ⇒ 0 ≤ p + q·s
    qsqrt-sign-pos : (p q d s : A) → le zer p → le q zer → le zer s → r (mul s s) d →
      le (mul (mul q q) d) (mul p p) → le zer (add p (mul q s))
    qsqrt-sign-pos p q d s hp hq hs hsd h = le-respects e0 e1 (le-add-right (mul q s) hle)
      where
      hnq : le zer (neg q)
      hnq = le-respects (r-refl _) (zero-add (neg q)) (sub-nonneg-of-le hq)
      hqs : le zer (mul (neg q) s)
      hqs = mul-nonneg hnq hs
      esq : r (mul (mul q q) d) (mul (mul (neg q) s) (mul (neg q) s))
      esq = r-trans (mul-congr (r-refl _) (r-symm hsd))
              (eq-of-norm (envOf q (q ∷ s ∷ [])) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1)))
                 (pmul (pmul (pneg (atom 0)) (atom 1)) (pmul (pneg (atom 0)) (atom 1))) refl)
      hle : le (mul (neg q) s) p
      hle = sq-cancel hqs hp (le-respects esq (r-refl _) h)
      e0 : r (add (mul (neg q) s) (mul q s)) zer
      e0 = eq-of-normC (envOf q (q ∷ s ∷ [])) (padd (pmul (pneg (atom 0)) (atom 1)) (pmul (atom 0) (atom 1))) pzero refl
      e1 : r (add p (mul q s)) (add p (mul q s))
      e1 = r-refl _
