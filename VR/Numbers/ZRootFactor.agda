-- VR.Numbers.ZRootFactor — a root of a^m·q where q has none is a root of a. Twin of ../ZTL/lean/ZRootFactor.lean
-- (2026-11-27). The constructive ordered field's laws (ZField.CF) used, as module parameters over VR's CR.
-- --safe --without-K, no postulates.
module VR.Numbers.ZRootFactor where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm

module _ {A : Set} (S : CR A) where
  open CR S using (csr)
  open CSR csr
  open Norm csr using (eq-of-norm)

  module Laws (pos : A → Set)
              (pos-congr : {a b : A} → r a b → pos a → pos b)
              (pos-mul : {a b : A} → pos a → pos b → pos (mul a b))
              (pos-one : pos one)
              (inv : {a : A} → (pos a ⊎ pos (neg a)) → Σ A (λ b → r (mul a b) one))
              (ap-tight : {a : A} → ¬ (pos a ⊎ pos (neg a)) → r a zer) where

    ap : A → Set
    ap x = pos x ⊎ pos (neg x)

    pw : A → ℕ → A
    pw x zero = one
    pw x (suc k) = mul x (pw x k)

    e2 : (a b : A) → ℕ → A
    e2 a b = envOf a (a ∷ b ∷ [])

    ap-mul2 : {a b : A} → ap a → ap b → ap (mul a b)
    ap-mul2 {a} {b} (inl pa) (inl pb) = inl (pos-mul pa pb)
    ap-mul2 {a} {b} (inl pa) (inr nb) = inr (pos-congr (eq-of-norm (e2 a b) (pmul (atom 0) (pneg (atom 1))) (pneg (pmul (atom 0) (atom 1))) refl) (pos-mul pa nb))
    ap-mul2 {a} {b} (inr na) (inl pb) = inr (pos-congr (eq-of-norm (e2 a b) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl) (pos-mul na pb))
    ap-mul2 {a} {b} (inr na) (inr nb) = inl (pos-congr (eq-of-norm (e2 a b) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl) (pos-mul na nb))

    ap-pow : {a : A} → ap a → (m : ℕ) → ap (pw a m)
    ap-pow ha zero = inl pos-one
    ap-pow ha (suc m) = ap-mul2 ha (ap-pow ha m)

    -- THE FACTOR: p ≈ a^m·q, p ≈ 0, and q has no zero here ⇒ a ≈ 0
    root-factor : (a q p : A) (m : ℕ) → r p (mul (pw a m) q) → r p zer → (r q zer → ⊥) → r a zer
    root-factor a q p m hid hp hq = ap-tight no-ap
      where
      no-ap : ¬ ap a
      no-ap ha with inv (ap-pow ha m)
      ... | c , hc = hq (r-trans e1 (r-trans e2' (r-trans e3 (mz c))))
        where
        mz : (x : A) → r (mul x zer) zer
        mz x = r-trans (mul-comm x zer) (zero-mul x)
        e1 : r q (mul (mul (pw a m) c) q)
        e1 = r-trans (r-symm (one-mul q)) (mul-congr (r-symm hc) (r-refl q))
        e2' : r (mul (mul (pw a m) c) q) (mul c (mul (pw a m) q))
        e2' = eq-of-norm (envOf q (pw a m ∷ c ∷ q ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl
        e3 : r (mul c (mul (pw a m) q)) (mul c zer)
        e3 = mul-congr (r-refl c) (r-trans (r-symm hid) hp)
