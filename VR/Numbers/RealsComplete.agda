-- VR.Numbers.RealsComplete — Cauchy completeness of VR's operational reals (curator 2026-12-16). Twin of
-- ../VR/VRCycle/VR/Numbers/RealsComplete.lean. A sequence of reals given WITH its moduli as data (inner μ i, outer ν,
-- ν monotone) has a limit — one explicit act: L(n) = x_{ν(n+2)} read at μ(ν(n+2), n+2) — and the limit is unique (rEq).
-- (Here RExpr's own modulus is already a Σ, data; the twin keeps Lean's shape: the moduli of the sequence are fields.)
-- The one linear step (3·ε_{k+2} ≤ ε_k) is a checked Farkas certificate. --safe --without-K, no postulates.
module VR.Numbers.RealsComplete where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

ss : ℕ → ℕ
ss n = suc (suc n)

-- Smaller index, larger precision bound.
rc-qeps-anti : {a b : ℕ} → a ≤ b → qle (qeps b) (qeps a)
rc-qeps-anti {.zero} {zero} z≤n = qle-refl (qeps zero)
rc-qeps-anti {a} {suc b} h with ≤-split h
... | inl refl = qle-refl (qeps (suc b))
... | inr (s≤s h') = qle-trans (qeps (suc b)) (qeps b) (qeps a) (qeps-succ-le b) (rc-qeps-anti h')

-- Three quarters fit in one: ε_{k+2} + ε_{k+2} + ε_{k+2} ≤ ε_k.
rc-three-eps : (k : ℕ) → qle (qadd (qadd (qeps (ss k)) (qeps (ss k))) (qeps (ss k))) (qeps k)
rc-three-eps k =
  lin env ((q₀ ⊞ q₀ , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ (pzero , q₀) ∷ []) (2 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₀) ⊞ q₀) q₂
    (h1 , h2 , qeps-nonneg (ss k) , tt) refl
  where
  env : ℕ → QExpr
  env = envR (qeps (ss k) ∷ qeps (suc k) ∷ qeps k ∷ [])
  h1 : qle (qadd (qeps (ss k)) (qeps (ss k))) (qeps (suc k))
  h1 = qle-of-qEq (qadd (qeps (ss k)) (qeps (ss k))) (qeps (suc k)) (qeps-succ-add (suc k))
  h2 : qle (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
  h2 = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)

-- A Cauchy sequence of reals, WITH its moduli in hand.
record RCauchySeq : Set where
  field
    x : ℕ → RExpr
    μ : ℕ → ℕ → ℕ
    hμ : (i k m n : ℕ) → μ i k ≤ m → μ i k ≤ n → qclose (seq (x i) m) (seq (x i) n) (qeps k)
    ν : ℕ → ℕ
    ν-mono : (k : ℕ) → ν k ≤ ν (suc k)
    hν : (k i j : ℕ) → ν k ≤ i → ν k ≤ j →
      Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (seq (x i) n) (seq (x j) n) (qeps k))

module Lim (S : RCauchySeq) where
  open RCauchySeq S

  ν-le : {a b : ℕ} → a ≤ b → ν a ≤ ν b
  ν-le {.zero} {zero} z≤n = ≤-refl
  ν-le {a} {suc b} h with ≤-split h
  ... | inl refl = ≤-refl
  ... | inr (s≤s h') = ≤-trans (ν-le h') (ν-mono b)

  lim-seq : ℕ → QExpr
  lim-seq n = seq (x (ν (ss n))) (μ (ν (ss n)) (ss n))

  lim-cauchy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (lim-seq m) (lim-seq n) (qeps k))
  lim-cauchy k = k , go
    where
    go : (m n : ℕ) → k ≤ m → k ≤ n → qclose (lim-seq m) (lim-seq n) (qeps k)
    go m n hm hn with hν (ss k) (ν (ss m)) (ν (ss n)) (ν-le (s≤s (s≤s hm))) (ν-le (s≤s (s≤s hn)))
    ... | N' , hN' = qclose-mono A D (qadd (qadd e e) e) (qeps k)
                       (qclose-trans A C D (qadd e e) e (qclose-trans A B C e e a1 a2) a3) (rc-three-eps k)
      where
      i = ν (ss m)
      j = ν (ss n)
      p = μ i (ss m)
      q = μ j (ss n)
      r = p + q + N'
      e = qeps (ss k)
      A = seq (x i) p
      B = seq (x i) r
      C = seq (x j) r
      D = seq (x j) q
      a1 : qclose A B e
      a1 = qclose-mono A B (qeps (ss m)) e (hμ i (ss m) p r ≤-refl (≤-trans (≤-+-r p q) (≤-+-r (p + q) N')))
             (rc-qeps-anti (s≤s (s≤s hm)))
      a2 : qclose B C e
      a2 = hN' r (≤-+-l (p + q) N')
      a3 : qclose C D e
      a3 = qclose-mono C D (qeps (ss n)) e (hμ j (ss n) r q (≤-trans (≤-+-l p q) (≤-+-r (p + q) N')) ≤-refl)
             (rc-qeps-anti (s≤s (s≤s hn)))

  -- The limit, one explicit act.
  lim : RExpr
  lim = record { seq = lim-seq ; cauchy = lim-cauchy }

  IsLim : RExpr → Set
  IsLim L = (k : ℕ) → Σ ℕ (λ I → (i : ℕ) → I ≤ i →
    Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (seq (x i) n) (seq L n) (qeps k)))

  -- The limit is a limit.
  lim-isLim : IsLim lim
  lim-isLim k = ν (ss k) , λ i hi → (μ i (ss k) + k) , go i hi
    where
    go : (i : ℕ) → ν (ss k) ≤ i → (n : ℕ) → μ i (ss k) + k ≤ n → qclose (seq (x i) n) (lim-seq n) (qeps k)
    go i hi n hn with hν (ss k) i (ν (ss n)) hi (ν-le (s≤s (s≤s (≤-trans (≤-+-l (μ i (ss k)) k) hn))))
    ... | N' , hN' = qclose-mono A D (qadd (qadd e e) e) (qeps k)
                       (qclose-trans A C D (qadd e e) e (qclose-trans A B C e e b1 b2) b3) (rc-three-eps k)
      where
      j = ν (ss n)
      p = μ j (ss n)
      s = n + p + N'
      e = qeps (ss k)
      hkn = ≤-trans (≤-+-l (μ i (ss k)) k) hn
      hmn = ≤-trans (≤-+-r (μ i (ss k)) k) hn
      A = seq (x i) n
      B = seq (x i) s
      C = seq (x j) s
      D = seq (x j) p
      b1 : qclose A B e
      b1 = hμ i (ss k) n s hmn (≤-trans hmn (≤-trans (≤-+-r n p) (≤-+-r (n + p) N')))
      b2 : qclose B C e
      b2 = hN' s (≤-+-l (n + p) N')
      b3 : qclose C D e
      b3 = qclose-mono C D (qeps (ss n)) e (hμ j (ss n) s p (≤-trans (≤-+-l n p) (≤-+-r (n + p) N')) ≤-refl)
             (rc-qeps-anti (s≤s (s≤s hkn)))

  -- The limit is unique.
  lim-unique : {L L' : RExpr} → IsLim L → IsLim L' → rEq L L'
  lim-unique {L} {L'} h h' k with h (suc k) | h' (suc k)
  ... | I1 , h1 | I2 , h2 with h1 (I1 + I2) (≤-+-r I1 I2) | h2 (I1 + I2) (≤-+-l I1 I2)
  ...   | N1 , hN1 | N2 , hN2 = (N1 + N2) , go
    where
    e = qeps (suc k)
    xi = x (I1 + I2)
    go : (n : ℕ) → N1 + N2 ≤ n → qclose (seq L n) (seq L' n) (qeps k)
    go n hn = qclose-mono (seq L n) (seq L' n) (qadd e e) (qeps k)
      (qclose-trans (seq L n) (seq xi n) (seq L' n) e e
        (qclose-symm (seq xi n) (seq L n) e (hN1 n (≤-trans (≤-+-r N1 N2) hn)))
        (hN2 n (≤-trans (≤-+-l N1 N2) hn)))
      (qle-of-qEq (qadd e e) (qeps k) (qeps-succ-add k))

open Lim public

-- VR's reals are Cauchy complete: every Cauchy sequence of reals with its moduli in hand has exactly one limit.
reals-complete : (S : RCauchySeq) → Σ RExpr (λ L → IsLim S L × ((L' : RExpr) → IsLim S L' → rEq L L'))
reals-complete S = lim S , lim-isLim S , (λ L' h' → lim-unique S {lim S} {L'} (lim-isLim S) h')
