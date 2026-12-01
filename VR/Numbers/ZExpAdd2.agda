-- VR.Numbers.ZExpAdd2 — exp's addition law, stage 2: the product of partial sums is squeezed. Twin of
-- ../ZTL/lean/ZExpAdd2.lean (2026-11-27). For non-negative terms: triangle(n) ≤ square(n) ≤ triangle(2n), written
-- without sets — the triangle is Σ_{i<n} R_i(n − i), the square Σ_{i<n} R_i(n), rows monotone in their length.
-- Our own ∸ recurses on the second argument first, so n ∸ 0 = n and (n+1) ∸ (i+1) = n ∸ i hold by definition.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZExpAdd2 where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-pred; subst)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.ZExp using (qadd-le-add; qle-step; le-ex; ≤-+r)
open import VR.Numbers.ZExpAdd using (diag)

open CRN qcr using (eq-of-normC)

-- ── finite sums ─────────────────────────────────────────────────────────────
sumTo : (ℕ → QExpr) → ℕ → QExpr
sumTo g zero = qzero
sumTo g (suc m) = qadd (sumTo g m) (g m)

sumTo-le : (g h : ℕ → QExpr) (m : ℕ) → ((i : ℕ) → suc i ≤ m → qle (g i) (h i)) → qle (sumTo g m) (sumTo h m)
sumTo-le g h zero _ = qle-refl qzero
sumTo-le g h (suc m) hh = qadd-le-add {sumTo g m} {sumTo h m} {g m} {h m}
  (sumTo-le g h m (λ i hi → hh i (≤-trans hi ≤-suc))) (hh m ≤-refl)

sumTo-nonneg : (g : ℕ → QExpr) (m : ℕ) → ((i : ℕ) → suc i ≤ m → qle qzero (g i)) → qle qzero (sumTo g m)
sumTo-nonneg g zero _ = qle-refl qzero
sumTo-nonneg g (suc m) hh = qle-trans qzero (sumTo g m) (sumTo g (suc m)) (sumTo-nonneg g m (λ i hi → hh i (≤-trans hi ≤-suc)))
  (qle-step (sumTo g m) (g m) (hh m ≤-refl))

sumTo-respects : (g h : ℕ → QExpr) (m : ℕ) → ((i : ℕ) → suc i ≤ m → qEq (g i) (h i)) → qEq (sumTo g m) (sumTo h m)
sumTo-respects g h zero _ = qEq-refl qzero
sumTo-respects g h (suc m) hh = qadd-respects (sumTo g m) (sumTo h m) (g m) (h m)
  (sumTo-respects g h m (λ i hi → hh i (≤-trans hi ≤-suc))) (hh m ≤-refl)

-- longer is larger, for non-negative terms
sumTo-extend : (g : ℕ → QExpr) → ((i : ℕ) → qle qzero (g i)) → (m d : ℕ) → qle (sumTo g m) (sumTo g (m + d))
sumTo-extend g hg m zero rewrite Prelude.Nat.+-zero m = qle-refl (sumTo g m)
sumTo-extend g hg m (suc d) rewrite Prelude.Nat.+-suc m d =
  qle-trans (sumTo g m) (sumTo g (m + d)) (sumTo g (suc (m + d))) (sumTo-extend g hg m d) (qle-step (sumTo g (m + d)) (g (m + d)) (hg (m + d)))

sumTo-mono-len : (g : ℕ → QExpr) → ((i : ℕ) → qle qzero (g i)) → {m m' : ℕ} → m ≤ m' → qle (sumTo g m) (sumTo g m')
sumTo-mono-len g hg {m} h with le-ex h
... | d , refl = sumTo-extend g hg m d

-- the first term split off
sumTo-first : (g : ℕ → QExpr) (m : ℕ) → qEq (sumTo g (suc m)) (qadd (g 0) (sumTo (λ i → g (suc i)) m))
sumTo-first g zero = qadd-comm qzero (g 0)
sumTo-first g (suc m) =
  qEq-trans (sumTo g (suc (suc m))) (qadd (qadd (g 0) (sumTo (λ i → g (suc i)) m)) (g (suc m))) (qadd (g 0) (sumTo (λ i → g (suc i)) (suc m)))
    (qadd-respects (sumTo g (suc m)) (qadd (g 0) (sumTo (λ i → g (suc i)) m)) (g (suc m)) (g (suc m)) (sumTo-first g m) (qEq-refl (g (suc m))))
    (qadd-assoc (g 0) (sumTo (λ i → g (suc i)) m) (g (suc m)))

sumTo-add : (g h : ℕ → QExpr) (m : ℕ) → qEq (sumTo (λ i → qadd (g i) (h i)) m) (qadd (sumTo g m) (sumTo h m))
sumTo-add g h zero = qEq-symm (qadd qzero qzero) qzero (qadd-zero qzero)
sumTo-add g h (suc m) =
  qEq-trans (sumTo (λ i → qadd (g i) (h i)) (suc m)) (qadd (qadd (sumTo g m) (sumTo h m)) (qadd (g m) (h m)))
    (qadd (sumTo g (suc m)) (sumTo h (suc m)))
    (qadd-respects (sumTo (λ i → qadd (g i) (h i)) m) (qadd (sumTo g m) (sumTo h m)) (qadd (g m) (h m)) (qadd (g m) (h m))
      (sumTo-add g h m) (qEq-refl (qadd (g m) (h m))))
    (eq-of-normC (envOf qzero (sumTo g m ∷ sumTo h m ∷ g m ∷ h m ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))
      (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)

sumTo-smul : (c : QExpr) (g : ℕ → QExpr) (m : ℕ) → qEq (sumTo (λ i → qmul c (g i)) m) (qmul c (sumTo g m))
sumTo-smul c g zero = eq-of-normC (envOf qzero (c ∷ [])) pzero (pmul (atom 0) pzero) refl
sumTo-smul c g (suc m) =
  qEq-trans (sumTo (λ i → qmul c (g i)) (suc m)) (qadd (qmul c (sumTo g m)) (qmul c (g m))) (qmul c (sumTo g (suc m)))
    (qadd-respects (sumTo (λ i → qmul c (g i)) m) (qmul c (sumTo g m)) (qmul c (g m)) (qmul c (g m)) (sumTo-smul c g m) (qEq-refl (qmul c (g m))))
    (qEq-symm (qmul c (sumTo g (suc m))) (qadd (qmul c (sumTo g m)) (qmul c (g m))) (qmul-add c (sumTo g m) (g m)))

-- ── ℕ subtraction, the few facts needed ─────────────────────────────────────
infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

succ-sub : (i n : ℕ) → i ≤ n → suc n ∸ i ≡ suc (n ∸ i)
succ-sub zero n _ = refl
succ-sub (suc i) (suc n) (s≤s h) = succ-sub i n h

sub-le : (n i : ℕ) → n ∸ i ≤ n
sub-le n zero = ≤-refl
sub-le zero (suc i) = z≤n
sub-le (suc n) (suc i) = ≤-trans (sub-le n i) ≤-suc

sub-self : (n : ℕ) → n ∸ n ≡ zero
sub-self zero = refl
sub-self (suc n) = sub-self n

-- a ≤ (a + b) ∸ i for i ≤ b; in particular n ≤ (n + n) ∸ i for i ≤ n
sub-add-le : (a b i : ℕ) → i ≤ b → a ≤ (a + b) ∸ i
sub-add-le a b zero _ = ≤-+r a b
sub-add-le a (suc b) (suc i) (s≤s h) rewrite Prelude.Nat.+-suc a b = sub-add-le a b i h

le-double-sub : (i n : ℕ) → i ≤ n → n ≤ (n + n) ∸ i
le-double-sub i n h = sub-add-le n n i h

-- ── the triangle as rows ────────────────────────────────────────────────────
-- diag f n = Σ_{i ≤ n} f i (n − i)
diag-eq-sum : (n : ℕ) (f : ℕ → ℕ → QExpr) → qEq (diag f n) (sumTo (λ i → f i (n ∸ i)) (suc n))
diag-eq-sum zero f = qEq-symm (qadd qzero (f 0 0)) (f 0 0) (qzero-add (f 0 0))
diag-eq-sum (suc n) f =
  qEq-trans (diag f (suc n)) (qadd (f 0 (suc n)) (sumTo (λ i → f (suc i) (n ∸ i)) (suc n))) (sumTo g (suc (suc n)))
    (qadd-respects (f 0 (suc n)) (f 0 (suc n)) (diag (λ i j → f (suc i) j) n) (sumTo (λ i → f (suc i) (n ∸ i)) (suc n))
      (qEq-refl (f 0 (suc n))) (diag-eq-sum n (λ i j → f (suc i) j)))
    (qEq-symm (sumTo g (suc (suc n))) (qadd (g 0) (sumTo (λ i → g (suc i)) (suc n))) (sumTo-first g (suc n)))
  where
  g : ℕ → QExpr
  g i = f i (suc n ∸ i)

-- the row sums
row : (ℕ → ℕ → QExpr) → ℕ → ℕ → QExpr
row f i m = sumTo (f i) m

-- THE TRIANGLE, by rows: Σ_{k<n} diag f k = Σ_{i<n} row i (n − i)
tri-rows : (f : ℕ → ℕ → QExpr) (n : ℕ) → qEq (sumTo (diag f) n) (sumTo (λ i → row f i (n ∸ i)) n)
tri-rows f zero = qEq-refl qzero
tri-rows f (suc n) =
  qEq-trans (sumTo (diag f) (suc n)) (qadd (sumTo R n) (sumTo F (suc n))) RHS
    (qadd-respects (sumTo (diag f) n) (sumTo R n) (diag f n) (sumTo F (suc n)) (tri-rows f n) (diag-eq-sum n f))
    (qEq-trans (qadd (sumTo R n) (sumTo F (suc n))) (qadd (sumTo R (suc n)) (sumTo F (suc n))) RHS
      (qadd-respects (sumTo R n) (sumTo R (suc n)) (sumTo F (suc n)) (sumTo F (suc n))
        (qEq-symm (sumTo R (suc n)) (sumTo R n) hlast) (qEq-refl (sumTo F (suc n))))
      (qEq-symm RHS (qadd (sumTo R (suc n)) (sumTo F (suc n)))
        (qEq-trans RHS (sumTo (λ i → qadd (R i) (F i)) (suc n)) (qadd (sumTo R (suc n)) (sumTo F (suc n)))
          (sumTo-respects (λ i → row f i (suc n ∸ i)) (λ i → qadd (R i) (F i)) (suc n) hrow) (sumTo-add R F (suc n)))))
  where
  R : ℕ → QExpr
  R i = row f i (n ∸ i)
  F : ℕ → QExpr
  F i = f i (n ∸ i)
  RHS = sumTo (λ i → row f i (suc n ∸ i)) (suc n)
  -- rows i < n + 1 gain one term f i (n − i)
  hrow : (i : ℕ) → suc i ≤ suc n → qEq (row f i (suc n ∸ i)) (qadd (R i) (F i))
  hrow i (s≤s h) = subst (λ m → qEq (row f i m) (qadd (R i) (F i))) (sym (succ-sub i n h)) (qEq-refl (qadd (R i) (F i)))
  -- row n is empty at length n − n
  hlast : qEq (sumTo R (suc n)) (sumTo R n)
  hlast = subst (λ m → qEq (qadd (sumTo R n) (row f n m)) (sumTo R n)) (sym (sub-self n)) (qadd-zero (sumTo R n))

-- ── the squeeze, for non-negative terms ─────────────────────────────────────
row-mono : (f : ℕ → ℕ → QExpr) → ((i j : ℕ) → qle qzero (f i j)) → (i : ℕ) {m m' : ℕ} → m ≤ m' → qle (row f i m) (row f i m')
row-mono f hf i h = sumTo-mono-len (f i) (hf i) h

-- triangle(n) ≤ square(n)
tri-le-sq : (f : ℕ → ℕ → QExpr) → ((i j : ℕ) → qle qzero (f i j)) → (n : ℕ) → qle (sumTo (diag f) n) (sumTo (λ i → row f i n) n)
tri-le-sq f hf n = qle-respects (sumTo (λ i → row f i (n ∸ i)) n) (sumTo (diag f) n) (sumTo (λ i → row f i n) n) (sumTo (λ i → row f i n) n)
  (qEq-symm (sumTo (diag f) n) (sumTo (λ i → row f i (n ∸ i)) n) (tri-rows f n)) (qEq-refl (sumTo (λ i → row f i n) n))
  (sumTo-le (λ i → row f i (n ∸ i)) (λ i → row f i n) n (λ i _ → row-mono f hf i (sub-le n i)))

-- square(n) ≤ triangle(2n)
sq-le-tri : (f : ℕ → ℕ → QExpr) → ((i j : ℕ) → qle qzero (f i j)) → (n : ℕ) → qle (sumTo (λ i → row f i n) n) (sumTo (diag f) (n + n))
sq-le-tri f hf n = qle-respects (sumTo (λ i → row f i n) n) (sumTo (λ i → row f i n) n) T2 (sumTo (diag f) (n + n))
  (qEq-refl (sumTo (λ i → row f i n) n)) (qEq-symm (sumTo (diag f) (n + n)) T2 (tri-rows f (n + n)))
  (qle-trans (sumTo (λ i → row f i n) n) (sumTo (λ i → row f i ((n + n) ∸ i)) n) T2
    (sumTo-le (λ i → row f i n) (λ i → row f i ((n + n) ∸ i)) n (λ i hi → row-mono f hf i (le-double-sub i n (≤-pred hi))))
    (sumTo-mono-len (λ i → row f i ((n + n) ∸ i)) (λ i → sumTo-nonneg (f i) ((n + n) ∸ i) (λ j _ → hf i j)) (≤-+r n n)))
  where
  T2 = sumTo (λ i → row f i ((n + n) ∸ i)) (n + n)
