-- VR.Numbers.ZExpAdd — exp's addition law, stage 1: THE CAUCHY PRODUCT OF THE TERMS. Twin of ../ZTL/lean/ZExpAdd.lean
-- (2026-11-27). conv a b k = Σ_{i+j=k} t_i(a)·t_j(b) equals t_k(a + b) — the binomial theorem divided by k!, proved
-- without binomial coefficients: (k+1)·conv(k+1) = (a+b)·conv k, t_{k+1}'s own recursion, and k + 1 ≠ 0 cancels.
-- Agda's + recurses on the first argument, so the weight (i+1)+j is suc (i+j) by definition (Lean needed a rewrite).
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZExpAdd where

open import Prelude.Base
open import Prelude.Nat using (_+_)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.ZExp using (qnat; qnat-add; qnat-succ-pos; tm; tm-succ; eq-cancel)

open CRN qcr using (eq-of-normC)

E : List QExpr → ℕ → QExpr
E = envOf qzero

-- Σ_{i+j=k} f i j, by the first index
diag : (ℕ → ℕ → QExpr) → ℕ → QExpr
diag f zero = f 0 0
diag f (suc k) = qadd (f 0 (suc k)) (diag (λ i j → f (suc i) j) k)

diag-congr : (k : ℕ) (f g : ℕ → ℕ → QExpr) → ((i j : ℕ) → qEq (f i j) (g i j)) → qEq (diag f k) (diag g k)
diag-congr zero f g h = h 0 0
diag-congr (suc k) f g h = qadd-respects (f 0 (suc k)) (g 0 (suc k)) (diag (λ i j → f (suc i) j) k) (diag (λ i j → g (suc i) j) k)
  (h 0 (suc k)) (diag-congr k (λ i j → f (suc i) j) (λ i j → g (suc i) j) (λ i j → h (suc i) j))

diag-add : (k : ℕ) (f g : ℕ → ℕ → QExpr) → qEq (diag (λ i j → qadd (f i j) (g i j)) k) (qadd (diag f k) (diag g k))
diag-add zero f g = qEq-refl (qadd (f 0 0) (g 0 0))
diag-add (suc k) f g =
  qEq-trans (diag (λ i j → qadd (f i j) (g i j)) (suc k)) (qadd (qadd f0 g0) (qadd Df Dg)) (qadd (qadd f0 Df) (qadd g0 Dg))
    (qadd-respects (qadd f0 g0) (qadd f0 g0) (diag (λ i j → qadd (f (suc i) j) (g (suc i) j)) k) (qadd Df Dg)
      (qEq-refl (qadd f0 g0)) (diag-add k (λ i j → f (suc i) j) (λ i j → g (suc i) j)))
    (eq-of-normC (E (f0 ∷ g0 ∷ Df ∷ Dg ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))
      (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)
  where
  f0 = f 0 (suc k) ; g0 = g 0 (suc k)
  Df = diag (λ i j → f (suc i) j) k ; Dg = diag (λ i j → g (suc i) j) k

diag-smul : (k : ℕ) (c : QExpr) (f : ℕ → ℕ → QExpr) → qEq (diag (λ i j → qmul c (f i j)) k) (qmul c (diag f k))
diag-smul zero c f = qEq-refl (qmul c (f 0 0))
diag-smul (suc k) c f =
  qEq-trans (diag (λ i j → qmul c (f i j)) (suc k)) (qadd (qmul c f0) (qmul c Df)) (qmul c (qadd f0 Df))
    (qadd-respects (qmul c f0) (qmul c f0) (diag (λ i j → qmul c (f (suc i) j)) k) (qmul c Df)
      (qEq-refl (qmul c f0)) (diag-smul k c (λ i j → f (suc i) j)))
    (eq-of-normC (E (c ∷ f0 ∷ Df ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2)))
      (pmul (atom 0) (padd (atom 1) (atom 2))) refl)
  where
  f0 = f 0 (suc k) ; Df = diag (λ i j → f (suc i) j) k

-- the other split: by the last index
diag-right : (k : ℕ) (f : ℕ → ℕ → QExpr) → qEq (diag f (suc k)) (qadd (diag (λ i j → f i (suc j)) k) (f (suc k) 0))
diag-right zero f = qEq-refl (qadd (f 0 1) (f 1 0))
diag-right (suc k) f =
  qEq-trans (diag f (suc (suc k))) (qadd X (qadd D Y)) (qadd (qadd X D) Y)
    (qadd-respects X X (diag (λ i j → f (suc i) j) (suc k)) (qadd D Y) (qEq-refl X) (diag-right k (λ i j → f (suc i) j)))
    (eq-of-normC (E (X ∷ D ∷ Y ∷ [])) (padd (atom 0) (padd (atom 1) (atom 2))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl)
  where
  X = f 0 (suc (suc k)) ; Y = f (suc (suc k)) 0 ; D = diag (λ i j → f (suc i) (suc j)) k

-- the weights: Σ_{i+j=k} (i + j)·f i j = k · Σ f
diag-weight : (k : ℕ) (f : ℕ → ℕ → QExpr) → qEq (diag (λ i j → qmul (qnat (i + j)) (f i j)) k) (qmul (qnat k) (diag f k))
diag-weight zero f = qEq-refl (qmul (qnat 0) (f 0 0))
diag-weight (suc k) f =
  qEq-trans (diag W (suc k)) (qadd (qmul (qnat (suc k)) f0) (qadd (qmul K D') D')) (qmul (qnat (suc k)) (qadd f0 D'))
    (qadd-respects (qmul (qnat (suc k)) f0) (qmul (qnat (suc k)) f0) (diag (λ i j → W (suc i) j) k) (qadd (qmul K D') D')
      (qEq-refl (qmul (qnat (suc k)) f0))
      (qEq-trans (diag (λ i j → W (suc i) j) k) (diag (λ i j → qadd (P i j) (f' i j)) k) (qadd (qmul K D') D')
        (diag-congr k (λ i j → W (suc i) j) (λ i j → qadd (P i j) (f' i j)) hshift)
        (qEq-trans (diag (λ i j → qadd (P i j) (f' i j)) k) (qadd (diag P k) D') (qadd (qmul K D') D')
          (diag-add k P f')
          (qadd-respects (diag P k) (qmul K D') D' D' (diag-weight k f') (qEq-refl D')))))
    (eq-of-normC (E (K ∷ f0 ∷ D' ∷ [])) (padd (pmul (padd pone (atom 0)) (atom 1)) (padd (pmul (atom 0) (atom 2)) (atom 2)))
      (pmul (padd pone (atom 0)) (padd (atom 1) (atom 2))) refl)
  where
  W : ℕ → ℕ → QExpr
  W i j = qmul (qnat (i + j)) (f i j)
  f' : ℕ → ℕ → QExpr
  f' i j = f (suc i) j
  P : ℕ → ℕ → QExpr
  P i j = qmul (qnat (i + j)) (f' i j)
  K = qnat k ; f0 = f 0 (suc k) ; D' = diag f' k
  hshift : (i j : ℕ) → qEq (W (suc i) j) (qadd (P i j) (f' i j))
  hshift i j = eq-of-normC (E (qnat (i + j) ∷ f' i j ∷ [])) (pmul (padd pone (atom 0)) (atom 1)) (padd (pmul (atom 0) (atom 1)) (atom 1)) refl

-- THE CAUCHY PRODUCT of the terms
conv : QExpr → QExpr → ℕ → QExpr
conv a b k = diag (λ i j → qmul (tm a i) (tm b j)) k

-- (k+1)·conv(k+1) = (a + b)·conv k
conv-step : (a b : QExpr) (k : ℕ) → qEq (qmul (qnat (suc k)) (conv a b (suc k))) (qmul (qadd a b) (conv a b k))
conv-step a b k =
  qEq-trans (qmul (qnat (suc k)) (conv a b (suc k))) (diag Wt (suc k)) (qmul (qadd a b) Ck)
    (qEq-symm (diag Wt (suc k)) (qmul (qnat (suc k)) (conv a b (suc k))) (diag-weight (suc k) F))
    (qEq-trans (diag Wt (suc k)) (diag (λ i j → qadd (G i j) (H i j)) (suc k)) (qmul (qadd a b) Ck)
      (diag-congr (suc k) Wt (λ i j → qadd (G i j) (H i j)) hsplit)
      (qEq-trans (diag (λ i j → qadd (G i j) (H i j)) (suc k)) (qadd (diag G (suc k)) (diag H (suc k))) (qmul (qadd a b) Ck)
        (diag-add (suc k) G H)
        (qEq-trans (qadd (diag G (suc k)) (diag H (suc k))) (qadd (qmul a Ck) (qmul b Ck)) (qmul (qadd a b) Ck)
          (qadd-respects (diag G (suc k)) (qmul a Ck) (diag H (suc k)) (qmul b Ck) hA hB)
          (qEq-symm (qmul (qadd a b) Ck) (qadd (qmul a Ck) (qmul b Ck)) (qadd-mul a b Ck)))))
  where
  F : ℕ → ℕ → QExpr
  F i j = qmul (tm a i) (tm b j)
  Wt : ℕ → ℕ → QExpr
  Wt i j = qmul (qnat (i + j)) (F i j)
  G : ℕ → ℕ → QExpr
  G i j = qmul (qmul (qnat i) (tm a i)) (tm b j)
  H : ℕ → ℕ → QExpr
  H i j = qmul (tm a i) (qmul (qnat j) (tm b j))
  Ck = conv a b k
  hsplit : (i j : ℕ) → qEq (Wt i j) (qadd (G i j) (H i j))
  hsplit i j = qEq-trans (Wt i j) (qmul (qadd (qnat i) (qnat j)) (F i j)) (qadd (G i j) (H i j))
    (qmul-respects (qnat (i + j)) (qadd (qnat i) (qnat j)) (F i j) (F i j) (qnat-add i j) (qEq-refl (F i j)))
    (eq-of-normC (E (qnat i ∷ qnat j ∷ tm a i ∷ tm b j ∷ [])) (pmul (padd (atom 0) (atom 1)) (pmul (atom 2) (atom 3)))
      (padd (pmul (pmul (atom 0) (atom 2)) (atom 3)) (pmul (atom 2) (pmul (atom 1) (atom 3)))) refl)
  -- the i-part: the first term has weight 0; the rest is a·conv k
  hrA : (i j : ℕ) → qEq (G (suc i) j) (qmul a (F i j))
  hrA i j = qEq-trans (G (suc i) j) (qmul (qmul (tm a i) a) (tm b j)) (qmul a (F i j))
    (qmul-respects (qmul (qnat (suc i)) (tm a (suc i))) (qmul (tm a i) a) (tm b j) (tm b j) (tm-succ a i) (qEq-refl (tm b j)))
    (eq-of-normC (E (tm a i ∷ a ∷ tm b j ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl)
  hA : qEq (diag G (suc k)) (qmul a Ck)
  hA = qEq-trans (diag G (suc k)) (qadd qzero (qmul a Ck)) (qmul a Ck)
    (qadd-respects (G 0 (suc k)) qzero (diag (λ i j → G (suc i) j) k) (qmul a Ck)
      (eq-of-normC (E (tm b (suc k) ∷ [])) (pmul (pmul pzero pone) (atom 0)) pzero refl)
      (qEq-trans (diag (λ i j → G (suc i) j) k) (diag (λ i j → qmul a (F i j)) k) (qmul a Ck)
        (diag-congr k (λ i j → G (suc i) j) (λ i j → qmul a (F i j)) hrA) (diag-smul k a F)))
    (qzero-add (qmul a Ck))
  -- the j-part: the last term has weight 0; the rest is b·conv k
  hrB : (i j : ℕ) → qEq (H i (suc j)) (qmul b (F i j))
  hrB i j = qEq-trans (H i (suc j)) (qmul (tm a i) (qmul (tm b j) b)) (qmul b (F i j))
    (qmul-respects (tm a i) (tm a i) (qmul (qnat (suc j)) (tm b (suc j))) (qmul (tm b j) b) (qEq-refl (tm a i)) (tm-succ b j))
    (eq-of-normC (E (tm a i ∷ tm b j ∷ b ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (atom 2) (pmul (atom 0) (atom 1))) refl)
  hB : qEq (diag H (suc k)) (qmul b Ck)
  hB = qEq-trans (diag H (suc k)) (qadd (diag (λ i j → H i (suc j)) k) (H (suc k) 0)) (qmul b Ck) (diag-right k H)
    (qEq-trans (qadd (diag (λ i j → H i (suc j)) k) (H (suc k) 0)) (qadd (qmul b Ck) qzero) (qmul b Ck)
      (qadd-respects (diag (λ i j → H i (suc j)) k) (qmul b Ck) (H (suc k) 0) qzero
        (qEq-trans (diag (λ i j → H i (suc j)) k) (diag (λ i j → qmul b (F i j)) k) (qmul b Ck)
          (diag-congr k (λ i j → H i (suc j)) (λ i j → qmul b (F i j)) hrB) (diag-smul k b F))
        (eq-of-normC (E (tm a (suc k) ∷ [])) (pmul (atom 0) (pmul pzero pone)) pzero refl))
      (qadd-zero (qmul b Ck)))

-- STAGE 1: conv a b k = t_k(a + b) — the binomial theorem over k!, for every pre-rational a, b
conv-tm : (a b : QExpr) (k : ℕ) → qEq (conv a b k) (tm (qadd a b) k)
conv-tm a b zero = qmul-one qone
conv-tm a b (suc k) =
  eq-cancel (qnat (suc k)) (conv a b (suc k)) (tm s (suc k)) (qnat-succ-pos k)
    (qEq-trans (qmul (qnat (suc k)) (conv a b (suc k))) (qmul s (conv a b k)) (qmul (qnat (suc k)) (tm s (suc k)))
      (conv-step a b k)
      (qEq-trans (qmul s (conv a b k)) (qmul s (tm s k)) (qmul (qnat (suc k)) (tm s (suc k)))
        (qmul-respects s s (conv a b k) (tm s k) (qEq-refl s) (conv-tm a b k))
        (qEq-trans (qmul s (tm s k)) (qmul (tm s k) s) (qmul (qnat (suc k)) (tm s (suc k)))
          (qmul-comm s (tm s k)) (qEq-symm (qmul (qnat (suc k)) (tm s (suc k))) (qmul (tm s k) s) (tm-succ s k)))))
  where
  s = qadd a b
