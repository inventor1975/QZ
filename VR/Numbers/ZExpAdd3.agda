-- VR.Numbers.ZExpAdd3 — exp's addition law, stage 3: exp(a + b) = exp a · exp b at non-negative pre-rationals, on
-- VR's continuum. Twin of ../ZTL/lean/ZExpAdd3.lean (2026-11-27). ZExpAdd2 squeezes S(a, n)·S(b, n) between
-- S(a+b, n) and S(a+b, 2n); the series S(a+b, ·) is Cauchy (ZExp), so the ends meet. --safe --without-K, no
-- postulates. Written with AI.
module VR.Numbers.ZExpAdd3 where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; ≤-trans; subst)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qmul-nonneg; qsub; qclose; qeps; qeps-nonneg; RExpr; seq; cauchy; rEq; rmul)
open import VR.Numbers.ZExp using (tm; S; tm-nonneg; qadd-le-add; ≤-+r; eseq; eseq-pos; eseq-cauchy; rexp)
open import VR.Numbers.ZExpAdd using (diag; conv-tm)
open import VR.Numbers.ZExpAdd2 using (sumTo; sumTo-smul; sumTo-respects; row; tri-le-sq; sq-le-tri)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

S-sumTo : (x : QExpr) (n : ℕ) → S x n ≡ sumTo (tm x) n
S-sumTo x zero = refl
S-sumTo x (suc n) = cong (λ z → qadd z (tm x n)) (S-sumTo x n)

-- the products of the terms
F : QExpr → QExpr → ℕ → ℕ → QExpr
F a b i j = qmul (tm a i) (tm b j)

-- the square is the product of the partial sums
square-is-product : (a b : QExpr) (n : ℕ) → qEq (sumTo (λ i → row (F a b) i n) n) (qmul (S a n) (S b n))
square-is-product a b n rewrite S-sumTo a n | S-sumTo b n =
  qEq-trans (sumTo (λ i → row (F a b) i n) n) (sumTo (λ i → qmul B (tm a i)) n) (qmul A B)
    (sumTo-respects (λ i → row (F a b) i n) (λ i → qmul B (tm a i)) n hrow)
    (qEq-trans (sumTo (λ i → qmul B (tm a i)) n) (qmul B A) (qmul A B) (sumTo-smul B (tm a) n) (qmul-comm B A))
  where
  A = sumTo (tm a) n ; B = sumTo (tm b) n
  hrow : (i : ℕ) → suc i ≤ n → qEq (row (F a b) i n) (qmul B (tm a i))
  hrow i _ = qEq-trans (row (F a b) i n) (qmul (tm a i) B) (qmul B (tm a i)) (sumTo-smul (tm a i) (tm b) n) (qmul-comm (tm a i) B)

-- the triangle is the partial sum of the sum
triangle-is-S : (a b : QExpr) (n : ℕ) → qEq (sumTo (diag (F a b)) n) (S (qadd a b) n)
triangle-is-S a b n rewrite S-sumTo (qadd a b) n = sumTo-respects (diag (F a b)) (tm (qadd a b)) n (λ k _ → conv-tm a b k)

-- THE SQUEEZE, a, b ≥ 0: S(a+b, n) ≤ S(a, n)·S(b, n) ≤ S(a+b, n + n)
squeeze : {a b : QExpr} → qle qzero a → qle qzero b → (n : ℕ) →
  qle (S (qadd a b) n) (qmul (S a n) (S b n)) × qle (qmul (S a n) (S b n)) (S (qadd a b) (n + n))
squeeze {a} {b} ha hb n =
  qle-respects (sumTo (diag (F a b)) n) (S (qadd a b) n) Sq (qmul (S a n) (S b n)) (triangle-is-S a b n) (square-is-product a b n)
    (tri-le-sq (F a b) hf n) ,
  qle-respects Sq (qmul (S a n) (S b n)) (sumTo (diag (F a b)) (n + n)) (S (qadd a b) (n + n)) (square-is-product a b n)
    (triangle-is-S a b (n + n)) (sq-le-tri (F a b) hf n)
  where
  Sq = sumTo (λ i → row (F a b) i n) n
  hf : (i j : ℕ) → qle qzero (F a b i j)
  hf i j = qmul-nonneg (tm a i) (tm b j) (tm-nonneg ha i) (tm-nonneg hb j)

-- squeezed between two close ends ⇒ close to the lower end
close-of-squeeze : {L P U e : QExpr} → qle L P → qle P U → qclose U L e → qle qzero e → qclose P L e
close-of-squeeze {L} {P} {U} {e} h1 h2 hU he =
  qle-trans (qsub P L) (qsub U L) e (qle-add-right P U (qneg L) h2) (fst hU) ,
  lin (envOf qzero (L ∷ P ∷ e ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pneg (atom 2)) (padd (atom 1) (pneg (atom 0))) (h1 , he , tt) refl

-- STAGE 3: exp(a + b) = exp a · exp b, a, b ≥ 0 pre-rationals
rexp-add-nonneg : {a b : QExpr} → qle qzero a → qle qzero b → rEq (rmul (rexp a) (rexp b)) (rexp (qadd a b))
rexp-add-nonneg {a} {b} ha hb k = N , at
  where
  s = qadd a b
  e = qeps k
  hab : qle qzero s
  hab = qle-respects (qadd qzero qzero) qzero s s (qadd-zero qzero) (qEq-refl s) (qadd-le-add {qzero} {a} {qzero} {b} ha hb)
  N = fst (eseq-cauchy s k)
  hN = snd (eseq-cauchy s k)
  at : (n : ℕ) → N ≤ n → qclose (qmul (eseq a n) (eseq b n)) (eseq s n) e
  at n hn =
    subst (λ z → qclose (qmul (eseq a n) (eseq b n)) z e) (sym (eseq-pos hab n))
      (subst (λ z → qclose (qmul (eseq a n) z) (S s n) e) (sym (eseq-pos hb n))
        (subst (λ z → qclose (qmul z (S b n)) (S s n) e) (sym (eseq-pos ha n))
          (close-of-squeeze {S s n} {qmul (S a n) (S b n)} {S s (n + n)} {e}
            (fst (squeeze ha hb n)) (snd (squeeze ha hb n)) hU (qeps-nonneg k))))
    where
    hU0 : qclose (eseq s (n + n)) (eseq s n) e
    hU0 = hN (n + n) n (≤-trans hn (≤-+r n n)) hn
    hU : qclose (S s (n + n)) (S s n) e
    hU = subst (λ z → qclose z (S s n) e) (eseq-pos hab (n + n)) (subst (λ z → qclose (eseq s (n + n)) z e) (eseq-pos hab n) hU0)
