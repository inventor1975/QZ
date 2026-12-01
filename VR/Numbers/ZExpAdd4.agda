-- VR.Numbers.ZExpAdd4 — exp's addition law, stage 4: exp(a + b) = exp a · exp b at EVERY pre-rational, by signs.
-- Twin of ../ZTL/lean/ZExpAdd4.lean (2026-11-27). Stage 3 has a, b ≥ 0; the other signs follow from it and the
-- reciprocal law at the partial sums (ZRealExp.eseq-recip) by three ring arguments on VR's reals (rcr):
--   a, b < 0: exp(−a)·exp(−b) = exp(−(a+b)) and every exp has its reciprocal;  a ≥ 0 > b, a+b ≥ 0: exp(a+b)·exp(−b) =
--   exp a;  a ≥ 0 > b, a+b < 0: exp a·exp(−(a+b)) = exp(−b);  a < 0 ≤ b: the same with a, b exchanged.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZExpAdd4 where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qeps; qeps-nonneg; qclose-refl; qclose-respects; RExpr; rEq; rEq-refl; rEq-symm; rEq-trans;
  rEq-of-seq; rmul; rmul-respects; rmul-comm; rone; rcr)
open import VR.Numbers.ZExp using (eseq; rexp; neg-nonneg-of-not)
open import VR.Numbers.ZExpAdd3 using (rexp-add-nonneg)
open import VR.Numbers.ZLn using (eseq-respects)
open import VR.Numbers.ZRealExp using (eseq-recip)

open CRN qcr using () renaming (eq-of-normC to qring)
open CRN rcr using () renaming (eq-of-normC to rring)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

rexp-respects : {x y : QExpr} → qEq x y → rEq (rexp x) (rexp y)
rexp-respects {x} {y} h = rEq-of-seq (rexp x) (rexp y) (λ n → eseq-respects h n)

rexp-recip : (x : QExpr) → rEq (rmul (rexp x) (rexp (qneg x))) rone
rexp-recip x k = 1 , λ n hn →
  qclose-respects qone (qmul (eseq x n) (eseq (qneg x) n)) qone qone (qeps k) (qeps k)
    (qEq-symm (qmul (eseq x n) (eseq (qneg x) n)) qone (eseq-recip x n hn)) (qEq-refl qone) (qEq-refl (qeps k))
    (qclose-refl qone (qeps k) (qeps-nonneg k))

R : List RExpr → ℕ → RExpr
R = envOf rone

-- u·u' = 1, v·v' = 1, w·w' = 1, u'·v' = w'  ⇒  u·v = w
law-L1 : {u u' v v' w w' : RExpr} → rEq (rmul u u') rone → rEq (rmul v v') rone → rEq (rmul w w') rone →
  rEq (rmul u' v') w' → rEq (rmul u v) w
law-L1 {u} {u'} {v} {v'} {w} {w'} hu hv hw h =
  rEq-trans uv (rmul uv (rmul w w')) w e1
    (rEq-trans (rmul uv (rmul w w')) (rmul w (rmul uv w')) w (rring env (pmul (pmul A0 A2) (pmul A4 A5)) (pmul A4 (pmul (pmul A0 A2) A5)) refl)
      (rEq-trans (rmul w (rmul uv w')) (rmul w (rmul uv (rmul u' v'))) w
        (rmul-respects w w (rmul uv w') (rmul uv (rmul u' v')) (rEq-refl w)
          (rmul-respects uv uv w' (rmul u' v') (rEq-refl uv) (rEq-symm (rmul u' v') w' h)))
        (rEq-trans (rmul w (rmul uv (rmul u' v'))) (rmul w (rmul (rmul u u') (rmul v v'))) w
          (rring env (pmul A4 (pmul (pmul A0 A2) (pmul A1 A3))) (pmul A4 (pmul (pmul A0 A1) (pmul A2 A3))) refl)
          (rEq-trans (rmul w (rmul (rmul u u') (rmul v v'))) (rmul w (rmul rone rone)) w
            (rmul-respects w w (rmul (rmul u u') (rmul v v')) (rmul rone rone) (rEq-refl w)
              (rmul-respects (rmul u u') rone (rmul v v') rone hu hv))
            (rring env (pmul A4 (pmul pone pone)) A4 refl)))))
  where
  uv = rmul u v
  env = R (u ∷ u' ∷ v ∷ v' ∷ w ∷ w' ∷ [])
  A0 = atom 0 ; A1 = atom 1 ; A2 = atom 2 ; A3 = atom 3 ; A4 = atom 4 ; A5 = atom 5
  e1 : rEq uv (rmul uv (rmul w w'))
  e1 = rEq-trans uv (rmul uv rone) (rmul uv (rmul w w')) (rring env (pmul A0 A2) (pmul (pmul A0 A2) pone) refl)
         (rmul-respects uv uv rone (rmul w w') (rEq-refl uv) (rEq-symm (rmul w w') rone hw))

-- w·v' = u, v·v' = 1  ⇒  u·v = w
law-L2 : {u v v' w : RExpr} → rEq (rmul v v') rone → rEq (rmul w v') u → rEq (rmul u v) w
law-L2 {u} {v} {v'} {w} hv h =
  rEq-trans (rmul u v) (rmul (rmul w v') v) w (rmul-respects u (rmul w v') v v (rEq-symm (rmul w v') u h) (rEq-refl v))
    (rEq-trans (rmul (rmul w v') v) (rmul w (rmul v v')) w (rring env (pmul (pmul (atom 0) (atom 2)) (atom 1)) (pmul (atom 0) (pmul (atom 1) (atom 2))) refl)
      (rEq-trans (rmul w (rmul v v')) (rmul w rone) w (rmul-respects w w (rmul v v') rone (rEq-refl w) hv)
        (rring env (pmul (atom 0) pone) (atom 0) refl)))
  where
  env = R (w ∷ v ∷ v' ∷ [])

-- u·w' = v', v·v' = 1, w·w' = 1  ⇒  u·v = w
law-L3 : {u v v' w w' : RExpr} → rEq (rmul v v') rone → rEq (rmul w w') rone → rEq (rmul u w') v' → rEq (rmul u v) w
law-L3 {u} {v} {v'} {w} {w'} hv hw h =
  rEq-trans uv (rmul uv (rmul w w')) w e1
    (rEq-trans (rmul uv (rmul w w')) (rmul w (rmul (rmul u w') v)) w
      (rring env (pmul (pmul A0 A1) (pmul A3 A4)) (pmul A3 (pmul (pmul A0 A4) A1)) refl)
      (rEq-trans (rmul w (rmul (rmul u w') v)) (rmul w (rmul v' v)) w
        (rmul-respects w w (rmul (rmul u w') v) (rmul v' v) (rEq-refl w) (rmul-respects (rmul u w') v' v v h (rEq-refl v)))
        (rEq-trans (rmul w (rmul v' v)) (rmul w (rmul v v')) w (rring env (pmul A3 (pmul A2 A1)) (pmul A3 (pmul A1 A2)) refl)
          (rEq-trans (rmul w (rmul v v')) (rmul w rone) w (rmul-respects w w (rmul v v') rone (rEq-refl w) hv)
            (rring env (pmul A3 pone) A3 refl)))))
  where
  uv = rmul u v
  env = R (u ∷ v ∷ v' ∷ w ∷ w' ∷ [])
  A0 = atom 0 ; A1 = atom 1 ; A2 = atom 2 ; A3 = atom 3 ; A4 = atom 4
  e1 : rEq uv (rmul uv (rmul w w'))
  e1 = rEq-trans uv (rmul uv rone) (rmul uv (rmul w w')) (rring env (pmul A0 A1) (pmul (pmul A0 A1) pone) refl)
         (rmul-respects uv uv rone (rmul w w') (rEq-refl uv) (rEq-symm (rmul w w') rone hw))

-- one non-negative, one negative (a ≥ 0 > b)
mixed : {a b : QExpr} → qle qzero a → ¬ qle qzero b → rEq (rmul (rexp a) (rexp b)) (rexp (qadd a b))
mixed {a} {b} ha hb with qle-total qzero (qadd a b)
... | inl hs = law-L2 {rexp a} {rexp b} {rexp (qneg b)} {rexp (qadd a b)} (rexp-recip b)
  (rEq-trans (rmul (rexp (qadd a b)) (rexp (qneg b))) (rexp (qadd (qadd a b) (qneg b))) (rexp a)
    (rexp-add-nonneg hs hnb)
    (rexp-respects (qring (envOf qzero (a ∷ b ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 1))) (atom 0) refl)))
  where
  hnb = neg-nonneg-of-not {b} hb
... | inr hs = law-L3 {rexp a} {rexp b} {rexp (qneg b)} {rexp (qadd a b)} {rexp (qneg (qadd a b))} (rexp-recip b) (rexp-recip (qadd a b))
  (rEq-trans (rmul (rexp a) (rexp (qneg (qadd a b)))) (rexp (qadd a (qneg (qadd a b)))) (rexp (qneg b))
    (rexp-add-nonneg ha hns)
    (rexp-respects (qring (envOf qzero (a ∷ b ∷ [])) (padd (atom 0) (pneg (padd (atom 0) (atom 1)))) (pneg (atom 1)) refl)))
  where
  hns : qle qzero (qneg (qadd a b))
  hns = lin (envOf qzero (a ∷ b ∷ [])) (((padd (atom 0) (atom 1)) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (padd (atom 0) (atom 1))) (hs , tt) refl

-- STAGE 4: exp(a + b) = exp a · exp b for all pre-rationals a, b
-- (the signs are decided by an argument, so that the decision is not abstracted out of `rexp a` itself)
rexp-addD : (a b : QExpr) → Dec (qle qzero a) → Dec (qle qzero b) → rEq (rmul (rexp a) (rexp b)) (rexp (qadd a b))
rexp-addD a b (yes ha) (yes hb) = rexp-add-nonneg ha hb
rexp-addD a b (yes ha) (no hb) = mixed ha hb
rexp-addD a b (no ha) (yes hb) =
  rEq-trans (rmul (rexp a) (rexp b)) (rmul (rexp b) (rexp a)) (rexp (qadd a b)) (rmul-comm (rexp a) (rexp b))
    (rEq-trans (rmul (rexp b) (rexp a)) (rexp (qadd b a)) (rexp (qadd a b)) (mixed hb ha) (rexp-respects (qadd-comm b a)))
rexp-addD a b (no ha) (no hb) =
  law-L1 {rexp a} {rexp (qneg a)} {rexp b} {rexp (qneg b)} {rexp (qadd a b)} {rexp (qneg (qadd a b))}
    (rexp-recip a) (rexp-recip b) (rexp-recip (qadd a b))
    (rEq-trans (rmul (rexp (qneg a)) (rexp (qneg b))) (rexp (qadd (qneg a) (qneg b))) (rexp (qneg (qadd a b)))
      (rexp-add-nonneg (neg-nonneg-of-not {a} ha) (neg-nonneg-of-not {b} hb))
      (rexp-respects (qring (envOf qzero (a ∷ b ∷ [])) (padd (pneg (atom 0)) (pneg (atom 1))) (pneg (padd (atom 0) (atom 1))) refl)))

rexp-add : (a b : QExpr) → rEq (rmul (rexp a) (rexp b)) (rexp (qadd a b))
rexp-add a b = rexp-addD a b (qle-dec qzero a) (qle-dec qzero b)
