-- VR.Numbers.ZSlopeExp — ZSlope with exp, on VR's operational reals. Twin of ../ZTL/lean/ZSlopeExp.lean (2026-11-27).
-- Values are operational reals (exp of a rational is not rational), built as sequences (evalN, evalR); every statement
-- is "for every precision, from some index on" (Ev). value-soundE (products by approximate corners, exp by monotonicity,
-- the Lipschitz bound and ZExp.bracket-sound); slope-soundE (the exp step by E-slope — no point between a and b chosen,
-- no mean value theorem); mono-upE / mono-downE and certificate-soundE: the kernel's certificate rule, premise-free, in
-- the real order rle (not total — corner-bound-R uses reflexivity and transitivity only). Not ported: Lean's
-- nonvacuity example. Each arithmetic step is one `lin` certificate (tools/lincert.py, tools/lingen.py).
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZSlopeExp where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; s≤s; ≤-trans; ≤-suc; ≤-+-r; ≤-+-l; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.IntegersOp using (zeroI; oneI)
open import VR.Numbers.Integers using (iadd)
open import VR.Numbers.IntegersOrd using (pow2; pow2-succ; pow2-nonneg; one-le-pow2)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qsub; qclose; qeps; qeps-nonneg; qeps-le-add; qeps-zero; qeps-succ-add; qpow2-mul-eps; qofInt-le;
  qexpr-bound; qmul-abs-bound; rle; rle-refl; rle-trans; RExpr; seq; rofQ; radd; rneg; rmul; qmul-nonneg)
open import VR.Numbers.ZExp using (scale; scale-l; rexpR; eseq; tm; tm-nonneg; good-exists; tm-small; E-slope; ExpCert; bracket-sound; S-bounded; E-mono; E-lip) renaming (S to S-fn)
open import VR.Numbers.ZSlope using (Corners; mul-lo; mul-hi; qOrd; upd-other)
open import ZTL.ZCertify using (Point; Box; InBox; upd; endOf; upd-end-inbox; upd-at; cornerOn; corner; cornerOn-agrees; Tree; Accepts; Leaf;
  interval; monotone; accepts-sound)
open import VR.Meta.CRNorm
open CRN qcr using () renaming (eq-of-normC to qring)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- moving both factors by at most e ≤ 1 moves the product by at most e·(2M + 1) (|x|, |y| ≤ M)
shift-prod : {x y u v M e : QExpr} → qclose x qzero M → qclose y qzero M → qclose u qzero e → qclose v qzero e → qle e qone →
  qclose (qmul (qadd x u) (qadd y v)) (qmul x y) (qmul e (qadd (qadd M M) qone))
shift-prod {x} {y} {u} {v} {M} {e} hx hy hu hv he1 = lin (envOf qzero (x ∷ y ∷ u ∷ v ∷ M ∷ e ∷ [])) (((padd (pmul (atom 0) (atom 3)) (pneg pzero)) , (pmul (atom 4) (atom 5))) ∷ ((pneg (pmul (atom 4) (atom 5))) , (padd (pmul (atom 0) (atom 3)) (pneg pzero))) ∷ ((padd (pmul (atom 2) (atom 1)) (pneg pzero)) , (pmul (atom 5) (atom 4))) ∷ ((pneg (pmul (atom 5) (atom 4))) , (padd (pmul (atom 2) (atom 1)) (pneg pzero))) ∷ ((padd (pmul (atom 2) (atom 3)) (pneg pzero)) , (pmul (atom 5) (atom 5))) ∷ ((pneg (pmul (atom 5) (atom 5))) , (padd (pmul (atom 2) (atom 3)) (pneg pzero))) ∷ ((pmul (atom 5) (atom 5)) , (pmul (atom 5) pone)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (pmul (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) (pneg (pmul (atom 0) (atom 1)))) (pmul (atom 5) (padd (padd (atom 4) (atom 4)) pone)) ((fst p1) , (snd p1) , (fst p2) , (snd p2) , (fst p3) , (snd p3) , f , tt) refl , lin (envOf qzero (x ∷ y ∷ u ∷ v ∷ M ∷ e ∷ [])) (((padd (pmul (atom 0) (atom 3)) (pneg pzero)) , (pmul (atom 4) (atom 5))) ∷ ((pneg (pmul (atom 4) (atom 5))) , (padd (pmul (atom 0) (atom 3)) (pneg pzero))) ∷ ((padd (pmul (atom 2) (atom 1)) (pneg pzero)) , (pmul (atom 5) (atom 4))) ∷ ((pneg (pmul (atom 5) (atom 4))) , (padd (pmul (atom 2) (atom 1)) (pneg pzero))) ∷ ((padd (pmul (atom 2) (atom 3)) (pneg pzero)) , (pmul (atom 5) (atom 5))) ∷ ((pneg (pmul (atom 5) (atom 5))) , (padd (pmul (atom 2) (atom 3)) (pneg pzero))) ∷ ((pmul (atom 5) (atom 5)) , (pmul (atom 5) pone)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 5) (padd (padd (atom 4) (atom 4)) pone))) (padd (pmul (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) (pneg (pmul (atom 0) (atom 1)))) ((fst p1) , (snd p1) , (fst p2) , (snd p2) , (fst p3) , (snd p3) , f , tt) refl
  where
  p1 = qmul-abs-bound x v M e hx hv
  p2 = qmul-abs-bound u y e M hu hy
  p3 = qmul-abs-bound u v e e hu hv
  he = lin (envOf qzero (u ∷ e ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 0 pzero (atom 1) ((fst hu) , (snd hu) , tt) refl
  f = scale-l {e} {qone} {e} he1 he

-- corners of [a1, a2] × [b1, b2] between l and h; factors within e of their intervals, the ends within M:
-- the product lies in [l − e(2M+1), h + e(2M+1)]
approx-corner : {a1 a2 b1 b2 l h e M a b : QExpr} → Corners l h a1 a2 b1 b2 →
  qclose a1 qzero M → qclose a2 qzero M → qclose b1 qzero M → qclose b2 qzero M → qle qzero e → qle e qone →
  qle (qsub a1 e) a → qle a (qadd a2 e) → qle (qsub b1 e) b → qle b (qadd b2 e) →
  qle (qsub l (qmul e (qadd (qadd M M) qone))) (qmul a b) × qle (qmul a b) (qadd h (qmul e (qadd (qadd M M) qone)))
approx-corner {a1} {a2} {b1} {b2} {l} {h} {e} {M} {a} {b} hc m1 m2 m3 m4 he he1 ha1 ha2 hb1 hb2 =
  mul-lo {qsub a1 e} {qadd a2 e} {qsub b1 e} {qadd b2 e} {a} {b} {qsub l W} ha1 ha2 hb1 hb2 (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((atom 4) , (pmul (atom 0) (atom 2))) ∷ ((pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) , (padd (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 2) (pneg (atom 6)))) (pneg (pmul (atom 0) (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone)))) (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 2) (pneg (atom 6)))) ((fst (fst hc)) , (snd c11) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((atom 4) , (pmul (atom 0) (atom 3))) ∷ ((pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) , (padd (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 6))) (pneg (pmul (atom 0) (atom 3))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone)))) (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 6))) ((fst (snd (fst hc))) , (snd c12) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((atom 4) , (pmul (atom 1) (atom 2))) ∷ ((pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) , (padd (pmul (padd (atom 1) (atom 6)) (padd (atom 2) (pneg (atom 6)))) (pneg (pmul (atom 1) (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone)))) (pmul (padd (atom 1) (atom 6)) (padd (atom 2) (pneg (atom 6)))) ((fst (snd (snd (fst hc)))) , (snd c21) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((atom 4) , (pmul (atom 1) (atom 3))) ∷ ((pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) , (padd (pmul (padd (atom 1) (atom 6)) (padd (atom 3) (atom 6))) (pneg (pmul (atom 1) (atom 3))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone)))) (pmul (padd (atom 1) (atom 6)) (padd (atom 3) (atom 6))) ((snd (snd (snd (fst hc)))) , (snd c22) , tt) refl) ,
  mul-hi {qsub a1 e} {qadd a2 e} {qsub b1 e} {qadd b2 e} {a} {b} {qadd h W} ha1 ha2 hb1 hb2 (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((pmul (atom 0) (atom 2)) , (atom 5)) ∷ ((padd (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 2) (pneg (atom 6)))) (pneg (pmul (atom 0) (atom 2)))) , (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 2) (pneg (atom 6)))) (padd (atom 5) (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ((fst (snd hc)) , (fst c11) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((pmul (atom 0) (atom 3)) , (atom 5)) ∷ ((padd (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 6))) (pneg (pmul (atom 0) (atom 3)))) , (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 6))) (padd (atom 5) (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ((fst (snd (snd hc))) , (fst c12) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((pmul (atom 1) (atom 2)) , (atom 5)) ∷ ((padd (pmul (padd (atom 1) (atom 6)) (padd (atom 2) (pneg (atom 6)))) (pneg (pmul (atom 1) (atom 2)))) , (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 1) (atom 6)) (padd (atom 2) (pneg (atom 6)))) (padd (atom 5) (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ((fst (snd (snd (snd hc)))) , (fst c21) , tt) refl) (lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ l ∷ h ∷ e ∷ M ∷ [])) (((pmul (atom 1) (atom 3)) , (atom 5)) ∷ ((padd (pmul (padd (atom 1) (atom 6)) (padd (atom 3) (atom 6))) (pneg (pmul (atom 1) (atom 3)))) , (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 1) (atom 6)) (padd (atom 3) (atom 6))) (padd (atom 5) (pmul (atom 6) (padd (padd (atom 7) (atom 7)) pone))) ((snd (snd (snd (snd hc)))) , (fst c22) , tt) refl)
  where
  W = qmul e (qadd (qadd M M) qone)
  en : qclose (qneg e) qzero e
  en = lin (envOf qzero (e ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (padd (pneg (atom 0)) (pneg pzero)) (atom 0) (he , tt) refl , lin (envOf qzero (e ∷ [])) ((pzero , (atom 0)) ∷ []) (0 ∷ []) 0 0 (pneg (atom 0)) (padd (pneg (atom 0)) (pneg pzero)) (he , tt) refl
  ep : qclose e qzero e
  ep = lin (envOf qzero (e ∷ [])) ((pzero , (atom 0)) ∷ []) (0 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 0) (he , tt) refl , lin (envOf qzero (e ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 0)) (padd (atom 0) (pneg pzero)) (he , tt) refl
  c11 = shift-prod {a1} {b1} {qneg e} {qneg e} {M} {e} m1 m3 en en he1
  c12 = shift-prod {a1} {b2} {qneg e} {e} {M} {e} m1 m4 en ep he1
  c21 = shift-prod {a2} {b1} {e} {qneg e} {M} {e} m2 m3 ep en he1
  c22 = shift-prod {a2} {b2} {e} {e} {M} {e} m2 m4 ep ep he1

-- ── "eventually in [l, h], to every precision" ──────────────────────────────
Ev : (ℕ → QExpr) → QExpr → QExpr → Set
Ev x l h = (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qsub l (qeps k)) (x n) × qle (x n) (qadd h (qeps k)))

Ev-of-exact : {x : ℕ → QExpr} {l h : QExpr} (N0 : ℕ) → ((n : ℕ) → N0 ≤ n → qle l (x n) × qle (x n) h) → Ev x l h
Ev-of-exact {x} {l} {h} N0 hx k = N0 , λ n hn → let a = hx n hn ; xn = x n ; ek = qeps k ; ek0 = qeps-nonneg k in
  (lin (envOf qzero (l ∷ h ∷ xn ∷ ek ∷ [])) (((atom 0) , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (atom 2) ((fst a) , ek0 , tt) refl) , (lin (envOf qzero (l ∷ h ∷ xn ∷ ek ∷ [])) (((atom 2) , (atom 1)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 1) (atom 3)) ((snd a) , ek0 , tt) refl)

Ev-widen : {x : ℕ → QExpr} {l h l2 h2 : QExpr} → Ev x l h → qle l2 l → qle h h2 → Ev x l2 h2
Ev-widen {x} {l} {h} {l2} {h2} hv hl hh k = fst (hv k) , λ n hn → let a = snd (hv k) n hn ; xn = x n ; ek = qeps k in
  (lin (envOf qzero (l ∷ l2 ∷ xn ∷ ek ∷ [])) (((padd (atom 0) (pneg (atom 3))) , (atom 2)) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 3))) (atom 2) ((fst a) , hl , tt) refl) , (lin (envOf qzero (h ∷ h2 ∷ xn ∷ ek ∷ [])) (((atom 2) , (padd (atom 0) (atom 3))) ∷ ((atom 0) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 1) (atom 3)) ((snd a) , hh , tt) refl)

Ev-add : {x y : ℕ → QExpr} {l1 h1 l2 h2 : QExpr} → Ev x l1 h1 → Ev y l2 h2 → Ev (λ n → qadd (x n) (y n)) (qadd l1 l2) (qadd h1 h2)
Ev-add {x} {y} {l1} {h1} {l2} {h2} hx hy k = (N1 + N2) , λ n hn →
  let a = snd (hx (suc k)) n (≤-trans (≤-+-r N1 N2) hn) ; b = snd (hy (suc k)) n (≤-trans (≤-+-l N1 N2) hn)
      xn = x n ; yn = y n ; ek1 = qeps (suc k) ; ek = qeps k
      e' = qle-of-qEq (qadd ek1 ek1) ek (qeps-succ-add k) in
  (lin (envOf qzero (l1 ∷ l2 ∷ xn ∷ yn ∷ ek1 ∷ ek ∷ [])) (((padd (atom 0) (pneg (atom 4))) , (atom 2)) ∷ ((padd (atom 1) (pneg (atom 4))) , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (atom 5))) (padd (atom 2) (atom 3)) ((fst a) , (fst b) , e' , tt) refl) , (lin (envOf qzero (h1 ∷ h2 ∷ xn ∷ yn ∷ ek1 ∷ ek ∷ [])) (((atom 2) , (padd (atom 0) (atom 4))) ∷ ((atom 3) , (padd (atom 1) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 2) (atom 3)) (padd (padd (atom 0) (atom 1)) (atom 5)) ((snd a) , (snd b) , e' , tt) refl)
  where
  N1 = fst (hx (suc k)) ; N2 = fst (hy (suc k))

Ev-sub : {x y : ℕ → QExpr} {l1 h1 l2 h2 : QExpr} → Ev x l1 h1 → Ev y l2 h2 → Ev (λ n → qsub (x n) (y n)) (qsub l1 h2) (qsub h1 l2)
Ev-sub {x} {y} {l1} {h1} {l2} {h2} hx hy k = (N1 + N2) , λ n hn →
  let a = snd (hx (suc k)) n (≤-trans (≤-+-r N1 N2) hn) ; b = snd (hy (suc k)) n (≤-trans (≤-+-l N1 N2) hn)
      xn = x n ; yn = y n ; ek1 = qeps (suc k) ; ek = qeps k
      e' = qle-of-qEq (qadd ek1 ek1) ek (qeps-succ-add k) in
  (lin (envOf qzero (l1 ∷ h2 ∷ xn ∷ yn ∷ ek1 ∷ ek ∷ [])) (((padd (atom 0) (pneg (atom 4))) , (atom 2)) ∷ ((atom 3) , (padd (atom 1) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg (atom 5))) (padd (atom 2) (pneg (atom 3))) ((fst a) , (snd b) , e' , tt) refl) , (lin (envOf qzero (h1 ∷ l2 ∷ xn ∷ yn ∷ ek1 ∷ ek ∷ [])) (((atom 2) , (padd (atom 0) (atom 4))) ∷ ((padd (atom 1) (pneg (atom 4))) , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 3))) (padd (padd (atom 0) (pneg (atom 1))) (atom 5)) ((snd a) , (fst b) , e' , tt) refl)
  where
  N1 = fst (hx (suc k)) ; N2 = fst (hy (suc k))

eps-le-one : (k : ℕ) → qle (qeps k) qone
eps-le-one k = qle-trans (qeps k) (qeps 0) qone (qeps-le-add 0 k) (qle-of-qEq (qeps 0) qone qeps-zero)

-- ε_(k+B+2)·(2M + 1) ≤ ε_k when 0 ≤ M ≤ 2^B
eps-scale : {M : QExpr} {B : ℕ} → qle qzero M → qle M (qofInt (pow2 B)) → (k : ℕ) →
  qle (qmul (qeps (k + suc (suc B))) (qadd (qadd M M) qone)) (qeps k)
eps-scale {M} {B} hM0 hM k = lin (envOf qzero (M ∷ P2 ∷ eK ∷ ek ∷ [])) (((pmul (atom 2) (padd (padd (atom 0) (atom 0)) pone)) , (pmul (atom 2) (atom 1))) ∷ ((pmul (atom 1) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (atom 2) (padd (padd (atom 0) (atom 0)) pone)) (atom 3) (f , e , tt) refl
  where
  P = qofInt (pow2 B) ; P1 = qofInt (pow2 (suc B)) ; P2 = qofInt (pow2 (suc (suc B))) ; eK = qeps (k + suc (suc B)) ; ek = qeps k
  q1 : qEq P1 (qadd P P)
  q1 = qEq-trans P1 (qofInt (iadd (pow2 B) (pow2 B))) (qadd P P) (qofInt-respects (pow2 (suc B)) (iadd (pow2 B) (pow2 B)) (pow2-succ B)) (qofInt-add (pow2 B) (pow2 B))
  q2 : qEq P2 (qadd P1 P1)
  q2 = qEq-trans P2 (qofInt (iadd (pow2 (suc B)) (pow2 (suc B)))) (qadd P1 P1)
         (qofInt-respects (pow2 (suc (suc B))) (iadd (pow2 (suc B)) (pow2 (suc B))) (pow2-succ (suc B))) (qofInt-add (pow2 (suc B)) (pow2 (suc B)))
  p1 = qle-of-qEq P1 (qadd P P) q1 ; p1' = qle-of-qEq (qadd P P) P1 (qEq-symm P1 (qadd P P) q1)
  p2 = qle-of-qEq P2 (qadd P1 P1) q2 ; p2' = qle-of-qEq (qadd P1 P1) P2 (qEq-symm P2 (qadd P1 P1) q2)
  one : qle qone P
  one = qofInt-le oneI (pow2 B) (one-le-pow2 B)
  hle : qle (qadd (qadd M M) qone) P2
  hle = lin (envOf qzero (M ∷ P ∷ P1 ∷ P2 ∷ [])) (((atom 0) , (atom 1)) ∷ (pone , (atom 1)) ∷ ((atom 2) , (padd (atom 1) (atom 1))) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((atom 3) , (padd (atom 2) (atom 2))) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ []) (2 ∷ 2 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (padd (atom 0) (atom 0)) pone) (atom 3) (hM , one , p1 , p1' , p2 , p2' , tt) refl
  f = scale-l {qadd (qadd M M) qone} {P2} {eK} hle (qeps-nonneg (k + suc (suc B)))
  e = qle-of-qEq (qmul P2 eK) ek (qpow2-mul-eps (suc (suc B)) k)

-- a pre-rational bound common to four: |x| ≤ M ≤ 2^B
bound4 : (a b c d : QExpr) → Σ QExpr (λ M → Σ ℕ (λ B → qle qzero M × (qle M (qofInt (pow2 B)) ×
  (qclose a qzero M × (qclose b qzero M × (qclose c qzero M × qclose d qzero M))))))
bound4 a b c d = Mv , (B , ((lin (envOf qzero (P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (p1 , p2 , p3 , p4 , tt) refl) , ((lin (envOf qzero (P1 ∷ P2 ∷ P3 ∷ P4 ∷ PB ∷ [])) (((padd (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (pneg pzero)) , (atom 4)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (atom 4) ((fst hB) , tt) refl) , (((lin (envOf qzero (a ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4))) ((fst ha) , (snd ha) , p2 , p3 , p4 , tt) refl) , (lin (envOf qzero (a ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ (pzero , (atom 4)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (atom 0) (pneg pzero)) ((fst ha) , (snd ha) , p2 , p3 , p4 , tt) refl)) , (((lin (envOf qzero (b ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 3)) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4))) ((fst hb) , (snd hb) , p1 , p3 , p4 , tt) refl) , (lin (envOf qzero (b ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 3)) ∷ (pzero , (atom 4)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (atom 0) (pneg pzero)) ((fst hb) , (snd hb) , p1 , p3 , p4 , tt) refl)) , (((lin (envOf qzero (c ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4))) ((fst hc) , (snd hc) , p1 , p2 , p4 , tt) refl) , (lin (envOf qzero (c ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 4)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (atom 0) (pneg pzero)) ((fst hc) , (snd hc) , p1 , p2 , p4 , tt) refl)) , ((lin (envOf qzero (d ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4))) ((fst hd) , (snd hd) , p1 , p2 , p3 , tt) refl) , (lin (envOf qzero (d ∷ P1 ∷ P2 ∷ P3 ∷ P4 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 1) (atom 2)) (padd (atom 3) (atom 4)))) (padd (atom 0) (pneg pzero)) ((fst hd) , (snd hd) , p1 , p2 , p3 , tt) refl))))))))
  where
  B1 = fst (qexpr-bound a) ; ha = snd (qexpr-bound a)
  B2 = fst (qexpr-bound b) ; hb = snd (qexpr-bound b)
  B3 = fst (qexpr-bound c) ; hc = snd (qexpr-bound c)
  B4 = fst (qexpr-bound d) ; hd = snd (qexpr-bound d)
  P1 = qofInt (pow2 B1) ; P2 = qofInt (pow2 B2) ; P3 = qofInt (pow2 B3) ; P4 = qofInt (pow2 B4)
  p1 = qofInt-le zeroI (pow2 B1) (pow2-nonneg B1) ; p2 = qofInt-le zeroI (pow2 B2) (pow2-nonneg B2)
  p3 = qofInt-le zeroI (pow2 B3) (pow2-nonneg B3) ; p4 = qofInt-le zeroI (pow2 B4) (pow2-nonneg B4)
  Mv = qadd (qadd P1 P2) (qadd P3 P4)
  B = fst (qexpr-bound Mv) ; hB = snd (qexpr-bound Mv)
  PB = qofInt (pow2 B)

-- PRODUCTS: factors eventually in their intervals, the corners bracketed: the product eventually in [l, h]
Ev-mul : {x y : ℕ → QExpr} {a1 a2 b1 b2 l h : QExpr} → Ev x a1 a2 → Ev y b1 b2 → Corners l h a1 a2 b1 b2 → Ev (λ n → qmul (x n) (y n)) l h
Ev-mul {x} {y} {a1} {a2} {b1} {b2} {l} {h} hx hy hc k = (N1 + N2) , λ n hn →
  let xs = snd (hx K) n (≤-trans (≤-+-r N1 N2) hn) ; ys = snd (hy K) n (≤-trans (≤-+-l N1 N2) hn)
      xn = x n ; yn = y n
      cc = approx-corner {a1} {a2} {b1} {b2} {l} {h} {eK} {M} {xn} {yn} hc m1 m2 m3 m4 (qeps-nonneg K) (eps-le-one K)
             (fst xs) (snd xs) (fst ys) (snd ys) in
  (lin (envOf qzero (l ∷ eK ∷ M ∷ ek ∷ xn ∷ yn ∷ [])) (((padd (atom 0) (pneg (pmul (atom 1) (padd (padd (atom 2) (atom 2)) pone)))) , (pmul (atom 4) (atom 5))) ∷ ((pmul (atom 1) (padd (padd (atom 2) (atom 2)) pone)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (pmul (atom 4) (atom 5)) ((fst cc) , es , tt) refl) , (lin (envOf qzero (h ∷ eK ∷ M ∷ ek ∷ xn ∷ yn ∷ [])) (((pmul (atom 4) (atom 5)) , (padd (atom 0) (pmul (atom 1) (padd (padd (atom 2) (atom 2)) pone)))) ∷ ((pmul (atom 1) (padd (padd (atom 2) (atom 2)) pone)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (atom 4) (atom 5)) (padd (atom 0) (atom 3)) ((snd cc) , es , tt) refl)
  where
  bd = bound4 a1 a2 b1 b2
  M = fst bd ; B = fst (snd bd)
  hM0 = fst (snd (snd bd)) ; hMB = fst (snd (snd (snd bd)))
  m1 = fst (snd (snd (snd (snd bd)))) ; m2 = fst (snd (snd (snd (snd (snd bd)))))
  m3 = fst (snd (snd (snd (snd (snd (snd bd)))))) ; m4 = snd (snd (snd (snd (snd (snd (snd bd))))))
  K = k + suc (suc B)
  eK = qeps K ; ek = qeps k
  N1 = fst (hx K) ; N2 = fst (hy K)
  es = eps-scale {M} {B} hM0 hMB k

-- ── part 2: exp — the argument eventually in [lu, hu], the brackets certified at the ends: exp eventually in [El, Eh]
-- (monotone, Lipschitz on a bounded range, and ZExp.bracket-sound at lu and at hu)
Ev-exp : {x : ℕ → QExpr} {lu hu El Eh : QExpr} → Ev x lu hu → Σ QExpr (λ z → ExpCert lu El z) → Σ QExpr (λ z → ExpCert hu z Eh) →
  Ev (λ n → eseq (x n) n) El Eh
Ev-exp {x} {lu} {hu} {El} {Eh} hx cl ch k = suc (N1 + N2 + N3) , go
  where
  bl = fst (bracket-sound {lu} {El} {fst cl} (snd cl))
  bh = snd (bracket-sound {hu} {fst ch} {Eh} (snd ch))
  bd = bound4 lu hu lu hu
  M = fst bd
  hM0 = fst (snd (snd bd))
  ml = fst (snd (snd (snd (snd bd)))) ; mh = fst (snd (snd (snd (snd (snd bd)))))
  Rv = qadd M qone
  hR0 : qle qzero Rv
  hR0 = lin (envOf qzero (M ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 pzero (padd (atom 0) pone) (hM0 , tt) refl
  H = fst (S-bounded {Rv} hR0) ; hH = snd (S-bounded {Rv} hR0)
  C = fst (qexpr-bound H) ; PC = qofInt (pow2 C)
  hC : qle H PC
  hC = lin (envOf qzero (H ∷ PC ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (snd (qexpr-bound H))) , tt) refl
  K = suc k + C
  N1 = fst (hx K) ; N2 = fst (bl (suc k)) ; N3 = fst (bh (suc k))
  d = qeps K ; ek1 = qeps (suc k) ; ek = qeps k
  d0 = qeps-nonneg K ; d1 = eps-le-one K
  e2 = qle-of-qEq (qmul PC d) ek1 (qpow2-mul-eps C (suc k))
  e3 = qle-of-qEq (qadd ek1 ek1) ek (qeps-succ-add k)
  go : (n : ℕ) → suc (N1 + N2 + N3) ≤ n → qle (qsub El ek) (eseq (x n) n) × qle (eseq (x n) n) (qadd Eh ek)
  go zero ()
  go (suc n') (s≤s hn) = (lin (envOf qzero (El ∷ X ∷ Ea ∷ Elu ∷ d ∷ S ∷ PC ∷ ek1 ∷ ek ∷ [])) (((atom 2) , (atom 1)) ∷ ((padd (atom 2) (pneg (atom 3))) , (pmul (atom 4) (atom 5))) ∷ ((pneg (pmul (atom 4) (atom 5))) , (padd (atom 2) (pneg (atom 3)))) ∷ ((pmul (atom 4) (atom 5)) , (pmul (atom 4) (atom 6))) ∷ ((pmul (atom 6) (atom 4)) , (atom 7)) ∷ ((padd (atom 0) (pneg (atom 3))) , (atom 7)) ∷ ((padd (atom 7) (atom 7)) , (atom 8)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 8))) (atom 1) (m1 , L1' , L1 , s1 , e2 , g2 , e3 , tt) refl) , (lin (envOf qzero (Eh ∷ X ∷ Ehd ∷ Ehu ∷ d ∷ S ∷ PC ∷ ek1 ∷ ek ∷ [])) (((atom 1) , (atom 2)) ∷ ((padd (atom 2) (pneg (atom 3))) , (pmul (atom 4) (atom 5))) ∷ ((pmul (atom 4) (atom 5)) , (pmul (atom 4) (atom 6))) ∷ ((pmul (atom 6) (atom 4)) , (atom 7)) ∷ ((padd (atom 3) (pneg (atom 0))) , (atom 7)) ∷ ((padd (atom 7) (atom 7)) , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 8)) (m2 , L2 , s1 , e2 , g3 , e3 , tt) refl)
    where
    n = suc n'
    X = eseq (x n) n ; Elu = eseq lu n ; Ehu = eseq hu n ; Ea = eseq (qsub lu d) n ; Ehd = eseq (qadd hu d) n ; S = S-fn Rv n
    xs = snd (hx K) n (≤-trans (≤-+-r N1 N2) (≤-trans (≤-+-r (N1 + N2) N3) (≤-trans hn ≤-suc)))
    g2 = snd (bl (suc k)) n (≤-trans (≤-+-l N1 N2) (≤-trans (≤-+-r (N1 + N2) N3) (≤-trans hn ≤-suc)))
    g3 = snd (bh (suc k)) n (≤-trans (≤-+-l (N1 + N2) N3) (≤-trans hn ≤-suc))
    rl : qclose (qsub lu d) qzero Rv
    rl = (lin (envOf qzero (lu ∷ M ∷ d ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 1 (padd (padd (atom 0) (pneg (atom 2))) (pneg pzero)) (padd (atom 1) pone) ((fst ml) , d0 , d1 , tt) refl) , (lin (envOf qzero (lu ∷ M ∷ d ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 1) pone)) (padd (padd (atom 0) (pneg (atom 2))) (pneg pzero)) ((snd ml) , d0 , d1 , tt) refl)
    rl' : qclose lu qzero Rv
    rl' = (lin (envOf qzero (lu ∷ M ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (atom 1) pone) ((fst ml) , tt) refl) , (lin (envOf qzero (lu ∷ M ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (atom 0) (pneg pzero)) ((snd ml) , tt) refl)
    rh : qclose (qadd hu d) qzero Rv
    rh = (lin (envOf qzero (hu ∷ M ∷ d ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 2)) (pneg pzero)) (padd (atom 1) pone) ((fst mh) , d0 , d1 , tt) refl) , (lin (envOf qzero (hu ∷ M ∷ d ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (padd (atom 0) (atom 2)) (pneg pzero)) ((snd mh) , d0 , d1 , tt) refl)
    rh' : qclose hu qzero Rv
    rh' = (lin (envOf qzero (hu ∷ M ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (atom 1) pone) ((fst mh) , tt) refl) , (lin (envOf qzero (hu ∷ M ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (atom 0) (pneg pzero)) ((snd mh) , tt) refl)
    dl : qclose (qsub lu d) lu d
    dl = (lin (envOf qzero (lu ∷ d ∷ [])) ((pzero , (atom 1)) ∷ []) (2 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg (atom 0))) (atom 1) (d0 , tt) refl) , (lin (envOf qzero (lu ∷ d ∷ [])) ((pzero , (atom 1)) ∷ []) (0 ∷ []) 0 0 (pneg (atom 1)) (padd (padd (atom 0) (pneg (atom 1))) (pneg (atom 0))) (d0 , tt) refl)
    dh : qclose (qadd hu d) hu d
    dh = (lin (envOf qzero (hu ∷ d ∷ [])) ((pzero , (atom 1)) ∷ []) (0 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) (d0 , tt) refl) , (lin (envOf qzero (hu ∷ d ∷ [])) ((pzero , (atom 1)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 1)) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (d0 , tt) refl)
    m1 = E-mono {qsub lu d} {x n} (fst xs) n'
    m2 = E-mono {x n} {qadd hu d} (snd xs) n'
    L1' = fst (E-lip {qsub lu d} {lu} {Rv} {d} rl rl' dl n')
    L1 = snd (E-lip {qsub lu d} {lu} {Rv} {d} rl rl' dl n')
    L2 = fst (E-lip {qadd hu d} {hu} {Rv} {d} rh rh' dh n')
    s1 = scale-l {S} {PC} {d} (qle-trans S H PC (hH n) hC) d0

-- ── part 3: the grammar with exp, its value as an operational real ──────────
data F : Set where
  fc : QExpr → F
  fv : ℕ → F
  fadd fsub fmul : F → F → F
  fexp : F → F

-- the n-th rational approximant of the value
evalN : ℕ → Point QExpr → F → QExpr
evalN n p (fc c) = c
evalN n p (fv i) = p i
evalN n p (fadd u v) = qadd (evalN n p u) (evalN n p v)
evalN n p (fsub u v) = qsub (evalN n p u) (evalN n p v)
evalN n p (fmul u v) = qmul (evalN n p u) (evalN n p v)
evalN n p (fexp u) = eseq (evalN n p u) n

-- the value, an operational real (each constructor's sequence is evalN's)
evalR : Point QExpr → F → RExpr
evalR p (fc c) = rofQ c
evalR p (fv i) = rofQ (p i)
evalR p (fadd u v) = radd (evalR p u) (evalR p v)
evalR p (fsub u v) = radd (evalR p u) (rneg (evalR p v))
evalR p (fmul u v) = rmul (evalR p u) (evalR p v)
evalR p (fexp u) = rexpR (evalR p u)

evalR-seq : (p : Point QExpr) (n : ℕ) (e : F) → seq (evalR p e) n ≡ evalN n p e
evalR-seq p n (fc c) = refl
evalR-seq p n (fv i) = refl
evalR-seq p n (fadd u v) = cong₂ qadd (evalR-seq p n u) (evalR-seq p n v)
evalR-seq p n (fsub u v) = cong₂ (λ a b → qadd a (qneg b)) (evalR-seq p n u) (evalR-seq p n v)
evalR-seq p n (fmul u v) = cong₂ qmul (evalR-seq p n u) (evalR-seq p n v)
evalR-seq p n (fexp u) = cong (λ z → eseq z n) (evalR-seq p n u)

-- what the kernel checks of a value reading, now with exp: the argument's reading [lu, hu], and its own exp
-- brackets certified at the two ends (ExpCert, the rule zexpcert.py applies)
data VReadE (B : Box QExpr) : F → QExpr → QExpr → Set where
  r-const : {c l h : QExpr} → qle l c → qle c h → VReadE B (fc c) l h
  r-var : {i : ℕ} {l h : QExpr} → qle l (fst (B i)) → qle (snd (B i)) h → VReadE B (fv i) l h
  r-add : {u v : F} {l1 h1 l2 h2 l h : QExpr} → VReadE B u l1 h1 → VReadE B v l2 h2 →
    qle l (qadd l1 l2) → qle (qadd h1 h2) h → VReadE B (fadd u v) l h
  r-sub : {u v : F} {l1 h1 l2 h2 l h : QExpr} → VReadE B u l1 h1 → VReadE B v l2 h2 →
    qle l (qsub l1 h2) → qle (qsub h1 l2) h → VReadE B (fsub u v) l h
  r-mul : {u v : F} {l1 h1 l2 h2 l h : QExpr} → VReadE B u l1 h1 → VReadE B v l2 h2 →
    Corners l h l1 h1 l2 h2 → VReadE B (fmul u v) l h
  r-exp : {u : F} {lu hu El Eh : QExpr} → VReadE B u lu hu →
    Σ QExpr (λ z → ExpCert lu El z) → Σ QExpr (λ z → ExpCert hu z Eh) → VReadE B (fexp u) El Eh

-- THE VALUE READING IS SOUND: eventually in [l, h], to every precision
value-soundE : {B : Box QExpr} {p : Point QExpr} → InBox qOrd B p → {e : F} {l h : QExpr} → VReadE B e l h → Ev (λ n → evalN n p e) l h
value-soundE hp (r-const {c} {l} {h} h1 h2) = Ev-of-exact {λ _ → c} {l} {h} 0 (λ _ _ → h1 , h2)
value-soundE {B} {p} hp (r-var {i} {l} {h} h1 h2) =
  Ev-of-exact {λ _ → p i} {l} {h} 0 (λ _ _ → qle-trans l (fst (B i)) (p i) h1 (fst (hp i)) , qle-trans (p i) (snd (B i)) h (snd (hp i)) h2)
value-soundE {B} {p} hp (r-add {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) =
  Ev-widen {λ n → qadd (evalN n p u) (evalN n p v)} {qadd l1 l2} {qadd h1 h2} {l} {h}
    (Ev-add {λ n → evalN n p u} {λ n → evalN n p v} {l1} {h1} {l2} {h2} (value-soundE {B} {p} hp r1) (value-soundE {B} {p} hp r2)) hl hh
value-soundE {B} {p} hp (r-sub {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) =
  Ev-widen {λ n → qsub (evalN n p u) (evalN n p v)} {qsub l1 h2} {qsub h1 l2} {l} {h}
    (Ev-sub {λ n → evalN n p u} {λ n → evalN n p v} {l1} {h1} {l2} {h2} (value-soundE {B} {p} hp r1) (value-soundE {B} {p} hp r2)) hl hh
value-soundE {B} {p} hp (r-mul {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hc) =
  Ev-mul {λ n → evalN n p u} {λ n → evalN n p v} {l1} {h1} {l2} {h2} {l} {h} (value-soundE {B} {p} hp r1) (value-soundE {B} {p} hp r2) hc
value-soundE {B} {p} hp (r-exp {u} {lu} {hu} {El} {Eh} r cl ch) =
  Ev-exp {λ n → evalN n p u} {lu} {hu} {El} {Eh} (value-soundE {B} {p} hp r) cl ch

Ev-congr : {x y : ℕ → QExpr} {l h : QExpr} → ((n : ℕ) → qEq (x n) (y n)) → Ev x l h → Ev y l h
Ev-congr {x} {y} {l} {h} e hx k = fst (hx k) , λ n hn →
  qle-respects (qsub l (qeps k)) (qsub l (qeps k)) (x n) (y n) (qEq-refl (qsub l (qeps k))) (e n) (fst (snd (hx k) n hn)) ,
  qle-respects (x n) (y n) (qadd h (qeps k)) (qadd h (qeps k)) (e n) (qEq-refl (qadd h (qeps k))) (snd (snd (hx k) n hn))

-- corners scaled by d ≥ 0 in the second factor
corners-scale : {m M a1 a2 b1 b2 d : QExpr} → Corners m M a1 a2 b1 b2 → qle qzero d → Corners (qmul m d) (qmul M d) a1 a2 (qmul b1 d) (qmul b2 d)
corners-scale {m} {M} {a1} {a2} {b1} {b2} {d} hc hd =
  (lo a1 b1 (fst (fst hc)) , (lo a1 b2 (fst (snd (fst hc))) , (lo a2 b1 (fst (snd (snd (fst hc)))) , lo a2 b2 (snd (snd (snd (fst hc))))))) ,
  (hi a1 b1 (fst (snd hc)) , (hi a1 b2 (fst (snd (snd hc))) , (hi a2 b1 (fst (snd (snd (snd hc)))) , hi a2 b2 (snd (snd (snd (snd hc)))))))
  where
  lo : (x y : QExpr) → qle m (qmul x y) → qle (qmul m d) (qmul x (qmul y d))
  lo x y h = qle-respects (qmul m d) (qmul m d) (qmul (qmul x y) d) (qmul x (qmul y d)) (qEq-refl (qmul m d)) (qmul-assoc x y d) (scale {m} {qmul x y} {d} h hd)
  hi : (x y : QExpr) → qle (qmul x y) M → qle (qmul x (qmul y d)) (qmul M d)
  hi x y h = qle-respects (qmul (qmul x y) d) (qmul x (qmul y d)) (qmul M d) (qmul M d) (qmul-assoc x y d) (qEq-refl (qmul M d)) (scale {qmul x y} {M} {d} h hd)


-- THE exp STEP. The argument's approximants at the two points, a_n and b_n, eventually in [lu, hu]; the exp values
-- eventually in [El, Eh]; the argument's difference eventually in [t1, t2]; the corners of [El, Eh] × [t1, t2] between
-- m and M. Then the difference of the exp values is eventually in [m, M]. At each index E-slope writes it between
-- σ·(b − a) for two slopes σ near [El, Eh] — no point between a and b is chosen.
Ev-exp-slope : {a b : ℕ → QExpr} {lu hu El Eh t1 t2 m M : QExpr} → Ev a lu hu → Ev b lu hu →
  Ev (λ n → eseq (a n) n) El Eh → Ev (λ n → eseq (b n) n) El Eh → Ev (λ n → qsub (b n) (a n)) t1 t2 → Corners m M El Eh t1 t2 →
  Ev (λ n → qsub (eseq (b n) n) (eseq (a n) n)) m M
Ev-exp-slope {a} {b} {lu} {hu} {El} {Eh} {t1} {t2} {m} {M} ha hb Ea Eb hΔ hc k = suc S6 , go
  where
  bd1 = bound4 El Eh t1 t2
  Mc = fst bd1 ; B = fst (snd bd1) ; hM0 = fst (snd (snd bd1)) ; hMB = fst (snd (snd (snd bd1)))
  c1 = fst (snd (snd (snd (snd bd1)))) ; c2 = fst (snd (snd (snd (snd (snd bd1)))))
  c3 = fst (snd (snd (snd (snd (snd (snd bd1)))))) ; c4 = snd (snd (snd (snd (snd (snd (snd bd1))))))
  bd2 = bound4 lu hu lu hu
  Mu = fst bd2 ; hMu0 = fst (snd (snd bd2))
  mlu = fst (snd (snd (snd (snd bd2)))) ; mhu = fst (snd (snd (snd (snd (snd bd2)))))
  Rv = qadd Mu qone
  hR0 : qle qzero Rv
  hR0 = lin (envOf qzero (Mu ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 pzero (padd (atom 0) pone) (hMu0 , tt) refl
  KB = k + suc (suc B) ; K1 = suc KB
  Kg = fst (good-exists Rv) ; hg = snd (good-exists Rv)
  ts = tm-small {Rv} hR0 {Kg} hg K1
  Nt = fst ts ; hNt = snd (snd ts)
  Na = fst (ha 0) ; Nb = fst (hb 0) ; Nea = fst (Ea K1) ; Neb = fst (Eb K1) ; Nd = fst (hΔ KB)
  S6 = Nt + Na + Nb + Nea + Neb + Nd
  eKB = qeps KB ; eK1 = qeps K1 ; ek = qeps k ; e0 = qeps 0
  eE = qeps-nonneg KB ; e1 = eps-le-one KB ; eK10 = qeps-nonneg K1
  ee = qle-of-qEq (qadd eK1 eK1) eKB (qeps-succ-add KB)
  e00 = qle-of-qEq e0 qone qeps-zero
  es = eps-scale {Mc} {B} hM0 hMB k
  go : (n : ℕ) → suc S6 ≤ n →
    qle (qsub m ek) (qsub (eseq (b n) n) (eseq (a n) n)) × qle (qsub (eseq (b n) n) (eseq (a n) n)) (qadd M ek)
  go zero ()
  go (suc n') (s≤s hn) = fin (qle-total A Bn)
    where
    n = suc n'
    up : {X : ℕ} → X ≤ S6 → X ≤ n
    up h = ≤-trans h (≤-trans hn ≤-suc)
    A = a n ; Bn = b n ; Ea' = eseq A n ; Eb' = eseq Bn n ; t = tm Rv n'
    a12 = snd (ha 0) n (up (≤-trans (≤-+-l Nt Na) (≤-trans (≤-+-r (Nt + Na) Nb) (≤-trans (≤-+-r _ Nea) (≤-trans (≤-+-r _ Neb) (≤-+-r _ Nd))))))
    b12 = snd (hb 0) n (up (≤-trans (≤-+-l (Nt + Na) Nb) (≤-trans (≤-+-r _ Nea) (≤-trans (≤-+-r _ Neb) (≤-+-r _ Nd)))))
    ea = snd (Ea K1) n (up (≤-trans (≤-+-l (Nt + Na + Nb) Nea) (≤-trans (≤-+-r _ Neb) (≤-+-r _ Nd))))
    eb = snd (Eb K1) n (up (≤-trans (≤-+-l (Nt + Na + Nb + Nea) Neb) (≤-+-r _ Nd)))
    d12 = snd (hΔ KB) n (up (≤-+-l (Nt + Na + Nb + Nea + Neb) Nd))
    hT = hNt n' (≤-trans (≤-trans (≤-+-r Nt Na) (≤-trans (≤-+-r (Nt + Na) Nb) (≤-trans (≤-+-r _ Nea) (≤-trans (≤-+-r _ Neb) (≤-+-r _ Nd))))) hn)
    t0 = tm-nonneg hR0 n'
    aR : qclose A qzero Rv
    aR = let lu' = lu in (lin (envOf qzero (A ∷ lu ∷ hu ∷ Mu ∷ e0 ∷ [])) (((atom 0) , (padd (atom 2) (atom 4))) ∷ ((padd (atom 2) (pneg pzero)) , (atom 3)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (atom 3) pone) ((snd a12) , (fst mhu) , e00 , tt) refl) , (lin (envOf qzero (A ∷ lu ∷ hu ∷ Mu ∷ e0 ∷ [])) (((padd (atom 1) (pneg (atom 4))) , (atom 0)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg pzero))) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 3) pone)) (padd (atom 0) (pneg pzero)) ((fst a12) , (snd mlu) , e00 , tt) refl)
    bR : qclose Bn qzero Rv
    bR = (lin (envOf qzero (Bn ∷ lu ∷ hu ∷ Mu ∷ e0 ∷ [])) (((atom 0) , (padd (atom 2) (atom 4))) ∷ ((padd (atom 2) (pneg pzero)) , (atom 3)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (padd (atom 3) pone) ((snd b12) , (fst mhu) , e00 , tt) refl) , (lin (envOf qzero (Bn ∷ lu ∷ hu ∷ Mu ∷ e0 ∷ [])) (((padd (atom 1) (pneg (atom 4))) , (atom 0)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg pzero))) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 3) pone)) (padd (atom 0) (pneg pzero)) ((fst b12) , (snd mlu) , e00 , tt) refl)
    fin : (qle A Bn ⊎ qle Bn A) → qle (qsub m ek) (qsub Eb' Ea') × qle (qsub Eb' Ea') (qadd M ek)
    fin (inl hab) = (lin (envOf qzero (A ∷ Bn ∷ Ea' ∷ Eb' ∷ t ∷ m ∷ Mc ∷ eKB ∷ ek ∷ [])) (((pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 2) (pneg (atom 4)))) , (padd (atom 3) (pneg (atom 2)))) ∷ ((padd (atom 5) (pneg (pmul (atom 7) (padd (padd (atom 6) (atom 6)) pone)))) , (pmul (padd (atom 2) (pneg (atom 4))) (padd (atom 1) (pneg (atom 0))))) ∷ ((pmul (atom 7) (padd (padd (atom 6) (atom 6)) pone)) , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 5) (pneg (atom 8))) (padd (atom 3) (pneg (atom 2))) (L , (fst p1) , es , tt) refl) , (lin (envOf qzero (A ∷ Bn ∷ Ea' ∷ Eb' ∷ M ∷ Mc ∷ eKB ∷ ek ∷ [])) (((padd (atom 3) (pneg (atom 2))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 3))) ∷ ((pmul (atom 3) (padd (atom 1) (pneg (atom 0)))) , (padd (atom 4) (pmul (atom 6) (padd (padd (atom 5) (atom 5)) pone)))) ∷ ((pmul (atom 6) (padd (padd (atom 5) (atom 5)) pone)) , (atom 7)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 2))) (padd (atom 4) (atom 7)) (U , (snd p2) , es , tt) refl)
      where
      L = fst (E-slope {A} {Bn} {Rv} hab aR bR n')
      U = snd (E-slope {A} {Bn} {Rv} hab aR bR n')
      ex = ea
      p1 = approx-corner {El} {Eh} {t1} {t2} {m} {M} {eKB} {Mc} {qsub Ea' t} {qsub Bn A} hc c1 c2 c3 c4 eE e1
             (lin (envOf qzero (El ∷ Ea' ∷ t ∷ eK1 ∷ eKB ∷ [])) (((padd (atom 0) (pneg (atom 3))) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 4))) (padd (atom 1) (pneg (atom 2))) ((fst ex) , hT , t0 , ee , tt) refl) (lin (envOf qzero (Eh ∷ Ea' ∷ t ∷ eK1 ∷ eKB ∷ [])) (((atom 1) , (padd (atom 0) (atom 3))) ∷ (pzero , (atom 2)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 2))) (padd (atom 0) (atom 4)) ((snd ex) , t0 , ee , eK10 , tt) refl) (fst d12) (snd d12)
      p2 = approx-corner {El} {Eh} {t1} {t2} {m} {M} {eKB} {Mc} {Eb'} {qsub Bn A} hc c1 c2 c3 c4 eE e1
             (lin (envOf qzero (El ∷ Eb' ∷ eK1 ∷ eKB ∷ [])) (((padd (atom 0) (pneg (atom 2))) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (atom 1) ((fst eb) , ee , eK10 , tt) refl) (lin (envOf qzero (Eh ∷ Eb' ∷ eK1 ∷ eKB ∷ [])) (((atom 1) , (padd (atom 0) (atom 2))) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 3)) ((snd eb) , ee , eK10 , tt) refl) (fst d12) (snd d12)
    fin (inr hba) = (lin (envOf qzero (A ∷ Bn ∷ Ea' ∷ Eb' ∷ m ∷ Mc ∷ eKB ∷ ek ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (pmul (padd (atom 0) (pneg (atom 1))) (atom 2))) ∷ ((padd (atom 4) (pneg (pmul (atom 6) (padd (padd (atom 5) (atom 5)) pone)))) , (pmul (atom 2) (padd (atom 1) (pneg (atom 0))))) ∷ ((pmul (atom 6) (padd (padd (atom 5) (atom 5)) pone)) , (atom 7)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (atom 7))) (padd (atom 3) (pneg (atom 2))) (U , (fst p1) , es , tt) refl) , (lin (envOf qzero (A ∷ Bn ∷ Ea' ∷ Eb' ∷ t ∷ M ∷ Mc ∷ eKB ∷ ek ∷ [])) (((pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 2) (pneg (atom 3)))) ∷ ((pmul (padd (atom 3) (pneg (atom 4))) (padd (atom 1) (pneg (atom 0)))) , (padd (atom 5) (pmul (atom 7) (padd (padd (atom 6) (atom 6)) pone)))) ∷ ((pmul (atom 7) (padd (padd (atom 6) (atom 6)) pone)) , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 2))) (padd (atom 5) (atom 8)) (L , (snd p2) , es , tt) refl)
      where
      L = fst (E-slope {Bn} {A} {Rv} hba bR aR n')
      U = snd (E-slope {Bn} {A} {Rv} hba bR aR n')
      ex = eb
      p1 = approx-corner {El} {Eh} {t1} {t2} {m} {M} {eKB} {Mc} {Ea'} {qsub Bn A} hc c1 c2 c3 c4 eE e1
             (lin (envOf qzero (El ∷ Ea' ∷ eK1 ∷ eKB ∷ [])) (((padd (atom 0) (pneg (atom 2))) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (atom 1) ((fst ea) , ee , eK10 , tt) refl) (lin (envOf qzero (Eh ∷ Ea' ∷ eK1 ∷ eKB ∷ [])) (((atom 1) , (padd (atom 0) (atom 2))) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 3)) ((snd ea) , ee , eK10 , tt) refl) (fst d12) (snd d12)
      p2 = approx-corner {El} {Eh} {t1} {t2} {m} {M} {eKB} {Mc} {qsub Eb' t} {qsub Bn A} hc c1 c2 c3 c4 eE e1
             (lin (envOf qzero (El ∷ Eb' ∷ t ∷ eK1 ∷ eKB ∷ [])) (((padd (atom 0) (pneg (atom 3))) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 4))) (padd (atom 1) (pneg (atom 2))) ((fst ex) , hT , t0 , ee , tt) refl) (lin (envOf qzero (Eh ∷ Eb' ∷ t ∷ eK1 ∷ eKB ∷ [])) (((atom 1) , (padd (atom 0) (atom 3))) ∷ (pzero , (atom 2)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 2))) (padd (atom 0) (atom 4)) ((snd ex) , t0 , ee , eK10 , tt) refl) (fst d12) (snd d12)

-- ── part 5: the derivative reading with exp, the slope, monotone, the certificate rule on the reals ──
-- (e^u)' = e^u · u', the exp interval being the value reading's (brackets certified at the argument's ends)
data DReadE (B : Box QExpr) (i : ℕ) : F → QExpr → QExpr → Set where
  e-const : {c l h : QExpr} → qle l qzero → qle qzero h → DReadE B i (fc c) l h
  e-self : {l h : QExpr} → qle l qone → qle qone h → DReadE B i (fv i) l h
  e-other : {j : ℕ} {l h : QExpr} → ¬ (j ≡ i) → qle l qzero → qle qzero h → DReadE B i (fv j) l h
  e-add : {u v : F} {l1 h1 l2 h2 l h : QExpr} → DReadE B i u l1 h1 → DReadE B i v l2 h2 →
    qle l (qadd l1 l2) → qle (qadd h1 h2) h → DReadE B i (fadd u v) l h
  e-sub : {u v : F} {l1 h1 l2 h2 l h : QExpr} → DReadE B i u l1 h1 → DReadE B i v l2 h2 →
    qle l (qsub l1 h2) → qle (qsub h1 l2) h → DReadE B i (fsub u v) l h
  e-mul : {u v : F} {lu hu lv hv du1 du2 dv1 dv2 m1 M1 m2 M2 l h : QExpr} →
    VReadE B u lu hu → VReadE B v lv hv → DReadE B i u du1 du2 → DReadE B i v dv1 dv2 →
    Corners m1 M1 lu hu dv1 dv2 → Corners m2 M2 lv hv du1 du2 →
    qle l (qadd m1 m2) → qle (qadd M1 M2) h → DReadE B i (fmul u v) l h
  e-exp : {u : F} {lu hu El Eh du1 du2 m M l h : QExpr} →
    VReadE B u lu hu → Σ QExpr (λ z → ExpCert lu El z) → Σ QExpr (λ z → ExpCert hu z Eh) → DReadE B i u du1 du2 →
    Corners m M El Eh du1 du2 → qle l m → qle M h → DReadE B i (fexp u) l h

-- THE SLOPE, WITH exp: two points of the piece differing only in i by d ≥ 0 — the difference of the values is eventually
-- in [l·d, h·d], to every precision
slope-soundE : {B : Box QExpr} {i : ℕ} {p p' : Point QExpr} → InBox qOrd B p → InBox qOrd B p' → ((j : ℕ) → ¬ (j ≡ i) → p' j ≡ p j) →
  qle qzero (qsub (p' i) (p i)) → {e : F} {l h : QExpr} → DReadE B i e l h →
  Ev (λ n → qsub (evalN n p' e) (evalN n p e)) (qmul l (qsub (p' i) (p i))) (qmul h (qsub (p' i) (p i)))
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-const {c} {l} {h} hl hh) =
  Ev-of-exact {λ _ → qsub c c} {qmul l (qsub (p' i) (p i))} {qmul h (qsub (p' i) (p i))} 0 (λ _ _ → (lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (pneg (atom 0)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (atom 2) (pneg (atom 2))) (f1 , tt) refl) , (lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 2))) (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (f2 , tt) refl))
  where
  Pp = p' i ; P = p i
  f1 = qmul-nonneg (qneg l) (qsub Pp P) (lin (envOf qzero (l ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (hl , tt) refl) hd
  f2 = qmul-nonneg h (qsub Pp P) hh hd
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-self {l} {h} hl hh) =
  Ev-of-exact {λ _ → qsub (p' i) (p i)} {qmul l (qsub (p' i) (p i))} {qmul h (qsub (p' i) (p i))} 0 (λ _ _ → (lin (envOf qzero (l ∷ h ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (padd pone (pneg (atom 0))) (padd (atom 2) (pneg (atom 3))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 2) (pneg (atom 3)))) (padd (atom 2) (pneg (atom 3))) (f1 , tt) refl) , (lin (envOf qzero (l ∷ h ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg pone)) (padd (atom 2) (pneg (atom 3))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 3))) (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (f2 , tt) refl))
  where
  Pp = p' i ; P = p i
  f1 = qmul-nonneg (qsub qone l) (qsub Pp P) (lin (envOf qzero (l ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) (hl , tt) refl) hd
  f2 = qmul-nonneg (qsub h qone) (qsub Pp P) (lin (envOf qzero (h ∷ [])) ((pone , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg pone)) (hh , tt) refl) hd
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-other {j} {l} {h} hj hl hh) =
  subst (λ z → Ev (λ _ → qsub z (p j)) (qmul l (qsub (p' i) (p i))) (qmul h (qsub (p' i) (p i)))) (sym (hfix j hj))
    (Ev-of-exact {λ _ → qsub (p j) (p j)} {qmul l (qsub (p' i) (p i))} {qmul h (qsub (p' i) (p i))} 0 (λ _ _ → (lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (pneg (atom 0)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (atom 2) (pneg (atom 2))) (f1 , tt) refl) , (lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 2))) (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (f2 , tt) refl)))
  where
  Pp = p' i ; P = p i ; c = p j
  f1 = qmul-nonneg (qneg l) (qsub Pp P) (lin (envOf qzero (l ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (hl , tt) refl) hd
  f2 = qmul-nonneg h (qsub Pp P) hh hd
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-add {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) =
  Ev-widen {X} {qadd (qmul l1 D) (qmul l2 D)} {qadd (qmul h1 D) (qmul h2 D)} {qmul l D} {qmul h D}
    (Ev-congr {λ n → qadd (dU n) (dV n)} {X} {qadd (qmul l1 D) (qmul l2 D)} {qadd (qmul h1 D) (qmul h2 D)} rg (Ev-add {dU} {dV} {qmul l1 D} {qmul h1 D} {qmul l2 D} {qmul h2 D} ih1 ih2))
    (lin (envOf qzero (l ∷ l1 ∷ l2 ∷ Pp ∷ P ∷ [])) (((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) (s1 , tt) refl) (lin (envOf qzero (h ∷ h1 ∷ h2 ∷ Pp ∷ P ∷ [])) (((pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (s2 , tt) refl)
  where
  Pp = p' i ; P = p i ; D = qsub Pp P
  dU = λ n → qsub (evalN n p' u) (evalN n p u) ; dV = λ n → qsub (evalN n p' v) (evalN n p v)
  X = λ n → qsub (evalN n p' (fadd u v)) (evalN n p (fadd u v))
  ih1 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r2
  s1 = scale {l} {qadd l1 l2} {D} hl hd ; s2 = scale {qadd h1 h2} {h} {D} hh hd
  rg : (n : ℕ) → qEq (qadd (dU n) (dV n)) (X n)
  rg n = qring (envOf qzero (evalN n p' u ∷ evalN n p u ∷ evalN n p' v ∷ evalN n p v ∷ []))
    (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))) (padd (padd (atom 0) (atom 2)) (pneg (padd (atom 1) (atom 3)))) refl
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-sub {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) =
  Ev-widen {X} {qsub (qmul l1 D) (qmul h2 D)} {qsub (qmul h1 D) (qmul l2 D)} {qmul l D} {qmul h D}
    (Ev-congr {λ n → qsub (dU n) (dV n)} {X} {qsub (qmul l1 D) (qmul h2 D)} {qsub (qmul h1 D) (qmul l2 D)} rg (Ev-sub {dU} {dV} {qmul l1 D} {qmul h1 D} {qmul l2 D} {qmul h2 D} ih1 ih2))
    (lin (envOf qzero (l ∷ l1 ∷ h2 ∷ Pp ∷ P ∷ [])) (((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pneg (pmul (atom 2) (padd (atom 3) (pneg (atom 4)))))) (s1 , tt) refl) (lin (envOf qzero (h ∷ h1 ∷ l2 ∷ Pp ∷ P ∷ [])) (((pmul (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pneg (pmul (atom 2) (padd (atom 3) (pneg (atom 4)))))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (s2 , tt) refl)
  where
  Pp = p' i ; P = p i ; D = qsub Pp P
  dU = λ n → qsub (evalN n p' u) (evalN n p u) ; dV = λ n → qsub (evalN n p' v) (evalN n p v)
  X = λ n → qsub (evalN n p' (fsub u v)) (evalN n p (fsub u v))
  ih1 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r2
  s1 = scale {l} {qsub l1 h2} {D} hl hd ; s2 = scale {qsub h1 l2} {h} {D} hh hd
  rg : (n : ℕ) → qEq (qsub (dU n) (dV n)) (X n)
  rg n = qring (envOf qzero (evalN n p' u ∷ evalN n p u ∷ evalN n p' v ∷ evalN n p v ∷ []))
    (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 2) (pneg (atom 3))))) (padd (padd (atom 0) (pneg (atom 2))) (pneg (padd (atom 1) (pneg (atom 3))))) refl
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd
  (e-mul {u} {v} {lu} {hu} {lv} {hv} {du1} {du2} {dv1} {dv2} {m1} {M1} {m2} {M2} {l} {h} ru rv r1 r2 c1 c2 hl hh) =
  Ev-widen {X} {qadd (qmul m1 D) (qmul m2 D)} {qadd (qmul M1 D) (qmul M2 D)} {qmul l D} {qmul h D}
    (Ev-congr {λ n → qadd (qmul (evalN n p' u) (dV n)) (qmul (evalN n p v) (dU n))} {X} {qadd (qmul m1 D) (qmul m2 D)} {qadd (qmul M1 D) (qmul M2 D)} rg
      (Ev-add {λ n → qmul (evalN n p' u) (dV n)} {λ n → qmul (evalN n p v) (dU n)} {qmul m1 D} {qmul M1 D} {qmul m2 D} {qmul M2 D} Av Bv))
    (lin (envOf qzero (l ∷ m1 ∷ m2 ∷ Pp ∷ P ∷ [])) (((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) (s1 , tt) refl) (lin (envOf qzero (h ∷ M1 ∷ M2 ∷ Pp ∷ P ∷ [])) (((pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (s2 , tt) refl)
  where
  Pp = p' i ; P = p i ; D = qsub Pp P
  dU = λ n → qsub (evalN n p' u) (evalN n p u) ; dV = λ n → qsub (evalN n p' v) (evalN n p v)
  X = λ n → qsub (evalN n p' (fmul u v)) (evalN n p (fmul u v))
  ih1 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r2
  Av = Ev-mul {λ n → evalN n p' u} {dV} {lu} {hu} {qmul dv1 D} {qmul dv2 D} {qmul m1 D} {qmul M1 D}
         (value-soundE {B} {p'} hp' ru) ih2 (corners-scale {m1} {M1} {lu} {hu} {dv1} {dv2} {D} c1 hd)
  Bv = Ev-mul {λ n → evalN n p v} {dU} {lv} {hv} {qmul du1 D} {qmul du2 D} {qmul m2 D} {qmul M2 D}
         (value-soundE {B} {p} hp rv) ih1 (corners-scale {m2} {M2} {lv} {hv} {du1} {du2} {D} c2 hd)
  s1 = scale {l} {qadd m1 m2} {D} hl hd ; s2 = scale {qadd M1 M2} {h} {D} hh hd
  rg : (n : ℕ) → qEq (qadd (qmul (evalN n p' u) (dV n)) (qmul (evalN n p v) (dU n))) (X n)
  rg n = qring (envOf qzero (evalN n p' u ∷ evalN n p u ∷ evalN n p' v ∷ evalN n p v ∷ []))
    (padd (pmul (atom 0) (padd (atom 2) (pneg (atom 3)))) (pmul (atom 3) (padd (atom 0) (pneg (atom 1)))))
    (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 3)))) refl
slope-soundE {B} {i} {p} {p'} hp hp' hfix hd (e-exp {u} {lu} {hu} {El} {Eh} {du1} {du2} {m} {M} {l} {h} ru cl ch r hc hl hh) =
  Ev-widen {λ n → qsub (eseq (b n) n) (eseq (a n) n)} {qmul m D} {qmul M D} {qmul l D} {qmul h D}
    (Ev-exp-slope {a} {b} {lu} {hu} {El} {Eh} {qmul du1 D} {qmul du2 D} {qmul m D} {qmul M D} va vb
      (Ev-exp {a} {lu} {hu} {El} {Eh} va cl ch) (Ev-exp {b} {lu} {hu} {El} {Eh} vb cl ch)
      (slope-soundE {B} {i} {p} {p'} hp hp' hfix hd r) (corners-scale {m} {M} {El} {Eh} {du1} {du2} {D} hc hd))
    (scale {l} {m} {D} hl hd) (scale {M} {h} {D} hh hd)
  where
  D = qsub (p' i) (p i)
  a = λ n → evalN n p u ; b = λ n → evalN n p' u
  va = value-soundE {B} {p} hp ru ; vb = value-soundE {B} {p'} hp' ru

-- ── monotone, and the certificate rule — on the operational reals ───────────
to-rle : (x y : RExpr) (f g : ℕ → QExpr) → ((n : ℕ) → seq x n ≡ f n) → ((n : ℕ) → seq y n ≡ g n) →
  ((k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qsub (f n) (g n)) (qeps k))) → rle x y
to-rle x y f g ex ey h k = fst (h k) , λ n hn →
  subst (λ z → qle (qsub z (seq y n)) (qeps k)) (sym (ex n)) (subst (λ z → qle (qsub (f n) z) (qeps k)) (sym (ey n)) (snd (h k) n hn))

-- a derivative read non-negative: moving i to the top never lowers the (real) value
mono-upE : {B : Box QExpr} {i : ℕ} {e : F} {l h : QExpr} → DReadE B i e l h → qle qzero l →
  (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (evalR (upd p i (endOf B true i)) e)
mono-upE {B} {i} {e} {l} {h} r hl p hp =
  to-rle (evalR p e) (evalR p' e) (λ n → evalN n p e) (λ n → evalN n p' e) (λ n → evalR-seq p n e) (λ n → evalR-seq p' n e)
    (λ k → fst (sl k) , λ n hn → let s = snd (sl k) n hn ; Ep = evalN n p' e ; Ev' = evalN n p e ; ek = qeps k in lin (envOf qzero (l ∷ Pp ∷ P ∷ Ep ∷ Ev' ∷ ek ∷ [])) (((padd (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) (pneg (atom 5))) , (padd (atom 3) (pneg (atom 4)))) ∷ (pzero , (pmul (atom 0) (padd (atom 1) (pneg (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 4) (pneg (atom 3))) (atom 5) ((fst s) , f , tt) refl)
  where
  p' = upd p i (endOf B true i)
  hp' = upd-end-inbox qOrd {B} {p} i true hp
  Pi = p i ; T = snd (B i)
  hd : qle qzero (qsub (p' i) (p i))
  hd = subst (λ z → qle qzero (qsub z (p i))) (sym (upd-at p i (endOf B true i))) (lin (envOf qzero (Pi ∷ T ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((snd (hp i)) , tt) refl)
  sl = slope-soundE {B} {i} {p} {p'} hp hp' (upd-other p i (endOf B true i)) hd r
  Pp = p' i ; P = p i
  f = qmul-nonneg l (qsub Pp P) hl hd

-- a derivative read non-positive: moving i to the bottom never lowers the value
mono-downE : {B : Box QExpr} {i : ℕ} {e : F} {l h : QExpr} → DReadE B i e l h → qle h qzero →
  (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (evalR (upd p i (endOf B false i)) e)
mono-downE {B} {i} {e} {l} {h} r hh p hp =
  to-rle (evalR p e) (evalR q e) (λ n → evalN n p e) (λ n → evalN n q e) (λ n → evalR-seq p n e) (λ n → evalR-seq q n e)
    (λ k → fst (sl k) , λ n hn → let s = snd (sl k) n hn ; Ep = evalN n p e ; Eq = evalN n q e ; ek = qeps k in lin (envOf qzero (h ∷ Pi ∷ Q ∷ Ep ∷ Eq ∷ ek ∷ [])) (((padd (atom 3) (pneg (atom 4))) , (padd (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) (atom 5))) ∷ (pzero , (pmul (pneg (atom 0)) (padd (atom 1) (pneg (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (atom 5) ((snd s) , f , tt) refl)
  where
  q = upd p i (endOf B false i)
  hq = upd-end-inbox qOrd {B} {p} i false hp
  Pi = p i ; T = fst (B i) ; Q = q i
  hd : qle qzero (qsub (p i) (q i))
  hd = subst (λ z → qle qzero (qsub (p i) z)) (sym (upd-at p i (endOf B false i))) (lin (envOf qzero (Pi ∷ T ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg (atom 1))) ((fst (hp i)) , tt) refl)
  sl = slope-soundE {B} {i} {q} {p} hq hp (λ j hj → sym (upd-other p i (endOf B false i) j hj)) hd r
  f = qmul-nonneg (qneg h) (qsub (p i) (q i)) (lin (envOf qzero (h ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (hh , tt) refl) hd

-- the quantities an expression reads
UsesF : F → ℕ → Set
UsesF (fc _) j = ⊥
UsesF (fv i) j = j ≡ i
UsesF (fadd u v) j = UsesF u j ⊎ UsesF v j
UsesF (fsub u v) j = UsesF u j ⊎ UsesF v j
UsesF (fmul u v) j = UsesF u j ⊎ UsesF v j
UsesF (fexp u) j = UsesF u j

evalN-dep : (n : ℕ) (p q : Point QExpr) (e : F) → ((j : ℕ) → UsesF e j → p j ≡ q j) → evalN n p e ≡ evalN n q e
evalN-dep n p q (fc c) h = refl
evalN-dep n p q (fv i) h = h i refl
evalN-dep n p q (fadd u v) h = cong₂ qadd (evalN-dep n p q u (λ j hj → h j (inl hj))) (evalN-dep n p q v (λ j hj → h j (inr hj)))
evalN-dep n p q (fsub u v) h = cong₂ qsub (evalN-dep n p q u (λ j hj → h j (inl hj))) (evalN-dep n p q v (λ j hj → h j (inr hj)))
evalN-dep n p q (fmul u v) h = cong₂ qmul (evalN-dep n p q u (λ j hj → h j (inl hj))) (evalN-dep n p q v (λ j hj → h j (inr hj)))
evalN-dep n p q (fexp u) h = cong (λ z → eseq z n) (evalN-dep n p q u h)

-- every point is below the corner its signs point to (ZCertify.corner-bound, for the real order rle, which is not
-- total — only reflexivity and transitivity are used)
corner-bound-R : (e : F) (B : Box QExpr) (sg : ℕ → Bool) (ns : List ℕ) →
  ((i : ℕ) → i ∈ ns → (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (evalR (upd p i (endOf B (sg i) i)) e)) →
  (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (evalR (cornerOn B sg ns p) e)
corner-bound-R e B sg [] hm p hp = rle-refl (evalR p e)
corner-bound-R e B sg (i ∷ ns) hm p hp =
  rle-trans (evalR p e) (evalR p1 e) (evalR (cornerOn B sg ns p1) e) (hm i here p hp)
    (corner-bound-R e B sg ns (λ j hj → hm j (there hj)) p1 (upd-end-inbox qOrd {B} {p} i (sg i) hp))
  where
  p1 = upd p i (endOf B (sg i) i)

-- the one-point box at a corner — where the kernel reads the value
cornerBox : Box QExpr → (ℕ → Bool) → Box QExpr
cornerBox B sg j = corner B sg j , corner B sg j

IvOKE : F → QExpr → Box QExpr → Set
IvOKE e c B = Σ QExpr (λ l → Σ QExpr (λ h → VReadE B e l h × qle h c))

DerivOKE : F → Box QExpr → ℕ → Bool → Set
DerivOKE e B i true = Σ QExpr (λ l → Σ QExpr (λ h → DReadE B i e l h × qle qzero l))
DerivOKE e B i false = Σ QExpr (λ l → Σ QExpr (λ h → DReadE B i e l h × qle h qzero))

LeafOKE : F → List ℕ → QExpr → Box QExpr → Leaf → Set
LeafOKE e ns c B interval = IvOKE e c B
LeafOKE e ns c B (monotone sg) = ((i : ℕ) → i ∈ ns → DerivOKE e B i (sg i)) × IvOKE e c (cornerBox B sg)

-- an interval reading under the bound: the real value is below it
iv-le : {B : Box QExpr} {e : F} {c : QExpr} → IvOKE e c B → (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (rofQ c)
iv-le {B} {e} {c} (l , (h , (r , hc))) p hp =
  to-rle (evalR p e) (rofQ c) (λ n → evalN n p e) (λ _ → c) (λ n → evalR-seq p n e) (λ _ → refl)
    (λ k → fst (vs k) , λ n hn → let b = snd (vs k) n hn ; X = evalN n p e ; ek = qeps k in lin (envOf qzero (X ∷ h ∷ c ∷ ek ∷ [])) (((atom 0) , (padd (atom 1) (atom 3))) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 2))) (atom 3) ((snd b) , hc , tt) refl)
  where
  vs = value-soundE {B} {p} hp r

rle-of-seq-eq : (x y : RExpr) → ((n : ℕ) → seq x n ≡ seq y n) → rle x y
rle-of-seq-eq x y h = to-rle x y (seq x) (seq x) (λ _ → refl) (λ n → sym (h n))
  (λ k → 0 , λ n _ → let ek = qeps k ; e0 = qeps-nonneg k in lin (envOf qzero (seq x n ∷ ek ∷ [])) ((pzero , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 0))) (atom 1) (e0 , tt) refl)

-- THE CERTIFICATE RULE IS SOUND, WITH exp, ON VR'S OPERATIONAL REALS, premise-free: every quantity the expression reads
-- listed, an accepted certificate shows e ≤ c — as the real order rle — on the whole box
certificate-soundE : (e : F) (ns : List ℕ) (c : QExpr) → ((j : ℕ) → UsesF e j → j ∈ ns) →
  (t : Tree QExpr Leaf) (B : Box QExpr) → Accepts (LeafOKE e ns c) B t → (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (rofQ c)
certificate-soundE e ns c hns = accepts-sound qOrd (LeafOKE e ns c) (λ p → rle (evalR p e) (rofQ c)) hleaf
  where
  mon : (B : Box QExpr) (i : ℕ) (s : Bool) → DerivOKE e B i s → (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (evalR (upd p i (endOf B s i)) e)
  mon B i true (l , (h , (r , hl))) = mono-upE {B} {i} {e} {l} {h} r hl
  mon B i false (l , (h , (r , hh))) = mono-downE {B} {i} {e} {l} {h} r hh
  hleaf : (B : Box QExpr) (lf : Leaf) → LeafOKE e ns c B lf → (p : Point QExpr) → InBox qOrd B p → rle (evalR p e) (rofQ c)
  hleaf B interval hok p hp = iv-le {B} {e} {c} hok p hp
  hleaf B (monotone sg) (hd , hcorner) p hp =
    rle-trans (evalR p e) (evalR (cornerOn B sg ns p) e) (rofQ c) step
      (rle-trans (evalR (cornerOn B sg ns p) e) (evalR (corner B sg) e) (rofQ c) same (iv-le {cornerBox B sg} {e} {c} hcorner (corner B sg) atc))
    where
    step = corner-bound-R e B sg ns (λ i hi → mon B i (sg i) (hd i hi)) p hp
    same = rle-of-seq-eq (evalR (cornerOn B sg ns p) e) (evalR (corner B sg) e)
      (λ n → trans (evalR-seq (cornerOn B sg ns p) n e)
        (trans (evalN-dep n (cornerOn B sg ns p) (corner B sg) e (λ j hj → cornerOn-agrees B sg ns p j (hns j hj))) (sym (evalR-seq (corner B sg) n e))))
    atc : InBox qOrd (cornerBox B sg) (corner B sg)
    atc j = qle-refl (corner B sg j) , qle-refl (corner B sg j)
