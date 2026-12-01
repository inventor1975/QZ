-- VR.Numbers.ZRealExp — twin of ../ZTL/lean/ZRealExp.lean, PARTS 1–2 (2026-11-27): the reciprocal law at the partial
-- sums, E_m(x)·E_m(−x) = 1 (eseq-recip); part 2: rln and exp (ln y) = y (rexp-rln). Not ported: the laws at dyadic points, r-mono,
-- the ExpLaws instance. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZRealExp where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-trans; ≤-suc; ≤-+-r; ≤-+-l)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RationalsOp
open import VR.Numbers.ZExp using (S; eseq; eseqD; S-ge-one; S-zero; neg-nonneg-of-not; rexpR; S-bounded; E-lip; scale; scale-l)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.IntegersOrd using (pow2; pow2-nonneg)
open import VR.Numbers.RealsOp using (qsub; qclose; qeps; qeps-nonneg; qeps-pos; qpow2-mul-eps; qofInt-le; qexpr-bound; qinv'-nonneg-of-pos;
  RExpr; rexpr; seq; cauchy; rEq; rlt; rzero; rmul; rbounded)
open import VR.Numbers.ZSlopeExp using (Ev-of-exact; eps-le-one)
open import VR.Numbers.ZRecip using (not-le)
open import VR.Numbers.ZLn using (S-respects; lnseq; ln-cauchy; ln-bracket-unif; ln-range; eps-anti; qeps-mul)

open CRN qcr using (eq-of-normC)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- a partial sum at least 1 is not zero
ne-zero-of-ge-one : (y : QExpr) → qle qone y → ¬ qEq y qzero
ne-zero-of-ge-one y h h0 = snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (qle-respects qone qone y qzero (qEq-refl qone) h0 h)

eseqD-recip : (x : QExpr) (d : Dec (qle qzero x)) (d' : Dec (qle qzero (qneg x))) (j : ℕ) →
  qEq (qmul (eseqD x d (suc j)) (eseqD (qneg x) d' (suc j))) qone
eseqD-recip x (yes hx) (yes hnx) j =
  qEq-trans (qmul (S x m) (S (qneg x) m)) (qmul qone qone) qone
    (qmul-respects (S x m) qone (S (qneg x) m) qone
      (qEq-trans (S x m) (S qzero m) qone (S-respects z m) (S-zero j))
      (qEq-trans (S (qneg x) m) (S qzero m) qone (S-respects z' m) (S-zero j)))
    (qmul-one qone)
  where
  m = suc j
  z : qEq x qzero
  z = qle-antisymm x qzero (lin (envOf qzero (x ∷ [])) ((pzero , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) pzero (hnx , tt) refl) hx
  z' : qEq (qneg x) qzero
  z' = qEq-trans (qneg x) (qneg qzero) qzero (qneg-respects x qzero z) (eq-of-normC (envOf qzero []) (pneg pzero) pzero refl)
eseqD-recip x (yes hx) (no hnx) j =
  qEq-trans (qmul (S x m) (qinv' (S (qneg (qneg x)) m))) (qmul (S x m) (qinv' (S x m))) qone
    (qmul-respects (S x m) (S x m) (qinv' (S (qneg (qneg x)) m)) (qinv' (S x m)) (qEq-refl (S x m))
      (qinv'-respects (S (qneg (qneg x)) m) (S x m) (S-respects nn m)))
    (qmul-inv'-cancel (S x m) (ne-zero-of-ge-one (S x m) (S-ge-one hx j)))
  where
  m = suc j
  nn : qEq (qneg (qneg x)) x
  nn = eq-of-normC (envOf qzero (x ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl
eseqD-recip x (no hx) (yes hnx) j =
  qEq-trans (qmul (qinv' (S (qneg x) m)) (S (qneg x) m)) (qmul (S (qneg x) m) (qinv' (S (qneg x) m))) qone
    (qmul-comm (qinv' (S (qneg x) m)) (S (qneg x) m))
    (qmul-inv'-cancel (S (qneg x) m) (ne-zero-of-ge-one (S (qneg x) m) (S-ge-one hnx j)))
  where
  m = suc j
eseqD-recip x (no hx) (no hnx) j = ⊥-elim (hnx (neg-nonneg-of-not {x} hx))

-- the reciprocal law at the partial sums: E_m(x)·E_m(−x) = 1, m ≥ 1
eseq-recip : (x : QExpr) (m : ℕ) → suc zero ≤ m → qEq (qmul (eseq x m) (eseq (qneg x) m)) qone
eseq-recip x (suc j) (s≤s z≤n) = eseqD-recip x (qle-dec qzero x) (qle-dec qzero (qneg x)) j

-- ── part 2: the logarithm of a positive VR real, and exp (ln y) = y ─────────
-- a positive pre-real is eventually in [ε_k, 2^B]
pos-range : {y : RExpr} → rlt rzero y →
  Σ ℕ (λ k → Σ ℕ (λ B → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qeps k) (seq y n) × qle (seq y n) (qofInt (pow2 B)))))
pos-range {y} hy = k , (B , ((N + Nb) , at))
  where
  k = fst hy ; N = fst (snd hy) ; hk = snd (snd hy)
  B = fst (rbounded y) ; Nb = fst (snd (rbounded y)) ; hb = snd (snd (rbounded y))
  PB = qofInt (pow2 B) ; ek = qeps k
  at : (n : ℕ) → N + Nb ≤ n → qle ek (seq y n) × qle (seq y n) PB
  at n hn = let yn = seq y n ; hk' = hk n (≤-trans (≤-+-r N Nb) hn) ; hb' = hb n (≤-trans (≤-+-l N Nb) hn) in (lin (envOf qzero (yn ∷ ek ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) (hk' , tt) refl) , (lin (envOf qzero (yn ∷ PB ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst hb') , tt) refl)

-- ln y, y > 0, on VR's continuum: the grid answers of ZLn.lnseq, Cauchy by ZLn.ln-cauchy
rln : (y : RExpr) → rlt rzero y → RExpr
rln y hy = rexpr (λ n → lnseq (seq y n) n)
  (ln-cauchy {seq y} {qeps k} {qofInt (pow2 B)} (cauchy y) (Ev-of-exact {seq y} {qeps k} {qofInt (pow2 B)} N hr) (qeps-pos k))
  where
  pr = pos-range {y} hy
  k = fst pr ; B = fst (snd pr) ; N = fst (snd (snd pr)) ; hr = snd (snd (snd pr))

-- exp (ln y) = y on VR's continuum: the grid brackets y between E(x) and E(x + ε_n), and E is Lipschitz on the range
rexp-rln : (y : RExpr) (hy : rlt rzero y) → rEq (rexpR (rln y hy)) y
rexp-rln y hy j = suc (suc S3) , go
  where
  pr = pos-range {y} hy
  k = fst pr ; B = fst (snd pr) ; N = fst (snd (snd pr)) ; hr = snd (snd (snd pr))
  ek = qeps k ; PB = qofInt (pow2 B) ; ilo = qinv' ek
  hlo = qeps-pos k
  bu = ln-bracket-unif {ek} {PB} hlo
  N0 = fst bu ; hb = snd bu
  i0 = qinv'-nonneg-of-pos ek hlo
  hB0 = qofInt-le zeroI (pow2 B) (pow2-nonneg B)
  R0 : qle qzero (qadd (qadd (qadd ilo qone) PB) qone)
  R0 = lin (envOf qzero (ilo ∷ PB ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 2 pzero (padd (padd (padd (atom 0) pone) (atom 1)) pone) (i0 , hB0 , tt) refl
  H = fst (S-bounded {(qadd (qadd (qadd ilo qone) PB) qone)} R0) ; hH = snd (S-bounded {(qadd (qadd (qadd ilo qone) PB) qone)} R0)
  C = fst (qexpr-bound H) ; PC = qofInt (pow2 C)
  hHC : qle H PC
  hHC = lin (envOf qzero (H ∷ PC ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (snd (qexpr-bound H))) , tt) refl
  hC0 = qofInt-le zeroI (pow2 C) (pow2-nonneg C)
  ej = qeps j ; ejC = qeps (j + C)
  ej0 = qeps-nonneg j
  c3 = qle-of-qEq (qmul PC ejC) ej (qpow2-mul-eps C j)
  S3 = N + N0 + (j + C)
  -- the core, for an abstract answer X at index n' + 2
  core : (n' : ℕ) → j + C ≤ suc (suc n') → (yv X : QExpr) → qle ek yv → qle yv PB →
    qle (eseq X (suc (suc n'))) yv → qle yv (eseq (qadd X (qeps (suc (suc n')))) (suc (suc n'))) →
    qle (qneg (qadd ilo qone)) X → qle X PB → qclose (eseq X (suc (suc n'))) yv ej
  core n' hjC yv X y1 y2 b1 yu g1 g2 = let EX = eseq X (suc (suc n')) ; EXe = eseq (qadd X (qeps (suc (suc n')))) (suc (suc n')) in
    (lin (envOf qzero (EX ∷ yv ∷ ej ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) (b1 , ej0 , tt) refl) , (lin (envOf qzero (EX ∷ EXe ∷ yv ∷ e ∷ S' ∷ PC ∷ ejC ∷ ej ∷ [])) (((atom 2) , (atom 1)) ∷ ((padd (atom 1) (pneg (atom 0))) , (pmul (atom 3) (atom 4))) ∷ ((pmul (atom 3) (atom 4)) , (pmul (atom 3) (atom 5))) ∷ ((pmul (atom 3) (atom 5)) , (pmul (atom 6) (atom 5))) ∷ ((pmul (atom 5) (atom 6)) , (atom 7)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 7)) (padd (atom 0) (pneg (atom 2))) (yu , (fst l1) , s1 , s2 , c3 , tt) refl)
    where
    e = qeps (suc (suc n')) ; e1 = eps-le-one (suc (suc n')) ; ep = qeps-nonneg (suc (suc n'))
    S' = S (qadd (qadd (qadd ilo qone) PB) qone) (suc (suc n'))
    xR : qclose X qzero (qadd (qadd (qadd ilo qone) PB) qone)
    xR = (lin (envOf qzero (X ∷ ilo ∷ PB ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 3) , pone) ∷ (pzero , (atom 3)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 2 (padd (atom 0) (pneg pzero)) (padd (padd (padd (atom 1) pone) (atom 2)) pone) (g1 , g2 , i0 , hB0 , e1 , ep , tt) refl) , (lin (envOf qzero (X ∷ ilo ∷ PB ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 3) , pone) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 1 (pneg (padd (padd (padd (atom 1) pone) (atom 2)) pone)) (padd (atom 0) (pneg pzero)) (g1 , g2 , i0 , hB0 , e1 , ep , tt) refl)
    xeR : qclose (qadd X e) qzero (qadd (qadd (qadd ilo qone) PB) qone)
    xeR = (lin (envOf qzero (X ∷ ilo ∷ PB ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 3) , pone) ∷ (pzero , (atom 3)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 1 (padd (padd (atom 0) (atom 3)) (pneg pzero)) (padd (padd (padd (atom 1) pone) (atom 2)) pone) (g1 , g2 , i0 , hB0 , e1 , ep , tt) refl) , (lin (envOf qzero (X ∷ ilo ∷ PB ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ ((atom 3) , pone) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 1 (pneg (padd (padd (padd (atom 1) pone) (atom 2)) pone)) (padd (padd (atom 0) (atom 3)) (pneg pzero)) (g1 , g2 , i0 , hB0 , e1 , ep , tt) refl)
    cl : qclose (qadd X e) X e
    cl = (lin (envOf qzero (X ∷ e ∷ [])) ((pzero , (atom 1)) ∷ []) (0 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) (ep , tt) refl) , (lin (envOf qzero (X ∷ e ∷ [])) ((pzero , (atom 1)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 1)) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (ep , tt) refl)
    l1 = E-lip {qadd X e} {X} {(qadd (qadd (qadd ilo qone) PB) qone)} {e} xeR xR cl (suc n')
    s1 = scale-l {S'} {PC} {e} (qle-trans S' H PC (hH (suc (suc n'))) hHC) ep
    s2 = scale {e} {ejC} {PC} (eps-anti {j + C} {suc (suc n')} hjC) hC0
  go : (n : ℕ) → suc (suc S3) ≤ n → qclose (eseq (lnseq (seq y n) n) n) (seq y n) ej
  go zero ()
  go (suc zero) (s≤s ())
  go (suc (suc n')) (s≤s (s≤s h0)) =
    core n' hjC (seq y (suc (suc n'))) (lnseq (seq y (suc (suc n'))) (suc (suc n'))) (fst yy) (snd yy) (fst br)
      (not-le {eseq (qadd (lnseq (seq y (suc (suc n'))) (suc (suc n'))) (qeps (suc (suc n')))) (suc (suc n'))} {seq y (suc (suc n'))} (snd br))
      (fst rg) (snd rg)
    where
    up = ≤-trans h0 (≤-trans ≤-suc ≤-suc)
    yy = hr (suc (suc n')) (≤-trans (≤-trans (≤-+-r N N0) (≤-+-r (N + N0) (j + C))) up)
    br = hb (seq y (suc (suc n'))) (fst yy) (snd yy) n' (≤-trans (≤-trans (≤-+-l N N0) (≤-+-r (N + N0) (j + C))) h0)
    rg = ln-range {ek} {PB} {seq y (suc (suc n'))} {n'} hlo (fst yy) (snd yy) br
    hjC = ≤-trans (≤-+-l (N + N0) (j + C)) up

-- the product of two positive reals is positive
rpos-mul : {x y : RExpr} → rlt rzero x → rlt rzero y → rlt rzero (rmul x y)
rpos-mul {x} {y} hx hy = (a + b) , ((Na + Nb) , at)
  where
  a = fst hx ; Na = fst (snd hx) ; ha = snd (snd hx)
  b = fst hy ; Nb = fst (snd hy) ; hb = snd (snd hy)
  at : (n : ℕ) → Na + Nb ≤ n → qle (qeps (a + b)) (qsub (qmul (seq x n) (seq y n)) qzero)
  at n hn = qle-respects (qmul ea eb) (qeps (a + b)) (qsub (qmul xn yn) qzero) (qsub (qmul xn yn) qzero) (qeps-mul a b)
      (qEq-refl (qsub (qmul xn yn) qzero)) (lin (envOf qzero (xn ∷ yn ∷ ea ∷ eb ∷ [])) (((atom 2) , (padd (atom 0) (pneg pzero))) ∷ ((atom 3) , (padd (atom 1) (pneg pzero))) ∷ ((pmul (atom 2) (atom 3)) , (pmul (atom 0) (atom 1))) ∷ (pzero , (atom 2)) ∷ []) (0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (pmul (atom 2) (atom 3)) (padd (pmul (atom 0) (atom 1)) (pneg pzero)) (ha' , hb' , f , ea0 , tt) refl)
    where
    xn = seq x n ; yn = seq y n ; ea = qeps a ; eb = qeps b
    ha' = ha n (≤-trans (≤-+-r Na Nb) hn) ; hb' = hb n (≤-trans (≤-+-l Na Nb) hn)
    ea0 = qeps-nonneg a ; eb0 = qeps-nonneg b
    xn0 : qle qzero xn
    xn0 = lin (envOf qzero (xn ∷ yn ∷ ea ∷ eb ∷ [])) (((atom 2) , (padd (atom 0) (pneg pzero))) ∷ ((atom 3) , (padd (atom 1) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 pzero (atom 0) (ha' , hb' , ea0 , eb0 , tt) refl
    f = qle-trans (qmul ea eb) (qmul xn eb) (qmul xn yn) (scale {ea} {xn} {eb} (lin (envOf qzero (xn ∷ ea ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) (ha' , tt) refl) eb0)
      (scale-l {eb} {yn} {xn} (lin (envOf qzero (yn ∷ eb ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) (hb' , tt) refl) xn0)
