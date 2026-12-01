-- VR.Numbers.ZExpAdd5 — exp's addition law, stage 5: exp(x + y) = exp x · exp y for REAL x, y (VR's rexpR). Twin of
-- ../ZTL/lean/ZExpAdd5.lean (2026-11-27). Stage 4 holds at pre-rationals with its own index per pair; on VR's reals the
-- argument moves with the index, so the law is needed UNIFORMLY on a bounded set (uniform-law), from stage 4 at a
-- LATER index M and the uniform Cauchy property E-unif, through
--   E_n(a)E_n(b) − E_n(a+b) = (E_n a − E_M a)·E_n b + E_M a·(E_n b − E_M b) + (E_M a·E_M b − E_M(a+b)) + (E_M(a+b) − E_n(a+b)),
-- each part ≤ ε/4. Then rexpR-add: VR's reals are bounded (rbounded). Each arithmetic step is one `lin` certificate.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZExpAdd5 where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-trans; ≤-suc; ≤-+-l)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.IntegersOrd using (pow2; pow2-nonneg)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qsub; qclose; qeps; qeps-le-add; qeps-succ-add; qpow2-mul-eps; qofInt-le; qexpr-bound;
  qmul-abs-bound; RExpr; seq; rEq; rmul; radd; rbounded)
open import VR.Numbers.ZExp using (S; eseq; E-nonneg; E-le-SR; S-bounded; E-unif; rexpR; qadd-le-add; ≤-+r)
open import VR.Numbers.ZExpAdd4 using (rexp-add)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

close-add-bound : {a b R : QExpr} → qclose a qzero R → qclose b qzero R → qclose (qadd a b) qzero (qadd R R)
close-add-bound {a} {b} {R} ha hb =
  lin (envOf qzero (a ∷ b ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ ((padd (atom 1) (pneg pzero)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (padd (atom 0) (atom 1)) (pneg pzero))
    (padd (atom 2) (atom 2))
    ((fst ha) , (fst hb) , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ R ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg pzero))) ∷ ((pneg (atom 2)) , (padd (atom 1) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pneg (padd (atom 2) (atom 2)))
    (padd (padd (atom 0) (atom 1)) (pneg pzero))
    ((snd ha) , (snd hb) , tt) refl

close-widen : {a R : QExpr} → qclose a qzero R → qle qzero R → qclose a qzero (qadd R R)
close-widen {a} {R} ha hR =
  lin (envOf qzero (a ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (atom 0) (pneg pzero))
    (padd (atom 1) (atom 1))
    ((fst ha) , hR , tt) refl ,
  lin (envOf qzero (a ∷ R ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pneg (padd (atom 1) (atom 1)))
    (padd (atom 0) (pneg pzero))
    ((snd ha) , hR , tt) refl

-- |E_(m+1)(y)| ≤ 2^B on |y| ≤ R2, H ≤ 2^B the bound of S(R2, ·)
E-bound : {y R2 H : QExpr} {B : ℕ} → qclose y qzero R2 → ((n : ℕ) → qle (S R2 n) H) → qclose H qzero (qofInt (pow2 B)) →
  (m : ℕ) → qclose (eseq y (suc m)) qzero (qofInt (pow2 B))
E-bound {y} {R2} {H} {B} hy hH hB m =
  lin (envOf qzero (E ∷ H ∷ P ∷ [])) (((atom 0) , (atom 1)) ∷ ((padd (atom 1) (pneg pzero)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (atom 0) (pneg pzero))
    (atom 2)
    (h1 , (fst hB) , tt) refl ,
  lin (envOf qzero (E ∷ H ∷ P ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pneg (atom 2))
    (padd (atom 0) (pneg pzero))
    (h0 , hp , tt) refl
  where
  E = eseq y (suc m) ; P = qofInt (pow2 B)
  h0 = E-nonneg y m
  h1 = qle-trans E (S R2 (suc m)) H (E-le-SR {y} {R2} hy m) (hH (suc m))
  hp : qle qzero P
  hp = qofInt-le zeroI (pow2 B) (pow2-nonneg B)

-- THE LAW, UNIFORMLY on |a|, |b| ≤ R
uniform-law : {R : QExpr} → qle qzero R → (k : ℕ) →
  Σ ℕ (λ N → (a b : QExpr) → qclose a qzero R → qclose b qzero R → (n : ℕ) → N ≤ n →
    qclose (qmul (eseq a n) (eseq b n)) (eseq (qadd a b) n) (qeps k))
uniform-law {R} hR k = suc N1 , at
  where
  R2 = qadd R R
  hR2 : qle qzero R2
  hR2 = qle-respects (qadd qzero qzero) qzero R2 R2 (qadd-zero qzero) (qEq-refl R2) (qadd-le-add {qzero} {R} {qzero} {R} hR hR)
  H = fst (S-bounded {R2} hR2)
  hH = snd (S-bounded {R2} hR2)
  B = fst (qexpr-bound H)
  hB = snd (qexpr-bound H)
  K' = suc (suc k) + B
  N1 = fst (E-unif {R2} hR2 K')
  hU = snd (E-unif {R2} hR2 K')
  at : (a b : QExpr) → qclose a qzero R → qclose b qzero R → (n : ℕ) → suc N1 ≤ n →
    qclose (qmul (eseq a n) (eseq b n)) (eseq (qadd a b) n) (qeps k)
  at a b ha hb zero ()
  at a b ha hb (suc n') (s≤s hn') =
    lin (envOf qzero (Ean ∷ EaM ∷ Ebn ∷ EbM ∷ EsM ∷ Esn ∷ P ∷ eK ∷ ek2 ∷ ek1 ∷ ek ∷ [])) (((padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (pneg pzero)) , (pmul (atom 7) (atom 6))) ∷ ((padd (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (pneg pzero)) , (pmul (atom 6) (atom 7))) ∷ ((padd (pmul (atom 1) (atom 3)) (pneg (atom 4))) , (atom 7)) ∷ ((padd (atom 4) (pneg (atom 5))) , (atom 7)) ∷ ((pmul (atom 6) (atom 7)) , (atom 8)) ∷ ((atom 7) , (atom 8)) ∷ ((padd (atom 8) (atom 8)) , (atom 9)) ∷ ((padd (atom 9) (atom 9)) , (atom 10)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []) 0 0
      (padd (pmul (atom 0) (atom 2)) (pneg (atom 5)))
      (atom 10)
      ((fst p1) , (fst p2) , (fst d3) , (fst d4) , hc , hle , e2 , e1 , tt) refl ,
    lin (envOf qzero (Ean ∷ EaM ∷ Ebn ∷ EbM ∷ EsM ∷ Esn ∷ P ∷ eK ∷ ek2 ∷ ek1 ∷ ek ∷ [])) (((pneg (pmul (atom 7) (atom 6))) , (padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (pneg pzero))) ∷ ((pneg (pmul (atom 6) (atom 7))) , (padd (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (pneg pzero))) ∷ ((pneg (atom 7)) , (padd (pmul (atom 1) (atom 3)) (pneg (atom 4)))) ∷ ((pneg (atom 7)) , (padd (atom 4) (pneg (atom 5)))) ∷ ((pmul (atom 6) (atom 7)) , (atom 8)) ∷ ((atom 7) , (atom 8)) ∷ ((padd (atom 8) (atom 8)) , (atom 9)) ∷ ((padd (atom 9) (atom 9)) , (atom 10)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []) 0 0
      (pneg (atom 10))
      (padd (pmul (atom 0) (atom 2)) (pneg (atom 5)))
      ((snd p1) , (snd p2) , (snd d3) , (snd d4) , hc , hle , e2 , e1 , tt) refl
    where
    s = qadd a b
    ha2 = close-widen {a} {R} ha hR
    hb2 = close-widen {b} {R} hb hR
    hs2 = close-add-bound {a} {b} {R} ha hb
    N2 = fst (rexp-add a b K')
    M = suc n' + N2
    hnM : suc n' ≤ M
    hnM = ≤-+r (suc n') N2
    hN1n : N1 ≤ suc n'
    hN1n = ≤-trans hn' ≤-suc
    hN1M = ≤-trans hN1n hnM
    Ean = eseq a (suc n') ; EaM = eseq a M ; Ebn = eseq b (suc n') ; EbM = eseq b M ; EsM = eseq s M ; Esn = eseq s (suc n')
    P = qofInt (pow2 B) ; eK = qeps K' ; ek2 = qeps (suc (suc k)) ; ek1 = qeps (suc k) ; ek = qeps k
    d1 = hU a ha2 (suc n') M hN1n hN1M
    d2 = hU b hb2 (suc n') M hN1n hN1M
    d4 = hU s hs2 M (suc n') hN1M hN1n
    d3 = snd (rexp-add a b K') M (≤-+-l (suc n') N2)
    bnb = E-bound {b} {R2} {H} {B} hb2 hH hB n'
    bMa = E-bound {a} {R2} {H} {B} ha2 hH hB (n' + N2)
    hza : qclose (qsub Ean EaM) qzero eK
    hza = lin (envOf qzero (Ean ∷ EaM ∷ eK ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((fst d1) , tt) refl ,
      lin (envOf qzero (Ean ∷ EaM ∷ eK ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd d1) , tt) refl
    p1 = qmul-abs-bound (qsub Ean EaM) Ebn eK P hza bnb
    hzb : qclose (qsub Ebn EbM) qzero eK
    hzb = lin (envOf qzero (Ebn ∷ EbM ∷ eK ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((fst d2) , tt) refl ,
      lin (envOf qzero (Ebn ∷ EbM ∷ eK ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd d2) , tt) refl
    p2 = qmul-abs-bound EaM (qsub Ebn EbM) P eK bMa hzb
    hc = qle-of-qEq (qmul P eK) ek2 (qpow2-mul-eps B (suc (suc k)))
    hle = qeps-le-add (suc (suc k)) B
    e2 = qle-of-qEq (qadd ek2 ek2) ek1 (qeps-succ-add (suc k))
    e1 = qle-of-qEq (qadd ek1 ek1) ek (qeps-succ-add k)

-- STAGE 5: exp(x + y) = exp x · exp y on VR's reals
rexpR-add : (x y : RExpr) → rEq (rmul (rexpR x) (rexpR y)) (rexpR (radd x y))
rexpR-add x y k = (N + Nx + Ny) , λ n hn →
  snd (uniform-law {R} hR k) (seq x n) (seq y n) (ax n hn) (ay n hn) n
    (≤-trans (≤-+r N Nx) (≤-trans (≤-+r (N + Nx) Ny) hn))
  where
  Bx = fst (rbounded x) ; Nx = fst (snd (rbounded x)) ; hbx = snd (snd (rbounded x))
  By = fst (rbounded y) ; Ny = fst (snd (rbounded y)) ; hby = snd (snd (rbounded y))
  Px = qofInt (pow2 Bx) ; Py = qofInt (pow2 By)
  R = qadd Px Py
  p1 : qle qzero Px
  p1 = qofInt-le zeroI (pow2 Bx) (pow2-nonneg Bx)
  p2 : qle qzero Py
  p2 = qofInt-le zeroI (pow2 By) (pow2-nonneg By)
  hR : qle qzero R
  hR = qle-respects (qadd qzero qzero) qzero R R (qadd-zero qzero) (qEq-refl R) (qadd-le-add {qzero} {Px} {qzero} {Py} p1 p2)
  N = fst (uniform-law {R} hR k)
  ax : (n : ℕ) → N + Nx + Ny ≤ n → qclose (seq x n) qzero R
  ax n hn =
    lin (envOf qzero (xn ∷ Px ∷ Py ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (padd (atom 0) (pneg pzero))
      (padd (atom 1) (atom 2))
      ((fst h) , p2 , tt) refl ,
    lin (envOf qzero (xn ∷ Px ∷ Py ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (pneg (padd (atom 1) (atom 2)))
      (padd (atom 0) (pneg pzero))
      ((snd h) , p2 , tt) refl
    where
    xn = seq x n
    h = hbx n (≤-trans (≤-+-l N Nx) (≤-trans (≤-+r (N + Nx) Ny) hn))
  ay : (n : ℕ) → N + Nx + Ny ≤ n → qclose (seq y n) qzero R
  ay n hn =
    lin (envOf qzero (yn ∷ Px ∷ Py ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (padd (atom 0) (pneg pzero))
      (padd (atom 1) (atom 2))
      ((fst h) , p1 , tt) refl ,
    lin (envOf qzero (yn ∷ Px ∷ Py ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (pneg (padd (atom 1) (atom 2)))
      (padd (atom 0) (pneg pzero))
      ((snd h) , p1 , tt) refl
    where
    yn = seq y n
    h = hby n (≤-trans (≤-+-l (N + Nx) Ny) hn)
