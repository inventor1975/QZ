-- VR.Numbers.ZLnMul — ln(x·y) = ln x + ln y on VR's continuum (stage 6 of exp's addition law). Twin of
-- ../ZTL/lean/ZLnMul.lean (2026-11-27). From ZExpAdd5.rexpR-add (exp(u + v) = exp u · exp v on VR's reals),
-- ZRealExp.rexp-rln (exp (ln y) = y) and the injectivity of exp. Lean gets injectivity from ZExpLaw.ex_reflect for the
-- lawful exponential rExpLaws (ZRealCF / ZNone / ZXE behind it); here it is proved DIRECTLY from the gap: if a_n − b_n
-- ≥ ε_k then E(a_n) − E(b_n) ≥ ε_k·ε_C (ZLn.trap with ZLn.gap-const), which the closeness of exp a and exp b forbids.
-- This is the law zlogexact uses when it reads ln 6 as ln 2 + ln 3. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZLnMul where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-trans; ≤-suc; ≤-+-r; ≤-+-l; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.IntegersOrd using (pow2; pow2-nonneg)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qsub; qclose; qeps; qeps-nonneg; qeps-pos; qeps-succ-add; qofInt-le; qclose-refl; qclose-respects;
  RExpr; seq; rEq; rEq-refl; rEq-symm; rEq-trans; rle; rle-antisymm; rlt; rzero; rone; rmul; radd; rmul-respects; rbounded)
open import VR.Numbers.ZExp using (eseq; eseq-pos; S-zero; rexpR)
open import VR.Numbers.ZLn using (trap; gap-const; qeps-mul)
open import VR.Numbers.ZRealExp using (rln; rexp-rln; rpos-mul)
open import VR.Numbers.ZExpAdd5 using (rexpR-add)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- exp a ≤-close to exp b forces a ≤ b: the gap
exp-reflect : (a b : RExpr) → rEq (rexpR a) (rexpR b) → rle a b
exp-reflect a b h k = suc S4 , go
  where
  Ba = fst (rbounded a) ; Na = fst (snd (rbounded a)) ; hba = snd (snd (rbounded a))
  Bb = fst (rbounded b) ; Nb = fst (snd (rbounded b)) ; hbb = snd (snd (rbounded b))
  Pa = qofInt (pow2 Ba) ; Pb = qofInt (pow2 Bb)
  pa0 = qofInt-le zeroI (pow2 Ba) (pow2-nonneg Ba) ; pb0 = qofInt-le zeroI (pow2 Bb) (pow2-nonneg Bb)
  Rv = qadd (qadd Pa Pb) qone
  hR1 : qle qone Rv
  hR1 = lin (envOf qzero (Pa ∷ Pb ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone (padd (padd (atom 0) (atom 1)) pone) (pa0 , pb0 , tt) refl
  gc = gap-const {Rv} hR1
  C = fst gc ; Ng = fst (snd gc) ; hgC = snd (snd gc)
  J = suc (k + C)
  Nh = fst (h J) ; hh = snd (h J)
  S4 = Na + Nb + Ng + Nh
  ek = qeps k ; eC = qeps C ; ekC = qeps (k + C) ; eJ = qeps J
  pm1 = qle-of-qEq ekC (qmul ek eC) (qEq-symm (qmul ek eC) ekC (qeps-mul k C))
  sJ = qle-of-qEq (qadd eJ eJ) ekC (qeps-succ-add (k + C))
  go : (n : ℕ) → suc S4 ≤ n → qle (qsub (seq a n) (seq b n)) ek
  go zero ()
  go (suc n'') (s≤s hn) = pick (qle-total (qsub an bn) ek)
    where
    an = seq a (suc n'') ; bn = seq b (suc n'')
    up = ≤-trans hn ≤-suc
    han = hba (suc n'') (≤-trans (≤-trans (≤-+-r Na Nb) (≤-trans (≤-+-r (Na + Nb) Ng) (≤-+-r (Na + Nb + Ng) Nh))) up)
    hbn = hbb (suc n'') (≤-trans (≤-trans (≤-+-l Na Nb) (≤-trans (≤-+-r (Na + Nb) Ng) (≤-+-r (Na + Nb + Ng) Nh))) up)
    aR : qclose an qzero Rv
    aR = (lin (envOf qzero (an ∷ Pa ∷ Pb ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) pone) ((fst han) , pa0 , pb0 , tt) refl) , (lin (envOf qzero (an ∷ Pa ∷ Pb ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 1 (pneg (padd (padd (atom 1) (atom 2)) pone)) (padd (atom 0) (pneg pzero)) ((snd han) , pa0 , pb0 , tt) refl)
    bR : qclose bn qzero Rv
    bR = (lin (envOf qzero (bn ∷ Pa ∷ Pb ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (padd (atom 1) (atom 2)) pone) ((fst hbn) , pa0 , pb0 , tt) refl) , (lin (envOf qzero (bn ∷ Pa ∷ Pb ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 1 (pneg (padd (padd (atom 1) (atom 2)) pone)) (padd (atom 0) (pneg pzero)) ((snd hbn) , pa0 , pb0 , tt) refl)
    hg = hgC n'' (≤-trans (≤-trans (≤-+-l (Na + Nb) Ng) (≤-+-r (Na + Nb + Ng) Nh)) hn)
    close : qclose (eseq an (suc n'')) (eseq bn (suc n'')) eJ
    close = hh (suc n'') (≤-trans (≤-+-l (Na + Nb + Ng) Nh) up)
    pick : (qle (qsub an bn) ek ⊎ qle ek (qsub an bn)) → qle (qsub an bn) ek
    pick (inl ok) = ok
    pick (inr h') = ⊥-elim (snd (to (qlt-iff-le-not-le qzero eJ) (qeps-pos J)) (lin (envOf qzero (an ∷ bn ∷ ek ∷ eC ∷ ekC ∷ eJ ∷ eseq bn (suc n'') ∷ eseq an (suc n'') ∷ [])) (((padd (atom 6) (pmul (atom 2) (atom 3))) , (atom 7)) ∷ ((padd (atom 7) (pneg (atom 6))) , (atom 5)) ∷ ((atom 4) , (pmul (atom 2) (atom 3))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 5) pzero (t , (fst close) , pm1 , sJ , tt) refl))
      where
      t = trap {bn} {an} {ek} {Rv} {eC} {n''} hR1 bR aR (qeps-nonneg k) (qeps-nonneg C) hg (lin (envOf qzero (an ∷ bn ∷ ek ∷ [])) (((atom 2) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (atom 1) (atom 2)) (atom 0) (h' , tt) refl)

-- exp a = exp b ⇒ a = b
rexpR-inj : {a b : RExpr} → rEq (rexpR a) (rexpR b) → rEq a b
rexpR-inj {a} {b} h = rle-antisymm a b (exp-reflect a b h) (exp-reflect b a (rEq-symm (rexpR a) (rexpR b) h))

-- ln(x·y) = ln x + ln y, x, y > 0
rln-mul : (x y : RExpr) (hx : rlt rzero x) (hy : rlt rzero y) →
  rEq (rln (rmul x y) (rpos-mul {x} {y} hx hy)) (radd (rln x hx) (rln y hy))
rln-mul x y hx hy = rexpR-inj {rln (rmul x y) hxy} {radd (rln x hx) (rln y hy)}
  (rEq-trans (rexpR (rln (rmul x y) hxy)) (rmul x y) (rexpR (radd (rln x hx) (rln y hy))) (rexp-rln (rmul x y) hxy)
    (rEq-trans (rmul x y) (rmul (rexpR (rln x hx)) (rexpR (rln y hy))) (rexpR (radd (rln x hx) (rln y hy)))
      (rEq-symm (rmul (rexpR (rln x hx)) (rexpR (rln y hy))) (rmul x y)
        (rmul-respects (rexpR (rln x hx)) x (rexpR (rln y hy)) y (rexp-rln x hx) (rexp-rln y hy)))
      (rexpR-add (rln x hx) (rln y hy))))
  where
  hxy = rpos-mul {x} {y} hx hy

-- ln respects equality of its argument
rln-respects : {a b : RExpr} (ha : rlt rzero a) (hb : rlt rzero b) → rEq a b → rEq (rln a ha) (rln b hb)
rln-respects {a} {b} ha hb h = rexpR-inj {rln a ha} {rln b hb}
  (rEq-trans (rexpR (rln a ha)) a (rexpR (rln b hb)) (rexp-rln a ha)
    (rEq-trans a b (rexpR (rln b hb)) h (rEq-symm (rexpR (rln b hb)) b (rexp-rln b hb))))

-- ln 1 = 0
rln-one : (h : rlt rzero rone) → rEq (rln rone h) rzero
rln-one h = rexpR-inj {rln rone h} {rzero} (rEq-trans (rexpR (rln rone h)) rone (rexpR rzero) (rexp-rln rone h) e0)
  where
  -- exp 0 = 1: the partial sums at 0 are 1 from the first term on
  e0 : rEq rone (rexpR rzero)
  e0 k = 1 , go
    where
    go : (n : ℕ) → suc zero ≤ n → qclose qone (eseq qzero n) (qeps k)
    go zero ()
    go (suc m) _ = subst (λ z → qclose qone z (qeps k)) (sym (eseq-pos {qzero} (qle-refl qzero) (suc m)))
      (qclose-respects qone qone qone (S0 m) (qeps k) (qeps k) (qEq-refl qone) (qEq-symm (S0 m) qone (S-zero m)) (qEq-refl (qeps k))
        (qclose-refl qone (qeps k) (qeps-nonneg k)))
      where
      S0 : ℕ → QExpr
      S0 m' = VR.Numbers.ZExp.S qzero (suc m')
