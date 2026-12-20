-- VR.Numbers.RealsFix2 — the EXACT fixed point on the square costs LLPO (2026-12-19, stage S4 of ZTL addendum 50,
-- acc1d07). Twin of ../VR/VRCycle/VR/Numbers/RealsFix2.lean (VR 7f55ca8).
--   √2 irrational by descent on VR's naturals                                              (sq2-descent)
--   every rational y keeps |y² − ½| ≥ ε_{2·fuel y + 1}                                      (sq-half-gap)
--   the act fixAct α β: tents in s = y² − ½, a finite maximum, one modulus; maps the square into itself
--   an exact fixed point (displacement form IsFix2) for every such act gives LLPO            (llpo-of-fix2)
-- Not claimed: the converse; that VR refutes PFix2; dimension ≥ 3; IsFix2 ⟺ F(c) = c. Linear steps are checked Farkas
-- certificates (generated from tools/gen/RealsFix2.agda.in by tools/gen/vrgen.py). --safe --without-K.
module VR.Numbers.RealsFix2 where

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
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.RealsProductUC using (qeps-le-one)
open import VR.Numbers.RealsMax using (qmx; qmx-cases; qmx-ge-l; qmx-ge-r; qmx-le; plus)
open import VR.Numbers.RealsAttain using (Lip1; lip1-const; lip1-sub-r; lip1-sub-l; lip1-qmx; qmn; qmn-le-l; qmn-le-r;
  qmn-ge; lip1-qmn; nle-flip; fuel; den-le-fuel; sel; Case; stable-aux; plus-comm; LLPO)
open import VR.Numbers.RealsBrouwer2 using (UCFun2)

open OCRN qocr using () renaming (le-of-cert to lin)
open OCRN intocr using () renaming (le-of-cert to ilin)
open CRN qcr using () renaming (eq-of-normC to qring)
open UCFun2

VE : List VRObj → ℕ → VRObj
VE = envOf base

-- ── §1. √2 is irrational: descent on VR's naturals ──────────────────────────────────────────────────────────────
s-inj : {x y : VRObj} → succ x ≡ succ y → x ≡ y
s-inj {x} {y} h = P4-succ-inj x y h

succ≢base : {x : VRObj} → succ x ≡ base → ⊥
succ≢base ()

dd : (c : VRObj) → vadd (succ c) (succ c) ≡ succ (succ (vadd c c))
dd c = cong succ (vadd-succ-left c c)

v-parity : (v : VRObj) → Σ VRObj (λ r → v ≡ vadd r r) ⊎ Σ VRObj (λ r → v ≡ succ (vadd r r))
v-parity base = inl (base , refl)
v-parity (succ v) with v-parity v
... | inl (r , h) = inr (r , cong succ h)
... | inr (r , h) = inl (succ r , trans (cong succ h) (sym (dd r)))

v-even-ne-odd : (a b : VRObj) → vadd a a ≡ succ (vadd b b) → ⊥
v-even-ne-odd base b ()
v-even-ne-odd (succ a) base h = succ≢base (s-inj (trans (sym (dd a)) h))
v-even-ne-odd (succ a) (succ b) h = v-even-ne-odd a b (s-inj (s-inj (trans (sym (dd a)) (trans h (cong succ (dd b))))))

v-dbl-inj : (a b : VRObj) → vadd a a ≡ vadd b b → a ≡ b
v-dbl-inj base base h = refl
v-dbl-inj base (succ b) ()
v-dbl-inj (succ a) base ()
v-dbl-inj (succ a) (succ b) h = cong succ (v-dbl-inj a b (s-inj (s-inj (trans (sym (dd a)) (trans h (dd b))))))

v-sq-even : (r : VRObj) → vmul (vadd r r) (vadd r r) ≡ vadd (vadd (vmul r r) (vmul r r)) (vadd (vmul r r) (vmul r r))
v-sq-even r = vring (VE (r ∷ [])) (pmul (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0)))
  (padd (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0))) (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0)))) refl

oddX : VRObj → VRObj
oddX r = vadd (vadd (vmul r r) (vmul r r)) (vadd r r)

v-sq-odd : (r : VRObj) → vmul (succ (vadd r r)) (succ (vadd r r)) ≡ succ (vadd (oddX r) (oddX r))
v-sq-odd r = vring (VE (r ∷ [])) (pmul (padd (padd (atom 0) (atom 0)) pone) (padd (padd (atom 0) (atom 0)) pone))
  (padd (padd X X) pone) refl
  where
  X : PE
  X = padd (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0))) (padd (atom 0) (atom 0))

mutual
  sq2-desc-le : (n q p : VRObj) → vle q n → vadd (vmul p p) (vmul p p) ≡ vmul q q → q ≡ base
  sq2-desc-le base q p hq h = vle-antisymm hq (vle-zero-left q)
  sq2-desc-le (succ n) q p hq h with v-parity q
  ... | inr (r , hr) = ⊥-elim (v-even-ne-odd (vmul p p) (oddX r) (trans h (trans (cong (λ z → vmul z z) hr) (v-sq-odd r))))
  ... | inl (r , hr) = trans hr (cong (λ z → vadd z z) (even-case n r p (subst (λ z → vle z (succ n)) hr hq) h1))
    where
    h1 : vmul p p ≡ vadd (vmul r r) (vmul r r)
    h1 = v-dbl-inj (vmul p p) (vadd (vmul r r) (vmul r r)) (trans h (trans (cong (λ z → vmul z z) hr) (v-sq-even r)))

  even-case : (n r p : VRObj) → vle (vadd r r) (succ n) → vmul p p ≡ vadd (vmul r r) (vmul r r) → r ≡ base
  even-case n r p hq h1 with v-parity p
  ... | inr (u , hu) = ⊥-elim (v-even-ne-odd (vmul r r) (oddX u) (trans (sym h1) (trans (cong (λ z → vmul z z) hu) (v-sq-odd u))))
  ... | inl (u , hu) = even-step n r u hq
          (v-dbl-inj (vadd (vmul u u) (vmul u u)) (vmul r r) (trans (sym (trans (cong (λ z → vmul z z) hu) (v-sq-even u))) h1))

  even-step : (n r u : VRObj) → vle (vadd r r) (succ n) → vadd (vmul u u) (vmul u u) ≡ vmul r r → r ≡ base
  even-step n base u hq h2 = refl
  even-step n (succ r') u hq h2 = ⊥-elim (succ≢base (sq2-desc-le n (succ r') u hle h2))
    where
    hle : vle (succ r') n
    hle = vle-trans (r' , refl) (to vle-succ-succ-iff hq)

sq2-descent : (q p : VRObj) → vadd (vmul p p) (vmul p p) ≡ vmul q q → q ≡ base
sq2-descent q p h = sq2-desc-le q q p (vle-refl q) h

-- ── §2. Quantitatively: rationals keep away from y² = ½ ─────────────────────────────────────────────────────────
sqp : (n : VRObj) → intEq (imul (mk n base) (mk n base)) (mk (vmul n n) base)
sqp n = vring (VE (n ∷ [])) (padd (padd (pmul (atom 0) (atom 0)) (pmul pzero pzero)) pzero)
  (padd (padd (pmul (atom 0) pzero) (pmul pzero (atom 0))) (pmul (atom 0) (atom 0))) refl

sqn : (n : VRObj) → intEq (imul (mk base n) (mk base n)) (mk (vmul n n) base)
sqn n = vring (VE (n ∷ [])) (padd (padd (pmul pzero pzero) (pmul (atom 0) (atom 0))) pzero)
  (padd (padd (pmul pzero (atom 0)) (pmul (atom 0) pzero)) (pmul (atom 0) (atom 0))) refl

int-sq-canon : (e : IntExpr) → Σ VRObj (λ n → intEq (imul e e) (mk (vmul n n) base) ×
  (intEq e (mk n base) ⊎ intEq e (mk base n)))
int-sq-canon e with canonical-form e
... | inl (n , hn) = n , intEq-trans (imul e e) (imul (mk n base) (mk n base)) (mk (vmul n n) base)
                          (imul-respects e (mk n base) e (mk n base) hn hn) (sqp n) , inl hn
... | inr (n , hn) = n , intEq-trans (imul e e) (imul (mk base n) (mk base n)) (mk (vmul n n) base)
                          (imul-respects e (mk base n) e (mk base n) hn hn) (sqn n) , inr hn

zero-of : (Q : IntExpr) (q : VRObj) → q ≡ base → intEq Q (mk q base) ⊎ intEq Q (mk base q) → intEq Q zeroI
zero-of Q q refl (inl e) = e
zero-of Q q refl (inr e) = e

int-two-sq-ne : (P Q : IntExpr) → intPos Q → intEq (iadd (imul P P) (imul P P)) (imul Q Q) → ⊥
int-two-sq-ne P Q hQ h = ne-zero-of-intPos Q hQ (zero-of Q q (sq2-descent q p h3) hqs)
  where
  cp = int-sq-canon P
  cq = int-sq-canon Q
  p : VRObj
  p = fst cp
  q : VRObj
  q = fst cq
  hp : intEq (imul P P) (mk (vmul p p) base)
  hp = fst (snd cp)
  hq : intEq (imul Q Q) (mk (vmul q q) base)
  hq = fst (snd cq)
  hqs : intEq Q (mk q base) ⊎ intEq Q (mk base q)
  hqs = snd (snd cq)
  h2 : intEq (iadd (mk (vmul p p) base) (mk (vmul p p) base)) (mk (vmul q q) base)
  h2 = intEq-trans (iadd (mk (vmul p p) base) (mk (vmul p p) base)) (iadd (imul P P) (imul P P)) (mk (vmul q q) base)
         (intEq-symm (iadd (imul P P) (imul P P)) (iadd (mk (vmul p p) base) (mk (vmul p p) base))
           (iadd-respects (imul P P) (mk (vmul p p) base) (imul P P) (mk (vmul p p) base) hp hp))
         (intEq-trans (iadd (imul P P) (imul P P)) (imul Q Q) (mk (vmul q q) base) h hq)
  h3 : vadd (vmul p p) (vmul p p) ≡ vmul q q
  h3 = trans h2 (vadd-zero-left (vmul q q))

sq : QExpr → QExpr
sq y = qsub (qmul y y) (qeps 1)

leq2 : (e f : IntExpr) → intEq e f → intLe e f × intLe f e
leq2 e f h = intLe-of-intEq e f h , intLe-of-intEq f e (intEq-symm e f h)

sq-half-num : (y : QExpr) → intLe oneI (num (sq y)) ⊎ intLe (num (sq y)) (ineg oneI)
sq-half-num y with intLt-trichotomy zeroI (num (sq y))
... | inl h = inl (ilin (envI ((num (sq y)) ∷ [])) (((padd pzero pone) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pone (atom 0) ((h) , tt) refl)
... | inr (inr h) = inr (ilin (envI ((num (sq y)) ∷ [])) (((padd (atom 0) pone) , pzero) ∷ []) (1 ∷ []) 0 0 (atom 0) (pneg pone) ((h) , tt) refl)
... | inr (inl h) = ⊥-elim (int-two-sq-ne (num y) (den y) (den-pos y) (intLe-antisymm (iadd (imul (num y) (num y)) (imul (num y) (num y))) (imul (den y) (den y)) up dn))
  where
  N D P1 : IntExpr
  N = num y
  D = den y
  P1 = pow2 1
  m : intEq (imul (imul N N) P1) (imul (imul N N) (iadd oneI oneI))
  m = imul-respects (imul N N) (imul N N) P1 (iadd oneI oneI) (intEq-refl (imul N N)) (pow2-succ 0)
  mm2 = leq2 (imul (imul N N) P1) (imul (imul N N) (iadd oneI oneI)) m
  m1 : intLe (imul (imul N N) P1) (imul (imul N N) (iadd oneI oneI))
  m1 = fst mm2
  m2 : intLe (imul (imul N N) (iadd oneI oneI)) (imul (imul N N) P1)
  m2 = snd mm2
  zz = leq2 zeroI (num (sq y)) h
  z1 : intLe zeroI (num (sq y))
  z1 = fst zz
  z2 : intLe (num (sq y)) zeroI
  z2 = snd zz
  up : intLe (iadd (imul N N) (imul N N)) (imul D D)
  up = (ilin (envI ((num y) ∷ (den y) ∷ (pow2 1) ∷ [])) (((pmul (pmul (atom 0) (atom 0)) (atom 2)) , (pmul (pmul (atom 0) (atom 0)) (padd pone pone))) ∷ ((pmul (pmul (atom 0) (atom 0)) (padd pone pone)) , (pmul (pmul (atom 0) (atom 0)) (atom 2))) ∷ (pzero , (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1))))) ∷ ((padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) , pzero) ∷ []) (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0))) (pmul (atom 1) (atom 1)) ((m1) , (m2) , (z1) , (z2) , tt) refl)
  dn : intLe (imul D D) (iadd (imul N N) (imul N N))
  dn = (ilin (envI ((num y) ∷ (den y) ∷ (pow2 1) ∷ [])) (((pmul (pmul (atom 0) (atom 0)) (atom 2)) , (pmul (pmul (atom 0) (atom 0)) (padd pone pone))) ∷ ((pmul (pmul (atom 0) (atom 0)) (padd pone pone)) , (pmul (pmul (atom 0) (atom 0)) (atom 2))) ∷ (pzero , (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1))))) ∷ ((padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) , pzero) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (pmul (atom 1) (atom 1)) (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0))) ((m1) , (m2) , (z1) , (z2) , tt) refl)

K2 : QExpr → ℕ
K2 y = suc (fuel y + fuel y)

sq-half-gap : (y : QExpr) → qle (qeps (K2 y)) (sq y) ⊎ qle (sq y) (qneg (qeps (K2 y)))
sq-half-gap y with sq-half-num y
... | inl h = inl (ilin (envI ((num y) ∷ (den y) ∷ (pow2 1) ∷ (pow2 (K2 y)) ∷ (pow2 (fuel y + fuel y)) ∷ (pow2 (fuel y)) ∷ [])) (((atom 1) , (atom 5)) ∷ ((pmul (atom 1) (atom 1)) , (pmul (atom 5) (atom 1))) ∷ ((pmul (atom 1) (atom 5)) , (pmul (atom 5) (atom 5))) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 4) , (pmul (atom 5) (atom 5))) ∷ ((pmul (atom 5) (atom 5)) , (atom 4)) ∷ ((pmul (pmul (atom 1) (atom 1)) (atom 2)) , (pmul (pmul (atom 1) (atom 1)) (padd pone pone))) ∷ ((pmul (pmul (atom 1) (atom 1)) (padd pone pone)) , (pmul (pmul (atom 1) (atom 1)) (atom 2))) ∷ ((pmul pone (atom 3)) , (pmul (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) (atom 3))) ∷ []) (0 ∷ 2 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (pmul pone (pmul (pmul (atom 1) (atom 1)) (atom 2))) (pmul (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) (atom 3)) ((hQ) , (a1) , (a2) , (k1a) , (k1b) , (k2a) , (k2b) , (hda) , (hdb) , (mm) , tt) refl)
  where
  D F M K : IntExpr
  D = den y
  F = pow2 (fuel y)
  M = pow2 (fuel y + fuel y)
  K = pow2 (K2 y)
  hQ : intLe D F
  hQ = den-le-fuel y
  a1 : intLe (imul D D) (imul F D)
  a1 = intLe-mul-right D F D (den-pos y) (den-le-fuel y)
  a2 : intLe (imul D F) (imul F F)
  a2 = intLe-mul-right D F F (pow2-pos (fuel y)) (den-le-fuel y)
  k1 = leq2 K (iadd M M) (pow2-succ (fuel y + fuel y))
  k1a : intLe K (iadd M M)
  k1a = fst k1
  k1b : intLe (iadd M M) K
  k1b = snd k1
  k2 = leq2 M (imul F F) (pow2-add (fuel y) (fuel y))
  k2a : intLe M (imul F F)
  k2a = fst k2
  k2b : intLe (imul F F) M
  k2b = snd k2
  hd = leq2 (imul (imul D D) (pow2 1)) (imul (imul D D) (iadd oneI oneI))
         (imul-respects (imul D D) (imul D D) (pow2 1) (iadd oneI oneI) (intEq-refl (imul D D)) (pow2-succ 0))
  hda : intLe (imul (imul D D) (pow2 1)) (imul (imul D D) (iadd oneI oneI))
  hda = fst hd
  hdb : intLe (imul (imul D D) (iadd oneI oneI)) (imul (imul D D) (pow2 1))
  hdb = snd hd
  mm : intLe (imul oneI K) (imul (num (sq y)) K)
  mm = intLe-mul-right oneI (num (sq y)) K (pow2-pos (K2 y)) h
... | inr h = inr (ilin (envI ((num y) ∷ (den y) ∷ (pow2 1) ∷ (pow2 (K2 y)) ∷ (pow2 (fuel y + fuel y)) ∷ (pow2 (fuel y)) ∷ [])) (((atom 1) , (atom 5)) ∷ ((pmul (atom 1) (atom 1)) , (pmul (atom 5) (atom 1))) ∷ ((pmul (atom 1) (atom 5)) , (pmul (atom 5) (atom 5))) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 4) , (pmul (atom 5) (atom 5))) ∷ ((pmul (atom 5) (atom 5)) , (atom 4)) ∷ ((pmul (pmul (atom 1) (atom 1)) (atom 2)) , (pmul (pmul (atom 1) (atom 1)) (padd pone pone))) ∷ ((pmul (pmul (atom 1) (atom 1)) (padd pone pone)) , (pmul (pmul (atom 1) (atom 1)) (atom 2))) ∷ ((pmul (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) (atom 3)) , (pmul (pneg pone) (atom 3))) ∷ []) (0 ∷ 2 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (pmul (padd (pmul (pmul (atom 0) (atom 0)) (atom 2)) (pmul (pneg pone) (pmul (atom 1) (atom 1)))) (atom 3)) (pmul (pneg pone) (pmul (pmul (atom 1) (atom 1)) (atom 2))) ((hQ) , (a1) , (a2) , (k1a) , (k1b) , (k2a) , (k2b) , (hda) , (hdb) , (mm) , tt) refl)
  where
  D F M K : IntExpr
  D = den y
  F = pow2 (fuel y)
  M = pow2 (fuel y + fuel y)
  K = pow2 (K2 y)
  hQ : intLe D F
  hQ = den-le-fuel y
  a1 : intLe (imul D D) (imul F D)
  a1 = intLe-mul-right D F D (den-pos y) (den-le-fuel y)
  a2 : intLe (imul D F) (imul F F)
  a2 = intLe-mul-right D F F (pow2-pos (fuel y)) (den-le-fuel y)
  k1 = leq2 K (iadd M M) (pow2-succ (fuel y + fuel y))
  k1a : intLe K (iadd M M)
  k1a = fst k1
  k1b : intLe (iadd M M) K
  k1b = snd k1
  k2 = leq2 M (imul F F) (pow2-add (fuel y) (fuel y))
  k2a : intLe M (imul F F)
  k2a = fst k2
  k2b : intLe (imul F F) M
  k2b = snd k2
  hd = leq2 (imul (imul D D) (pow2 1)) (imul (imul D D) (iadd oneI oneI))
         (imul-respects (imul D D) (imul D D) (pow2 1) (iadd oneI oneI) (intEq-refl (imul D D)) (pow2-succ 0))
  hda : intLe (imul (imul D D) (pow2 1)) (imul (imul D D) (iadd oneI oneI))
  hda = fst hd
  hdb : intLe (imul (imul D D) (iadd oneI oneI)) (imul (imul D D) (pow2 1))
  hdb = snd hd
  mm : intLe (imul (num (sq y)) K) (imul (ineg oneI) K)
  mm = intLe-mul-right (num (sq y)) (ineg oneI) K (pow2-pos (K2 y)) h

-- ── §3. The act: tents in s = y² − ½, a finite maximum, and the map ─────────────────────────────────────────────
gt : ℕ → QExpr → QExpr
gt t s = qmx qzero (qmn (qsub (qeps (suc (suc t))) s) (qsub s (qneg (qeps (suc (suc t))))))

gterm : (ℕ → Bool) → ℕ → QExpr → QExpr
gterm b t s = sel (b t) (gt t s)

gmax : (ℕ → Bool) → ℕ → QExpr → QExpr
gmax b zero s = qzero
gmax b (suc N) s = qmx (gmax b N s) (gterm b N s)

lip1-gt : (t : ℕ) → Lip1 (gt t)
lip1-gt t = lip1-qmx (λ _ → qzero) (λ s → qmn (qsub (qeps (suc (suc t))) s) (qsub s (qneg (qeps (suc (suc t))))))
  (lip1-const qzero)
  (lip1-qmn (λ s → qsub (qeps (suc (suc t))) s) (λ s → qsub s (qneg (qeps (suc (suc t)))))
    (lip1-sub-l (qeps (suc (suc t)))) (lip1-sub-r (qneg (qeps (suc (suc t))))))

lip1-gsel : (c : Bool) (g : QExpr → QExpr) → Lip1 g → Lip1 (λ x → sel c (g x))
lip1-gsel true g hg = hg
lip1-gsel false g hg = lip1-const qzero

lip1-gterm : (b : ℕ → Bool) (t : ℕ) → Lip1 (gterm b t)
lip1-gterm b t = lip1-gsel (b t) (gt t) (lip1-gt t)

lip1-gmax : (b : ℕ → Bool) (N : ℕ) → Lip1 (gmax b N)
lip1-gmax b zero = lip1-const qzero
lip1-gmax b (suc N) = lip1-qmx (gmax b N) (gterm b N) (lip1-gmax b N) (lip1-gterm b N)

gt-nonneg : (t : ℕ) (s : QExpr) → qle qzero (gt t s)
gt-nonneg t s = qmx-ge-l qzero (qmn (qsub (qeps (suc (suc t))) s) (qsub s (qneg (qeps (suc (suc t))))))

sel-nonneg' : (c : Bool) (v : QExpr) → qle qzero v → qle qzero (sel c v)
sel-nonneg' true v h = h
sel-nonneg' false v h = qle-refl qzero

sel-le' : (c : Bool) (v U : QExpr) → qle qzero U → qle v U → qle (sel c v) U
sel-le' true v U h0 h = h
sel-le' false v U h0 h = h0

sel-false : (c : Bool) (v : QExpr) → c ≡ false → qle (sel c v) qzero
sel-false false v refl = qle-refl qzero
sel-false true v ()

gsel-zero : (c : Bool) (v : QExpr) → qEq v qzero → qEq (sel c v) qzero
gsel-zero true v h = h
gsel-zero false v h = qEq-refl qzero

gterm-nonneg : (b : ℕ → Bool) (t : ℕ) (s : QExpr) → qle qzero (gterm b t s)
gterm-nonneg b t s = sel-nonneg' (b t) (gt t s) (gt-nonneg t s)

gmax-nonneg : (b : ℕ → Bool) (s : QExpr) (N : ℕ) → qle qzero (gmax b N s)
gmax-nonneg b s zero = qle-refl qzero
gmax-nonneg b s (suc N) = qle-trans qzero (gmax b N s) (qmx (gmax b N s) (gterm b N s)) (gmax-nonneg b s N)
  (qmx-ge-l (gmax b N s) (gterm b N s))

gt-le : (t : ℕ) (s : QExpr) → qle (gt t s) (qeps (suc (suc t)))
gt-le t s = qmx-le qzero m e (qeps-nonneg (suc (suc t))) (go (qle-total qzero s))
  where
  e : QExpr
  e = qeps (suc (suc t))
  m : QExpr
  m = qmn (qsub e s) (qsub s (qneg e))
  go : qle qzero s ⊎ qle s qzero → qle m e
  go (inl h) = (lin (envR ((m) ∷ (s) ∷ (e) ∷ [])) (((atom 0) , (padd (atom 2) (pneg (atom 1)))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((qmn-le-l (qsub e s) (qsub s (qneg e))) , (h) , tt) refl)
  go (inr h) = (lin (envR ((m) ∷ (s) ∷ (e) ∷ [])) (((atom 0) , (padd (atom 1) (pneg (pneg (atom 2))))) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((qmn-le-r (qsub e s) (qsub s (qneg e))) , (h) , tt) refl)

gterm-le : (b : ℕ → Bool) (t : ℕ) (s : QExpr) → qle (gterm b t s) (qeps 2)
gterm-le b t s = sel-le' (b t) (gt t s) (qeps 2) (qeps-nonneg 2)
  (qle-trans (gt t s) (qeps (suc (suc t))) (qeps 2) (gt-le t s) (rc-qeps-anti {2} {suc (suc t)} (s≤s (s≤s z≤n))))

gmax-le : (b : ℕ → Bool) (s : QExpr) (N : ℕ) → qle (gmax b N s) (qeps 2)
gmax-le b s zero = qeps-nonneg 2
gmax-le b s (suc N) = qmx-le (gmax b N s) (gterm b N s) (qeps 2) (gmax-le b s N) (gterm-le b N s)

gt-ge : (t : ℕ) (s d : QExpr) → qclose s qzero d → qle (qsub (qeps (suc (suc t))) d) (gt t s)
gt-ge t s d h = qle-trans (qsub e d) m (gt t s) (qmn-ge (qsub e s) (qsub s (qneg e)) (qsub e d) c1 c2) (qmx-ge-r qzero m)
  where
  e : QExpr
  e = qeps (suc (suc t))
  m : QExpr
  m = qmn (qsub e s) (qsub s (qneg e))
  h1 : qle (qsub s qzero) d
  h1 = fst h
  h2 : qle (qneg d) (qsub s qzero)
  h2 = snd h
  c1 : qle (qsub e d) (qsub e s)
  c1 = (lin (envR ((s) ∷ (d) ∷ (e) ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 1))) (padd (atom 2) (pneg (atom 0))) ((h1) , tt) refl)
  c2 : qle (qsub e d) (qsub s (qneg e))
  c2 = (lin (envR ((s) ∷ (d) ∷ (e) ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 1))) (padd (atom 0) (pneg (pneg (atom 2)))) ((h2) , tt) refl)

nf : QExpr → ℕ
nf y = suc (suc (fuel y + fuel y))

le-plus : (m i : ℕ) → m ≤ plus m i
le-plus m zero = ≤-refl
le-plus m (suc i) = ≤-trans (le-plus m i) ≤-suc

-- Past nf y no tent reaches y — by §2.
gt-zero-past : (y : QExpr) (i : ℕ) → qEq (gt (plus (nf y) i) (sq y)) qzero
gt-zero-past y i = qle-antisymm (gt T S) qzero up (gt-nonneg T S)
  where
  T : ℕ
  T = plus (nf y) i
  S : QExpr
  S = sq y
  e : QExpr
  e = qeps (suc (suc T))
  k : QExpr
  k = qeps (K2 y)
  m : QExpr
  m = qmn (qsub e S) (qsub S (qneg e))
  a : qle e k
  a = rc-qeps-anti {K2 y} {suc (suc T)} (≤-trans ≤-suc (≤-trans (le-plus (nf y) i) (≤-trans ≤-suc ≤-suc)))
  go : qle k S ⊎ qle S (qneg k) → qle m qzero
  go (inl h) = (lin (envR ((m) ∷ (S) ∷ (e) ∷ (k) ∷ [])) (((atom 0) , (padd (atom 2) (pneg (atom 1)))) ∷ ((atom 3) , (atom 1)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) pzero ((qmn-le-l (qsub e S) (qsub S (qneg e))) , (h) , (a) , tt) refl)
  go (inr h) = (lin (envR ((m) ∷ (S) ∷ (e) ∷ (k) ∷ [])) (((atom 0) , (padd (atom 1) (pneg (pneg (atom 2))))) ∷ ((atom 1) , (pneg (atom 3))) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) pzero ((qmn-le-r (qsub e S) (qsub S (qneg e))) , (h) , (a) , tt) refl)
  up : qle (gt T S) qzero
  up = qmx-le qzero m qzero (qle-refl qzero) (go (sq-half-gap y))

gmax-stable : (b : ℕ → Bool) (y : QExpr) (i : ℕ) → qEq (gmax b (plus (nf y) i) (sq y)) (gmax b (nf y) (sq y))
gmax-stable b y zero = qEq-refl (gmax b (nf y) (sq y))
gmax-stable b y (suc i) = stable-aux C T R (gmax-stable b y i)
  (gsel-zero (b (plus (nf y) i)) (gt (plus (nf y) i) (sq y)) (gt-zero-past y i))
  (gmax-nonneg b (sq y) (plus (nf y) i)) (qmx-cases C T)
  where
  C T R : QExpr
  C = gmax b (plus (nf y) i) (sq y)
  T = gterm b (plus (nf y) i) (sq y)
  R = gmax b (nf y) (sq y)

-- The row's weight at y: the maximum of the tents that can reach y — a finite maximum of rationals.
gA : (ℕ → Bool) → QExpr → QExpr
gA b y = gmax b (nf y) (sq y)

gA-close : (b : ℕ → Bool) (y y' e : QExpr) → qclose (sq y) (sq y') e → qclose (gA b y) (gA b y') e
gA-close b y y' e h = (lin (envR ((gA b y) ∷ (gA b y') ∷ (gmax b M (sq y)) ∷ (gmax b M (sq y')) ∷ (e) ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((atom 2) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) ((fst c) , (hx1) , (hx2) , (hy1) , (hy2) , tt) refl) ,
  (lin (envR ((gA b y) ∷ (gA b y') ∷ (gmax b M (sq y)) ∷ (gmax b M (sq y')) ∷ (e) ∷ [])) (((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 1))) ((snd c) , (hx1) , (hx2) , (hy1) , (hy2) , tt) refl)
  where
  M : ℕ
  M = plus (nf y) (nf y')
  hx : qEq (gmax b M (sq y)) (gA b y)
  hx = gmax-stable b y (nf y')
  hy : qEq (gmax b M (sq y')) (gA b y')
  hy = subst (λ n → qEq (gmax b n (sq y')) (gA b y')) (plus-comm (nf y') (nf y)) (gmax-stable b y' (nf y))
  hx1 = qle-of-qEq (gmax b M (sq y)) (gA b y) hx
  hx2 = qle-of-qEq (gA b y) (gmax b M (sq y)) (qEq-symm (gmax b M (sq y)) (gA b y) hx)
  hy1 = qle-of-qEq (gmax b M (sq y')) (gA b y') hy
  hy2 = qle-of-qEq (gA b y') (gmax b M (sq y')) (qEq-symm (gmax b M (sq y')) (gA b y') hy)
  c : qclose (gmax b M (sq y)) (gmax b M (sq y')) e
  c = lip1-gmax b M (sq y) (sq y') e h

gA-nonneg : (b : ℕ → Bool) (y : QExpr) → qle qzero (gA b y)
gA-nonneg b y = gmax-nonneg b (sq y) (nf y)

gA-le : (b : ℕ → Bool) (y : QExpr) → qle (gA b y) (qeps 2)
gA-le b y = gmax-le b (sq y) (nf y)

gmax-ge-at : (b : ℕ → Bool) (s : QExpr) (t i : ℕ) → qle (gterm b t s) (gmax b (plus (suc t) i) s)
gmax-ge-at b s t zero = qmx-ge-r (gmax b t s) (gterm b t s)
gmax-ge-at b s t (suc i) = qle-trans (gterm b t s) (gmax b (plus (suc t) i) s) (gmax b (plus (suc t) (suc i)) s)
  (gmax-ge-at b s t i) (qmx-ge-l (gmax b (plus (suc t) i) s) (gterm b (plus (suc t) i) s))

gA-ge : (b : ℕ → Bool) (y : QExpr) (t : ℕ) → qle (gterm b t (sq y)) (gA b y)
gA-ge b y t = qle-trans (gterm b t (sq y)) (gmax b (plus (suc t) (nf y)) (sq y)) (gA b y)
  (gmax-ge-at b (sq y) t (nf y)) (qle-of-qEq (gmax b (plus (suc t) (nf y)) (sq y)) (gA b y) st)
  where
  st : qEq (gmax b (plus (suc t) (nf y)) (sq y)) (gA b y)
  st = subst (λ n → qEq (gmax b n (sq y)) (gA b y)) (plus-comm (nf y) (suc t)) (gmax-stable b y (suc t))

gmax-none : (b : ℕ → Bool) → ((n : ℕ) → b n ≡ false) → (s : QExpr) (N : ℕ) → qle (gmax b N s) qzero
gmax-none b hb s zero = qle-refl qzero
gmax-none b hb s (suc N) = qmx-le (gmax b N s) (gterm b N s) qzero (gmax-none b hb s N) (sel-false (b N) (gt N s) (hb N))

gA-none : (b : ℕ → Bool) → ((n : ℕ) → b n ≡ false) → (y : QExpr) → qle (gA b y) qzero
gA-none b hb y = gmax-none b hb (sq y) (nf y)

F1 : (ℕ → Bool) → (ℕ → Bool) → QExpr → QExpr → QExpr
F1 α β x y = qadd (qsub x (qmul (gA α y) x)) (qmul (gA β y) (qsub qone x))

F2 : QExpr → QExpr
F2 y = qsub y (qmul (qeps 2) (sq y))

-- |y² − y'²| ≤ 2δ on the unit interval.
sq-close : (y y' d : QExpr) → inUnit y → inUnit y' → qclose y y' d → qclose (sq y) (sq y') (qadd d d)
sq-close y y' d hy hy' h =
  (lin (envR ((y) ∷ (y') ∷ (d) ∷ (qeps 1) ∷ [])) (((padd (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (atom 1))) (pneg pzero)) , (pmul (atom 2) (padd pone pone))) ∷ []) (1 ∷ []) 0 0 (padd (padd (pmul (atom 0) (atom 0)) (pneg (atom 3))) (pneg (padd (pmul (atom 1) (atom 1)) (pneg (atom 3))))) (padd (atom 2) (atom 2)) ((fst mb) , tt) refl) ,
  (lin (envR ((y) ∷ (y') ∷ (d) ∷ (qeps 1) ∷ [])) (((pneg (pmul (atom 2) (padd pone pone))) , (padd (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (atom 1))) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (pneg (padd (atom 2) (atom 2))) (padd (padd (pmul (atom 0) (atom 0)) (pneg (atom 3))) (pneg (padd (pmul (atom 1) (atom 1)) (pneg (atom 3))))) ((snd mb) , tt) refl)
  where
  a : qclose (qsub y y') qzero d
  a = (lin (envR ((y) ∷ (y') ∷ (d) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((fst h) , tt) refl) , (lin (envR ((y) ∷ (y') ∷ (d) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd h) , tt) refl)
  y0 = fst hy
  y1 = snd hy
  z0 = fst hy'
  z1 = snd hy'
  c : qclose (qadd y y') qzero (qadd qone qone)
  c = (lin (envR ((y) ∷ (y') ∷ [])) (((atom 0) , pone) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg pzero)) (padd pone pone) ((y1) , (z1) , tt) refl) , (lin (envR ((y) ∷ (y') ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 2 (pneg (padd pone pone)) (padd (padd (atom 0) (atom 1)) (pneg pzero)) ((y0) , (z0) , tt) refl)
  mb : qclose (qmul (qsub y y') (qadd y y')) qzero (qmul d (qadd qone qone))
  mb = qmul-abs-bound (qsub y y') (qadd y y') d (qadd qone qone) a c

-- |a·u − a'·u'| ≤ M·e2 + e1 when |a| ≤ M, |a − a'| ≤ e1, |u − u'| ≤ e2, |u'| ≤ 1.
prod-close : (a a' u u' M e1 e2 : QExpr) → qclose a qzero M → qclose a a' e1 → qclose u u' e2 → qclose u' qzero qone →
  qclose (qmul a u) (qmul a' u') (qadd (qmul M e2) e1)
prod-close a a' u u' M e1 e2 ha haa huu hu =
  (lin (envR ((a) ∷ (a') ∷ (u) ∷ (u') ∷ (M) ∷ (e1) ∷ (e2) ∷ [])) (((padd (pmul (atom 0) (padd (atom 2) (pneg (atom 3)))) (pneg pzero)) , (pmul (atom 4) (atom 6))) ∷ ((padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 3)) (pneg pzero)) , (pmul (atom 5) pone)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 3)))) (padd (pmul (atom 4) (atom 6)) (atom 5)) ((fst m) , (fst n) , tt) refl) ,
  (lin (envR ((a) ∷ (a') ∷ (u) ∷ (u') ∷ (M) ∷ (e1) ∷ (e2) ∷ [])) (((pneg (pmul (atom 4) (atom 6))) , (padd (pmul (atom 0) (padd (atom 2) (pneg (atom 3)))) (pneg pzero))) ∷ ((pneg (pmul (atom 5) pone)) , (padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 3)) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (pmul (atom 4) (atom 6)) (atom 5))) (padd (pmul (atom 0) (atom 2)) (pneg (pmul (atom 1) (atom 3)))) ((snd m) , (snd n) , tt) refl)
  where
  b1 : qclose (qsub u u') qzero e2
  b1 = (lin (envR ((u) ∷ (u') ∷ (e2) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((fst huu) , tt) refl) , (lin (envR ((u) ∷ (u') ∷ (e2) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd huu) , tt) refl)
  b2 : qclose (qsub a a') qzero e1
  b2 = (lin (envR ((a) ∷ (a') ∷ (e1) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((fst haa) , tt) refl) , (lin (envR ((a) ∷ (a') ∷ (e1) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd haa) , tt) refl)
  m : qclose (qmul a (qsub u u')) qzero (qmul M e2)
  m = qmul-abs-bound a (qsub u u') M e2 ha b1
  n : qclose (qmul (qsub a a') u') qzero (qmul e1 qone)
  n = qmul-abs-bound (qsub a a') u' e1 qone b2 hu

gA-small : (b : ℕ → Bool) (y : QExpr) → qclose (gA b y) qzero (qeps 2)
gA-small b y = (lin (envR ((gA b y) ∷ (qeps 2) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 1) ((gA-le b y) , tt) refl) , (lin (envR ((gA b y) ∷ (qeps 2) ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 1)) (padd (atom 0) (pneg pzero)) ((gA-nonneg b y) , (qeps-nonneg 2) , tt) refl)

unit-small : (x : QExpr) → inUnit x → qclose x qzero qone
unit-small x hx = (lin (envR ((x) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) pone ((snd hx) , tt) refl) , (lin (envR ((x) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 (pneg pone) (padd (atom 0) (pneg pzero)) ((fst hx) , tt) refl)

unit-small' : (x : QExpr) → inUnit x → qclose (qsub qone x) qzero qone
unit-small' x hx = (lin (envR ((x) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (padd (padd pone (pneg (atom 0))) (pneg pzero)) pone ((fst hx) , tt) refl) , (lin (envR ((x) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 1 (pneg pone) (padd (padd pone (pneg (atom 0))) (pneg pzero)) ((snd hx) , tt) refl)

close-mono : (u v e e' : QExpr) → qclose u v e → qle e e' → qclose u v e'
close-mono u v e e' h he = (lin (envR ((u) ∷ (v) ∷ (e) ∷ (e') ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 3) ((fst h) , (he) , tt) refl) ,
  (lin (envR ((u) ∷ (v) ∷ (e) ∷ (e') ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 3)) (padd (atom 0) (pneg (atom 1))) ((snd h) , (he) , tt) refl)

close-sub-add : (a a' b b' c c' e1 e2 e3 : QExpr) → qclose a a' e1 → qclose b b' e2 → qclose c c' e3 →
  qclose (qadd (qsub a b) c) (qadd (qsub a' b') c') (qadd (qadd e1 e2) e3)
close-sub-add a a' b b' c c' e1 e2 e3 ha hb hc =
  (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (c) ∷ (c') ∷ (e1) ∷ (e2) ∷ (e3) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 6)) ∷ ((pneg (atom 7)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((padd (atom 4) (pneg (atom 5))) , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (atom 0) (pneg (atom 2))) (atom 4)) (pneg (padd (padd (atom 1) (pneg (atom 3))) (atom 5)))) (padd (padd (atom 6) (atom 7)) (atom 8)) ((fst ha) , (snd hb) , (fst hc) , tt) refl) ,
  (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (c) ∷ (c') ∷ (e1) ∷ (e2) ∷ (e3) ∷ [])) (((pneg (atom 6)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 7)) ∷ ((pneg (atom 8)) , (padd (atom 4) (pneg (atom 5)))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 6) (atom 7)) (atom 8))) (padd (padd (padd (atom 0) (pneg (atom 2))) (atom 4)) (pneg (padd (padd (atom 1) (pneg (atom 3))) (atom 5)))) ((snd ha) , (fst hb) , (snd hc) , tt) refl)

close-sub2 : (a a' b b' e1 e2 : QExpr) → qclose a a' e1 → qclose b b' e2 → qclose (qsub a b) (qsub a' b') (qadd e1 e2)
close-sub2 a a' b b' e1 e2 ha hb =
  (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e1) ∷ (e2) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (atom 5)) , (padd (atom 2) (pneg (atom 3)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 2))) (pneg (padd (atom 1) (pneg (atom 3))))) (padd (atom 4) (atom 5)) ((fst ha) , (snd hb) , tt) refl) ,
  (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e1) ∷ (e2) ∷ [])) (((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 5)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 4) (atom 5))) (padd (padd (atom 0) (pneg (atom 2))) (pneg (padd (atom 1) (pneg (atom 3))))) ((snd ha) , (fst hb) , tt) refl)

q2d-le : (d : QExpr) → qle qzero d → qle (qadd (qmul (qeps 2) d) (qadd d d)) (qadd d (qadd d d))
q2d-le d hd = (lin (envR ((qeps 2) ∷ (d) ∷ [])) (((pmul (atom 0) (atom 1)) , (pmul pone (atom 1))) ∷ []) (1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 1)) (padd (atom 1) (atom 1))) (padd (atom 1) (padd (atom 1) (atom 1))) ((m) , tt) refl)
  where
  m = qmul-le-mul-of-nonneg (qeps 2) qone d (qeps-le-one 2) hd

q2dd-le : (d : QExpr) → qle qzero d → qle (qmul (qeps 2) (qadd d d)) (qadd d d)
q2dd-le d hd = (lin (envR ((qeps 2) ∷ (d) ∷ [])) (((pmul (atom 0) (padd (atom 1) (atom 1))) , (pmul pone (padd (atom 1) (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 1) (atom 1))) (padd (atom 1) (atom 1)) ((m) , tt) refl)
  where
  h2 : qle qzero (qadd d d)
  h2 = (lin (envR ((d) ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 pzero (padd (atom 0) (atom 0)) ((hd) , tt) refl)
  m = qmul-le-mul-of-nonneg (qeps 2) qone (qadd d d) (qeps-le-one 2) h2

eps7 : (k : ℕ) → qle (qadd (qadd (qeps (suc (suc (suc k)))) (qadd (qeps (suc (suc (suc k)))) (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k)))))))
  (qadd (qeps (suc (suc (suc k)))) (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k))))))) (qeps k)
eps7 k = (lin (envR ((qeps (suc (suc (suc k)))) ∷ (qeps (suc (suc k))) ∷ (qeps (suc k)) ∷ (qeps k) ∷ [])) (((padd (atom 0) (atom 0)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 0)) ∷ []) (4 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (padd (atom 0) (padd (atom 0) (atom 0)))) (padd (atom 0) (padd (atom 0) (atom 0)))) (atom 3) ((s2) , (s1) , (s0) , (z) , tt) refl)
  where
  s2 = qle-of-qEq (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k))))) (qeps (suc (suc k))) (qeps-succ-add (suc (suc k)))
  s1 = qle-of-qEq (qadd (qeps (suc (suc k))) (qeps (suc (suc k)))) (qeps (suc k)) (qeps-succ-add (suc k))
  s0 = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)
  z = qeps-nonneg (suc (suc (suc k)))

eps3 : (k : ℕ) → qle (qadd (qeps (suc (suc (suc k)))) (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k)))))) (qeps k)
eps3 k = (lin (envR ((qeps (suc (suc (suc k)))) ∷ (qeps (suc (suc k))) ∷ (qeps (suc k)) ∷ (qeps k) ∷ [])) (((padd (atom 0) (atom 0)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 0)) ∷ (pzero , (atom 2)) ∷ []) (6 ∷ 3 ∷ 4 ∷ 0 ∷ 5 ∷ []) 3 0 (padd (atom 0) (padd (atom 0) (atom 0))) (atom 3) ((s2) , (s1) , (s0) , (z) , (z1) , tt) refl)
  where
  s2 = qle-of-qEq (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k))))) (qeps (suc (suc k))) (qeps-succ-add (suc (suc k)))
  s1 = qle-of-qEq (qadd (qeps (suc (suc k))) (qeps (suc (suc k)))) (qeps (suc k)) (qeps-succ-add (suc k))
  s0 = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)
  z = qeps-nonneg (suc (suc (suc k)))
  z1 = qeps-nonneg (suc k)

-- ε_a · ε_b = ε_{a+b}.
qeps-mul : (a b : ℕ) → qEq (qmul (qeps a) (qeps b)) (qeps (a + b))
qeps-mul a b = intLe-antisymm (imul (imul oneI oneI) (pow2 (a + b))) (imul oneI (imul (pow2 a) (pow2 b)))
  (ilin (envI ((pow2 a) ∷ (pow2 b) ∷ (pow2 (a + b)) ∷ [])) (((atom 2) , (pmul (atom 0) (atom 1))) ∷ ((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 0 ∷ []) 0 0 (pmul (pmul pone pone) (atom 2)) (pmul pone (pmul (atom 0) (atom 1))) ((fst p) , (snd p) , tt) refl)
  (ilin (envI ((pow2 a) ∷ (pow2 b) ∷ (pow2 (a + b)) ∷ [])) (((atom 2) , (pmul (atom 0) (atom 1))) ∷ ((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pmul pone (pmul (atom 0) (atom 1))) (pmul (pmul pone pone) (atom 2)) ((fst p) , (snd p) , tt) refl)
  where
  p = leq2 (pow2 (a + b)) (imul (pow2 a) (pow2 b)) (pow2-add a b)

-- The act for two rows: rational at rationals (a finite maximum), one modulus ω k = k + 3.
fixAct : (α β : ℕ → Bool) → UCFun2
fixAct α β = record { f1 = F1 α β ; f2 = λ x y → F2 y ; ω = λ k → suc (suc (suc k)) ; hω = hw }
  where
  hw : (k : ℕ) (x y x' y' : QExpr) → inUnit x → inUnit y → inUnit x' → inUnit y' →
    qclose x x' (qeps (suc (suc (suc k)))) → qclose y y' (qeps (suc (suc (suc k)))) →
    qclose (F1 α β x y) (F1 α β x' y') (qeps k) × qclose (F2 y) (F2 y') (qeps k)
  hw k x y x' y' hx hy hx' hy' cx cy = f1p , f2p
    where
    d : QExpr
    d = qeps (suc (suc (suc k)))
    hd : qle qzero d
    hd = qeps-nonneg (suc (suc (suc k)))
    cs : qclose (sq y) (sq y') (qadd d d)
    cs = sq-close y y' d hy hy' cy
    pa : qclose (qmul (gA α y) x) (qmul (gA α y') x') (qadd (qmul (qeps 2) d) (qadd d d))
    pa = prod-close (gA α y) (gA α y') x x' (qeps 2) (qadd d d) d (gA-small α y) (gA-close α y y' (qadd d d) cs) cx (unit-small x' hx')
    cxo : qclose (qsub qone x) (qsub qone x') d
    cxo = (lin (envR ((x) ∷ (x') ∷ (d) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (padd pone (pneg (atom 0))) (pneg (padd pone (pneg (atom 1))))) (atom 2) ((snd cx) , tt) refl) , (lin (envR ((x) ∷ (x') ∷ (d) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd pone (pneg (atom 0))) (pneg (padd pone (pneg (atom 1))))) ((fst cx) , tt) refl)
    pb : qclose (qmul (gA β y) (qsub qone x)) (qmul (gA β y') (qsub qone x')) (qadd (qmul (qeps 2) d) (qadd d d))
    pb = prod-close (gA β y) (gA β y') (qsub qone x) (qsub qone x') (qeps 2) (qadd d d) d (gA-small β y) (gA-close β y y' (qadd d d) cs) cxo (unit-small' x' hx')
    pa' : qclose (qmul (gA α y) x) (qmul (gA α y') x') (qadd d (qadd d d))
    pa' = close-mono (qmul (gA α y) x) (qmul (gA α y') x') (qadd (qmul (qeps 2) d) (qadd d d)) (qadd d (qadd d d)) pa (q2d-le d hd)
    pb' : qclose (qmul (gA β y) (qsub qone x)) (qmul (gA β y') (qsub qone x')) (qadd d (qadd d d))
    pb' = close-mono (qmul (gA β y) (qsub qone x)) (qmul (gA β y') (qsub qone x')) (qadd (qmul (qeps 2) d) (qadd d d)) (qadd d (qadd d d)) pb (q2d-le d hd)
    f1p : qclose (F1 α β x y) (F1 α β x' y') (qeps k)
    f1p = close-mono (F1 α β x y) (F1 α β x' y') (qadd (qadd d (qadd d (qadd d d))) (qadd d (qadd d d))) (qeps k)
      (close-sub-add x x' (qmul (gA α y) x) (qmul (gA α y') x') (qmul (gA β y) (qsub qone x)) (qmul (gA β y') (qsub qone x'))
        d (qadd d (qadd d d)) (qadd d (qadd d d)) cx pa' pb') (eps7 k)
    b : qclose (qsub (sq y) (sq y')) qzero (qadd d d)
    b = (lin (envR ((sq y) ∷ (sq y') ∷ (d) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (padd (atom 2) (atom 2))) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (padd (atom 2) (atom 2)) ((fst cs) , tt) refl) , (lin (envR ((sq y) ∷ (sq y') ∷ (d) ∷ [])) (((pneg (padd (atom 2) (atom 2))) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (padd (atom 2) (atom 2))) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((snd cs) , tt) refl)
    z2 : qclose (qeps 2) qzero (qeps 2)
    z2 = (lin (envR ((qeps 2) ∷ [])) (((atom 0) , (atom 0)) ∷ []) (0 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 0) ((qle-refl (qeps 2)) , tt) refl) , (lin (envR ((qeps 2) ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 0)) (padd (atom 0) (pneg pzero)) ((qeps-nonneg 2) , tt) refl)
    mb : qclose (qmul (qeps 2) (qsub (sq y) (sq y'))) qzero (qmul (qeps 2) (qadd d d))
    mb = qmul-abs-bound (qeps 2) (qsub (sq y) (sq y')) (qeps 2) (qadd d d) z2 b
    hs : qclose (qmul (qeps 2) (sq y)) (qmul (qeps 2) (sq y')) (qmul (qeps 2) (qadd d d))
    hs = (lin (envR ((qeps 2) ∷ (sq y) ∷ (sq y') ∷ (d) ∷ [])) (((padd (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) (pneg pzero)) , (pmul (atom 0) (padd (atom 3) (atom 3)))) ∷ []) (1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) (pmul (atom 0) (padd (atom 3) (atom 3))) ((fst mb) , tt) refl) ,
         (lin (envR ((qeps 2) ∷ (sq y) ∷ (sq y') ∷ (d) ∷ [])) (((pneg (pmul (atom 0) (padd (atom 3) (atom 3)))) , (padd (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (pneg (pmul (atom 0) (padd (atom 3) (atom 3)))) (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) ((snd mb) , tt) refl)
    hs' : qclose (qmul (qeps 2) (sq y)) (qmul (qeps 2) (sq y')) (qadd d d)
    hs' = close-mono (qmul (qeps 2) (sq y)) (qmul (qeps 2) (sq y')) (qmul (qeps 2) (qadd d d)) (qadd d d) hs (q2dd-le d hd)
    f2p : qclose (F2 y) (F2 y') (qeps k)
    f2p = close-mono (F2 y) (F2 y') (qadd d (qadd d d)) (qeps k)
      (close-sub2 y y' (qmul (qeps 2) (sq y)) (qmul (qeps 2) (sq y')) d (qadd d d) cy hs') (eps3 k)

-- The act maps the square into the square.
fixAct-maps : (α β : ℕ → Bool) (x y : QExpr) → inUnit x → inUnit y → inUnit (F1 α β x y) × inUnit (F2 y)
fixAct-maps α β x y hx hy = (lo1 , hi1) , (lo2 , hi2)
  where
  A B q1 q2 q3 : QExpr
  A = gA α y
  B = gA β y
  q1 = qeps 1
  q2 = qeps 2
  q3 = qeps 3
  x0 = fst hx
  x1 = snd hx
  y0 = fst hy
  y1 = snd hy
  a0 = gA-nonneg α y
  a1 = gA-le α y
  b0 = gA-nonneg β y
  b1 = gA-le β y
  h1x : qle qzero (qsub qone x)
  h1x = (lin (envR ((x) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) ((x1) , tt) refl)
  m1 = qmul-le-mul-of-nonneg A q2 x a1 x0
  m2 = qmul-nonneg A x a0 x0
  m3 = qmul-le-mul-of-nonneg B q2 (qsub qone x) b1 h1x
  m4 = qmul-nonneg B (qsub qone x) b0 h1x
  m5 = qmul-le-mul-of-nonneg q2 qone x (qeps-le-one 2) x0
  m6 = qmul-le-mul-of-nonneg q2 qone (qsub qone x) (qeps-le-one 2) h1x
  lo1 : qle qzero (F1 α β x y)
  lo1 = (lin (envR ((x) ∷ (A) ∷ (B) ∷ (q2) ∷ [])) (((pmul (atom 1) (atom 0)) , (pmul (atom 3) (atom 0))) ∷ (pzero , (pmul (atom 2) (padd pone (pneg (atom 0))))) ∷ ((pmul (atom 3) (atom 0)) , (pmul pone (atom 0))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero (padd (padd (atom 0) (pneg (pmul (atom 1) (atom 0)))) (pmul (atom 2) (padd pone (pneg (atom 0))))) ((m1) , (m4) , (m5) , tt) refl)
  hi1 : qle (F1 α β x y) qone
  hi1 = (lin (envR ((x) ∷ (A) ∷ (B) ∷ (q2) ∷ [])) ((pzero , (pmul (atom 1) (atom 0))) ∷ ((pmul (atom 2) (padd pone (pneg (atom 0)))) , (pmul (atom 3) (padd pone (pneg (atom 0))))) ∷ ((pmul (atom 3) (padd pone (pneg (atom 0)))) , (pmul pone (padd pone (pneg (atom 0))))) ∷ ((atom 0) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 0) (pneg (pmul (atom 1) (atom 0)))) (pmul (atom 2) (padd pone (pneg (atom 0))))) pone ((m2) , (m3) , (m6) , (x1) , tt) refl)
  yy = qmul-le-mul-of-nonneg y qone y y1 y0
  m8 = qmul-le-mul-of-nonneg (qmul y y) (qmul qone y) q2 yy (qeps-nonneg 2)
  m11 = qmul-le-mul-of-nonneg q2 qone y (qeps-le-one 2) y0
  e21 = qeps-mul 2 1
  e21a = qle-of-qEq (qmul q2 q1) q3 e21
  e21b = qle-of-qEq q3 (qmul q2 q1) (qEq-symm (qmul q2 q1) q3 e21)
  z3 = qeps-nonneg 3
  lo2 : qle qzero (F2 y)
  lo2 = (lin (envR ((y) ∷ (q2) ∷ (q1) ∷ (q3) ∷ [])) (((pmul (pmul (atom 0) (atom 0)) (atom 1)) , (pmul (pmul pone (atom 0)) (atom 1))) ∷ ((pmul (atom 1) (atom 0)) , (pmul pone (atom 0))) ∷ ((pmul (atom 1) (atom 2)) , (atom 3)) ∷ ((atom 3) , (pmul (atom 1) (atom 2))) ∷ (pzero , (atom 3)) ∷ (pzero , (atom 0)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 pzero (padd (atom 0) (pneg (pmul (atom 1) (padd (pmul (atom 0) (atom 0)) (pneg (atom 2)))))) ((m8) , (m11) , (e21a) , (e21b) , (z3) , (y0) , tt) refl)
  h1y : qle qzero (qsub qone y)
  h1y = (lin (envR ((y) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) ((y1) , tt) refl)
  sqq = qmul-nonneg (qsub qone y) (qsub qone y) h1y h1y
  m10 = qmul-nonneg q2 (qmul (qsub qone y) (qsub qone y)) (qeps-nonneg 2) sqq
  r1 = qle-of-qEq (qadd q2 q2) q1 (qeps-succ-add 1)
  r1' = qle-of-qEq q1 (qadd q2 q2) (qEq-symm (qadd q2 q2) q1 (qeps-succ-add 1))
  r0 = qle-of-qEq (qadd q1 q1) (qeps 0) (qeps-succ-add 0)
  r0' = qle-of-qEq (qeps 0) (qadd q1 q1) (qEq-symm (qadd q1 q1) (qeps 0) (qeps-succ-add 0))
  o1 = qle-of-qEq (qeps 0) qone qeps-zero
  o1' = qle-of-qEq qone (qeps 0) (qEq-symm (qeps 0) qone qeps-zero)
  r2 = qle-of-qEq (qadd q3 q3) q2 (qeps-succ-add 2)
  r2' = qle-of-qEq q2 (qadd q3 q3) (qEq-symm (qadd q3 q3) q2 (qeps-succ-add 2))
  z1 = qeps-nonneg 1
  hc : qle qzero (qsub qone (qadd q2 q2))
  hc = (lin (envR ((q2) ∷ (q1) ∷ (qeps 0) ∷ [])) (((padd (atom 0) (atom 0)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((atom 2) , pone) ∷ (pzero , (atom 1)) ∷ []) (2 ∷ 1 ∷ 1 ∷ 0 ∷ []) 1 1 pzero (padd pone (pneg (padd (atom 0) (atom 0)))) ((r1) , (r0) , (o1) , (z1) , tt) refl)
  H = qmul-le-mul-of-nonneg y qone (qsub qone (qadd q2 q2)) y1 hc
  hi2 : qle (F2 y) qone
  hi2 = (lin (envR ((y) ∷ (q2) ∷ (q1) ∷ (q3) ∷ [])) ((pzero , (pmul (atom 1) (pmul (padd pone (pneg (atom 0))) (padd pone (pneg (atom 0)))))) ∷ ((pmul (atom 0) (padd pone (pneg (padd (atom 1) (atom 1))))) , (pmul pone (padd pone (pneg (padd (atom 1) (atom 1)))))) ∷ ((pmul (atom 1) (atom 2)) , (atom 3)) ∷ ((atom 3) , (pmul (atom 1) (atom 2))) ∷ ((padd (atom 3) (atom 3)) , (atom 1)) ∷ ((atom 1) , (padd (atom 3) (atom 3))) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (pmul (atom 1) (padd (pmul (atom 0) (atom 0)) (pneg (atom 2)))))) pone ((m10) , (H) , (e21a) , (e21b) , (r2) , (r2') , (z3) , tt) refl)

-- ── §4. The cost: an exact fixed point decides which row is empty ───────────────────────────────────────────────
-- A real point of the square whose approximants' displacement tends to 0 (an exact fixed point gives one).
IsFix2 : UCFun2 → RExpr → RExpr → Set
IsFix2 F c1 c2 = ((n : ℕ) → inUnit (seq c1 n) × inUnit (seq c2 n)) ×
  ((k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n →
    qclose (f1 F (seq c1 n) (seq c2 n)) (seq c1 n) (qeps k) × qclose (f2 F (seq c1 n) (seq c2 n)) (seq c2 n) (qeps k)))

-- P_fix: every 2D act mapping the square into itself has an exact fixed point (in the displacement form).
PFix2 : Set
PFix2 = (F : UCFun2) → ((x y : QExpr) → inUnit x → inUnit y → inUnit (f1 F x y) × inUnit (f2 F x y)) →
  Σ RExpr (λ c1 → Σ RExpr (λ c2 → IsFix2 F c1 c2))

s3 s4 s5 s6 : ℕ → ℕ
s3 t = suc (suc (suc t))
s4 t = suc (s3 t)
s5 t = suc (s4 t)
s6 t = suc (s5 t)

-- y almost fixed by F2: |s(y)| ≤ 4·ε_{t+6} = ε_{t+4}.
sq-small : (y : QExpr) (t : ℕ) → qclose (F2 y) y (qeps (s6 t)) → qclose (sq y) qzero (qeps (s4 t))
sq-small y t h =
  (lin (envR ((y) ∷ (sq y) ∷ (qeps 2) ∷ (qeps (s4 t)) ∷ (qeps (s5 t)) ∷ (qeps (s6 t)) ∷ [])) (((pneg (atom 5)) , (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 1)))) (pneg (atom 0)))) ∷ ((pmul (pmul (atom 2) (padd (padd pone pone) (padd pone pone))) (atom 1)) , (pmul pone (atom 1))) ∷ ((pmul pone (atom 1)) , (pmul (pmul (atom 2) (padd (padd pone pone) (padd pone pone))) (atom 1))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ []) (4 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg pzero)) (atom 3) ((snd h) , (K1) , (K2') , (e5) , (e4) , tt) refl) ,
  (lin (envR ((y) ∷ (sq y) ∷ (qeps 2) ∷ (qeps (s4 t)) ∷ (qeps (s5 t)) ∷ (qeps (s6 t)) ∷ [])) (((padd (padd (atom 0) (pneg (pmul (atom 2) (atom 1)))) (pneg (atom 0))) , (atom 5)) ∷ ((pmul (pmul (atom 2) (padd (padd pone pone) (padd pone pone))) (atom 1)) , (pmul pone (atom 1))) ∷ ((pmul pone (atom 1)) , (pmul (pmul (atom 2) (padd (padd pone pone) (padd pone pone))) (atom 1))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ []) (4 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ []) 0 0 (pneg (atom 3)) (padd (atom 1) (pneg pzero)) ((fst h) , (K1) , (K2') , (e5) , (e4) , tt) refl)
  where
  four : QExpr
  four = qadd (qadd qone qone) (qadd qone qone)
  rm : qEq (qmul (qeps 2) four) (qadd (qadd (qeps 2) (qeps 2)) (qadd (qeps 2) (qeps 2)))
  rm = qring (envR (qeps 2 ∷ [])) (pmul (atom 0) (padd (padd pone pone) (padd pone pone)))
    (padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0))) refl
  rma = qle-of-qEq (qmul (qeps 2) four) (qadd (qadd (qeps 2) (qeps 2)) (qadd (qeps 2) (qeps 2))) rm
  rmb = qle-of-qEq (qadd (qadd (qeps 2) (qeps 2)) (qadd (qeps 2) (qeps 2))) (qmul (qeps 2) four)
    (qEq-symm (qmul (qeps 2) four) (qadd (qadd (qeps 2) (qeps 2)) (qadd (qeps 2) (qeps 2))) rm)
  r1 = qle-of-qEq (qadd (qeps 2) (qeps 2)) (qeps 1) (qeps-succ-add 1)
  r1' = qle-of-qEq (qeps 1) (qadd (qeps 2) (qeps 2)) (qEq-symm (qadd (qeps 2) (qeps 2)) (qeps 1) (qeps-succ-add 1))
  r0 = qle-of-qEq (qadd (qeps 1) (qeps 1)) (qeps 0) (qeps-succ-add 0)
  r0' = qle-of-qEq (qeps 0) (qadd (qeps 1) (qeps 1)) (qEq-symm (qadd (qeps 1) (qeps 1)) (qeps 0) (qeps-succ-add 0))
  o1 = qle-of-qEq (qeps 0) qone qeps-zero
  o1' = qle-of-qEq qone (qeps 0) (qEq-symm (qeps 0) qone qeps-zero)
  c4a : qle (qmul (qeps 2) four) qone
  c4a = (lin (envR ((qeps 2) ∷ (qeps 1) ∷ (qeps 0) ∷ (qmul (qeps 2) four) ∷ [])) (((atom 3) , (padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0)))) ∷ ((padd (atom 0) (atom 0)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) pone ((rma) , (r1) , (r0) , (o1) , tt) refl)
  c4b : qle qone (qmul (qeps 2) four)
  c4b = (lin (envR ((qeps 2) ∷ (qeps 1) ∷ (qeps 0) ∷ (qmul (qeps 2) four) ∷ [])) (((padd (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0))) , (atom 3)) ∷ ((atom 1) , (padd (atom 0) (atom 0))) ∷ ((atom 2) , (padd (atom 1) (atom 1))) ∷ (pone , (atom 2)) ∷ []) (1 ∷ 2 ∷ 1 ∷ 1 ∷ []) 0 0 pone (atom 3) ((rmb) , (r1') , (r0') , (o1') , tt) refl)
  c4 : qEq (qmul (qeps 2) four) qone
  c4 = qle-antisymm (qmul (qeps 2) four) qone c4a c4b
  K : qEq (qmul (qmul (qeps 2) four) (sq y)) (qmul qone (sq y))
  K = qmul-respects (qmul (qeps 2) four) qone (sq y) (sq y) c4 (qEq-refl (sq y))
  K1 = qle-of-qEq (qmul (qmul (qeps 2) four) (sq y)) (qmul qone (sq y)) K
  K2' = qle-of-qEq (qmul qone (sq y)) (qmul (qmul (qeps 2) four) (sq y)) (qEq-symm (qmul (qmul (qeps 2) four) (sq y)) (qmul qone (sq y)) K)
  e5 = qle-of-qEq (qadd (qeps (s6 t)) (qeps (s6 t))) (qeps (s5 t)) (qeps-succ-add (s5 t))
  e4 = qle-of-qEq (qadd (qeps (s5 t)) (qeps (s5 t))) (qeps (s4 t)) (qeps-succ-add (s4 t))

-- The tent of the firing place is at least ε_{t+3} there.
fire-ge : (b : ℕ → Bool) (t : ℕ) → b t ≡ true → (y : QExpr) → qclose (sq y) qzero (qeps (s4 t)) → qle (qeps (s3 t)) (gA b y)
fire-ge b t hb y hs = (lin (envR ((gt t (sq y)) ∷ (gA b y) ∷ (qeps (suc (suc t))) ∷ (qeps (s3 t)) ∷ (qeps (s4 t)) ∷ [])) (((padd (atom 2) (pneg (atom 4))) , (atom 0)) ∷ ((atom 0) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 3) (atom 1) ((g) , (a') , (e2) , (e2') , (e3) , (e3') , (z) , tt) refl)
  where
  g : qle (qsub (qeps (suc (suc t))) (qeps (s4 t))) (gt t (sq y))
  g = gt-ge t (sq y) (qeps (s4 t)) hs
  a' : qle (gt t (sq y)) (gA b y)
  a' = subst (λ c → qle (sel c (gt t (sq y))) (gA b y)) hb (gA-ge b y t)
  e2 = qle-of-qEq (qadd (qeps (s3 t)) (qeps (s3 t))) (qeps (suc (suc t))) (qeps-succ-add (suc (suc t)))
  e2' = qle-of-qEq (qeps (suc (suc t))) (qadd (qeps (s3 t)) (qeps (s3 t))) (qEq-symm (qadd (qeps (s3 t)) (qeps (s3 t))) (qeps (suc (suc t))) (qeps-succ-add (suc (suc t))))
  e3 = qle-of-qEq (qadd (qeps (s4 t)) (qeps (s4 t))) (qeps (s3 t)) (qeps-succ-add (s3 t))
  e3' = qle-of-qEq (qeps (s3 t)) (qadd (qeps (s4 t)) (qeps (s4 t))) (qEq-symm (qadd (qeps (s4 t)) (qeps (s4 t))) (qeps (s3 t)) (qeps-succ-add (s3 t)))
  z = qeps-nonneg (s4 t)

eps-contra : (t : ℕ) → qle (qeps (s5 t)) (qeps (s6 t)) → ⊥
eps-contra t h = snd (to (qlt-iff-le-not-le qzero (qeps (s6 t))) (qeps-pos (s6 t))) hle
  where
  e = qle-of-qEq (qadd (qeps (s6 t)) (qeps (s6 t))) (qeps (s5 t)) (qeps-succ-add (s5 t))
  hle : qle (qeps (s6 t)) qzero
  hle = (lin (envR ((qeps (s5 t)) ∷ (qeps (s6 t)) ∷ [])) (((atom 0) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 1) pzero ((h) , (e) , tt) refl)

eps-t5 : (t : ℕ) → qEq (qmul (qeps 2) (qeps (s3 t))) (qeps (s5 t))
eps-t5 t = qeps-mul 2 (s3 t)

-- The right push: β fires at t, α never, the point is left of ½ + ε₄ — then it cannot be nearly fixed.
cost-right : (α β : ℕ → Bool) (t : ℕ) → ((m : ℕ) → α m ≡ false) → β t ≡ true → (x y : QExpr) → inUnit x →
  qle x (qadd (qeps 1) (qeps 4)) → qclose (F1 α β x y) x (qeps (s6 t)) → qclose (F2 y) y (qeps (s6 t)) → ⊥
cost-right α β t hα hb x y hx hx2 h1 h2 = eps-contra t (qle-trans (qeps (s5 t)) (qsub (F1 α β x y) x) (qeps (s6 t)) lo (fst h1))
  where
  A B g : QExpr
  A = gA α y
  B = gA β y
  g = qeps (s3 t)
  x0 = fst hx
  hg : qle g B
  hg = fire-ge β t hb y (sq-small y t h2)
  a0 = gA-nonneg α y
  a1 = gA-none α hα y
  p1 = qmul-le-mul-of-nonneg A qzero x a1 x0
  p2 = qmul-nonneg A x a0 x0
  s0 = qle-of-qEq (qadd (qeps 1) (qeps 1)) (qeps 0) (qeps-succ-add 0)
  s0' = qle-of-qEq (qeps 0) (qadd (qeps 1) (qeps 1)) (qEq-symm (qadd (qeps 1) (qeps 1)) (qeps 0) (qeps-succ-add 0))
  s1 = qle-of-qEq (qadd (qeps 2) (qeps 2)) (qeps 1) (qeps-succ-add 1)
  s2 = qle-of-qEq (qadd (qeps 3) (qeps 3)) (qeps 2) (qeps-succ-add 2)
  s3' = qle-of-qEq (qadd (qeps 4) (qeps 4)) (qeps 3) (qeps-succ-add 3)
  o1 = qle-of-qEq (qeps 0) qone qeps-zero
  z4 = qeps-nonneg 4
  h1x : qle (qeps 2) (qsub qone x)
  h1x = (lin (envR ((x) ∷ (qeps 0) ∷ (qeps 1) ∷ (qeps 2) ∷ (qeps 3) ∷ (qeps 4) ∷ [])) (((atom 0) , (padd (atom 2) (atom 5))) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((atom 1) , pone) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ (pzero , (atom 5)) ∷ []) (16 ∷ 13 ∷ 13 ∷ 10 ∷ 4 ∷ 8 ∷ 0 ∷ []) 15 3 (atom 3) (padd pone (pneg (atom 0))) ((hx2) , (s0) , (o1) , (s1) , (s2) , (s3') , (z4) , tt) refl)
  h1x0 : qle qzero (qsub qone x)
  h1x0 = qle-trans qzero (qeps 2) (qsub qone x) (qeps-nonneg 2) h1x
  p3 = qmul-le-mul-of-nonneg g B (qsub qone x) hg h1x0
  p4 = qmul-le-mul-of-nonneg (qeps 2) (qsub qone x) g h1x (qeps-nonneg (s3 t))
  e5a = qle-of-qEq (qmul (qeps 2) g) (qeps (s5 t)) (eps-t5 t)
  e5b = qle-of-qEq (qeps (s5 t)) (qmul (qeps 2) g) (qEq-symm (qmul (qeps 2) g) (qeps (s5 t)) (eps-t5 t))
  lo : qle (qeps (s5 t)) (qsub (F1 α β x y) x)
  lo = (lin (envR ((x) ∷ (A) ∷ (B) ∷ (qeps 2) ∷ (g) ∷ (qeps (s5 t)) ∷ [])) (((pmul (atom 1) (atom 0)) , (pmul pzero (atom 0))) ∷ (pzero , (pmul (atom 1) (atom 0))) ∷ ((pmul (atom 4) (padd pone (pneg (atom 0)))) , (pmul (atom 2) (padd pone (pneg (atom 0))))) ∷ ((pmul (atom 3) (atom 4)) , (pmul (padd pone (pneg (atom 0))) (atom 4))) ∷ ((atom 5) , (pmul (atom 3) (atom 4))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 5) (padd (padd (padd (atom 0) (pneg (pmul (atom 1) (atom 0)))) (pmul (atom 2) (padd pone (pneg (atom 0))))) (pneg (atom 0))) ((p1) , (p2) , (p3) , (p4) , (e5b) , tt) refl)

-- The left push: α fires at t, β never, the point is right of ½ − ε₄.
cost-left : (α β : ℕ → Bool) (t : ℕ) → α t ≡ true → ((m : ℕ) → β m ≡ false) → (x y : QExpr) → inUnit x →
  qle (qsub (qeps 1) (qeps 4)) x → qclose (F1 α β x y) x (qeps (s6 t)) → qclose (F2 y) y (qeps (s6 t)) → ⊥
cost-left α β t ha hβ x y hx hx2 h1 h2 = eps-contra t hh
  where
  A B g : QExpr
  A = gA α y
  B = gA β y
  g = qeps (s3 t)
  x0 = fst hx
  x1 = snd hx
  hg : qle g A
  hg = fire-ge α t ha y (sq-small y t h2)
  h1x0 : qle qzero (qsub qone x)
  h1x0 = (lin (envR ((x) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) ((x1) , tt) refl)
  b0 = gA-nonneg β y
  b1 = gA-none β hβ y
  p1 = qmul-le-mul-of-nonneg B qzero (qsub qone x) b1 h1x0
  p2 = qmul-nonneg B (qsub qone x) b0 h1x0
  s1 = qle-of-qEq (qadd (qeps 2) (qeps 2)) (qeps 1) (qeps-succ-add 1)
  s1' = qle-of-qEq (qeps 1) (qadd (qeps 2) (qeps 2)) (qEq-symm (qadd (qeps 2) (qeps 2)) (qeps 1) (qeps-succ-add 1))
  s2 = qle-of-qEq (qadd (qeps 3) (qeps 3)) (qeps 2) (qeps-succ-add 2)
  s3' = qle-of-qEq (qadd (qeps 4) (qeps 4)) (qeps 3) (qeps-succ-add 3)
  z4 = qeps-nonneg 4
  hxq : qle (qeps 2) x
  hxq = (lin (envR ((x) ∷ (qeps 1) ∷ (qeps 2) ∷ (qeps 3) ∷ (qeps 4) ∷ [])) (((padd (atom 1) (pneg (atom 4))) , (atom 0)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 2 ∷ 3 ∷ []) 0 0 (atom 2) (atom 0) ((hx2) , (s1) , (s2) , (s3') , (z4) , tt) refl)
  p3 = qmul-le-mul-of-nonneg g A x hg x0
  p4 = qmul-le-mul-of-nonneg (qeps 2) x g hxq (qeps-nonneg (s3 t))
  e5a = qle-of-qEq (qmul (qeps 2) g) (qeps (s5 t)) (eps-t5 t)
  e5b = qle-of-qEq (qeps (s5 t)) (qmul (qeps 2) g) (qEq-symm (qmul (qeps 2) g) (qeps (s5 t)) (eps-t5 t))
  hh : qle (qeps (s5 t)) (qeps (s6 t))
  hh = (lin (envR ((x) ∷ (A) ∷ (B) ∷ (qeps 2) ∷ (g) ∷ (qeps (s5 t)) ∷ (qeps (s6 t)) ∷ [])) (((pneg (atom 6)) , (padd (padd (padd (atom 0) (pneg (pmul (atom 1) (atom 0)))) (pmul (atom 2) (padd pone (pneg (atom 0))))) (pneg (atom 0)))) ∷ ((pmul (atom 2) (padd pone (pneg (atom 0)))) , (pmul pzero (padd pone (pneg (atom 0))))) ∷ ((pmul (atom 4) (atom 0)) , (pmul (atom 1) (atom 0))) ∷ ((pmul (atom 3) (atom 4)) , (pmul (atom 0) (atom 4))) ∷ ((atom 5) , (pmul (atom 3) (atom 4))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 5) (atom 6) ((snd h1) , (p1) , (p3) , (p4) , (e5b) , tt) refl)

notT : (c : Bool) → (c ≡ true → ⊥) → c ≡ false
notT true f = ⊥-elim (f refl)
notT false f = refl

-- The exact fixed point on the square costs LLPO.
llpo-of-fix2 : PFix2 → LLPO
llpo-of-fix2 H α β hab = go (qle-dec (seq c1 N0) (qeps 1))
  where
  r = H (fixAct α β) (λ x y hx hy → fixAct-maps α β x y hx hy)
  c1 : RExpr
  c1 = fst r
  c2 : RExpr
  c2 = fst (snd r)
  hu : (n : ℕ) → inUnit (seq c1 n) × inUnit (seq c2 n)
  hu = fst (snd (snd r))
  hfix : (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n →
    qclose (F1 α β (seq c1 n) (seq c2 n)) (seq c1 n) (qeps k) × qclose (F2 (seq c2 n)) (seq c2 n) (qeps k))
  hfix = snd (snd (snd r))
  N0 : ℕ
  N0 = fst (cauchy c1 4)
  hN0 : (m n : ℕ) → N0 ≤ m → N0 ≤ n → qclose (seq c1 m) (seq c1 n) (qeps 4)
  hN0 = snd (cauchy c1 4)
  right : (t : ℕ) → β t ≡ true → qle (seq c1 N0) (qeps 1) → ⊥
  right t hb hle = cost-right α β t hα hb (seq c1 n) (seq c2 n) (fst (hu n)) hx2 (fst fx) (snd fx)
    where
    hα : (m : ℕ) → α m ≡ false
    hα m = notT (α m) (λ ha → hab m t ha hb)
    N : ℕ
    N = fst (hfix (s6 t))
    n : ℕ
    n = N + N0
    fx : qclose (F1 α β (seq c1 n) (seq c2 n)) (seq c1 n) (qeps (s6 t)) × qclose (F2 (seq c2 n)) (seq c2 n) (qeps (s6 t))
    fx = snd (hfix (s6 t)) n (≤-+-r N N0)
    cl : qclose (seq c1 n) (seq c1 N0) (qeps 4)
    cl = hN0 n N0 (≤-+-l N N0) ≤-refl
    hx2 : qle (seq c1 n) (qadd (qeps 1) (qeps 4))
    hx2 = (lin (envR ((seq c1 n) ∷ (seq c1 N0) ∷ (qeps 1) ∷ (qeps 4) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 2) (atom 3)) ((fst cl) , (hle) , tt) refl)
  left : (t : ℕ) → α t ≡ true → qle (qeps 1) (seq c1 N0) → ⊥
  left t ha hge = cost-left α β t ha hβ (seq c1 n) (seq c2 n) (fst (hu n)) hx2 (fst fx) (snd fx)
    where
    hβ : (m : ℕ) → β m ≡ false
    hβ m = notT (β m) (λ hb → hab t m ha hb)
    N : ℕ
    N = fst (hfix (s6 t))
    n : ℕ
    n = N + N0
    fx : qclose (F1 α β (seq c1 n) (seq c2 n)) (seq c1 n) (qeps (s6 t)) × qclose (F2 (seq c2 n)) (seq c2 n) (qeps (s6 t))
    fx = snd (hfix (s6 t)) n (≤-+-r N N0)
    cl : qclose (seq c1 n) (seq c1 N0) (qeps 4)
    cl = hN0 n N0 (≤-+-l N N0) ≤-refl
    hx2 : qle (qsub (qeps 1) (qeps 4)) (seq c1 n)
    hx2 = (lin (envR ((seq c1 n) ∷ (seq c1 N0) ∷ (qeps 1) ∷ (qeps 4) ∷ [])) (((pneg (atom 3)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 3))) (atom 0) ((snd cl) , (hge) , tt) refl)
  go : Dec (qle (seq c1 N0) (qeps 1)) → ((n : ℕ) → α n ≡ false) ⊎ ((n : ℕ) → β n ≡ false)
  go (yes hle) = inr (λ t → notT (β t) (λ hb → right t hb hle))
  go (no hle) = inl (λ t → notT (α t) (λ ha → left t ha (nle-flip (seq c1 N0) (qeps 1) hle)))

-- ── §5. The act on REAL points, and the cost for the equation F(c) = c (addendum 51) ───────────────────────────
Unit2 : RExpr → RExpr → Set
Unit2 c1 c2 = (n : ℕ) → inUnit (seq c1 n) × inUnit (seq c2 n)

-- One N for two reals.
cauchy2 : (c1 c2 : RExpr) (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n →
  qclose (seq c1 m) (seq c1 n) (qeps k) × qclose (seq c2 m) (seq c2 n) (qeps k))
cauchy2 c1 c2 k = (N1 + N2) , λ m n hm hn →
  snd (cauchy c1 k) m n (≤-trans (≤-+-r N1 N2) hm) (≤-trans (≤-+-r N1 N2) hn) ,
  snd (cauchy c2 k) m n (≤-trans (≤-+-l N1 N2) hm) (≤-trans (≤-+-l N1 N2) hn)
  where
  N1 N2 : ℕ
  N1 = fst (cauchy c1 k)
  N2 = fst (cauchy c2 k)

-- F at a real point of the square, componentwise.
on1 : (F : UCFun2) (c1 c2 : RExpr) → Unit2 c1 c2 → RExpr
on1 F c1 c2 hu = rexpr (λ n → f1 F (seq c1 n) (seq c2 n)) (λ k → fst (cauchy2 c1 c2 (ω F k)) , λ m n hm hn →
  fst (hω F k (seq c1 m) (seq c2 m) (seq c1 n) (seq c2 n) (fst (hu m)) (snd (hu m)) (fst (hu n)) (snd (hu n))
    (fst (snd (cauchy2 c1 c2 (ω F k)) m n hm hn)) (snd (snd (cauchy2 c1 c2 (ω F k)) m n hm hn))))

on2 : (F : UCFun2) (c1 c2 : RExpr) → Unit2 c1 c2 → RExpr
on2 F c1 c2 hu = rexpr (λ n → f2 F (seq c1 n) (seq c2 n)) (λ k → fst (cauchy2 c1 c2 (ω F k)) , λ m n hm hn →
  snd (hω F k (seq c1 m) (seq c2 m) (seq c1 n) (seq c2 n) (fst (hu m)) (snd (hu m)) (fst (hu n)) (snd (hu n))
    (fst (snd (cauchy2 c1 c2 (ω F k)) m n hm hn)) (snd (snd (cauchy2 c1 c2 (ω F k)) m n hm hn))))

rEq2 : (c1 c2 d1 d2 : RExpr) → rEq c1 d1 → rEq c2 d2 → (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n →
  qclose (seq c1 n) (seq d1 n) (qeps k) × qclose (seq c2 n) (seq d2 n) (qeps k))
rEq2 c1 c2 d1 d2 h1 h2 k = (fst (h1 k) + fst (h2 k)) , λ n hn →
  snd (h1 k) n (≤-trans (≤-+-r (fst (h1 k)) (fst (h2 k))) hn) , snd (h2 k) n (≤-trans (≤-+-l (fst (h1 k)) (fst (h2 k))) hn)

-- R2: F on reals is well defined.
on-respects : (F : UCFun2) (c1 c2 d1 d2 : RExpr) (hc : Unit2 c1 c2) (hd : Unit2 d1 d2) → rEq c1 d1 → rEq c2 d2 →
  rEq (on1 F c1 c2 hc) (on1 F d1 d2 hd) × rEq (on2 F c1 c2 hc) (on2 F d1 d2 hd)
on-respects F c1 c2 d1 d2 hc hd h1 h2 =
  (λ k → fst (R k) , λ n hn → fst (W k n hn)) , (λ k → fst (R k) , λ n hn → snd (W k n hn))
  where
  R : (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n →
    qclose (seq c1 n) (seq d1 n) (qeps (ω F k)) × qclose (seq c2 n) (seq d2 n) (qeps (ω F k)))
  R k = rEq2 c1 c2 d1 d2 h1 h2 (ω F k)
  W : (k n : ℕ) → fst (R k) ≤ n →
    qclose (f1 F (seq c1 n) (seq c2 n)) (f1 F (seq d1 n) (seq d2 n)) (qeps k) ×
    qclose (f2 F (seq c1 n) (seq c2 n)) (f2 F (seq d1 n) (seq d2 n)) (qeps k)
  W k n hn = hω F k (seq c1 n) (seq c2 n) (seq d1 n) (seq d2 n) (fst (hc n)) (snd (hc n)) (fst (hd n)) (snd (hd n))
    (fst (snd (R k) n hn)) (snd (snd (R k) n hn))

-- F(c) = c as reals.
FixR : UCFun2 → RExpr → RExpr → Set
FixR F c1 c2 = Σ (Unit2 c1 c2) (λ hu → rEq (on1 F c1 c2 hu) c1 × rEq (on2 F c1 c2 hu) c2)

-- R3: the displacement form IS the equation.
isFix2-to-fixR : (F : UCFun2) (c1 c2 : RExpr) → IsFix2 F c1 c2 → FixR F c1 c2
isFix2-to-fixR F c1 c2 (hu , h) = hu , (λ k → fst (h k) , λ n hn → fst (snd (h k) n hn)) , (λ k → fst (h k) , λ n hn → snd (snd (h k) n hn))

fixR-to-isFix2 : (F : UCFun2) (c1 c2 : RExpr) → FixR F c1 c2 → IsFix2 F c1 c2
fixR-to-isFix2 F c1 c2 (hu , h1 , h2) = hu , rEq2 (on1 F c1 c2 hu) (on2 F c1 c2 hu) c1 c2 h1 h2

fixR-respects : (F : UCFun2) (c1 c2 d1 d2 : RExpr) → Unit2 d1 d2 → rEq c1 d1 → rEq c2 d2 → FixR F c1 c2 → FixR F d1 d2
fixR-respects F c1 c2 d1 d2 hd h1 h2 (hc , e1 , e2) =
  hd , rEq-trans (on1 F d1 d2 hd) (on1 F c1 c2 hc) d1 (rEq-symm (on1 F c1 c2 hc) (on1 F d1 d2 hd) (fst r))
         (rEq-trans (on1 F c1 c2 hc) c1 d1 e1 h1) ,
       rEq-trans (on2 F d1 d2 hd) (on2 F c1 c2 hc) d2 (rEq-symm (on2 F c1 c2 hc) (on2 F d1 d2 hd) (snd r))
         (rEq-trans (on2 F c1 c2 hc) c2 d2 e2 h2)
  where
  r = on-respects F c1 c2 d1 d2 hc hd h1 h2

PFixR : Set
PFixR = (F : UCFun2) → ((x y : QExpr) → inUnit x → inUnit y → inUnit (f1 F x y) × inUnit (f2 F x y)) →
  Σ RExpr (λ c1 → Σ RExpr (λ c2 → FixR F c1 c2))

-- R4: the exact fixed point on the square, as the equation F(c) = c on reals, costs LLPO.
llpo-of-fixR : PFixR → LLPO
llpo-of-fixR H = llpo-of-fix2 (λ F hF → fst (H F hF) , fst (snd (H F hF)) ,
  fixR-to-isFix2 F (fst (H F hF)) (fst (snd (H F hF))) (snd (snd (H F hF))))
