-- VR.Numbers.ZRecip — reciprocals on VR's operational reals. Twin of ../ZTL/lean/ZRecip.lean (2026-11-27). Part 1:
-- the inverse is unique, 1/(−x) = −1/x, 1/(xy) = (1/x)(1/y), the Lipschitz bound clear of zero (recip-close), the
-- kernel's division-free reciprocal reading RecipOK and recip-exact (on the interval the reciprocal is in the reading —
-- the negative case here goes through −v and the positive one, where Lean argues it directly). Part 2: near the
-- interval the reciprocal is near the reading, uniformly (recip-near), Ev-recip, Cauchy reciprocals (recip-cauchy). Each arithmetic step is one `lin` certificate.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZRecip where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; ≤-trans; ≤-+-r; ≤-+-l; +-comm; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.IntegersOrd using (pow2; pow2-nonneg)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qsub; qclose; qeps; qofInt-le; qmul-abs-bound; qinv'-bound; ne-zero-of-eps-le; qinv'-nonneg-of-pos;
  qeps-nonneg; qeps-pos; qeps-le-add; qeps-zero; qeps-succ-add; qpow2-mul-eps; qexpr-bound; qclose-refl; qclose-mono)
open import VR.Numbers.ZSlopeExp using (Ev)
open import VR.Numbers.ZExp using (scale; scale-l)

open CRN qcr using () renaming (eq-of-normC to qring)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

ne-zero-of-lt : {x : QExpr} → qlt qzero x → ¬ qEq x qzero
ne-zero-of-lt {x} h e = qlt-irrefl qzero (qlt-respects qzero qzero x qzero (qEq-refl qzero) e h)

lt-of-lt-le : {a b c : QExpr} → qlt a b → qle b c → qlt a c
lt-of-lt-le {a} {b} {c} h h' = from (qlt-iff-le-not-le a c)
  (qle-trans a b c (qle-of-qlt a b h) h' , λ hca → snd (to (qlt-iff-le-not-le a b) h) (qle-trans b c a h' hca))

-- the inverse is unique: x·y = 1 gives y = 1/x
inv-unique : {x y : QExpr} → ¬ qEq x qzero → qEq (qmul x y) qone → qEq y (qinv' x)
inv-unique {x} {y} hx h = qle-antisymm y ix (lin (envOf qzero (x ∷ y ∷ ix ∷ [])) (((pmul (atom 1) pone) , (pmul (atom 1) (pmul (atom 0) (atom 2)))) ∷ ((pmul (pmul (atom 0) (atom 1)) (atom 2)) , (pmul pone (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 2) (e3b , e2a , tt) refl) (lin (envOf qzero (x ∷ y ∷ ix ∷ [])) (((pmul (atom 1) (pmul (atom 0) (atom 2))) , (pmul (atom 1) pone)) ∷ ((pmul pone (atom 2)) , (pmul (pmul (atom 0) (atom 1)) (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 1) (e3a , e2b , tt) refl)
  where
  ix = qinv' x
  c = qmul-inv'-cancel x hx
  e3 = qmul-respects y y (qmul x ix) qone (qEq-refl y) c
  e3a = qle-of-qEq (qmul y (qmul x ix)) (qmul y qone) e3 ; e3b = qle-of-qEq (qmul y qone) (qmul y (qmul x ix)) (qEq-symm (qmul y (qmul x ix)) (qmul y qone) e3)
  e2 = qmul-respects (qmul x y) qone ix ix h (qEq-refl ix)
  e2a = qle-of-qEq (qmul (qmul x y) ix) (qmul qone ix) e2 ; e2b = qle-of-qEq (qmul qone ix) (qmul (qmul x y) ix) (qEq-symm (qmul (qmul x y) ix) (qmul qone ix) e2)

qinv'-neg : {x : QExpr} → ¬ qEq x qzero → qEq (qinv' (qneg x)) (qneg (qinv' x))
qinv'-neg {x} hx = qle-antisymm inx (qneg ix) (lin (envOf qzero (inx ∷ ix ∷ [])) (((atom 1) , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) (pneg (atom 1)) ((qle-of-qEq ix (qneg inx) (qEq-symm (qneg inx) ix u)) , tt) refl) (lin (envOf qzero (inx ∷ ix ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((qle-of-qEq (qneg inx) ix u) , tt) refl)
  where
  ix = qinv' x ; inx = qinv' (qneg x)
  hnx : ¬ qEq (qneg x) qzero
  hnx e = hx (qle-antisymm x qzero (lin (envOf qzero (x ∷ [])) ((pzero , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) pzero ((qle-of-qEq qzero (qneg x) (qEq-symm (qneg x) qzero e)) , tt) refl) (lin (envOf qzero (x ∷ [])) (((pneg (atom 0)) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (atom 0) ((qle-of-qEq (qneg x) qzero e) , tt) refl))
  c = qmul-inv'-cancel (qneg x) hnx
  u : qEq (qneg inx) ix
  u = inv-unique {x} {qneg inx} hx (qEq-trans (qmul x (qneg inx)) (qmul (qneg x) inx) qone
        (qring (envOf qzero (x ∷ inx ∷ [])) (pmul (atom 0) (pneg (atom 1))) (pmul (pneg (atom 0)) (atom 1)) refl) c)

qinv'-mul : {x y : QExpr} → ¬ qEq x qzero → ¬ qEq y qzero → qEq (qinv' (qmul x y)) (qmul (qinv' x) (qinv' y))
qinv'-mul {x} {y} hx hy = qEq-symm (qmul ix iy) (qinv' (qmul x y)) (inv-unique {qmul x y} {qmul ix iy} hxy prod)
  where
  ix = qinv' x ; iy = qinv' y
  cx = qmul-inv'-cancel x hx ; cy = qmul-inv'-cancel y hy
  Pq = qmul ix iy
  prod : qEq (qmul (qmul x y) Pq) qone
  prod = qEq-trans (qmul (qmul x y) Pq) (qmul (qmul x ix) (qmul y iy)) qone
    (qring (envOf qzero (x ∷ y ∷ ix ∷ iy ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3))) (pmul (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) refl)
    (qEq-trans (qmul (qmul x ix) (qmul y iy)) (qmul qone qone) qone (qmul-respects (qmul x ix) qone (qmul y iy) qone cx cy) (qmul-one qone))
  hxy : ¬ qEq (qmul x y) qzero
  hxy e = qzero-ne-one (qEq-trans qzero (qmul (qmul x y) Pq) qone
    (qEq-symm (qmul (qmul x y) Pq) qzero (qEq-trans (qmul (qmul x y) Pq) (qmul qzero Pq) qzero (qmul-respects (qmul x y) qzero Pq Pq e (qEq-refl Pq)) (qzero-mul Pq)))
    prod)

-- ε_k ≤ x, y: |1/x − 1/y| ≤ |x − y|·2^k·2^k
recip-close : {x y e : QExpr} {k : ℕ} → qle (qeps k) x → qle (qeps k) y → qclose x y e →
  qclose (qinv' x) (qinv' y) (qmul e (qmul (qofInt (pow2 k)) (qofInt (pow2 k))))
recip-close {x} {y} {e} {k} hx hy h = (lin (envOf qzero (x ∷ y ∷ e ∷ ix ∷ iy ∷ P ∷ [])) (((padd (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 3) (atom 4))) (pneg pzero)) , (pmul (atom 2) (pmul (atom 5) (atom 5)))) ∷ ((pneg (pmul (atom 2) (pmul (atom 5) (atom 5)))) , (padd (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 3) (atom 4))) (pneg pzero))) ∷ ((pmul (pmul (atom 1) (atom 4)) (atom 3)) , (pmul pone (atom 3))) ∷ ((pmul pone (atom 3)) , (pmul (pmul (atom 1) (atom 4)) (atom 3))) ∷ ((pmul (pmul (atom 0) (atom 3)) (atom 4)) , (pmul pone (atom 4))) ∷ ((pmul pone (atom 4)) , (pmul (pmul (atom 0) (atom 3)) (atom 4))) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (pmul (atom 2) (pmul (atom 5) (atom 5))) ((fst m) , (snd m) , e2a , e2b , e3a , e3b , tt) refl) , (lin (envOf qzero (x ∷ y ∷ e ∷ ix ∷ iy ∷ P ∷ [])) (((padd (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 3) (atom 4))) (pneg pzero)) , (pmul (atom 2) (pmul (atom 5) (atom 5)))) ∷ ((pneg (pmul (atom 2) (pmul (atom 5) (atom 5)))) , (padd (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 3) (atom 4))) (pneg pzero))) ∷ ((pmul (pmul (atom 1) (atom 4)) (atom 3)) , (pmul pone (atom 3))) ∷ ((pmul pone (atom 3)) , (pmul (pmul (atom 1) (atom 4)) (atom 3))) ∷ ((pmul (pmul (atom 0) (atom 3)) (atom 4)) , (pmul pone (atom 4))) ∷ ((pmul pone (atom 4)) , (pmul (pmul (atom 0) (atom 3)) (atom 4))) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 2) (pmul (atom 5) (atom 5)))) (padd (atom 3) (pneg (atom 4))) ((fst m) , (snd m) , e2a , e2b , e3a , e3b , tt) refl)
  where
  ix = qinv' x ; iy = qinv' y ; P = qofInt (pow2 k)
  P0 = qofInt-le zeroI (pow2 k) (pow2-nonneg k)
  cx = qmul-inv'-cancel x (ne-zero-of-eps-le x k hx) ; cy = qmul-inv'-cancel y (ne-zero-of-eps-le y k hy)
  bx : qclose ix qzero P
  bx = let ib = qinv'-bound x k hx ; i = ix in (lin (envOf qzero (i ∷ P ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 1) ((snd ib) , tt) refl) , (lin (envOf qzero (i ∷ P ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 1)) (padd (atom 0) (pneg pzero)) ((fst ib) , P0 , tt) refl)
  by' : qclose iy qzero P
  by' = let ib = qinv'-bound y k hy ; i = iy in (lin (envOf qzero (i ∷ P ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 1) ((snd ib) , tt) refl) , (lin (envOf qzero (i ∷ P ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 1)) (padd (atom 0) (pneg pzero)) ((fst ib) , P0 , tt) refl)
  d : qclose (qsub y x) qzero e
  d = (lin (envOf qzero (x ∷ y ∷ e ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) (atom 2) ((snd h) , tt) refl) , (lin (envOf qzero (x ∷ y ∷ e ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 1) (pneg (atom 0))) (pneg pzero)) ((fst h) , tt) refl)
  m = qmul-abs-bound (qsub y x) (qmul ix iy) e (qmul P P) d (qmul-abs-bound ix iy P P bx by')
  e2 = qmul-respects (qmul y iy) qone ix ix cy (qEq-refl ix)
  e2a = qle-of-qEq (qmul (qmul y iy) ix) (qmul qone ix) e2 ; e2b = qle-of-qEq (qmul qone ix) (qmul (qmul y iy) ix) (qEq-symm (qmul (qmul y iy) ix) (qmul qone ix) e2)
  e3 = qmul-respects (qmul x ix) qone iy iy cx (qEq-refl iy)
  e3a = qle-of-qEq (qmul (qmul x ix) iy) (qmul qone iy) e3 ; e3b = qle-of-qEq (qmul qone iy) (qmul (qmul x ix) iy) (qEq-symm (qmul (qmul x ix) iy) (qmul qone iy) e3)

-- what the kernel checks of a reciprocal reading [li, hi] of 1/v, v ∈ [lv, hv] not containing zero — division-free
RecipOK : QExpr → QExpr → QExpr → QExpr → Set
RecipOK li hi lv hv = qle lv hv × ((qlt qzero lv × (qle (qmul li hv) qone × qle qone (qmul hi lv))) ⊎
                                    (qlt hv qzero × (qle qone (qmul li hv) × qle (qmul hi lv) qone)))

-- on the interval itself the reciprocal lies in the reading: the positive case
recip-exact-pos : {li hi lv hv v : QExpr} → qlt qzero lv → qle (qmul li hv) qone → qle qone (qmul hi lv) →
  qle lv v → qle v hv → qle li (qinv' v) × qle (qinv' v) hi
recip-exact-pos {li} {hi} {lv} {hv} {v} hp a b h1 h2 = low (qle-total li qzero) , high
  where
  iv = qinv' v
  vp : qlt qzero v
  vp = lt-of-lt-le {qzero} {lv} {v} hp h1
  i0 = qinv'-nonneg-of-pos v vp
  c = qmul-inv'-cancel v (ne-zero-of-lt {v} vp)
  low : (qle li qzero ⊎ qle qzero li) → qle li iv
  low (inl hl) = qle-trans li qzero iv hl i0
  low (inr hl) = lin (envOf qzero (li ∷ v ∷ iv ∷ [])) (((pmul (pmul (atom 0) (atom 1)) (atom 2)) , (pmul pone (atom 2))) ∷ ((pmul (atom 0) (pmul (atom 1) (atom 2))) , (pmul (atom 0) pone)) ∷ ((pmul (atom 0) pone) , (pmul (atom 0) (pmul (atom 1) (atom 2)))) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) (f2 , e2a , e2b , tt) refl
    where
    f2 = scale {qmul li v} {qone} {iv} (qle-trans (qmul li v) (qmul li hv) qone (scale-l {v} {hv} {li} h2 hl) a) i0
    e2 = qmul-respects li li (qmul v iv) qone (qEq-refl li) c
    e2a = qle-of-qEq (qmul li (qmul v iv)) (qmul li qone) e2 ; e2b = qle-of-qEq (qmul li qone) (qmul li (qmul v iv)) (qEq-symm (qmul li (qmul v iv)) (qmul li qone) e2)
  lv0 = qle-of-qlt qzero lv hp
  hi0 : qle qzero hi
  hi0 with qle-total qzero hi
  ... | inl h = h
  ... | inr h = ⊥-elim (snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (lin (envOf qzero (hi ∷ lv ∷ [])) ((pone , (pmul (atom 0) (atom 1))) ∷ ((pmul (atom 0) (atom 1)) , (pmul pzero (atom 1))) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone pzero (b , f , tt) refl))
    where
    f = qle-respects (qmul hi lv) (qmul hi lv) (qmul qzero lv) (qmul qzero lv) (qEq-refl (qmul hi lv)) (qEq-refl (qmul qzero lv)) (scale {hi} {qzero} {lv} h lv0)
  high : qle iv hi
  high = lin (envOf qzero (hi ∷ v ∷ iv ∷ [])) (((pmul pone (atom 2)) , (pmul (pmul (atom 0) (atom 1)) (atom 2))) ∷ ((pmul (atom 0) (pmul (atom 1) (atom 2))) , (pmul (atom 0) pone)) ∷ ((pmul (atom 0) pone) , (pmul (atom 0) (pmul (atom 1) (atom 2)))) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 0 (atom 2) (atom 0) (f2 , e2a , e2b , tt) refl
    where
    f2 = scale {qone} {qmul hi v} {iv} (qle-trans qone (qmul hi lv) (qmul hi v) b (scale-l {lv} {v} {hi} h1 hi0)) i0
    e2 = qmul-respects hi hi (qmul v iv) qone (qEq-refl hi) c
    e2a = qle-of-qEq (qmul hi (qmul v iv)) (qmul hi qone) e2 ; e2b = qle-of-qEq (qmul hi qone) (qmul hi (qmul v iv)) (qEq-symm (qmul hi (qmul v iv)) (qmul hi qone) e2)

-- on the interval itself the reciprocal lies in the reading — both signs (negative through −v)
recip-exact : {li hi lv hv v : QExpr} → RecipOK li hi lv hv → qle lv v → qle v hv → qle li (qinv' v) × qle (qinv' v) hi
recip-exact {li} {hi} {lv} {hv} {v} (hlh , inl (hp , (a , b))) h1 h2 = recip-exact-pos {li} {hi} {lv} {hv} {v} hp a b h1 h2
recip-exact {li} {hi} {lv} {hv} {v} (hlh , inr (hn , (a , b))) h1 h2 = (lin (envOf qzero (li ∷ i ∷ iv ∷ [])) (((atom 1) , (pneg (atom 0))) ∷ ((pneg (atom 2)) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((snd r) , g2 , tt) refl) , (lin (envOf qzero (hi ∷ i ∷ iv ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ ((atom 1) , (pneg (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 0) ((fst r) , g1 , tt) refl)
  where
  iv = qinv' v ; i = qinv' (qneg v)
  hpos : qlt qzero (qneg hv)
  hpos = from (qlt-iff-le-not-le qzero (qneg hv)) ((lin (envOf qzero (hv ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((qle-of-qlt hv qzero hn) , tt) refl) ,
    λ h → snd (to (qlt-iff-le-not-le hv qzero) hn) (lin (envOf qzero (hv ∷ [])) (((pneg (atom 0)) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (atom 0) (h , tt) refl))
  r = recip-exact-pos {qneg hi} {qneg li} {qneg hv} {qneg lv} {qneg v} hpos (lin (envOf qzero (hi ∷ lv ∷ [])) (((pmul (atom 0) (atom 1)) , pone) ∷ []) (1 ∷ []) 0 0 (pmul (pneg (atom 0)) (pneg (atom 1))) pone (b , tt) refl) (lin (envOf qzero (li ∷ hv ∷ [])) ((pone , (pmul (atom 0) (atom 1))) ∷ []) (1 ∷ []) 0 0 pone (pmul (pneg (atom 0)) (pneg (atom 1))) (a , tt) refl) (lin (envOf qzero (hv ∷ v ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (pneg (atom 1)) (h2 , tt) refl) (lin (envOf qzero (lv ∷ v ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (h1 , tt) refl)
  vne : ¬ qEq v qzero
  vne e = qlt-irrefl qzero (qlt-respects v qzero qzero qzero e (qEq-refl qzero) (lt-of-le-lt' h2 hn))
    where
    lt-of-le-lt' : qle v hv → qlt hv qzero → qlt v qzero
    lt-of-le-lt' h h' = from (qlt-iff-le-not-le v qzero) (qle-trans v hv qzero h (qle-of-qlt hv qzero h') ,
      λ h0 → snd (to (qlt-iff-le-not-le hv qzero) h') (qle-trans qzero v hv h0 h))
  ng = qinv'-neg {v} vne
  g1 = qle-of-qEq i (qneg iv) ng
  g2 = qle-of-qEq (qneg iv) i (qEq-symm i (qneg iv) ng)

-- ── part 2: near the interval, Ev-recip, Cauchy reciprocals ─────────────────
not-le : {x y : QExpr} → ¬ qle x y → qle y x
not-le {x} {y} h with qle-total x y
... | inl h' = ⊥-elim (h h')
... | inr h' = h'

-- the point of [lv, hv] nearest to x (decidable comparisons — a computation, not a choice)
pickQ : {P : Set} → Dec P → QExpr → QExpr → QExpr
pickQ (yes _) a b = a
pickQ (no _) a b = b

clamp : QExpr → QExpr → QExpr → QExpr
clamp x lv hv = pickQ (qle-dec x lv) lv (pickQ (qle-dec hv x) hv x)

clamp-facts : {x lv hv d : QExpr} → qle lv hv → qle qzero d → qle (qsub lv d) x → qle x (qadd hv d) →
  qle lv (clamp x lv hv) × (qle (clamp x lv hv) hv × qclose x (clamp x lv hv) d)
clamp-facts {x} {lv} {hv} {d} hlh hd h1 h2 = go (qle-dec x lv) (qle-dec hv x)
  where
  go : (d1 : Dec (qle x lv)) (d2 : Dec (qle hv x)) →
    qle lv (pickQ d1 lv (pickQ d2 hv x)) × (qle (pickQ d1 lv (pickQ d2 hv x)) hv × qclose x (pickQ d1 lv (pickQ d2 hv x)) d)
  go (yes a) d2 = qle-refl lv , (hlh , ((lin (envOf qzero (x ∷ lv ∷ d ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) (a , hd , tt) refl) , (lin (envOf qzero (x ∷ lv ∷ d ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) (h1 , tt) refl)))
  go (no a) (yes b) = hlh , (qle-refl hv , ((lin (envOf qzero (x ∷ hv ∷ d ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) (h2 , tt) refl) , (lin (envOf qzero (x ∷ hv ∷ d ∷ [])) (((atom 1) , (atom 0)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) (b , hd , tt) refl)))
  go (no a) (no b) = not-le {x} {lv} a , (not-le {hv} {x} b , qclose-refl x d hd)

-- a positive lower end, certified by 1 ≤ hi·lv, lies above some ε_B
lv-floor : {hi lv : QExpr} → qlt qzero lv → qle qone (qmul hi lv) → Σ ℕ (λ B → qle (qeps B) lv)
lv-floor {hi} {lv} hp b = B , (lin (envOf qzero (lv ∷ PB ∷ eB ∷ e0 ∷ [])) (((pmul pone (atom 2)) , (pmul (pmul (atom 0) (atom 1)) (atom 2))) ∷ ((pmul (atom 0) (pmul (atom 1) (atom 2))) , (pmul (atom 0) (atom 3))) ∷ ((pmul (atom 0) (atom 3)) , (pmul (atom 0) pone)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 0) (f2 , m3 , m7 , tt) refl)
  where
  B = fst (qexpr-bound hi) ; PB = qofInt (pow2 B) ; eB = qeps B ; e0 = qeps 0
  hB : qle hi PB
  hB = lin (envOf qzero (hi ∷ PB ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (snd (qexpr-bound hi))) , tt) refl
  lv0 = qle-of-qlt qzero lv hp
  f1 = scale-l {hi} {PB} {lv} hB lv0
  f2 = scale {qone} {qmul lv PB} {eB} (lin (envOf qzero (lv ∷ hi ∷ PB ∷ [])) (((pmul (atom 0) (atom 1)) , (pmul (atom 0) (atom 2))) ∷ (pone , (pmul (atom 1) (atom 0))) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone (pmul (atom 0) (atom 2)) (f1 , b , tt) refl) (qeps-nonneg B)
  m1 = qpow2-mul-eps B 0
  m3 = qle-of-qEq (qmul lv (qmul PB eB)) (qmul lv e0) (qmul-respects lv lv (qmul PB eB) e0 (qEq-refl lv) m1)
  m7 = qle-of-qEq (qmul lv e0) (qmul lv qone) (qmul-respects lv lv e0 qone (qEq-refl lv) qeps-zero)

-- positive denominators: near [lv, hv] the reciprocal is near [li, hi], uniformly
recip-near-pos : {li hi lv hv : QExpr} → qle lv hv → qlt qzero lv → qle (qmul li hv) qone → qle qone (qmul hi lv) → (k : ℕ) →
  Σ ℕ (λ J → (x : QExpr) → qle (qsub lv (qeps J)) x → qle x (qadd hv (qeps J)) →
    qlt qzero x × (qle (qsub li (qeps k)) (qinv' x) × qle (qinv' x) (qadd hi (qeps k))))
recip-near-pos {li} {hi} {lv} {hv} hlh hp a b k = J , at
  where
  B = fst (lv-floor {hi} {lv} hp b) ; lvB = snd (lv-floor {hi} {lv} hp b)
  B1 = suc B
  J = (k + B1) + B1
  eJ = qeps J ; eB1 = qeps B1 ; eB = qeps B ; ek = qeps k ; ekB = qeps (k + B1) ; P1 = qofInt (pow2 B1)
  dJ : qle eJ eB1
  dJ = subst (λ z → qle (qeps z) eB1) (+-comm B1 (k + B1)) (qeps-le-add B1 (k + B1))
  sB = qle-of-qEq eB (qadd eB1 eB1) (qEq-symm (qadd eB1 eB1) eB (qeps-succ-add B))
  sB' = qle-of-qEq (qadd eB1 eB1) eB (qeps-succ-add B)
  p4 = qle-of-qEq (qmul P1 (qmul P1 eJ)) (qmul P1 ekB) (qmul-respects P1 P1 (qmul P1 eJ) ekB (qEq-refl P1) (qpow2-mul-eps B1 (k + B1)))
  p2 = qle-of-qEq (qmul P1 ekB) ek (qpow2-mul-eps B1 k)
  at : (x : QExpr) → qle (qsub lv eJ) x → qle x (qadd hv eJ) → qlt qzero x × (qle (qsub li ek) (qinv' x) × qle (qinv' x) (qadd hi ek))
  at x h1 h2 = lt-of-lt-le {qzero} {eB1} {x} (qeps-pos B1) xB , ((lin (envOf qzero (ix ∷ iw ∷ li ∷ eJ ∷ P1 ∷ ekB ∷ ek ∷ [])) (((pneg (pmul (atom 3) (pmul (atom 4) (atom 4)))) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 1)) ∷ ((pmul (atom 4) (pmul (atom 4) (atom 3))) , (pmul (atom 4) (atom 5))) ∷ ((pmul (atom 4) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 6))) (atom 0) ((snd rc) , (fst rr) , p4 , p2 , tt) refl) , (lin (envOf qzero (ix ∷ iw ∷ hi ∷ eJ ∷ P1 ∷ ekB ∷ ek ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (pmul (atom 3) (pmul (atom 4) (atom 4)))) ∷ ((atom 1) , (atom 2)) ∷ ((pmul (atom 4) (pmul (atom 4) (atom 3))) , (pmul (atom 4) (atom 5))) ∷ ((pmul (atom 4) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 2) (atom 6)) ((fst rc) , (snd rr) , p4 , p2 , tt) refl))
    where
    cf = clamp-facts {x} {lv} {hv} {eJ} hlh (qeps-nonneg J) h1 h2
    w = clamp x lv hv ; w1 = fst cf ; e1 = qeps-nonneg B1
    xB : qle eB1 x
    xB = lin (envOf qzero (x ∷ lv ∷ eJ ∷ eB1 ∷ eB ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ ((atom 4) , (atom 1)) ∷ ((atom 2) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) (atom 0) (h1 , lvB , dJ , sB' , tt) refl
    wB : qle eB1 w
    wB = lin (envOf qzero (w ∷ lv ∷ eB1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((atom 3) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 0) (w1 , lvB , sB' , e1 , tt) refl
    rc = recip-close {x} {w} {eJ} {B1} xB wB (snd (snd cf))
    rr = recip-exact-pos {li} {hi} {lv} {hv} {w} hp a b w1 (fst (snd cf))
    ix = qinv' x ; iw = qinv' w

-- NEAR V, THE RECIPROCAL IS NEAR ITS READING — both signs (negative through 1/(−x) = −1/x)
recip-near : {li hi lv hv : QExpr} → RecipOK li hi lv hv → (k : ℕ) →
  Σ ℕ (λ J → (x : QExpr) → qle (qsub lv (qeps J)) x → qle x (qadd hv (qeps J)) →
    ¬ qEq x qzero × (qle (qsub li (qeps k)) (qinv' x) × qle (qinv' x) (qadd hi (qeps k))))
recip-near {li} {hi} {lv} {hv} (hlh , inl (hp , (a , b))) k =
  fst rn , λ x h1 h2 → let q = snd rn x h1 h2 in ne-zero-of-lt {x} (fst q) , snd q
  where
  rn = recip-near-pos {li} {hi} {lv} {hv} hlh hp a b k
recip-near {li} {hi} {lv} {hv} (hlh , inr (hn , (a , b))) k = J , at
  where
  hp : qlt qzero (qneg hv)
  hp = from (qlt-iff-le-not-le qzero (qneg hv)) ((lin (envOf qzero (hv ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((qle-of-qlt hv qzero hn) , tt) refl) , λ h → snd (to (qlt-iff-le-not-le hv qzero) hn) (lin (envOf qzero (hv ∷ [])) (((pneg (atom 0)) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (atom 0) (h , tt) refl))
  rn = recip-near-pos {qneg hi} {qneg li} {qneg hv} {qneg lv} (lin (envOf qzero (lv ∷ hv ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (hlh , tt) refl) hp (lin (envOf qzero (hi ∷ lv ∷ [])) (((pmul (atom 0) (atom 1)) , pone) ∷ []) (1 ∷ []) 0 0 (pmul (pneg (atom 0)) (pneg (atom 1))) pone (b , tt) refl) (lin (envOf qzero (li ∷ hv ∷ [])) ((pone , (pmul (atom 0) (atom 1))) ∷ []) (1 ∷ []) 0 0 pone (pmul (pneg (atom 0)) (pneg (atom 1))) (a , tt) refl) k
  J = fst rn
  ek = qeps k
  at : (x : QExpr) → qle (qsub lv (qeps J)) x → qle x (qadd hv (qeps J)) → ¬ qEq x qzero × (qle (qsub li ek) (qinv' x) × qle (qinv' x) (qadd hi ek))
  at x h1 h2 = xne , ((lin (envOf qzero (li ∷ ix ∷ i ∷ ek ∷ [])) (((atom 2) , (padd (pneg (atom 0)) (atom 3))) ∷ ((pneg (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (atom 1) ((snd (snd q)) , g2 , tt) refl) , (lin (envOf qzero (hi ∷ ix ∷ i ∷ ek ∷ [])) (((padd (pneg (atom 0)) (pneg (atom 3))) , (atom 2)) ∷ ((atom 2) , (pneg (atom 1))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 3)) ((fst (snd q)) , g1 , tt) refl))
    where
    eJ = qeps J
    q = snd rn (qneg x) (lin (envOf qzero (x ∷ hv ∷ eJ ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ []) (1 ∷ []) 0 0 (padd (pneg (atom 1)) (pneg (atom 2))) (pneg (atom 0)) (h2 , tt) refl) (lin (envOf qzero (x ∷ lv ∷ eJ ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (padd (pneg (atom 1)) (atom 2)) (h1 , tt) refl)
    xne : ¬ qEq x qzero
    xne e = ne-zero-of-lt {qneg x} (fst q) (qEq-trans (qneg x) (qneg qzero) qzero (qneg-respects x qzero e) (qring (envOf qzero []) (pneg pzero) pzero refl))
    ix = qinv' x ; i = qinv' (qneg x)
    ng = qinv'-neg {x} xne
    g1 = qle-of-qEq i (qneg ix) ng
    g2 = qle-of-qEq (qneg ix) i (qEq-symm i (qneg ix) ng)

Ev-recip : {x : ℕ → QExpr} {li hi lv hv : QExpr} → Ev x lv hv → RecipOK li hi lv hv → Ev (λ n → qinv' (x n)) li hi
Ev-recip {x} {li} {hi} {lv} {hv} hx h k = fst (hx J) , λ n hn →
  let ab = snd (hx J) n hn ; q = snd (recip-near {li} {hi} {lv} {hv} h k) (x n) (fst ab) (snd ab) in fst (snd q) , snd (snd q)
  where
  J = fst (recip-near {li} {hi} {lv} {hv} h k)

-- ── Cauchy sequences of reciprocals ─────────────────────────────────────────
Cauchy : (ℕ → QExpr) → Set
Cauchy x = (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (x m) (x n) (qeps k))

-- Cauchy, clear of zero from some point on (ε_B ≤ y_n): the reciprocals are Cauchy
recip-cauchy-pos : {y : ℕ → QExpr} {B N0 : ℕ} → Cauchy y → ((n : ℕ) → N0 ≤ n → qle (qeps B) (y n)) → Cauchy (λ n → qinv' (y n))
recip-cauchy-pos {y} {B} {N0} hy hb k = (N + N0) , λ m n hm hn →
  qclose-mono (qinv' (y m)) (qinv' (y n)) (qmul e2 (qmul PB PB)) ek
    (recip-close {y m} {y n} {e2} {B} (hb m (≤-trans (≤-+-l N N0) hm)) (hb n (≤-trans (≤-+-l N N0) hn))
      (snd (hy ((k + B) + B)) m n (≤-trans (≤-+-r N N0) hm) (≤-trans (≤-+-r N N0) hn)))
    (lin (envOf qzero (e2 ∷ PB ∷ e1 ∷ ek ∷ [])) (((pmul (atom 1) (pmul (atom 1) (atom 0))) , (pmul (atom 1) (atom 2))) ∷ ((pmul (atom 1) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (pmul (atom 1) (atom 1))) (atom 3) (p4 , p2 , tt) refl)
  where
  N = fst (hy ((k + B) + B))
  e2 = qeps ((k + B) + B) ; e1 = qeps (k + B) ; ek = qeps k ; PB = qofInt (pow2 B)
  p4 = qle-of-qEq (qmul PB (qmul PB e2)) (qmul PB e1) (qmul-respects PB PB (qmul PB e2) e1 (qEq-refl PB) (qpow2-mul-eps B (k + B)))
  p2 = qle-of-qEq (qmul PB e1) ek (qpow2-mul-eps B k)

recip-cauchy : {y : ℕ → QExpr} {li hi lv hv : QExpr} → Cauchy y → Ev y lv hv → RecipOK li hi lv hv → Cauchy (λ n → qinv' (y n))
recip-cauchy {y} {li} {hi} {lv} {hv} hy hev (hlh , inl (hp , (a , b))) =
  recip-cauchy-pos {y} {suc B} {fst (hev (suc B))} hy (λ n hn → let c = snd (hev (suc B)) n hn ; yn = y n in lin (envOf qzero (yn ∷ lv ∷ eB1 ∷ eB ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ ((atom 3) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 0) ((fst c) , hB , sB , tt) refl)
  where
  B = fst (lv-floor {hi} {lv} hp b) ; hB = snd (lv-floor {hi} {lv} hp b)
  eB1 = qeps (suc B) ; eB = qeps B
  sB = qle-of-qEq (qadd eB1 eB1) eB (qeps-succ-add B)
recip-cauchy {y} {li} {hi} {lv} {hv} hy hev (hlh , inr (hn , (a , b))) k = (N + N0) , λ m n hm hn' →
  let cc = snd (rc k) m n (≤-trans (≤-+-r N N0) hm) (≤-trans (≤-+-r N N0) hn')
      im = qinv' (y m) ; ivn = qinv' (y n) ; jm = qinv' (qneg (y m)) ; jn = qinv' (qneg (y n)) ; ek = qeps k
      g1 = qinv'-neg {y m} (ynz m (≤-trans (≤-+-l N N0) hm)) ; g2 = qinv'-neg {y n} (ynz n (≤-trans (≤-+-l N N0) hn'))
      g1a = qle-of-qEq jm (qneg im) g1 ; g1b = qle-of-qEq (qneg im) jm (qEq-symm jm (qneg im) g1)
      g2a = qle-of-qEq jn (qneg ivn) g2 ; g2b = qle-of-qEq (qneg ivn) jn (qEq-symm jn (qneg ivn) g2) in
  (lin (envOf qzero (im ∷ ivn ∷ jm ∷ jn ∷ ek ∷ [])) (((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (pneg (atom 0))) ∷ ((pneg (atom 0)) , (atom 2)) ∷ ((atom 3) , (pneg (atom 1))) ∷ ((pneg (atom 1)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) ((snd cc) , g1a , g1b , g2a , g2b , tt) refl) , (lin (envOf qzero (im ∷ ivn ∷ jm ∷ jn ∷ ek ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((atom 2) , (pneg (atom 0))) ∷ ((pneg (atom 0)) , (atom 2)) ∷ ((atom 3) , (pneg (atom 1))) ∷ ((pneg (atom 1)) , (atom 3)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 1))) ((fst cc) , g1a , g1b , g2a , g2b , tt) refl)
  where
  hp' : qlt qzero (qneg hv)
  hp' = from (qlt-iff-le-not-le qzero (qneg hv)) ((lin (envOf qzero (hv ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((qle-of-qlt hv qzero hn) , tt) refl) , λ h → snd (to (qlt-iff-le-not-le hv qzero) hn) (lin (envOf qzero (hv ∷ [])) (((pneg (atom 0)) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (atom 0) (h , tt) refl))
  B = fst (lv-floor {qneg li} {qneg hv} hp' (lin (envOf qzero (li ∷ hv ∷ [])) ((pone , (pmul (atom 0) (atom 1))) ∷ []) (1 ∷ []) 0 0 pone (pmul (pneg (atom 0)) (pneg (atom 1))) (a , tt) refl)) ; hB = snd (lv-floor {qneg li} {qneg hv} hp' (lin (envOf qzero (li ∷ hv ∷ [])) ((pone , (pmul (atom 0) (atom 1))) ∷ []) (1 ∷ []) 0 0 pone (pmul (pneg (atom 0)) (pneg (atom 1))) (a , tt) refl))
  eB1 = qeps (suc B) ; eB = qeps B
  sB = qle-of-qEq (qadd eB1 eB1) eB (qeps-succ-add B)
  N0 = fst (hev (suc B))
  hneg : Cauchy (λ n → qneg (y n))
  hneg k' = fst (hy k') , λ m n hm hn → let c = snd (hy k') m n hm hn ; ym = y m ; yn = y n ; ek = qeps k' in (lin (envOf qzero (ym ∷ yn ∷ ek ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 2) ((snd c) , tt) refl) , (lin (envOf qzero (ym ∷ yn ∷ ek ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) ((fst c) , tt) refl)
  fl : (n : ℕ) → N0 ≤ n → qle eB1 (qneg (y n))
  fl n hn = let c = snd (hev (suc B)) n hn ; yn = y n in lin (envOf qzero (yn ∷ hv ∷ eB1 ∷ eB ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ ((atom 3) , (pneg (atom 1))) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 2) (pneg (atom 0)) ((snd c) , hB , sB , tt) refl
  rc = recip-cauchy-pos {λ n → qneg (y n)} {suc B} {N0} hneg fl
  N = fst (rc k)
  ynz : (n : ℕ) → N0 ≤ n → ¬ qEq (y n) qzero
  ynz n hn e = snd (to (qlt-iff-le-not-le qzero eB1) (qeps-pos (suc B))) (lin (envOf qzero (y n ∷ eB1 ∷ [])) (((atom 1) , (pneg (atom 0))) ∷ ((pneg (atom 0)) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 1) pzero (fy , yz , tt) refl)
    where
    fy = fl n hn
    yz = lin (envOf qzero (y n ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) pzero ((qle-of-qEq qzero (y n) (qEq-symm (y n) qzero e)) , tt) refl
