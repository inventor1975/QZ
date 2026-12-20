-- VR.Numbers.RealsNewtonLeibniz — Newton–Leibniz (curator 2026-12-16 21:25 «да»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsNewtonLeibniz.lean. An antiderivative of f is an act g : ℚ → ℚ with a uniform
-- modulus δ: for every k and 0 ≤ x ≤ y ≤ 1 with y − x ≤ ε_{δ k}, (f x − ε_k)(y − x) ≤ g y − g x ≤ (f x + ε_k)(y − x).
--   N1 such g respects equality on [0,1]                                                          (g-resp)
--   N2 every dyadic Riemann sum on a box, mesh ≤ ε_{δ k}, is within ε_k·ε_d of the chord of g       (chord)
--   N3 Newton–Leibniz: ∫₀¹ f = g 1 − g 0                                                          (newton-leibniz)
--   N4 f x = x is a UCFun, g x = x²/2 its antiderivative, so ∫₀¹ x dx = 1/2                         (integral-id)
-- Not claimed: ∫ₐᵇ for a general interval, g only real-valued, ∫₀^x f = g x − g 0 for every x. Every linear and
-- ring step over generic atoms. --safe --without-K.
module VR.Numbers.RealsNewtonLeibniz where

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
open import VR.Numbers.RealsIVT using (inUnit; UCFun)
open import VR.Numbers.RealsMax using (Box; box-left; box-right; box0; plus; plus-suc; plus-zero)
open import VR.Numbers.RealsIntegral using (R; integral)
open import VR.Numbers.RealsIntegralUpTo using (eqL; eqR)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- g is an antiderivative of f on [0,1] with the uniform modulus δ.
Antideriv : UCFun → (QExpr → QExpr) → (ℕ → ℕ) → Set
Antideriv F g δ = (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (δ k)) →
  qle (qmul (qsub (UCFun.f F x) (qeps k)) (qsub y x)) (qsub (g y) (g x)) ×
  qle (qsub (g y) (g x)) (qmul (qadd (UCFun.f F x) (qeps k)) (qsub y x))

-- ── Generic steps (atoms only) ───────────────────────────────────────────────────────────────────────────────────
-- t ≈ 0 squeezes g v − g u between L·t and H·t, hence to 0.
resp-gen : (L H t gu gv : QExpr) → qEq t qzero → qle (qmul L t) (qsub gv gu) → qle (qsub gv gu) (qmul H t) → qEq gu gv
resp-gen L H t gu gv ht b1 b2 =
  qle-antisymm gu gv
    (lin env hs (1 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 q₃ q₄ ps refl) (lin env hs (0 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 q₄ q₃ ps refl)
  where
  env = envR (L ∷ H ∷ t ∷ gu ∷ gv ∷ [])
  mL = qmul-respects L L t qzero (qEq-refl L) ht
  mH = qmul-respects H H t qzero (qEq-refl H) ht
  hs = (q₀ ⊠ q₂ , q₄ ⊟ q₃) ∷ (q₀ ⊠ pzero , q₀ ⊠ q₂) ∷ (q₄ ⊟ q₃ , q₁ ⊠ q₂) ∷ (q₁ ⊠ q₂ , q₁ ⊠ pzero) ∷ []
  ps = b1 , eqR (qmul L t) (qmul L qzero) mL , b2 , eqL (qmul H t) (qmul H qzero) mH , tt

sub-zero : (u v : QExpr) → qEq u v → qEq (qsub v u) qzero
sub-zero u v h =
  qle-antisymm (qsub v u) qzero
    (lin env hs (0 ∷ 1 ∷ []) 0 0 (q₁ ⊟ q₀) pzero (eqL u v h , eqR u v h , tt) refl)
    (lin env hs (1 ∷ 0 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (eqL u v h , eqR u v h , tt) refl)
  where
  env = envR (u ∷ v ∷ [])
  hs = (q₀ , q₁) ∷ (q₁ , q₀) ∷ []

zero-le : (t E : QExpr) → qEq t qzero → qle qzero E → qle t E
zero-le t E h he = lin (envR (t ∷ E ∷ [])) ((q₀ , pzero) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ q₁ (eqL t qzero h , he , tt) refl

-- Box facts over atoms (a, e, E).
box-lo : (a e : QExpr) → qle qzero a → qle (qadd a e) qone → qle qzero e → inUnit a
box-lo a e b1 b2 he = b1 , lin (envR (a ∷ e ∷ [])) ((q₀ ⊞ q₁ , pone) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ pone (b2 , he , tt) refl

box-hi : (a e : QExpr) → qle qzero a → qle (qadd a e) qone → qle qzero e → inUnit (qadd a e)
box-hi a e b1 b2 he = lin (envR (a ∷ e ∷ [])) ((pzero , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (q₀ ⊞ q₁) (b1 , he , tt) refl , b2

le-add : (a e : QExpr) → qle qzero e → qle a (qadd a e)
le-add a e he = lin (envR (a ∷ e ∷ [])) ((pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ (q₀ ⊞ q₁) (he , tt) refl

width : (a e E : QExpr) → qle e E → qle (qsub (qadd a e) a) E
width a e E h = lin (envR (a ∷ e ∷ E ∷ [])) ((q₁ , q₂) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊟ q₀) q₂ (h , tt) refl

halves-eq : (a e1 e : QExpr) → qEq (qadd e1 e1) e → qEq (qadd (qadd a e1) e1) (qadd a e)
halves-eq a e1 e h =
  qle-antisymm (qadd (qadd a e1) e1) (qadd a e)
    (lin env hs (1 ∷ 0 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊞ q₁) (q₀ ⊞ q₂) (eqL (qadd e1 e1) e h , eqR (qadd e1 e1) e h , tt) refl)
    (lin env hs (0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₂) ((q₀ ⊞ q₁) ⊞ q₁) (eqL (qadd e1 e1) e h , eqR (qadd e1 e1) e h , tt) refl)
  where
  env = envR (a ∷ e1 ∷ e ∷ [])
  hs = (q₁ ⊞ q₁ , q₂) ∷ (q₂ , q₁ ⊞ q₁) ∷ []

-- The leaf: R = f a·e against the chord of g over [a, a + e].
leaf-gen : (fa e ek a gA gB : QExpr) →
  qle (qmul (qsub fa ek) (qsub (qadd a e) a)) (qsub gA gB) → qle (qsub gA gB) (qmul (qadd fa ek) (qsub (qadd a e) a)) →
  qle (qmul fa e) (qadd (qsub gA gB) (qmul ek e)) × qle (qsub gA gB) (qadd (qmul fa e) (qmul ek e))
leaf-gen fa e ek a gA gB c1 c2 =
  lin env ((((q₀ ⊟ q₂) ⊠ ((q₃ ⊞ q₁) ⊟ q₃)) , q₄ ⊟ q₅) ∷ []) (1 ∷ []) 0 0 (q₀ ⊠ q₁) ((q₄ ⊟ q₅) ⊞ (q₂ ⊠ q₁)) (c1 , tt) refl ,
  lin env ((q₄ ⊟ q₅ , ((q₀ ⊞ q₂) ⊠ ((q₃ ⊞ q₁) ⊟ q₃))) ∷ []) (1 ∷ []) 0 0 (q₄ ⊟ q₅) ((q₀ ⊠ q₁) ⊞ (q₂ ⊠ q₁)) (c2 , tt) refl
  where env = envR (fa ∷ e ∷ ek ∷ a ∷ gA ∷ gB ∷ [])

-- One split: two half chords (errors ek·e1 each) make the whole chord (error ek·e), with g(a'+e1) ≈ g(a+e).
step-nl : (R1 R2 G0 G1 G2 G2' ek e1 e : QExpr) → qEq G2 G2' → qEq (qmul ek (qadd e1 e1)) (qmul ek e) →
  qle R1 (qadd (qsub G1 G0) (qmul ek e1)) → qle (qsub G1 G0) (qadd R1 (qmul ek e1)) →
  qle R2 (qadd (qsub G2 G1) (qmul ek e1)) → qle (qsub G2 G1) (qadd R2 (qmul ek e1)) →
  qle (qadd R1 R2) (qadd (qsub G2' G0) (qmul ek e)) × qle (qsub G2' G0) (qadd (qadd R1 R2) (qmul ek e))
step-nl R1 R2 G0 G1 G2 G2' ek e1 e hg he l1 l2 r1 r2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) ((q₅ ⊟ q₂) ⊞ (q₆ ⊠ q₈)) ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (q₅ ⊟ q₂) ((q₀ ⊞ q₁) ⊞ (q₆ ⊠ q₈)) ps refl
  where
  env = envR (R1 ∷ R2 ∷ G0 ∷ G1 ∷ G2 ∷ G2' ∷ ek ∷ e1 ∷ e ∷ [])
  hs = (q₀ , (q₃ ⊟ q₂) ⊞ (q₆ ⊠ q₇)) ∷ ((q₃ ⊟ q₂) , q₀ ⊞ (q₆ ⊠ q₇)) ∷
       (q₁ , (q₄ ⊟ q₃) ⊞ (q₆ ⊠ q₇)) ∷ ((q₄ ⊟ q₃) , q₁ ⊞ (q₆ ⊠ q₇)) ∷
       (q₄ , q₅) ∷ (q₅ , q₄) ∷ (q₆ ⊠ (q₇ ⊞ q₇) , q₆ ⊠ q₈) ∷ []
  ps = l1 , l2 , r1 , r2 , eqL G2 G2' hg , eqR G2 G2' hg , eqL (qmul ek (qadd e1 e1)) (qmul ek e) he , tt

-- The root: |R − (g(0+ε₀) − g 0)| ≤ ε_k·ε₀, with g(0+ε₀) ≈ g 1 and ε₀ ≈ 1.
root-nl : (Rn G1' G1 G0 ek e0 : QExpr) → qEq G1' G1 → qEq (qmul ek e0) (qmul ek qone) →
  qle Rn (qadd (qsub G1' G0) (qmul ek e0)) → qle (qsub G1' G0) (qadd Rn (qmul ek e0)) → qclose Rn (qsub G1 G0) ek
root-nl Rn G1' G1 G0 ek e0 hg he s1 s2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ (q₂ ⊟ q₃)) q₄ ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₄) (q₀ ⊟ (q₂ ⊟ q₃)) ps refl
  where
  env = envR (Rn ∷ G1' ∷ G1 ∷ G0 ∷ ek ∷ e0 ∷ [])
  hs = (q₀ , (q₁ ⊟ q₃) ⊞ (q₄ ⊠ q₅)) ∷ ((q₁ ⊟ q₃) , q₀ ⊞ (q₄ ⊠ q₅)) ∷ (q₁ , q₂) ∷ (q₂ , q₁) ∷ (q₄ ⊠ q₅ , q₄ ⊠ pone) ∷ []
  ps = s1 , s2 , eqL G1' G1 hg , eqR G1' G1 hg , eqL (qmul ek e0) (qmul ek qone) he , tt

one-eq : (e0 : QExpr) → qEq e0 qone → qEq (qadd qzero e0) qone
one-eq e0 h =
  qle-antisymm (qadd qzero e0) qone
    (lin env hs (1 ∷ 0 ∷ []) 0 0 (pzero ⊞ q₀) pone (eqL e0 qone h , eqR e0 qone h , tt) refl)
    (lin env hs (0 ∷ 1 ∷ []) 0 0 pone (pzero ⊞ q₀) (eqL e0 qone h , eqR e0 qone h , tt) refl)
  where
  env = envR (e0 ∷ [])
  hs = (q₀ , pone) ∷ (pone , q₀) ∷ []

one-unit : (e0 : QExpr) → qEq e0 qone → qle qzero e0 → inUnit (qadd qzero e0)
one-unit e0 h he0 =
  lin env ((pzero , q₀) ∷ []) (1 ∷ []) 0 0 pzero (pzero ⊞ q₀) (he0 , tt) refl ,
  lin env ((q₀ , pone) ∷ []) (1 ∷ []) 0 0 (pzero ⊞ q₀) pone (eqL e0 qone h , tt) refl
  where env = envR (e0 ∷ [])

unit-one : inUnit qone
unit-one = qeps-nonneg zero , qle-refl qone

module NL (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) where
  open UCFun F

  -- N1: an antiderivative respects equality on [0,1].
  g-resp : (u v : QExpr) → inUnit u → inUnit v → qEq u v → qEq (g u) (g v)
  g-resp u v hu hv h =
    resp-gen (qsub (f u) (qeps zero)) (qadd (f u) (qeps zero)) (qsub v u) (g u) (g v) ht (fst B) (snd B)
    where
    ht = sub-zero u v h
    B = hg zero u v hu hv (eqL u v h) (zero-le (qsub v u) (qeps (δ zero)) ht (qeps-nonneg (δ zero)))

  -- N2: on a box [a, a + ε_d] with mesh ε_{d+n} ≤ ε_{δ k}, the Riemann sum is within ε_k·ε_d of the chord.
  chord : (k n : ℕ) (a : QExpr) (d : ℕ) → Box a d → δ k ≤ plus d n →
    qle (R F a d n) (qadd (qsub (g (qadd a (qeps d))) (g a)) (qmul (qeps k) (qeps d))) ×
    qle (qsub (g (qadd a (qeps d))) (g a)) (qadd (R F a d n) (qmul (qeps k) (qeps d)))
  chord k zero a d (b1 , b2) hk =
    leaf-gen (f a) (qeps d) (qeps k) a (g (qadd a (qeps d))) (g a) (fst C) (snd C)
    where
    C = hg k a (qadd a (qeps d)) (box-lo a (qeps d) b1 b2 (qeps-nonneg d)) (box-hi a (qeps d) b1 b2 (qeps-nonneg d))
          (le-add a (qeps d) (qeps-nonneg d)) (width a (qeps d) (qeps (δ k)) (rc-qeps-anti {δ k} {d} hk))
  chord k (suc n) a d (b1 , b2) hk =
    step-nl (R F a (suc d) n) (R F a' (suc d) n) (g a) (g a') (g (qadd a' (qeps (suc d)))) (g (qadd a (qeps d)))
      (qeps k) (qeps (suc d)) (qeps d) gq
      (qmul-respects (qeps k) (qeps k) (qadd (qeps (suc d)) (qeps (suc d))) (qeps d) (qEq-refl (qeps k)) (qeps-succ-add d))
      (fst L) (snd L) (fst Q) (snd Q)
    where
    a' = qadd a (qeps (suc d))
    hk' = subst (λ t → δ k ≤ t) (sym (plus-suc d n)) hk
    L = chord k n a (suc d) (box-left {a} {d} (b1 , b2)) hk'
    Q = chord k n a' (suc d) (box-right {a} {d} (b1 , b2)) hk'
    BR = box-right {a} {d} (b1 , b2)
    gq = g-resp (qadd a' (qeps (suc d))) (qadd a (qeps d))
      (box-hi a' (qeps (suc d)) (fst BR) (snd BR) (qeps-nonneg (suc d))) (box-hi a (qeps d) b1 b2 (qeps-nonneg d))
      (halves-eq a (qeps (suc d)) (qeps d) (qeps-succ-add d))

  -- N3, Newton–Leibniz: ∫₀¹ f = g 1 − g 0.
  newton-leibniz : rEq (integral F) (rofQ (qsub (g qone) (g qzero)))
  newton-leibniz k = δ k , λ n hn →
    root-nl (R F qzero zero n) (g (qadd qzero (qeps zero))) (g qone) (g qzero) (qeps k) (qeps zero)
      (g-resp (qadd qzero (qeps zero)) qone (one-unit (qeps zero) qeps-zero (qeps-nonneg zero)) unit-one (one-eq (qeps zero) qeps-zero))
      (qmul-respects (qeps k) (qeps k) (qeps zero) qone (qEq-refl (qeps k)) qeps-zero)
      (fst (C n hn)) (snd (C n hn))
    where
    C = λ n hn → chord k n qzero zero box0 (subst (λ t → δ k ≤ t) (sym (plus-zero n)) hn)

open NL public

-- ── N4: ∫₀¹ x dx = 1/2 ─────────────────────────────────────────────────────────────────────────────────────────
idF : UCFun
idF = record { f = λ x → x ; ω = λ k → k ; hω = λ k x y hx hy h → h }

-- x²/2, written x·x·ε_1.
halfSq : QExpr → QExpr
halfSq x = qmul (qmul x x) (qeps 1)

-- atoms: q₀ = x, q₁ = y, q₂ = e1, q₃ = ek; t = y − x.
half-gen : (x y e1 ek : QExpr) → qle x y → qle (qsub y x) ek → qle qzero e1 → qle e1 qone → qle qzero ek →
  qEq (qadd e1 e1) qone →
  qle (qmul (qsub x ek) (qsub y x)) (qsub (qmul (qmul y y) e1) (qmul (qmul x x) e1)) ×
  qle (qsub (qmul (qmul y y) e1) (qmul (qmul x x) e1)) (qmul (qadd x ek) (qsub y x))
half-gen x y e1 ek hxy hs he1 h1 hek h2 =
  lin env ((pzero ⊠ (T ⊠ T) , q₂ ⊠ (T ⊠ T)) ∷ (pzero ⊠ T , q₃ ⊠ T) ∷ (pone ⊠ (q₀ ⊠ T) , (q₂ ⊞ q₂) ⊠ (q₀ ⊠ T)) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊟ q₃) ⊠ T) (((q₁ ⊠ q₁) ⊠ q₂) ⊟ ((q₀ ⊠ q₀) ⊠ q₂))
    (s1 , s4 , eqR (qmul (qadd e1 e1) (qmul x t)) (qmul qone (qmul x t)) two , tt) refl ,
  lin env ((T ⊠ T , q₃ ⊠ T) ∷ (q₂ ⊠ (T ⊠ T) , pone ⊠ (T ⊠ T)) ∷ ((q₂ ⊞ q₂) ⊠ (q₀ ⊠ T) , pone ⊠ (q₀ ⊠ T)) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ []) 0 0 (((q₁ ⊠ q₁) ⊠ q₂) ⊟ ((q₀ ⊠ q₀) ⊠ q₂)) ((q₀ ⊞ q₃) ⊠ T)
    (s3 , s2 , eqL (qmul (qadd e1 e1) (qmul x t)) (qmul qone (qmul x t)) two , tt) refl
  where
  env = envR (x ∷ y ∷ e1 ∷ ek ∷ [])
  T = q₁ ⊟ q₀
  t = qsub y x
  t0 : qle qzero t
  t0 = lin env ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero T (hxy , tt) refl
  P0 = qmul-le-mul-of-nonneg qzero t t t0 t0
  Pnn : qle qzero (qmul t t)
  Pnn = lin env ((pzero ⊠ T , T ⊠ T) ∷ []) (1 ∷ []) 0 0 pzero (T ⊠ T) (P0 , tt) refl
  s1 = qmul-le-mul-of-nonneg qzero e1 (qmul t t) he1 Pnn
  s2 = qmul-le-mul-of-nonneg e1 qone (qmul t t) h1 Pnn
  s3 = qmul-le-mul-of-nonneg t ek t hs t0
  s4 = qmul-le-mul-of-nonneg qzero ek t hek t0
  two = qmul-respects (qadd e1 e1) qone (qmul x t) (qmul x t) h2 (qEq-refl (qmul x t))

half-le-one : (e1 : QExpr) → qle qzero e1 → qEq (qadd e1 e1) qone → qle e1 qone
half-le-one e1 he h =
  lin (envR (e1 ∷ [])) ((q₀ ⊞ q₀ , pone) ∷ (pzero , q₀) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ pone (eqL (qadd e1 e1) qone h , he , tt) refl

-- N4: x²/2 is an antiderivative of x, with δ k = k.
halfSq-antideriv : Antideriv idF halfSq (λ k → k)
halfSq-antideriv k x y hx hy hxy hs =
  half-gen x y (qeps 1) (qeps k) hxy hs (qeps-nonneg 1) (half-le-one (qeps 1) (qeps-nonneg 1) (qeps-succ-add 0))
    (qeps-nonneg k) (qeps-succ-add 0)

half-val : (e : QExpr) → qEq (qsub (qmul (qmul qone qone) e) (qmul (qmul qzero qzero) e)) e
half-val e = qring (envR (e ∷ [])) (((pone ⊠ pone) ⊠ q₀) ⊟ ((pzero ⊠ pzero) ⊠ q₀)) q₀ refl

-- N4: ∫₀¹ x dx = 1/2 (ε_1).
integral-id : rEq (integral idF) (rofQ (qeps 1))
integral-id =
  rEq-trans (integral idF) (rofQ (qsub (halfSq qone) (halfSq qzero))) (rofQ (qeps 1))
    (newton-leibniz idF halfSq (λ k → k) halfSq-antideriv)
    (rEq-of-seq (rofQ (qsub (halfSq qone) (halfSq qzero))) (rofQ (qeps 1)) (λ _ → half-val (qeps 1)))
