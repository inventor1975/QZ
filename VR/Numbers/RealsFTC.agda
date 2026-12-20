-- VR.Numbers.RealsFTC — the fundamental theorem of calculus (curator 2026-12-16 20:57 «Да»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsFTC.lean. The clipped global grid of RealsIntegralUpTo; S_n(x) = the n-th clipped
-- sum of ∫₀^x f. The clipped weight grows with its bound, so S_n(y) − S_n(x) weighs only the cells meeting [x − ε_n, y]:
--   D1 lo ≤ f ≤ hi on [0,1] ∩ [x − ε_n, y] ⇒ lo·(y−x) ≤ S_n(y) − S_n(x) ≤ hi·(y−x)                    (diff-band)
--   D2 y − x ≤ ε_{ω k}, n ≥ ω k ⇒ (f x − ε_k)(y−x) ≤ S_n(y) − S_n(x) ≤ (f x + ε_k)(y−x)              (ftc-seq)
--   D3 the same for the reals ∫₀^y f − ∫₀^x f (rle)                                                    (ftc)
--   L1/L2 the same with the base point y, under y − x ≤ ε_{ω k + 1}, n ≥ ω k + 1               (ftc-seq-left, ftc-left)
-- Not claimed: Newton–Leibniz for a given antiderivative. Every linear and ring step over generic
-- atoms; no `with` on symbolic splits. --safe --without-K.
module VR.Numbers.RealsFTC where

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
open import VR.Numbers.RealsMax using (Box; In; in-unit; box-left; box-right; in-lo; box0; plus; plus-suc; plus-zero)
open import VR.Numbers.RealsIntegralUpTo using (wcl; WCase; wcl-cases; wcl-left; wcl-full; eqL; eqR; W; cW-split;
  I; upTo; W-top)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── The clipped weight grows with its bound ─────────────────────────────────────────────────────────────────────
mono-gen : (X Y vx vy : QExpr) → qEq X vx → qEq Y vy → qle vx vy → qle X Y
mono-gen X Y vx vy ex ey h3 =
  lin (envR (X ∷ Y ∷ vx ∷ vy ∷ [])) ((q₀ , q₂) ∷ (q₃ , q₁) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₀ q₁
    (eqL X vx ex , eqR Y vy ey , h3 , tt) refl

-- atoms: q₀ = a, q₁ = e, q₂ = x, q₃ = y
mono-c : (a e x y : QExpr) → qle qzero e → qle x y → WCase a e x → WCase a e y → qle (wcl a e x) (wcl a e y)
mono-c a e x y he hxy (inl (h1 , ex)) (inl (g1 , ey)) =
  mono-gen (wcl a e x) (wcl a e y) qzero qzero ex ey (qle-refl qzero)
mono-c a e x y he hxy (inl (h1 , ex)) (inr (inl (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) qzero e ex ey he
mono-c a e x y he hxy (inl (h1 , ex)) (inr (inr (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) qzero (qsub y a) ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₀ , q₃) ∷ []) (1 ∷ []) 0 0 pzero (q₃ ⊟ q₀) (g1 , tt) refl)
mono-c a e x y he hxy (inr (inl (h1 , h2 , ex))) (inl (g1 , ey)) =
  mono-gen (wcl a e x) (wcl a e y) e qzero ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₃ , q₀) ∷ (q₂ , q₃) ∷ (q₀ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₁ pzero
      (g1 , hxy , h2 , tt) refl)
mono-c a e x y he hxy (inr (inl (h1 , h2 , ex))) (inr (inl (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) e e ex ey (qle-refl e)
mono-c a e x y he hxy (inr (inl (h1 , h2 , ex))) (inr (inr (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) e (qsub y a) ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₂ , q₃) ∷ (q₀ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₁ (q₃ ⊟ q₀) (hxy , h2 , tt) refl)
mono-c a e x y he hxy (inr (inr (h1 , h2 , ex))) (inl (g1 , ey)) =
  mono-gen (wcl a e x) (wcl a e y) (qsub x a) qzero ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₃ , q₀) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₂ ⊟ q₀) pzero (g1 , hxy , tt) refl)
mono-c a e x y he hxy (inr (inr (h1 , h2 , ex))) (inr (inl (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) (qsub x a) e ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₂ , q₀ ⊞ q₁) ∷ []) (1 ∷ []) 0 0 (q₂ ⊟ q₀) q₁ (h2 , tt) refl)
mono-c a e x y he hxy (inr (inr (h1 , h2 , ex))) (inr (inr (g1 , g2 , ey))) =
  mono-gen (wcl a e x) (wcl a e y) (qsub x a) (qsub y a) ex ey
    (lin (envR (a ∷ e ∷ x ∷ y ∷ [])) ((q₂ , q₃) ∷ []) (1 ∷ []) 0 0 (q₂ ⊟ q₀) (q₃ ⊟ q₀) (hxy , tt) refl)

wcl-mono : (a e x y : QExpr) → qle qzero e → qle x y → qle (wcl a e x) (wcl a e y)
wcl-mono a e x y he hxy = mono-c a e x y he hxy (wcl-cases a e x) (wcl-cases a e y)

-- ── Generic leaf steps (atoms only) ──────────────────────────────────────────────────────────────────────────────
-- A cell carrying the same weight c at both bounds contributes 0 to every band.
same-gen : (lo m hi Wy Wx c : QExpr) → qEq Wx c → qEq Wy c →
  qle (qsub (qmul lo Wy) (qmul lo Wx)) (qsub (qmul m Wy) (qmul m Wx)) ×
  qle (qsub (qmul m Wy) (qmul m Wx)) (qsub (qmul hi Wy) (qmul hi Wx))
same-gen lo m hi Wy Wx c ex ey =
  lin env hs (1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 ((q₀ ⊠ q₃) ⊟ (q₀ ⊠ q₄)) ((q₁ ⊠ q₃) ⊟ (q₁ ⊠ q₄)) ps refl ,
  lin env hs (0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₁ ⊠ q₃) ⊟ (q₁ ⊠ q₄)) ((q₂ ⊠ q₃) ⊟ (q₂ ⊠ q₄)) ps refl
  where
  env = envR (lo ∷ m ∷ hi ∷ Wy ∷ Wx ∷ c ∷ [])
  ly = qmul-respects lo lo Wy c (qEq-refl lo) ey
  lx = qmul-respects lo lo Wx c (qEq-refl lo) ex
  my = qmul-respects m m Wy c (qEq-refl m) ey
  mx = qmul-respects m m Wx c (qEq-refl m) ex
  hy = qmul-respects hi hi Wy c (qEq-refl hi) ey
  hx = qmul-respects hi hi Wx c (qEq-refl hi) ex
  hs = (q₁ ⊠ q₅ , q₁ ⊠ q₃) ∷ (q₁ ⊠ q₄ , q₁ ⊠ q₅) ∷ (q₀ ⊠ q₃ , q₀ ⊠ q₅) ∷ (q₀ ⊠ q₅ , q₀ ⊠ q₄) ∷
       (q₂ ⊠ q₅ , q₂ ⊠ q₃) ∷ (q₂ ⊠ q₄ , q₂ ⊠ q₅) ∷ (q₁ ⊠ q₃ , q₁ ⊠ q₅) ∷ (q₁ ⊠ q₅ , q₁ ⊠ q₄) ∷ []
  ps = eqR (qmul m Wy) (qmul m c) my , eqL (qmul m Wx) (qmul m c) mx , eqL (qmul lo Wy) (qmul lo c) ly ,
       eqR (qmul lo Wx) (qmul lo c) lx , eqR (qmul hi Wy) (qmul hi c) hy , eqL (qmul hi Wx) (qmul hi c) hx ,
       eqL (qmul m Wy) (qmul m c) my , eqR (qmul m Wx) (qmul m c) mx , tt

-- A cell meeting [x − ε, y]: lo ≤ m ≤ hi and the weight difference is ≥ 0.
mid-gen : (lo m hi Wy Wx : QExpr) → qle lo m → qle m hi → qle Wx Wy →
  qle (qsub (qmul lo Wy) (qmul lo Wx)) (qsub (qmul m Wy) (qmul m Wx)) ×
  qle (qsub (qmul m Wy) (qmul m Wx)) (qsub (qmul hi Wy) (qmul hi Wx))
mid-gen lo m hi Wy Wx h1 h2 hw =
  lin env ((q₀ ⊠ (q₃ ⊟ q₄) , q₁ ⊠ (q₃ ⊟ q₄)) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊠ q₃) ⊟ (q₀ ⊠ q₄)) ((q₁ ⊠ q₃) ⊟ (q₁ ⊠ q₄)) (k1 , tt) refl ,
  lin env ((q₁ ⊠ (q₃ ⊟ q₄) , q₂ ⊠ (q₃ ⊟ q₄)) ∷ []) (1 ∷ []) 0 0 ((q₁ ⊠ q₃) ⊟ (q₁ ⊠ q₄)) ((q₂ ⊠ q₃) ⊟ (q₂ ⊠ q₄)) (k2 , tt) refl
  where
  env = envR (lo ∷ m ∷ hi ∷ Wy ∷ Wx ∷ [])
  dn = lin env ((q₄ , q₃) ∷ []) (1 ∷ []) 0 0 pzero (q₃ ⊟ q₄) (hw , tt) refl
  k1 = qmul-le-mul-of-nonneg lo m (qsub Wy Wx) h1 dn
  k2 = qmul-le-mul-of-nonneg m hi (qsub Wy Wx) h2 dn

sub-le : (x a e : QExpr) → qle x (qadd a e) → qle (qsub x e) a
sub-le x a e h = lin (envR (x ∷ a ∷ e ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₂) q₁ (h , tt) refl

-- One split step of the difference band (atoms: the weights and the four half sums).
stepD-lo : (A A1 A2 B B1 B2 Y1 Y2 X1 X2 : QExpr) → qEq A (qadd A1 A2) → qEq B (qadd B1 B2) →
  qle (qsub A1 B1) (qsub Y1 X1) → qle (qsub A2 B2) (qsub Y2 X2) → qle (qsub A B) (qsub (qadd Y1 Y2) (qadd X1 X2))
stepD-lo A A1 A2 B B1 B2 Y1 Y2 X1 X2 ea eb h1 h2 =
  lin env hs (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₃) ((q₆ ⊞ q₇) ⊟ (q₈ ⊞ q₉)) ps refl
  where
  env = envR (A ∷ A1 ∷ A2 ∷ B ∷ B1 ∷ B2 ∷ Y1 ∷ Y2 ∷ X1 ∷ X2 ∷ [])
  hs = (q₀ , q₁ ⊞ q₂) ∷ (q₄ ⊞ q₅ , q₃) ∷ (q₁ ⊟ q₄ , q₆ ⊟ q₈) ∷ (q₂ ⊟ q₅ , q₇ ⊟ q₉) ∷ []
  ps = eqL A (qadd A1 A2) ea , eqR B (qadd B1 B2) eb , h1 , h2 , tt

stepD-hi : (A A1 A2 B B1 B2 Y1 Y2 X1 X2 : QExpr) → qEq A (qadd A1 A2) → qEq B (qadd B1 B2) →
  qle (qsub Y1 X1) (qsub A1 B1) → qle (qsub Y2 X2) (qsub A2 B2) → qle (qsub (qadd Y1 Y2) (qadd X1 X2)) (qsub A B)
stepD-hi A A1 A2 B B1 B2 Y1 Y2 X1 X2 ea eb h1 h2 =
  lin env hs (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₆ ⊞ q₇) ⊟ (q₈ ⊞ q₉)) (q₀ ⊟ q₃) ps refl
  where
  env = envR (A ∷ A1 ∷ A2 ∷ B ∷ B1 ∷ B2 ∷ Y1 ∷ Y2 ∷ X1 ∷ X2 ∷ [])
  hs = (q₁ ⊞ q₂ , q₀) ∷ (q₃ , q₄ ⊞ q₅) ∷ (q₆ ⊟ q₈ , q₁ ⊟ q₄) ∷ (q₇ ⊟ q₉ , q₂ ⊟ q₅) ∷ []
  ps = eqR A (qadd A1 A2) ea , eqL B (qadd B1 B2) eb , h1 , h2 , tt

-- The root: W y 0 0 ≈ y, W x 0 0 ≈ x turn lo·Wy − lo·Wx into lo·(y − x).
root-gen : (lo hi Wy Wx y x Sy Sx : QExpr) → qEq Wy y → qEq Wx x →
  qle (qsub (qmul lo Wy) (qmul lo Wx)) (qsub Sy Sx) → qle (qsub Sy Sx) (qsub (qmul hi Wy) (qmul hi Wx)) →
  qle (qmul lo (qsub y x)) (qsub Sy Sx) × qle (qsub Sy Sx) (qmul hi (qsub y x))
root-gen lo hi Wy Wx y x Sy Sx ey ex b1 b2 =
  lin env hs (1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 (q₀ ⊠ (q₄ ⊟ q₅)) (q₆ ⊟ q₇) ps refl ,
  lin env hs (0 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₆ ⊟ q₇) (q₁ ⊠ (q₄ ⊟ q₅)) ps refl
  where
  env = envR (lo ∷ hi ∷ Wy ∷ Wx ∷ y ∷ x ∷ Sy ∷ Sx ∷ [])
  ly = qmul-respects lo lo Wy y (qEq-refl lo) ey
  lx = qmul-respects lo lo Wx x (qEq-refl lo) ex
  hy = qmul-respects hi hi Wy y (qEq-refl hi) ey
  hx = qmul-respects hi hi Wx x (qEq-refl hi) ex
  hs = (q₀ ⊠ q₄ , q₀ ⊠ q₂) ∷ (q₀ ⊠ q₃ , q₀ ⊠ q₅) ∷ ((q₀ ⊠ q₂) ⊟ (q₀ ⊠ q₃) , q₆ ⊟ q₇) ∷
       (q₁ ⊠ q₂ , q₁ ⊠ q₄) ∷ (q₁ ⊠ q₅ , q₁ ⊠ q₃) ∷ (q₆ ⊟ q₇ , (q₁ ⊠ q₂) ⊟ (q₁ ⊠ q₃)) ∷ []
  ps = eqR (qmul lo Wy) (qmul lo y) ly , eqL (qmul lo Wx) (qmul lo x) lx , b1 ,
       eqL (qmul hi Wy) (qmul hi y) hy , eqR (qmul hi Wx) (qmul hi x) hx , b2 , tt

-- Near x the point p is ε_{ω k}-close to x (atoms: p, x, y, En, E).
close-in : (p x y En E : QExpr) → qle (qsub y x) E → qle En E → qle (qsub x En) p → qle p y → qclose p x E
close-in p x y En E h1 h2 h3 h4 =
  lin env ((q₂ ⊟ q₁ , q₄) ∷ (q₀ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₄ (h1 , h4 , tt) refl ,
  lin env ((q₃ , q₄) ∷ (q₁ ⊟ q₃ , q₀) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ q₄) (q₀ ⊟ q₁) (h2 , h3 , tt) refl
  where env = envR (p ∷ x ∷ y ∷ En ∷ E ∷ [])

band-of-close : (fp fx e : QExpr) → qclose fp fx e → qle (qsub fx e) fp × qle fp (qadd fx e)
band-of-close fp fx e (c1 , c2) =
  lin env ((⊟ q₂ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (q₁ ⊟ q₂) q₀ (c2 , tt) refl ,
  lin env ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 q₀ (q₁ ⊞ q₂) (c1 , tt) refl
  where env = envR (fp ∷ fx ∷ e ∷ [])

real-lo : (L Sy Sx E : QExpr) → qle L (qsub Sy Sx) → qle qzero E → qle (qsub L (qadd Sy (qneg Sx))) E
real-lo L Sy Sx E h he =
  lin (envR (L ∷ Sy ∷ Sx ∷ E ∷ [])) ((q₀ , q₁ ⊟ q₂) ∷ (pzero , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ (q₁ ⊞ (⊟ q₂))) q₃ (h , he , tt) refl

real-hi : (U Sy Sx E : QExpr) → qle (qsub Sy Sx) U → qle qzero E → qle (qsub (qadd Sy (qneg Sx)) U) E
real-hi U Sy Sx E h he =
  lin (envR (U ∷ Sy ∷ Sx ∷ E ∷ [])) ((q₁ ⊟ q₂ , q₀) ∷ (pzero , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 ((q₁ ⊞ (⊟ q₂)) ⊟ q₀) q₃ (h , he , tt) refl

-- Near y from the left (atoms: p, y, x, En, E2, E with E2 + E2 = E).
close-in-left : (p y x En E2 E : QExpr) → qle (qsub y x) E2 → qle En E2 → qEq (qadd E2 E2) E → qle qzero E →
  qle (qsub x En) p → qle p y → qclose p y E
close-in-left p y x En E2 E h1 h2 he he0 h3 h4 =
  lin env ((q₀ , q₁) ∷ (pzero , q₅) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₅ (h4 , he0 , tt) refl ,
  lin env ((q₂ ⊟ q₃ , q₀) ∷ (q₁ ⊟ q₂ , q₄) ∷ (q₃ , q₄) ∷ (q₄ ⊞ q₄ , q₅) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) (q₀ ⊟ q₁)
    (h3 , h1 , h2 , eqL (qadd E2 E2) E he , tt) refl
  where env = envR (p ∷ y ∷ x ∷ En ∷ E2 ∷ E ∷ [])

module FT (F : UCFun) where
  open UCFun F

  Band : QExpr → QExpr → ℕ → QExpr → QExpr → Set
  Band x y t lo hi = (p : QExpr) → inUnit p → qle (qsub x (qeps t)) p → qle p y → qle lo (f p) × qle (f p) hi

  LeafGoal : QExpr → QExpr → QExpr → ℕ → QExpr → QExpr → Set
  LeafGoal x y a d lo hi =
    qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d))) (qsub (qmul (f a) (W y a d)) (qmul (f a) (W x a d))) ×
    qle (qsub (qmul (f a) (W y a d)) (qmul (f a) (W x a d))) (qsub (qmul hi (W y a d)) (qmul hi (W x a d)))

  leaf-same : (x y a : QExpr) (d : ℕ) (lo hi : QExpr) → Σ QExpr (λ c → qEq (W x a d) c × qEq (W y a d) c) →
    LeafGoal x y a d lo hi
  leaf-same x y a d lo hi (c , ex , ey) = same-gen lo (f a) hi (W y a d) (W x a d) c ex ey

  leaf-x : (x y : QExpr) → qle x y → (a : QExpr) (d : ℕ) (lo hi : QExpr) → Box a d → Band x y d lo hi → qle a y →
    qle (qadd a (qeps d)) x ⊎ qle x (qadd a (qeps d)) → LeafGoal x y a d lo hi
  leaf-x x y hxy a d lo hi hb h hy (inl hx) =
    leaf-same x y a d lo hi (qeps d , wcl-full a (qeps d) x (qeps-nonneg d) hx ,
      wcl-full a (qeps d) y (qeps-nonneg d) (qle-trans (qadd a (qeps d)) x y hx hxy))
  leaf-x x y hxy a d lo hi hb h hy (inr hx) =
    mid-gen lo (f a) hi (W y a d) (W x a d) (fst B) (snd B) (wcl-mono a (qeps d) x y (qeps-nonneg d) hxy)
    where B = h a (in-unit {a} {a} {d} hb (in-lo a d)) (sub-le x a (qeps d) hx) hy

  leaf-y : (x y : QExpr) → qle x y → (a : QExpr) (d : ℕ) (lo hi : QExpr) → Box a d → Band x y d lo hi →
    qle y a ⊎ qle a y → LeafGoal x y a d lo hi
  leaf-y x y hxy a d lo hi hb h (inl hy) =
    leaf-same x y a d lo hi (qzero , wcl-left a (qeps d) x (qeps-nonneg d) (qle-trans x y a hxy hy) ,
      wcl-left a (qeps d) y (qeps-nonneg d) hy)
  leaf-y x y hxy a d lo hi hb h (inr hy) = leaf-x x y hxy a d lo hi hb h hy (qle-total (qadd a (qeps d)) x)

  -- The difference band on a box; the leaf depth is plus d m.
  bandD : (x y : QExpr) → qle x y → (m : ℕ) (a : QExpr) (d : ℕ) (lo hi : QExpr) → Box a d → Band x y (plus d m) lo hi →
    qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d))) (qsub (I F y a d m) (I F x a d m)) ×
    qle (qsub (I F y a d m) (I F x a d m)) (qsub (qmul hi (W y a d)) (qmul hi (W x a d)))
  bandD x y hxy zero a d lo hi hb h = leaf-y x y hxy a d lo hi hb h (qle-total y a)
  bandD x y hxy (suc m) a d lo hi hb h =
    stepD-lo (qmul lo (W y a d)) (qmul lo (W y a (suc d))) (qmul lo (W y a' (suc d)))
      (qmul lo (W x a d)) (qmul lo (W x a (suc d))) (qmul lo (W x a' (suc d)))
      (I F y a (suc d) m) (I F y a' (suc d) m) (I F x a (suc d) m) (I F x a' (suc d) m)
      (cW-split lo y a d) (cW-split lo x a d) (fst L) (fst Q) ,
    stepD-hi (qmul hi (W y a d)) (qmul hi (W y a (suc d))) (qmul hi (W y a' (suc d)))
      (qmul hi (W x a d)) (qmul hi (W x a (suc d))) (qmul hi (W x a' (suc d)))
      (I F y a (suc d) m) (I F y a' (suc d) m) (I F x a (suc d) m) (I F x a' (suc d) m)
      (cW-split hi y a d) (cW-split hi x a d) (snd L) (snd Q)
    where
    a' = qadd a (qeps (suc d))
    h' : Band x y (plus (suc d) m) lo hi
    h' = subst (λ t → Band x y t lo hi) (sym (plus-suc d m)) h
    L = bandD x y hxy m a (suc d) lo hi (box-left {a} {d} hb) h'
    Q = bandD x y hxy m a' (suc d) lo hi (box-right {a} {d} hb) h'

  -- D1, the difference band.
  diff-band : (x y : QExpr) → inUnit x → inUnit y → qle x y → (lo hi : QExpr) (n : ℕ) → Band x y n lo hi →
    qle (qmul lo (qsub y x)) (qsub (seq (upTo F y) n) (seq (upTo F x) n)) ×
    qle (qsub (seq (upTo F y) n) (seq (upTo F x) n)) (qmul hi (qsub y x))
  diff-band x y hx hy hxy lo hi n h =
    root-gen lo hi (W y qzero zero) (W x qzero zero) y x (I F y qzero zero n) (I F x qzero zero n)
      (W-top F y hy) (W-top F x hx) (fst B) (snd B)
    where B = bandD x y hxy n qzero zero lo hi box0 (subst (λ t → Band x y t lo hi) (sym (plus-zero n)) h)

  near-x : (x y : QExpr) → inUnit x → (k n : ℕ) → qle (qsub y x) (qeps (ω k)) → ω k ≤ n →
    Band x y n (qsub (f x) (qeps k)) (qadd (f x) (qeps k))
  near-x x y hx k n hyx hn p hp p1 p2 =
    band-of-close (f p) (f x) (qeps k)
      (hω k p x hp hx (close-in p x y (qeps n) (qeps (ω k)) hyx (rc-qeps-anti {ω k} {n} hn) p1 p2))

  -- D2, the fundamental theorem, every sum.
  ftc-seq : (x y : QExpr) → inUnit x → inUnit y → qle x y → (k n : ℕ) → qle (qsub y x) (qeps (ω k)) → ω k ≤ n →
    qle (qmul (qsub (f x) (qeps k)) (qsub y x)) (qsub (seq (upTo F y) n) (seq (upTo F x) n)) ×
    qle (qsub (seq (upTo F y) n) (seq (upTo F x) n)) (qmul (qadd (f x) (qeps k)) (qsub y x))
  ftc-seq x y hx hy hxy k n hyx hn =
    diff-band x y hx hy hxy (qsub (f x) (qeps k)) (qadd (f x) (qeps k)) n (near-x x y hx k n hyx hn)

  -- D3, the fundamental theorem for the reals.
  ftc : (x y : QExpr) → inUnit x → inUnit y → qle x y → (k : ℕ) → qle (qsub y x) (qeps (ω k)) →
    rle (rofQ (qmul (qsub (f x) (qeps k)) (qsub y x))) (radd (upTo F y) (rneg (upTo F x))) ×
    rle (radd (upTo F y) (rneg (upTo F x))) (rofQ (qmul (qadd (f x) (qeps k)) (qsub y x)))
  ftc x y hx hy hxy k hyx =
    (λ j → ω k , λ n hn → real-lo (qmul (qsub (f x) (qeps k)) (qsub y x)) (seq (upTo F y) n) (seq (upTo F x) n) (qeps j)
      (fst (ftc-seq x y hx hy hxy k n hyx hn)) (qeps-nonneg j)) ,
    (λ j → ω k , λ n hn → real-hi (qmul (qadd (f x) (qeps k)) (qsub y x)) (seq (upTo F y) n) (seq (upTo F x) n) (qeps j)
      (snd (ftc-seq x y hx hy hxy k n hyx hn)) (qeps-nonneg j))

  near-y : (x y : QExpr) → inUnit y → (k n : ℕ) → qle (qsub y x) (qeps (suc (ω k))) → suc (ω k) ≤ n →
    Band x y n (qsub (f y) (qeps k)) (qadd (f y) (qeps k))
  near-y x y hy k n hyx hn p hp p1 p2 =
    band-of-close (f p) (f y) (qeps k)
      (hω k p y hp hy (close-in-left p y x (qeps n) (qeps (suc (ω k))) (qeps (ω k)) hyx (rc-qeps-anti {suc (ω k)} {n} hn)
        (qeps-succ-add (ω k)) (qeps-nonneg (ω k)) p1 p2))

  -- L1, the fundamental theorem from the left, every sum.
  ftc-seq-left : (x y : QExpr) → inUnit x → inUnit y → qle x y → (k n : ℕ) → qle (qsub y x) (qeps (suc (ω k))) →
    suc (ω k) ≤ n →
    qle (qmul (qsub (f y) (qeps k)) (qsub y x)) (qsub (seq (upTo F y) n) (seq (upTo F x) n)) ×
    qle (qsub (seq (upTo F y) n) (seq (upTo F x) n)) (qmul (qadd (f y) (qeps k)) (qsub y x))
  ftc-seq-left x y hx hy hxy k n hyx hn =
    diff-band x y hx hy hxy (qsub (f y) (qeps k)) (qadd (f y) (qeps k)) n (near-y x y hy k n hyx hn)

  -- L2, the fundamental theorem from the left for the reals.
  ftc-left : (x y : QExpr) → inUnit x → inUnit y → qle x y → (k : ℕ) → qle (qsub y x) (qeps (suc (ω k))) →
    rle (rofQ (qmul (qsub (f y) (qeps k)) (qsub y x))) (radd (upTo F y) (rneg (upTo F x))) ×
    rle (radd (upTo F y) (rneg (upTo F x))) (rofQ (qmul (qadd (f y) (qeps k)) (qsub y x)))
  ftc-left x y hx hy hxy k hyx =
    (λ j → suc (ω k) , λ n hn → real-lo (qmul (qsub (f y) (qeps k)) (qsub y x)) (seq (upTo F y) n) (seq (upTo F x) n) (qeps j)
      (fst (ftc-seq-left x y hx hy hxy k n hyx hn)) (qeps-nonneg j)) ,
    (λ j → suc (ω k) , λ n hn → real-hi (qmul (qadd (f y) (qeps k)) (qsub y x)) (seq (upTo F y) n) (seq (upTo F x) n) (qeps j)
      (snd (ftc-seq-left x y hx hy hxy k n hyx hn)) (qeps-nonneg j))

open FT public
