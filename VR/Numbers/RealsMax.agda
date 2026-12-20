-- VR.Numbers.RealsMax — the maximum of every uniformly continuous act on [0,1] (curator 2026-12-16 19:21 «да»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsMax.lean. M_n = max of f over the dyadic tree of depth n on [0,1] (a finite
-- max of rationals); (M_n) is Cauchy with modulus ω — a real S; f(x) ≤ S for every real x ∈ [0,1]; S is approached by
-- values f(p). Not claimed: a point c with f(c) = S exactly. No `with` on symbolic case splits (RealsUncountable).
-- The linear steps are checked Farkas certificates. --safe --without-K, no postulates.
module VR.Numbers.RealsMax where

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
open import VR.Numbers.RealsUncountable using (flip-le)
open import VR.Numbers.RealsOmniscience using (le-total)
open import VR.Numbers.RealsIVT using (inUnit; UCFun; pickP; pick-casesP; onR; halfShift)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- The larger of two rationals (a decision).
qmx : QExpr → QExpr → QExpr
qmx x y = pickP (qle-dec x y) y x

qmx-cases : (x y : QExpr) → (qle x y × (qmx x y ≡ y)) ⊎ ((¬ qle x y) × (qmx x y ≡ x))
qmx-cases x y = pick-casesP (qle-dec x y) y x

ge-l-aux : (x y : QExpr) → (qle x y × (qmx x y ≡ y)) ⊎ ((¬ qle x y) × (qmx x y ≡ x)) → qle x (qmx x y)
ge-l-aux x y (inl (h , e)) = subst (qle x) (sym e) h
ge-l-aux x y (inr (_ , e)) = subst (qle x) (sym e) (qle-refl x)

qmx-ge-l : (x y : QExpr) → qle x (qmx x y)
qmx-ge-l x y = ge-l-aux x y (qmx-cases x y)

ge-r-aux : (x y : QExpr) → (qle x y × (qmx x y ≡ y)) ⊎ ((¬ qle x y) × (qmx x y ≡ x)) → qle y (qmx x y)
ge-r-aux x y (inl (_ , e)) = subst (qle y) (sym e) (qle-refl y)
ge-r-aux x y (inr (h , e)) = subst (qle y) (sym e) (flip-le {x} {y} h (qle-total x y))

qmx-ge-r : (x y : QExpr) → qle y (qmx x y)
qmx-ge-r x y = ge-r-aux x y (qmx-cases x y)

le-aux : (x y z : QExpr) → qle x z → qle y z → (qle x y × (qmx x y ≡ y)) ⊎ ((¬ qle x y) × (qmx x y ≡ x)) →
  qle (qmx x y) z
le-aux x y z hx hy (inl (_ , e)) = subst (λ w → qle w z) (sym e) hy
le-aux x y z hx hy (inr (_ , e)) = subst (λ w → qle w z) (sym e) hx

qmx-le : (x y z : QExpr) → qle x z → qle y z → qle (qmx x y) z
qmx-le x y z hx hy = le-aux x y z hx hy (qmx-cases x y)

-- x ≤ y + e, y ≤ z ⇒ x ≤ z + e;   x ≤ y, 0 ≤ e ⇒ x ≤ y + e.
chain : (x y z e : QExpr) → qle x (qadd y e) → qle y z → qle x (qadd z e)
chain x y z e h1 h2 =
  lin (envR (x ∷ y ∷ z ∷ e ∷ [])) ((q₀ , q₁ ⊞ q₃) ∷ (q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (q₂ ⊞ q₃) (h1 , h2 , tt) refl

up : (x y e : QExpr) → qle x y → qle qzero e → qle x (qadd y e)
up x y e h1 h2 =
  lin (envR (x ∷ y ∷ e ∷ [])) ((q₀ , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (q₁ ⊞ q₂) (h1 , h2 , tt) refl

half : (n : ℕ) → qle (qadd (qeps (suc n)) (qeps (suc n))) (qeps n)
half n = qle-of-qEq (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) (qeps-succ-add n)

half' : (n : ℕ) → qle (qeps n) (qadd (qeps (suc n)) (qeps (suc n)))
half' n = qle-of-qEq (qeps n) (qadd (qeps (suc n)) (qeps (suc n)))
  (qEq-symm (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) (qeps-succ-add n))

e0-le : qle (qeps zero) qone
e0-le = qle-of-qEq (qeps zero) qone qeps-zero

e0-ge : qle qone (qeps zero)
e0-ge = qle-of-qEq qone (qeps zero) (qEq-symm (qeps zero) qone qeps-zero)

plus : ℕ → ℕ → ℕ
plus n zero = n
plus n (suc d) = suc (plus n d)

plus-zero : (d : ℕ) → plus zero d ≡ d
plus-zero zero = refl
plus-zero (suc d) = cong suc (plus-zero d)

plus-suc : (n d : ℕ) → plus (suc n) d ≡ suc (plus n d)
plus-suc n zero = refl
plus-suc n (suc d) = cong suc (plus-suc n d)

-- [a, a + ε_d] ⊆ [0,1], and p ∈ [a, a + ε_d].
Box : QExpr → ℕ → Set
Box a d = qle qzero a × qle (qadd a (qeps d)) qone

In : QExpr → QExpr → ℕ → Set
In p a d = qle a p × qle p (qadd a (qeps d))

in-unit : {p a : QExpr} {d : ℕ} → Box a d → In p a d → inUnit p
in-unit {p} {a} {d} (b1 , b2) (p1 , p2) = qle-trans qzero a p b1 p1 , qle-trans p (qadd a (qeps d)) qone p2 b2

box-left : {a : QExpr} {d : ℕ} → Box a d → Box a (suc d)
box-left {a} {d} (b1 , b2) = b1 ,
  lin (envR (a ∷ qeps (suc d) ∷ qeps d ∷ [])) ((q₀ ⊞ q₂ , pone) ∷ (q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) pone
    (b2 , qeps-succ-le d , tt) refl

box-right : {a : QExpr} {d : ℕ} → Box a d → Box (qadd a (qeps (suc d))) (suc d)
box-right {a} {d} (b1 , b2) =
  lin env ((pzero , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (q₀ ⊞ q₁) (b1 , qeps-nonneg (suc d) , tt) refl ,
  lin env ((q₀ ⊞ q₂ , pone) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊞ q₁) pone (b2 , half d , tt) refl
  where env = envR (a ∷ qeps (suc d) ∷ qeps d ∷ [])

in-left : {p a : QExpr} {d : ℕ} → In p a (suc d) → In p a d
in-left {p} {a} {d} (p1 , p2) = p1 ,
  lin (envR (p ∷ a ∷ qeps (suc d) ∷ qeps d ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (q₁ ⊞ q₃)
    (p2 , qeps-succ-le d , tt) refl

in-right : {p a : QExpr} {d : ℕ} → In p (qadd a (qeps (suc d))) (suc d) → In p a d
in-right {p} {a} {d} (p1 , p2) =
  lin env ((q₁ ⊞ q₂ , q₀) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₁ q₀ (p1 , qeps-nonneg (suc d) , tt) refl ,
  lin env ((q₀ , (q₁ ⊞ q₂) ⊞ q₂) ∷ (q₂ ⊞ q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (q₁ ⊞ q₃) (p2 , half d , tt) refl
  where env = envR (p ∷ a ∷ qeps (suc d) ∷ qeps d ∷ [])

in-lo : (a : QExpr) (d : ℕ) → In a a d
in-lo a d = qle-refl a , up a a (qeps d) (qle-refl a) (qeps-nonneg d)

in-hi : (a : QExpr) (d : ℕ) → In (qadd a (qeps d)) a d
in-hi a d = up a a (qeps d) (qle-refl a) (qeps-nonneg d) , qle-refl (qadd a (qeps d))

box0 : Box qzero zero
box0 = qle-refl qzero ,
  lin (envR (qeps zero ∷ [])) ((q₀ , pone) ∷ []) (1 ∷ []) 0 0 (pzero ⊞ q₀) pone (e0-le , tt) refl

-- x ≤ y + e', y ≤ z + e', 2e' ≤ e ⇒ x ≤ z + e.
sum2 : (x y z e' e : QExpr) → qle x (qadd y e') → qle y (qadd z e') → qle (qadd e' e') e → qle x (qadd z e)
sum2 x y z e' e h1 h2 h3 =
  lin (envR (x ∷ y ∷ z ∷ e' ∷ e ∷ [])) ((q₀ , q₁ ⊞ q₃) ∷ (q₁ , q₂ ⊞ q₃) ∷ (q₃ ⊞ q₃ , q₄) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    q₀ (q₂ ⊞ q₄) (h1 , h2 , h3 , tt) refl

-- a + u and (a + v) + v are within any e ≥ 0 when u = v + v (generic atoms: no ε inside the conversion).
shift-gen : (a u v e : QExpr) → qle u (qadd v v) → qle (qadd v v) u → qle qzero e →
  qclose (qadd a u) (qadd (qadd a v) v) e
shift-gen a u v e h1 h2 he =
  lin env hs (1 ∷ 0 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₂) ⊟ ((q₀ ⊞ q₁) ⊞ q₁)) q₃ ps refl ,
  lin env hs (0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₃) ((q₀ ⊞ q₂) ⊟ ((q₀ ⊞ q₁) ⊞ q₁)) ps refl
  where
  env = envR (a ∷ v ∷ u ∷ e ∷ [])
  hs = (q₂ , q₁ ⊞ q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ (pzero , q₃) ∷ []
  ps = h1 , h2 , he , tt

shift-close : (a : QExpr) (d : ℕ) (e : QExpr) → qle qzero e →
  qclose (qadd a (qeps d)) (qadd (qadd a (qeps (suc d))) (qeps (suc d))) e
shift-close a d e he = shift-gen a (qeps d) (qeps (suc d)) e (half' d) (half d) he

module MX (F : UCFun) where
  open UCFun F

  -- The maximum of f over the dyadic tree of depth n on [a, a + ε_d].
  T : QExpr → ℕ → ℕ → QExpr
  T a d zero = qmx (f a) (f (qadd a (qeps d)))
  T a d (suc n) = qmx (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n)

  near : (p q : QExpr) → inUnit p → inUnit q → (k : ℕ) → qclose p q (qeps (ω k)) → qle (f p) (qadd (f q) (qeps k))
  near p q hp hq k h =
    lin (envR (f p ∷ f q ∷ qeps k ∷ [])) ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 q₀ (q₁ ⊞ q₂) (fst (hω k p q hp hq h) , tt) refl

  -- A bound on the box bounds the tree.
  bound : (m : ℕ) (a : QExpr) (d : ℕ) (c : QExpr) → ((p : QExpr) → In p a d → qle (f p) c) → qle (T a d m) c
  bound zero a d c h = qmx-le (f a) (f (qadd a (qeps d))) c (h a (in-lo a d)) (h (qadd a (qeps d)) (in-hi a d))
  bound (suc m) a d c h = qmx-le (T a (suc d) m) (T (qadd a (qeps (suc d))) (suc d) m) c
    (bound m a (suc d) c (λ p hp → h p (in-left {p} {a} {d} hp)))
    (bound m (qadd a (qeps (suc d))) (suc d) c (λ p hp → h p (in-right {p} {a} {d} hp)))

  -- Every point of the box is below the tree's maximum, up to ε_k, once the mesh is below the modulus.
  cover : (k n : ℕ) (a : QExpr) (d : ℕ) → Box a d → (p : QExpr) → In p a d → ω k ≤ plus d n →
    qle (f p) (qadd (T a d n) (qeps k))
  cover-split : (k n : ℕ) (a : QExpr) (d : ℕ) → Box a d → (p : QExpr) → In p a d → ω k ≤ plus (suc d) n →
    qle p (qadd a (qeps (suc d))) ⊎ qle (qadd a (qeps (suc d))) p → qle (f p) (qadd (T a d (suc n)) (qeps k))

  cover k zero a d hb p (p1 , p2) hk =
    chain (f p) (f a) (T a d zero) (qeps k) h1 (qmx-ge-l (f a) (f (qadd a (qeps d))))
    where
    env = envR (p ∷ a ∷ qeps d ∷ qeps (ω k) ∷ [])
    hs = (q₁ , q₀) ∷ (q₀ , q₁ ⊞ q₂) ∷ (q₂ , q₃) ∷ (pzero , q₂) ∷ []
    ps = p1 , p2 , rc-qeps-anti hk , qeps-nonneg d , tt
    hc : qclose p a (qeps (ω k))
    hc = lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ ps refl ,
         lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁) ps refl
    h1 = near p a (in-unit {p} {a} {d} hb (p1 , p2)) (in-unit {a} {a} {d} hb (in-lo a d)) k hc
  cover k (suc n) a d hb p hp hk =
    cover-split k n a d hb p hp (subst (λ t → ω k ≤ t) (sym (plus-suc d n)) hk) (qle-total p (qadd a (qeps (suc d))))

  cover-split k n a d hb p (p1 , p2) hk (inl hl) =
    chain (f p) (T a (suc d) n) (T a d (suc n)) (qeps k) (cover k n a (suc d) (box-left {a} {d} hb) p (p1 , hl) hk)
      (qmx-ge-l (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n))
  cover-split k n a d hb p (p1 , p2) hk (inr hr) =
    chain (f p) (T (qadd a (qeps (suc d))) (suc d) n) (T a d (suc n)) (qeps k)
      (cover k n (qadd a (qeps (suc d))) (suc d) (box-right {a} {d} hb) p (hr , p2') hk)
      (qmx-ge-r (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n))
    where
    p2' : qle p (qadd (qadd a (qeps (suc d))) (qeps (suc d)))
    p2' = lin (envR (p ∷ a ∷ qeps (suc d) ∷ qeps d ∷ [])) ((q₀ , q₁ ⊞ q₃) ∷ (q₃ , q₂ ⊞ q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0
      q₀ ((q₁ ⊞ q₂) ⊞ q₂) (p2 , half' d , tt) refl

  -- The two ends of the box are below every refinement, up to any ε_k.
  ends : (n : ℕ) (a : QExpr) (d k : ℕ) → Box a d →
    qle (f a) (qadd (T a d n) (qeps k)) × qle (f (qadd a (qeps d))) (qadd (T a d n) (qeps k))
  ends zero a d k hb =
    up (f a) (T a d zero) (qeps k) (qmx-ge-l (f a) (f (qadd a (qeps d)))) (qeps-nonneg k) ,
    up (f (qadd a (qeps d))) (T a d zero) (qeps k) (qmx-ge-r (f a) (f (qadd a (qeps d)))) (qeps-nonneg k)
  ends (suc n) a d k hb =
    chain (f a) (T a (suc d) n) (T a d (suc n)) (qeps k) (fst (ends n a (suc d) k (box-left {a} {d} hb)))
      (qmx-ge-l (T a (suc d) n) (T a' (suc d) n)) ,
    chain (f (qadd a (qeps d))) (T a' (suc d) n) (T a d (suc n)) (qeps k)
      (sum2 (f (qadd a (qeps d))) (f (qadd a' (qeps (suc d)))) (T a' (suc d) n) (qeps (suc k)) (qeps k) nr
        (snd (ends n a' (suc d) (suc k) (box-right {a} {d} hb))) (half k))
      (qmx-ge-r (T a (suc d) n) (T a' (suc d) n))
    where
    a' = qadd a (qeps (suc d))
    nr = near (qadd a (qeps d)) (qadd a' (qeps (suc d))) (in-unit {qadd a (qeps d)} {a} {d} hb (in-hi a d))
      (in-unit {qadd a' (qeps (suc d))} {a'} {suc d} (box-right {a} {d} hb) (in-hi a' (suc d))) (suc k)
      (shift-close a d (qeps (ω (suc k))) (qeps-nonneg (ω (suc k))))

  -- Refining does not lower the maximum (up to any ε_k).
  mono : (n m : ℕ) (a : QExpr) (d k : ℕ) → n ≤ m → Box a d → qle (T a d n) (qadd (T a d m) (qeps k))
  mono zero m a d k _ hb =
    qmx-le (f a) (f (qadd a (qeps d))) (qadd (T a d m) (qeps k)) (fst (ends m a d k hb)) (snd (ends m a d k hb))
  mono (suc n) zero a d k () hb
  mono (suc n) (suc m) a d k (s≤s h) hb =
    qmx-le (T a (suc d) n) (T a' (suc d) n) (qadd (T a d (suc m)) (qeps k))
      (chain (T a (suc d) n) (T a (suc d) m) (T a d (suc m)) (qeps k) (mono n m a (suc d) k h (box-left {a} {d} hb))
        (qmx-ge-l (T a (suc d) m) (T a' (suc d) m)))
      (chain (T a' (suc d) n) (T a' (suc d) m) (T a d (suc m)) (qeps k) (mono n m a' (suc d) k h (box-right {a} {d} hb))
        (qmx-ge-r (T a (suc d) m) (T a' (suc d) m)))
    where a' = qadd a (qeps (suc d))

  -- Refining does not raise the maximum by more than ε_k, once the mesh is below the modulus.
  down : (n m : ℕ) (a : QExpr) (d k : ℕ) → n ≤ m → Box a d → ω k ≤ plus d n → qle (T a d m) (qadd (T a d n) (qeps k))
  down zero m a d k _ hb hk = bound m a d (qadd (T a d zero) (qeps k)) (λ p hp → cover k zero a d hb p hp hk)
  down (suc n) zero a d k () hb hk
  down (suc n) (suc m) a d k (s≤s h) hb hk =
    qmx-le (T a (suc d) m) (T a' (suc d) m) (qadd (T a d (suc n)) (qeps k))
      (chain (T a (suc d) m) (T a (suc d) n) (T a d (suc n)) (qeps k) (down n m a (suc d) k h (box-left {a} {d} hb) hk')
        (qmx-ge-l (T a (suc d) n) (T a' (suc d) n)))
      (chain (T a' (suc d) m) (T a' (suc d) n) (T a d (suc n)) (qeps k) (down n m a' (suc d) k h (box-right {a} {d} hb) hk')
        (qmx-ge-r (T a (suc d) n) (T a' (suc d) n)))
    where
    a' = qadd a (qeps (suc d))
    hk' = subst (λ t → ω k ≤ t) (sym (plus-suc d n)) hk

  -- The maximum is one of the values, at a point of the box.
  Att : QExpr → ℕ → ℕ → Set
  Att a d n = Σ QExpr (λ p → In p a d × (T a d n ≡ f p))

  att0 : (a : QExpr) (d : ℕ) → (qle (f a) (f (qadd a (qeps d))) × (T a d zero ≡ f (qadd a (qeps d))))
    ⊎ ((¬ qle (f a) (f (qadd a (qeps d)))) × (T a d zero ≡ f a)) → Att a d zero
  att0 a d (inl (_ , e)) = qadd a (qeps d) , in-hi a d , e
  att0 a d (inr (_ , e)) = a , in-lo a d , e

  attained : (n : ℕ) (a : QExpr) (d : ℕ) → Att a d n
  attS : (n : ℕ) (a : QExpr) (d : ℕ) →
    (qle (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n) × (T a d (suc n) ≡ T (qadd a (qeps (suc d))) (suc d) n))
    ⊎ ((¬ qle (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n)) × (T a d (suc n) ≡ T a (suc d) n)) → Att a d (suc n)
  attained zero a d = att0 a d (qmx-cases (f a) (f (qadd a (qeps d))))
  attained (suc n) a d = attS n a d (qmx-cases (T a (suc d) n) (T (qadd a (qeps (suc d))) (suc d) n))
  attS n a d (inl (_ , e)) =
    fst r , in-right {fst r} {a} {d} (fst (snd r)) , trans e (snd (snd r))
    where r = attained n (qadd a (qeps (suc d))) (suc d)
  attS n a d (inr (_ , e)) =
    fst r , in-left {fst r} {a} {d} (fst (snd r)) , trans e (snd (snd r))
    where r = attained n a (suc d)

  close-from : (k m n : ℕ) → m ≤ n → ω k ≤ m → qclose (T qzero zero m) (T qzero zero n) (qeps k)
  close-from k m n h hm =
    lin env hs (1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ ps refl ,
    lin env hs (0 ∷ 1 ∷ []) 0 0 (⊟ q₂) (q₀ ⊟ q₁) ps refl
    where
    env = envR (T qzero zero m ∷ T qzero zero n ∷ qeps k ∷ [])
    hs = (q₀ , q₁ ⊞ q₂) ∷ (q₁ , q₀ ⊞ q₂) ∷ []
    ps = mono m n qzero zero k h box0 ,
         down m n qzero zero k h box0 (subst (λ t → ω k ≤ t) (sym (plus-zero m)) hm) , tt

  sup-close : (k m n : ℕ) → ω k ≤ m → ω k ≤ n → (m ≤ n) ⊎ (n ≤ m) → qclose (T qzero zero m) (T qzero zero n) (qeps k)
  sup-close k m n hm hn (inl h) = close-from k m n h hm
  sup-close k m n hm hn (inr h) =
    qclose-symm (T qzero zero n) (T qzero zero m) (qeps k) (close-from k n m h hn)

  -- The maximum, one act: the limit of the tree maxima over [0,1].
  sup : RExpr
  sup = rexpr (λ n → T qzero zero n) (λ k → ω k , λ m n hm hn → sup-close k m n hm hn (le-total m n))

  -- f(x) ≤ max f for every real x ∈ [0,1].
  sup-upper : (x : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) → rle (onR F x hx) sup
  sup-upper x hx k = ω k , λ j hj →
    lin (envR (f (seq x j) ∷ T qzero zero j ∷ qeps k ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂
      (cover k j qzero zero box0 (seq x j) (hp j) (subst (λ t → ω k ≤ t) (sym (plus-zero j)) hj) , tt) refl
    where
    hp : (j : ℕ) → In (seq x j) qzero zero
    hp j = fst (hx j) ,
      lin (envR (seq x j ∷ qeps zero ∷ [])) ((q₀ , pone) ∷ (pone , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (pzero ⊞ q₁)
        (snd (hx j) , e0-ge , tt) refl

  -- The maximum is approached: for every k a rational p ∈ [0,1] with max f ≤ f(p) + ε_k.
  sup-approached : (k : ℕ) →
    Σ QExpr (λ p → inUnit p × Σ ℕ (λ N → (j : ℕ) → N ≤ j → qle (seq sup j) (qadd (f p) (qeps k))))
  sup-approached k = fst r , in-unit {fst r} {qzero} {zero} box0 (fst (snd r)) , ω k , λ j hj →
    subst (λ v → qle (T qzero zero j) (qadd v (qeps k))) (snd (snd r))
      (down (ω k) j qzero zero k hj box0 (subst (λ t → ω k ≤ t) (sym (plus-zero (ω k))) ≤-refl))
    where r = attained (ω k) qzero zero

open MX public

-- Every uniformly continuous act on [0,1] has a maximum: above every value, approached by values.
max-exists : (F : UCFun) → Σ RExpr (λ S → ((x : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) → rle (onR F x hx) S) ×
  ((k : ℕ) → Σ QExpr (λ p → inUnit p × Σ ℕ (λ N → (j : ℕ) → N ≤ j → qle (seq S j) (qadd (UCFun.f F p) (qeps k))))))
max-exists F = sup F , sup-upper F , sup-approached F

-- Non-vacuity: x − 1/2 has its maximum.
halfShift-max : Σ RExpr (λ S → ((x : RExpr) (hx : (n : ℕ) → inUnit (seq x n)) → rle (onR halfShift x hx) S) ×
  ((k : ℕ) → Σ QExpr (λ p → inUnit p × Σ ℕ (λ N → (j : ℕ) → N ≤ j → qle (seq S j) (qadd (UCFun.f halfShift p) (qeps k))))))
halfShift-max = max-exists halfShift
