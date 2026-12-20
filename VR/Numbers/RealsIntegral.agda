-- VR.Numbers.RealsIntegral — the integral of every uniformly continuous act on [0,1], as a number (curator 2026-12-16).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsIntegral.lean. R(a,d,n) = the left Riemann sum of f over the dyadic tree of
-- depth n on [a, a + ε_d]; (R(0,0,n)) is Cauchy with modulus ω — a real ∫f; lo ≤ f ≤ hi on [0,1] puts every sum in
-- [lo, hi]; the constant act c has every sum equal to c. Not claimed: linearity, additivity, the fundamental theorem.
-- Every linear step is a Farkas certificate over GENERIC atoms, instantiated afterwards (an ε inside the conversion of
-- a certificate hung in RealsMax). --safe --without-K, no postulates.
module VR.Numbers.RealsIntegral where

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
open import VR.Numbers.RealsOmniscience using (le-total)
open import VR.Numbers.RealsIVT using (inUnit; UCFun)
open import VR.Numbers.RealsMax using (Box; In; in-unit; box-left; box-right; in-left; in-right; in-lo; box0;
  plus; plus-zero; plus-suc; near)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- Generic linear steps (atoms only).

-- c·e' + c·e' ≤ c·ed and back, when e' + e' = ed.
wide : (c e' ed : QExpr) → qEq (qadd e' e') ed →
  qle (qadd (qmul c e') (qmul c e')) (qmul c ed) × qle (qmul c ed) (qadd (qmul c e') (qmul c e'))
wide c e' ed h =
  lin env ((q₀ ⊠ (q₁ ⊞ q₁) , q₀ ⊠ q₂) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₁)) (q₀ ⊠ q₂) (h1 , tt) refl ,
  lin env ((q₀ ⊠ q₂ , q₀ ⊠ (q₁ ⊞ q₁)) ∷ []) (1 ∷ []) 0 0 (q₀ ⊠ q₂) ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₁)) (h2 , tt) refl
  where
  env = envR (c ∷ e' ∷ ed ∷ [])
  m = qmul-respects c c (qadd e' e') ed (qEq-refl c) h
  h1 = qle-of-qEq (qmul c (qadd e' e')) (qmul c ed) m
  h2 = qle-of-qEq (qmul c ed) (qmul c (qadd e' e')) (qEq-symm (qmul c (qadd e' e')) (qmul c ed) m)

-- Two halves above lo·e' make a whole above lo·ed; below hi·e' make a whole below hi·ed.
band-lo : (lo Rl Rr e' ed : QExpr) → qle (qmul lo e') Rl → qle (qmul lo e') Rr →
  qle (qmul lo ed) (qadd (qmul lo e') (qmul lo e')) → qle (qmul lo ed) (qadd Rl Rr)
band-lo lo Rl Rr e' ed h1 h2 h3 =
  lin (envR (lo ∷ Rl ∷ Rr ∷ e' ∷ ed ∷ []))
    ((q₀ ⊠ q₃ , q₁) ∷ (q₀ ⊠ q₃ , q₂) ∷ (q₀ ⊠ q₄ , (q₀ ⊠ q₃) ⊞ (q₀ ⊠ q₃)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (q₀ ⊠ q₄) (q₁ ⊞ q₂) (h1 , h2 , h3 , tt) refl

band-hi : (hi Rl Rr e' ed : QExpr) → qle Rl (qmul hi e') → qle Rr (qmul hi e') →
  qle (qadd (qmul hi e') (qmul hi e')) (qmul hi ed) → qle (qadd Rl Rr) (qmul hi ed)
band-hi hi Rl Rr e' ed h1 h2 h3 =
  lin (envR (hi ∷ Rl ∷ Rr ∷ e' ∷ ed ∷ []))
    ((q₁ , q₀ ⊠ q₃) ∷ (q₂ , q₀ ⊠ q₃) ∷ ((q₀ ⊠ q₃) ⊞ (q₀ ⊠ q₃) , q₀ ⊠ q₄) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (q₁ ⊞ q₂) (q₀ ⊠ q₄) (h1 , h2 , h3 , tt) refl

-- p ∈ [a, a + ed], ed ≤ ew ⇒ p and a are ew-close, both ways.
close-box : (p a ed ew : QExpr) → qle a p → qle p (qadd a ed) → qle ed ew → qle qzero ed →
  qclose p a ew × qclose a p ew
close-box p a ed ew h1 h2 h3 h4 =
  (lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ ps refl ,
   lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁) ps refl) ,
  (lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (q₁ ⊟ q₀) q₃ ps refl ,
   lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (⊟ q₃) (q₁ ⊟ q₀) ps refl)
  where
  env = envR (p ∷ a ∷ ed ∷ ew ∷ [])
  hs = (q₁ , q₀) ∷ (q₀ , q₁ ⊞ q₂) ∷ (q₂ , q₃) ∷ (pzero , q₂) ∷ []
  ps = h1 , h2 , h3 , h4 , tt

-- x ≤ y + e ⇒ x − e ≤ y.
lower : (x y e : QExpr) → qle x (qadd y e) → qle (qsub x e) y
lower x y e h = lin (envR (x ∷ y ∷ e ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₂) q₁ (h , tt) refl

-- (x − e)·w ≤ Rm ≤ (x + e)·w ⇒ Rm and x·w are e·w-close.
base-gen : (x e w Rm : QExpr) → qle (qmul (qsub x e) w) Rm → qle Rm (qmul (qadd x e) w) →
  qle Rm (qadd (qmul x w) (qmul e w)) × qle (qmul x w) (qadd Rm (qmul e w))
base-gen x e w Rm h1 h2 =
  lin env hs (0 ∷ 1 ∷ []) 0 0 q₃ ((q₀ ⊠ q₂) ⊞ (q₁ ⊠ q₂)) ps refl ,
  lin env hs (1 ∷ 0 ∷ []) 0 0 (q₀ ⊠ q₂) (q₃ ⊞ (q₁ ⊠ q₂)) ps refl
  where
  env = envR (x ∷ e ∷ w ∷ Rm ∷ [])
  hs = ((q₀ ⊟ q₁) ⊠ q₂ , q₃) ∷ (q₃ , (q₀ ⊞ q₁) ⊠ q₂) ∷ []
  ps = h1 , h2 , tt

-- Two halves each within b' make a whole within b, when b' + b' ≤ b.
step-gen : (Lm Ln Rm Rn b' b : QExpr) → qle Lm (qadd Ln b') → qle Ln (qadd Lm b') → qle Rm (qadd Rn b') →
  qle Rn (qadd Rm b') → qle (qadd b' b') b →
  qle (qadd Lm Rm) (qadd (qadd Ln Rn) b) × qle (qadd Ln Rn) (qadd (qadd Lm Rm) b)
step-gen Lm Ln Rm Rn b' b h1 h2 h3 h4 h5 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₂) ((q₁ ⊞ q₃) ⊞ q₅) ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (q₁ ⊞ q₃) ((q₀ ⊞ q₂) ⊞ q₅) ps refl
  where
  env = envR (Lm ∷ Ln ∷ Rm ∷ Rn ∷ b' ∷ b ∷ [])
  hs = (q₀ , q₁ ⊞ q₄) ∷ (q₁ , q₀ ⊞ q₄) ∷ (q₂ , q₃ ⊞ q₄) ∷ (q₃ , q₂ ⊞ q₄) ∷ (q₄ ⊞ q₄ , q₅) ∷ []
  ps = h1 , h2 , h3 , h4 , h5 , tt

-- Within e·w with e·w ≤ e·1 ⇒ e-close.
close-gen : (Rm Rn e w : QExpr) → qle (qmul e w) (qmul e qone) → qle Rm (qadd Rn (qmul e w)) →
  qle Rn (qadd Rm (qmul e w)) → qclose Rm Rn e
close-gen Rm Rn e w h0 h1 h2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ ps refl ,
  lin env hs (0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₂) (q₀ ⊟ q₁) ps refl
  where
  env = envR (Rm ∷ Rn ∷ e ∷ w ∷ [])
  hs = (q₀ , q₁ ⊞ (q₂ ⊠ q₃)) ∷ (q₁ , q₀ ⊞ (q₂ ⊠ q₃)) ∷ (q₂ ⊠ q₃ , q₂ ⊠ pone) ∷ []
  ps = h1 , h2 , h0 , tt

-- lo·w ≤ R ≤ hi·w with w = 1 ⇒ lo ≤ R ≤ hi.
unit-gen : (lo hi R w : QExpr) → qEq w qone → qle (qmul lo w) R → qle R (qmul hi w) → qle lo R × qle R hi
unit-gen lo hi R w hw h1 h2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ q₂ ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 q₂ q₁ ps refl
  where
  env = envR (lo ∷ hi ∷ R ∷ w ∷ [])
  ml = qmul-respects lo lo w qone (qEq-refl lo) hw
  mh = qmul-respects hi hi w qone (qEq-refl hi) hw
  hs = (q₀ ⊠ pone , q₀ ⊠ q₃) ∷ (q₁ ⊠ q₃ , q₁ ⊠ pone) ∷ (q₀ ⊠ q₃ , q₂) ∷ (q₂ , q₁ ⊠ q₃) ∷ []
  ps = qle-of-qEq (qmul lo qone) (qmul lo w) (qEq-symm (qmul lo w) (qmul lo qone) ml) ,
       qle-of-qEq (qmul hi w) (qmul hi qone) mh , h1 , h2 , tt

module MI (F : UCFun) where
  open UCFun F

  -- The left Riemann sum of f over the dyadic tree of depth n on [a, a + ε_d].
  R : QExpr → ℕ → ℕ → QExpr
  R a d zero = qmul (f a) (qeps d)
  R a d (suc n) = qadd (R a (suc d) n) (R (qadd a (qeps (suc d))) (suc d) n)

  -- A band on the box bounds every Riemann sum.
  band : (m : ℕ) (a : QExpr) (d : ℕ) (lo hi : QExpr) → ((p : QExpr) → In p a d → qle lo (f p) × qle (f p) hi) →
    qle (qmul lo (qeps d)) (R a d m) × qle (R a d m) (qmul hi (qeps d))
  band zero a d lo hi h =
    qmul-le-mul-of-nonneg lo (f a) (qeps d) (fst (h a (in-lo a d))) (qeps-nonneg d) ,
    qmul-le-mul-of-nonneg (f a) hi (qeps d) (snd (h a (in-lo a d))) (qeps-nonneg d)
  band (suc m) a d lo hi h =
    band-lo lo (R a (suc d) m) (R a' (suc d) m) (qeps (suc d)) (qeps d) (fst L) (fst Q)
      (snd (wide lo (qeps (suc d)) (qeps d) (qeps-succ-add d))) ,
    band-hi hi (R a (suc d) m) (R a' (suc d) m) (qeps (suc d)) (qeps d) (snd L) (snd Q)
      (fst (wide hi (qeps (suc d)) (qeps d) (qeps-succ-add d)))
    where
    a' = qadd a (qeps (suc d))
    L = band m a (suc d) lo hi (λ p hp → h p (in-left {p} {a} {d} hp))
    Q = band m a' (suc d) lo hi (λ p hp → h p (in-right {p} {a} {d} hp))

  -- On a box finer than the modulus every value is within ε_k of the left end's value.
  flat : (k : ℕ) (a : QExpr) (d : ℕ) → Box a d → ω k ≤ d → (p : QExpr) → In p a d →
    qle (qsub (f a) (qeps k)) (f p) × qle (f p) (qadd (f a) (qeps k))
  flat k a d hb hk p (p1 , p2) =
    lower (f a) (f p) (qeps k) (near F a p ua up k (snd c)) , near F p a up ua k (fst c)
    where
    c = close-box p a (qeps d) (qeps (ω k)) p1 p2 (rc-qeps-anti hk) (qeps-nonneg d)
    up = in-unit {p} {a} {d} hb (p1 , p2)
    ua = in-unit {a} {a} {d} hb (in-lo a d)

  -- Refining moves the Riemann sum by at most ε_k·ε_d, once the mesh is below the modulus.
  refine : (n m : ℕ) (a : QExpr) (d k : ℕ) → n ≤ m → Box a d → ω k ≤ plus d n →
    qle (R a d m) (qadd (R a d n) (qmul (qeps k) (qeps d))) × qle (R a d n) (qadd (R a d m) (qmul (qeps k) (qeps d)))
  refine zero m a d k _ hb hk =
    base-gen (f a) (qeps k) (qeps d) (R a d m) (fst B) (snd B)
    where B = band m a d (qsub (f a) (qeps k)) (qadd (f a) (qeps k)) (flat k a d hb hk)
  refine (suc n) zero a d k () hb hk
  refine (suc n) (suc m) a d k (s≤s h) hb hk =
    step-gen (R a (suc d) m) (R a (suc d) n) (R a' (suc d) m) (R a' (suc d) n)
      (qmul (qeps k) (qeps (suc d))) (qmul (qeps k) (qeps d))
      (fst L) (snd L) (fst Q) (snd Q) (fst (wide (qeps k) (qeps (suc d)) (qeps d) (qeps-succ-add d)))
    where
    a' = qadd a (qeps (suc d))
    hk' = subst (λ t → ω k ≤ t) (sym (plus-suc d n)) hk
    L = refine n m a (suc d) k h (box-left {a} {d} hb) hk'
    Q = refine n m a' (suc d) k h (box-right {a} {d} hb) hk'

  e-one : (k : ℕ) → qle (qmul (qeps k) (qeps zero)) (qmul (qeps k) qone)
  e-one k = qle-of-qEq (qmul (qeps k) (qeps zero)) (qmul (qeps k) qone)
    (qmul-respects (qeps k) (qeps k) (qeps zero) qone (qEq-refl (qeps k)) qeps-zero)

  close-from : (k m n : ℕ) → m ≤ n → ω k ≤ m → qclose (R qzero zero m) (R qzero zero n) (qeps k)
  close-from k m n h hm =
    qclose-symm (R qzero zero n) (R qzero zero m) (qeps k)
      (close-gen (R qzero zero n) (R qzero zero m) (qeps k) (qeps zero) (e-one k) (fst r) (snd r))
    where r = refine m n qzero zero k h box0 (subst (λ t → ω k ≤ t) (sym (plus-zero m)) hm)

  int-close : (k m n : ℕ) → ω k ≤ m → ω k ≤ n → (m ≤ n) ⊎ (n ≤ m) → qclose (R qzero zero m) (R qzero zero n) (qeps k)
  int-close k m n hm hn (inl h) = close-from k m n h hm
  int-close k m n hm hn (inr h) = qclose-symm (R qzero zero n) (R qzero zero m) (qeps k) (close-from k n m h hn)

  -- The integral, one act: the limit of the Riemann sums over [0,1].
  integral : RExpr
  integral = rexpr (λ n → R qzero zero n) (λ k → ω k , λ m n hm hn → int-close k m n hm hn (le-total m n))

  -- Bounds: lo ≤ f ≤ hi on [0,1] puts every Riemann sum, hence the integral, in [lo, hi].
  integral-bounds : (lo hi : QExpr) → ((p : QExpr) → inUnit p → qle lo (f p) × qle (f p) hi) → (n : ℕ) →
    qle lo (seq integral n) × qle (seq integral n) hi
  integral-bounds lo hi h n = unit-gen lo hi (R qzero zero n) (qeps zero) qeps-zero (fst B) (snd B)
    where B = band n qzero zero lo hi (λ p hp → h p (in-unit {p} {qzero} {zero} box0 hp))

open MI public

-- The constant act c.
constF : QExpr → UCFun
constF c = record { f = λ _ → c ; ω = λ k → k ; hω = λ k _ _ _ _ _ → qclose-refl c (qeps k) (qeps-nonneg k) }

-- Non-vacuity: every Riemann sum of the constant act c is c.
integral-const : (c : QExpr) (n : ℕ) → qle c (seq (integral (constF c)) n) × qle (seq (integral (constF c)) n) c
integral-const c n = integral-bounds (constF c) c c (λ _ _ → qle-refl c , qle-refl c) n
