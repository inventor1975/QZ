-- VR.Numbers.RealsIntegralLaws — the integral's laws (curator 2026-12-16 20:21 «идём далее»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsIntegralLaws.lean. The sum and the negation of acts are acts;
-- ∫(f+g) = ∫f + ∫g; ∫(−f) = −∫f; the integral over a dyadic box is a real and the sum over its halves
-- (∫₀¹ = ∫₀^{1/2} + ∫_{1/2}^1); f ≤ g on [0,1] ⇒ ∫f ≤ ∫g. Not claimed here: arbitrary rational multiples
-- (later: RealsIntegralSmul, |c| ≤ 2^B supplied), the fundamental theorem (later: RealsFTC). Ring and linear steps over GENERIC atoms, instantiated afterwards. --safe --without-K.
module VR.Numbers.RealsIntegralLaws where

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
  plus; plus-suc)
open import VR.Numbers.RealsIntegral using (R; refine; integral)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- Generic ring identities.
dist : (x y w : QExpr) → qEq (qmul (qadd x y) w) (qadd (qmul x w) (qmul y w))
dist x y w = qring (envR (x ∷ y ∷ w ∷ [])) ((q₀ ⊞ q₁) ⊠ q₂) ((q₀ ⊠ q₂) ⊞ (q₁ ⊠ q₂)) refl

swap4 : (a b c d : QExpr) → qEq (qadd (qadd a b) (qadd c d)) (qadd (qadd a c) (qadd b d))
swap4 a b c d = qring (envR (a ∷ b ∷ c ∷ d ∷ [])) ((q₀ ⊞ q₁) ⊞ (q₂ ⊞ q₃)) ((q₀ ⊞ q₂) ⊞ (q₁ ⊞ q₃)) refl

neg-mul : (x w : QExpr) → qEq (qmul (qneg x) w) (qneg (qmul x w))
neg-mul x w = qring (envR (x ∷ w ∷ [])) ((⊟ q₀) ⊠ q₁) (⊟ (q₀ ⊠ q₁)) refl

neg-add : (a b : QExpr) → qEq (qadd (qneg a) (qneg b)) (qneg (qadd a b))
neg-add a b = qring (envR (a ∷ b ∷ [])) ((⊟ q₀) ⊞ (⊟ q₁)) (⊟ (q₀ ⊞ q₁)) refl

-- Generic linear steps.
cl-sum : (a b c d e' e : QExpr) → qclose a b e' → qclose c d e' → qle (qadd e' e') e → qclose (qadd a c) (qadd b d) e
cl-sum a b c d e' e (h1 , h2) (h3 , h4) h5 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₂) ⊟ (q₁ ⊞ q₃)) q₅ ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) ((q₀ ⊞ q₂) ⊟ (q₁ ⊞ q₃)) ps refl
  where
  env = envR (a ∷ b ∷ c ∷ d ∷ e' ∷ e ∷ [])
  hs = (q₀ ⊟ q₁ , q₄) ∷ (⊟ q₄ , q₀ ⊟ q₁) ∷ (q₂ ⊟ q₃ , q₄) ∷ (⊟ q₄ , q₂ ⊟ q₃) ∷ (q₄ ⊞ q₄ , q₅) ∷ []
  ps = h1 , h2 , h3 , h4 , h5 , tt

add-le : (a b c d : QExpr) → qle a c → qle b d → qle (qadd a b) (qadd c d)
add-le a b c d h1 h2 =
  lin (envR (a ∷ b ∷ c ∷ d ∷ [])) ((q₀ , q₂) ∷ (q₁ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) (q₂ ⊞ q₃) (h1 , h2 , tt) refl

-- Within w·e of each other, w ≤ o, o·e ≤ 1·e ⇒ e-close.
close-gen2 : (Rm Rn e w o : QExpr) → qle (qmul w e) (qmul o e) → qle (qmul o e) (qmul qone e) →
  qle Rm (qadd Rn (qmul e w)) → qle Rn (qadd Rm (qmul e w)) → qclose Rm Rn e
close-gen2 Rm Rn e w o h3 h4 h1 h2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ ps refl ,
  lin env hs (0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₂) (q₀ ⊟ q₁) ps refl
  where
  env = envR (Rm ∷ Rn ∷ e ∷ w ∷ o ∷ [])
  hs = (q₀ , q₁ ⊞ (q₂ ⊠ q₃)) ∷ (q₁ , q₀ ⊞ (q₂ ⊠ q₃)) ∷ (q₃ ⊠ q₂ , q₄ ⊠ q₂) ∷ (q₄ ⊠ q₂ , pone ⊠ q₂) ∷ []
  ps = h1 , h2 , h3 , h4 , tt

mono-gen : (x y e : QExpr) → qle x y → qle qzero e → qle (qsub x y) e
mono-gen x y e h1 h2 =
  lin (envR (x ∷ y ∷ e ∷ [])) ((q₀ , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ (h1 , h2 , tt) refl

le-plus : (d m : ℕ) → m ≤ plus d m
le-plus d zero = z≤n
le-plus d (suc m) = s≤s (le-plus d m)

-- The sum of two acts is an act.
add : UCFun → UCFun → UCFun
add F G = record { f = λ x → qadd (UCFun.f F x) (UCFun.f G x) ; ω = w ; hω = hw }
  where
  w : ℕ → ℕ
  w k = UCFun.ω F (suc k) + UCFun.ω G (suc k)
  hw : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (w k)) →
    qclose (qadd (UCFun.f F x) (UCFun.f G x)) (qadd (UCFun.f F y) (UCFun.f G y)) (qeps k)
  hw k x y hx hy h =
    cl-sum (UCFun.f F x) (UCFun.f F y) (UCFun.f G x) (UCFun.f G y) (qeps (suc k)) (qeps k)
      (UCFun.hω F (suc k) x y hx hy
        (qclose-mono x y (qeps (w k)) (qeps (UCFun.ω F (suc k))) h (rc-qeps-anti (≤-+-r (UCFun.ω F (suc k)) (UCFun.ω G (suc k))))))
      (UCFun.hω G (suc k) x y hx hy
        (qclose-mono x y (qeps (w k)) (qeps (UCFun.ω G (suc k))) h (rc-qeps-anti (≤-+-l (UCFun.ω F (suc k)) (UCFun.ω G (suc k))))))
      (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))

-- The negation of an act is an act.
neg : UCFun → UCFun
neg F = record { f = λ x → qneg (UCFun.f F x) ; ω = UCFun.ω F ;
  hω = λ k x y hx hy h → neg-close (UCFun.f F x) (UCFun.f F y) (qeps k) (UCFun.hω F k x y hx hy h) }

R-add : (F G : UCFun) (n : ℕ) (a : QExpr) (d : ℕ) → qEq (R (add F G) a d n) (qadd (R F a d n) (R G a d n))
R-add F G zero a d = dist (UCFun.f F a) (UCFun.f G a) (qeps d)
R-add F G (suc n) a d =
  qEq-trans (qadd (R (add F G) a (suc d) n) (R (add F G) a' (suc d) n))
    (qadd (qadd (R F a (suc d) n) (R G a (suc d) n)) (qadd (R F a' (suc d) n) (R G a' (suc d) n)))
    (qadd (qadd (R F a (suc d) n) (R F a' (suc d) n)) (qadd (R G a (suc d) n) (R G a' (suc d) n)))
    (qadd-respects (R (add F G) a (suc d) n) (qadd (R F a (suc d) n) (R G a (suc d) n))
      (R (add F G) a' (suc d) n) (qadd (R F a' (suc d) n) (R G a' (suc d) n))
      (R-add F G n a (suc d)) (R-add F G n a' (suc d)))
    (swap4 (R F a (suc d) n) (R G a (suc d) n) (R F a' (suc d) n) (R G a' (suc d) n))
  where a' = qadd a (qeps (suc d))

R-neg : (F : UCFun) (n : ℕ) (a : QExpr) (d : ℕ) → qEq (R (neg F) a d n) (qneg (R F a d n))
R-neg F zero a d = neg-mul (UCFun.f F a) (qeps d)
R-neg F (suc n) a d =
  qEq-trans (qadd (R (neg F) a (suc d) n) (R (neg F) a' (suc d) n))
    (qadd (qneg (R F a (suc d) n)) (qneg (R F a' (suc d) n)))
    (qneg (qadd (R F a (suc d) n) (R F a' (suc d) n)))
    (qadd-respects (R (neg F) a (suc d) n) (qneg (R F a (suc d) n)) (R (neg F) a' (suc d) n) (qneg (R F a' (suc d) n))
      (R-neg F n a (suc d)) (R-neg F n a' (suc d)))
    (neg-add (R F a (suc d) n) (R F a' (suc d) n))
  where a' = qadd a (qeps (suc d))

-- ∫(f+g) = ∫f + ∫g.
integral-add : (F G : UCFun) → rEq (integral (add F G)) (radd (integral F) (integral G))
integral-add F G = rEq-of-seq (integral (add F G)) (radd (integral F) (integral G)) (λ n → R-add F G n qzero zero)

-- ∫(−f) = −∫f.
integral-neg : (F : UCFun) → rEq (integral (neg F)) (rneg (integral F))
integral-neg F = rEq-of-seq (integral (neg F)) (rneg (integral F)) (λ n → R-neg F n qzero zero)

small : (k d : ℕ) → qle (qmul (qeps d) (qeps k)) (qmul (qeps zero) (qeps k)) × qle (qmul (qeps zero) (qeps k)) (qmul qone (qeps k))
small k d = qmul-le-mul-of-nonneg (qeps d) (qeps zero) (qeps k) (rc-qeps-anti {zero} {d} z≤n) (qeps-nonneg k) ,
  qle-of-qEq (qmul (qeps zero) (qeps k)) (qmul qone (qeps k))
    (qmul-respects (qeps zero) qone (qeps k) (qeps k) qeps-zero (qEq-refl (qeps k)))

module BX (F : UCFun) where
  open UCFun F

  step-close : (a : QExpr) (d k m n : ℕ) → m ≤ n → Box a d → ω k ≤ m → qclose (R F a d m) (R F a d n) (qeps k)
  step-close a d k m n h hb hm =
    qclose-symm (R F a d n) (R F a d m) (qeps k)
      (close-gen2 (R F a d n) (R F a d m) (qeps k) (qeps d) (qeps zero) (fst (small k d)) (snd (small k d)) (fst r) (snd r))
    where r = refine F m n a d k h hb (≤-trans hm (le-plus d m))

  box-close : (a : QExpr) (d k m n : ℕ) → Box a d → ω k ≤ m → ω k ≤ n → (m ≤ n) ⊎ (n ≤ m) →
    qclose (R F a d m) (R F a d n) (qeps k)
  box-close a d k m n hb hm hn (inl h) = step-close a d k m n h hb hm
  box-close a d k m n hb hm hn (inr h) = qclose-symm (R F a d n) (R F a d m) (qeps k) (step-close a d k n m h hb hn)

  -- The integral over a dyadic box, one act.
  boxIntegral : (a : QExpr) (d : ℕ) → Box a d → RExpr
  boxIntegral a d hb = rexpr (λ n → R F a d n) (λ k → ω k , λ m n hm hn → box-close a d k m n hb hm hn (le-total m n))

  -- The integral over a box is the sum over its two halves.
  boxIntegral-split : (a : QExpr) (d : ℕ) (hb : Box a d) →
    rEq (boxIntegral a d hb) (radd (boxIntegral a (suc d) (box-left {a} {d} hb))
                                   (boxIntegral (qadd a (qeps (suc d))) (suc d) (box-right {a} {d} hb)))
  boxIntegral-split a d hb k = ω k , λ n hn → step-close a d k n (suc n) ≤-suc hb hn

  -- ∫₀¹ = ∫₀^{1/2} + ∫_{1/2}^1.
  integral-halves : rEq (integral F) (radd (boxIntegral qzero (suc zero) (box-left {qzero} {zero} box0))
                                          (boxIntegral (qadd qzero (qeps (suc zero))) (suc zero) (box-right {qzero} {zero} box0)))
  integral-halves = boxIntegral-split qzero zero box0

open BX public

R-mono : (F G : UCFun) (n : ℕ) (a : QExpr) (d : ℕ) → ((p : QExpr) → In p a d → qle (UCFun.f F p) (UCFun.f G p)) →
  qle (R F a d n) (R G a d n)
R-mono F G zero a d h = qmul-le-mul-of-nonneg (UCFun.f F a) (UCFun.f G a) (qeps d) (h a (in-lo a d)) (qeps-nonneg d)
R-mono F G (suc n) a d h =
  add-le (R F a (suc d) n) (R F a' (suc d) n) (R G a (suc d) n) (R G a' (suc d) n)
    (R-mono F G n a (suc d) (λ p hp → h p (in-left {p} {a} {d} hp)))
    (R-mono F G n a' (suc d) (λ p hp → h p (in-right {p} {a} {d} hp)))
  where a' = qadd a (qeps (suc d))

-- f ≤ g on [0,1] ⇒ ∫f ≤ ∫g.
integral-mono : (F G : UCFun) → ((p : QExpr) → inUnit p → qle (UCFun.f F p) (UCFun.f G p)) → rle (integral F) (integral G)
integral-mono F G h k = 0 , λ n _ →
  mono-gen (R F qzero zero n) (R G qzero zero n) (qeps k)
    (R-mono F G n qzero zero (λ p hp → h p (in-unit {p} {qzero} {zero} box0 hp))) (qeps-nonneg k)
