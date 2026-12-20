-- VR.Numbers.RealsOp — ℝ below the choice floor: a pre-real is a sequence of pre-rationals WITH a Cauchy modulus.
-- Twin of ../VR/VRCycle/VR/Numbers/RealsOp.lean (part 1: ε-closeness on pre-rationals).
-- Every rat_linarith of the Lean file is a checked Farkas certificate here: the coefficients are written at the use
-- site (Lean's meta-program searches them), the check is `refl`. Every rat_ring is the ring normaliser on qcr.
module VR.Numbers.RealsOp where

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

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open Norm qcsr using () renaming (eval to evalQ)

-- PE over pre-rational atoms
infixl 6 _⊞_
_⊞_ : PE → PE → PE
_⊞_ = padd
⊟_ : PE → PE
⊟_ = pneg
_⊟_ : PE → PE → PE
a ⊟ b = padd a (pneg b)
q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ : PE
q₀ = atom 0
q₁ = atom 1
q₂ = atom 2
q₃ = atom 3
q₄ = atom 4
q₅ = atom 5
q₆ = atom 6
q₇ = atom 7

envR : List QExpr → ℕ → QExpr
envR = envOf qzero

-- ε_k = 1 / 2^k
qeps : ℕ → QExpr
qeps k = qe oneI (pow2 k) (pow2-pos k)

qsub : QExpr → QExpr → QExpr
qsub x y = qadd x (qneg y)

-- |x − y| ≤ e, as two inequalities.
qclose : QExpr → QExpr → QExpr → Set
qclose x y e = qle (qsub x y) e × qle (qneg e) (qsub x y)

qeps-pos : (k : ℕ) → qlt qzero (qeps k)
qeps-pos k = from (qpos-iff (qeps k)) intPos-one

qeps-nonneg : (k : ℕ) → qle qzero (qeps k)
qeps-nonneg k = qle-of-qlt qzero (qeps k) (qeps-pos k)

-- ε_{k+1} + ε_{k+1} ≈ ε_k
qeps-succ-add : (k : ℕ) → qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
qeps-succ-add k = beginᵢ
  imul (iadd (imul oneI P1) (imul oneI P1)) P0
    ≈⟨ imul-respects (iadd (imul oneI P1) (imul oneI P1)) (iadd (imul oneI S) (imul oneI S)) P0 P0
         (iadd-respects (imul oneI P1) (imul oneI S) (imul oneI P1) (imul oneI S) (imul-congr-right oneI P1 S h) (imul-congr-right oneI P1 S h))
         (intEq-refl P0) ⟩
  imul (iadd (imul oneI S) (imul oneI S)) P0
    ≈⟨ int-ring (envI (P0 ∷ [])) (pmul (padd (pmul pone (padd (atom 0) (atom 0))) (pmul pone (padd (atom 0) (atom 0)))) (atom 0))
                                 (pmul pone (pmul (padd (atom 0) (atom 0)) (padd (atom 0) (atom 0)))) refl ⟩
  imul oneI (imul S S)
    ≈⟨ imul-congr-right oneI (imul S S) (imul P1 P1) (imul-respects S P1 S P1 (intEq-symm P1 S h) (intEq-symm P1 S h)) ⟩
  imul oneI (imul P1 P1) ∎ᵢ
  where
  P0 P1 S : IntExpr
  P0 = pow2 k
  P1 = pow2 (suc k)
  S = iadd P0 P0
  h : intEq P1 S
  h = pow2-succ k

-- certificate: (ε_k − ε_{k+1}) = (ε_k − 2ε_{k+1}) + (ε_{k+1} − 0)
qeps-succ-le : (k : ℕ) → qle (qeps (suc k)) (qeps k)
qeps-succ-le k =
  lin (envR (qeps (suc k) ∷ qeps k ∷ [])) ((q₀ ⊞ q₀ , q₁) ∷ (pzero , q₀) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ q₁
    (qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k) , qeps-nonneg (suc k) , tt) refl

qeps-le-add : (k e : ℕ) → qle (qeps (k + e)) (qeps k)
qeps-le-add k zero = subst (λ t → qle (qeps t) (qeps k)) (sym (+-zero k)) (qle-refl (qeps k))
qeps-le-add k (suc e) = subst (λ t → qle (qeps t) (qeps k)) (sym (+-suc k e))
  (qle-trans (qeps (suc (k + e))) (qeps (k + e)) (qeps k) (qeps-succ-le (k + e)) (qeps-le-add k e))

qeps-zero : qEq (qeps 0) qone
qeps-zero = qEq-refl qone

-- 2^B · ε_{k+B} ≈ ε_k
qpow2-mul-eps : (B k : ℕ) → qEq (qmul (qofInt (pow2 B)) (qeps (k + B))) (qeps k)
qpow2-mul-eps B k = beginᵢ
  imul (imul (pow2 B) oneI) (pow2 k)
    ≈⟨ int-ring (envI (pow2 B ∷ pow2 k ∷ [])) (pmul (pmul (atom 0) pone) (atom 1)) (pmul pone (pmul pone (pmul (atom 1) (atom 0)))) refl ⟩
  imul oneI (imul oneI (imul (pow2 k) (pow2 B)))
    ≈⟨ imul-congr-right oneI (imul oneI (imul (pow2 k) (pow2 B))) (imul oneI (pow2 (k + B)))
         (imul-congr-right oneI (imul (pow2 k) (pow2 B)) (pow2 (k + B)) (intEq-symm (pow2 (k + B)) (imul (pow2 k) (pow2 B)) (pow2-add k B))) ⟩
  imul oneI (imul oneI (pow2 (k + B))) ∎ᵢ

-- |x − x| ≤ e for e ≥ 0 (x − x cancels in the normal form).
qclose-refl : (x e : QExpr) → qle qzero e → qclose x x e
qclose-refl x e he =
  lin env ((pzero , q₁) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₀) q₁ (he , tt) refl ,
  lin env ((pzero , q₁) ∷ []) (1 ∷ []) 0 0 (⊟ q₁) (q₀ ⊟ q₀) (he , tt) refl
  where
  env : ℕ → QExpr
  env = envR (x ∷ e ∷ [])

qclose-symm : (x y e : QExpr) → qclose x y e → qclose y x e
qclose-symm x y e (h1 , h2) =
  lin env ((⊟ q₂ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (q₁ ⊟ q₀) q₂ (h2 , tt) refl ,
  lin env ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) (q₁ ⊟ q₀) (h1 , tt) refl
  where
  env : ℕ → QExpr
  env = envR (x ∷ y ∷ e ∷ [])

qclose-trans : (x y z e₁ e₂ : QExpr) → qclose x y e₁ → qclose y z e₂ → qclose x z (qadd e₁ e₂)
qclose-trans x y z e₁ e₂ (h11 , h12) (h21 , h22) =
  lin env ((q₀ ⊟ q₁ , q₃) ∷ (q₁ ⊟ q₂ , q₄) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₂) (q₃ ⊞ q₄) (h11 , h21 , tt) refl ,
  lin env ((⊟ q₃ , q₀ ⊟ q₁) ∷ (⊟ q₄ , q₁ ⊟ q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ (q₃ ⊞ q₄)) (q₀ ⊟ q₂) (h12 , h22 , tt) refl
  where
  env : ℕ → QExpr
  env = envR (x ∷ y ∷ z ∷ e₁ ∷ e₂ ∷ [])

qclose-mono : (x y e e' : QExpr) → qclose x y e → qle e e' → qclose x y e'
qclose-mono x y e e' (h1 , h2) he =
  lin env ((q₀ ⊟ q₁ , q₂) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ (h1 , he , tt) refl ,
  lin env ((⊟ q₂ , q₀ ⊟ q₁) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁) (h2 , he , tt) refl
  where
  env : ℕ → QExpr
  env = envR (x ∷ y ∷ e ∷ e' ∷ [])

qclose-respects : (x x' y y' e e' : QExpr) → qEq x x' → qEq y y' → qEq e e' → qclose x y e → qclose x' y' e'
qclose-respects x x' y y' e e' hx hy he (h1 , h2) =
  lin env ((q₀ ⊟ q₂ , q₄) ∷ (q₄ , q₅) ∷ (q₁ , q₀) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₁ ⊟ q₃) q₅
    (h1 , qle-of-qEq e e' he , qle-of-qEq x' x (qEq-symm x x' hx) , qle-of-qEq y y' hy , tt) refl ,
  lin env ((⊟ q₄ , q₀ ⊟ q₂) ∷ (q₄ , q₅) ∷ (q₀ , q₁) ∷ (q₃ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) (q₁ ⊟ q₃)
    (h2 , qle-of-qEq e e' he , qle-of-qEq x x' hx , qle-of-qEq y' y (qEq-symm y y' hy) , tt) refl
  where
  env : ℕ → QExpr
  env = envR (x ∷ x' ∷ y ∷ y' ∷ e ∷ e' ∷ [])

------------------------------------------------------------------------
-- Part 2: pre-reals. The Cauchy modulus is a Σ — DATA, computable N for each k (Lean's ∃ in Prop is not).

record RExpr : Set where
  constructor rexpr
  field
    seq : ℕ → QExpr
    cauchy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (seq m) (seq n) (qeps k))
open RExpr public

-- Witnessed identity: eventually within every ε_k (also with a computable N).
rEq : RExpr → RExpr → Set
rEq x y = (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (seq x n) (seq y n) (qeps k))

rEq-refl : (x : RExpr) → rEq x x
rEq-refl x k = 0 , λ n _ → qclose-refl (seq x n) (qeps k) (qeps-nonneg k)

rEq-symm : (x y : RExpr) → rEq x y → rEq y x
rEq-symm x y h k = fst (h k) , λ n hn → qclose-symm (seq x n) (seq y n) (qeps k) (snd (h k) n hn)

halves : (k : ℕ) → qle (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
halves k = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)

rEq-trans : (x y z : RExpr) → rEq x y → rEq y z → rEq x z
rEq-trans x y z hxy hyz k = (N1 + N2) , λ n hn →
  qclose-mono (seq x n) (seq z n) (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
    (qclose-trans (seq x n) (seq y n) (seq z n) (qeps (suc k)) (qeps (suc k))
      (snd (hxy (suc k)) n (≤-trans (≤-+-r N1 N2) hn)) (snd (hyz (suc k)) n (≤-trans (≤-+-l N1 N2) hn)))
    (halves k)
  where
  N1 N2 : ℕ
  N1 = fst (hxy (suc k))
  N2 = fst (hyz (suc k))

-- Termwise-identical sequences are identical reals.
rEq-of-seq : (x y : RExpr) → ((n : ℕ) → qEq (seq x n) (seq y n)) → rEq x y
rEq-of-seq x y h k = 0 , λ n _ →
  qclose-respects (seq x n) (seq x n) (seq x n) (seq y n) (qeps k) (qeps k) (qEq-refl (seq x n)) (h n) (qEq-refl (qeps k))
    (qclose-refl (seq x n) (qeps k) (qeps-nonneg k))

-- A pre-rational as a constant pre-real.
rofQ : QExpr → RExpr
rofQ q = rexpr (λ _ → q) (λ k → 0 , λ _ _ _ _ → qclose-refl q (qeps k) (qeps-nonneg k))

rzero rone : RExpr
rzero = rofQ qzero
rone = rofQ qone

-- certificates for negation: |(−a) − (−b)| ≤ e from |a − b| ≤ e
neg-close : (a b e : QExpr) → qclose a b e → qclose (qneg a) (qneg b) e
neg-close a b e (h1 , h2) =
  lin env ((⊟ q₂ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 ((⊟ q₀) ⊟ (⊟ q₁)) q₂ (h2 , tt) refl ,
  lin env ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) ((⊟ q₀) ⊟ (⊟ q₁)) (h1 , tt) refl
  where
  env : ℕ → QExpr
  env = envR (a ∷ b ∷ e ∷ [])

-- certificates for addition: |a−a'| ≤ ε, |b−b'| ≤ ε, 2ε ≤ e ⊢ |(a+b) − (a'+b')| ≤ e
add-close : (a a' b b' ε e : QExpr) → qclose a a' ε → qclose b b' ε → qle (qadd ε ε) e → qclose (qadd a b) (qadd a' b') e
add-close a a' b b' ε e (hx1 , hx2) (hy1 , hy2) he =
  lin env ((q₀ ⊟ q₁ , q₄) ∷ (q₂ ⊟ q₃ , q₄) ∷ (q₄ ⊞ q₄ , q₅) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₂) ⊟ (q₁ ⊞ q₃)) q₅ (hx1 , hy1 , he , tt) refl ,
  lin env ((⊟ q₄ , q₀ ⊟ q₁) ∷ (⊟ q₄ , q₂ ⊟ q₃) ∷ (q₄ ⊞ q₄ , q₅) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) ((q₀ ⊞ q₂) ⊟ (q₁ ⊞ q₃)) (hx2 , hy2 , he , tt) refl
  where
  env : ℕ → QExpr
  env = envR (a ∷ a' ∷ b ∷ b' ∷ ε ∷ e ∷ [])

rneg : RExpr → RExpr
rneg x = rexpr (λ n → qneg (seq x n))
  (λ k → fst (cauchy x k) , λ m n hm hn → neg-close (seq x m) (seq x n) (qeps k) (snd (cauchy x k) m n hm hn))

radd : RExpr → RExpr → RExpr
radd x y = rexpr (λ n → qadd (seq x n) (seq y n)) cy
  where
  cy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (qadd (seq x m) (seq y m)) (qadd (seq x n) (seq y n)) (qeps k))
  cy k = (N1 + N2) , λ m n hm hn →
    add-close (seq x m) (seq x n) (seq y m) (seq y n) (qeps (suc k)) (qeps k)
      (snd (cauchy x (suc k)) m n (≤-trans (≤-+-r N1 N2) hm) (≤-trans (≤-+-r N1 N2) hn))
      (snd (cauchy y (suc k)) m n (≤-trans (≤-+-l N1 N2) hm) (≤-trans (≤-+-l N1 N2) hn))
      (halves k)
    where
    N1 N2 : ℕ
    N1 = fst (cauchy x (suc k))
    N2 = fst (cauchy y (suc k))

rneg-respects : (x x' : RExpr) → rEq x x' → rEq (rneg x) (rneg x')
rneg-respects x x' h k = fst (h k) , λ n hn → neg-close (seq x n) (seq x' n) (qeps k) (snd (h k) n hn)

radd-respects : (x x' y y' : RExpr) → rEq x x' → rEq y y' → rEq (radd x y) (radd x' y')
radd-respects x x' y y' hx hy k = (N1 + N2) , λ n hn →
  add-close (seq x n) (seq x' n) (seq y n) (seq y' n) (qeps (suc k)) (qeps k)
    (snd (hx (suc k)) n (≤-trans (≤-+-r N1 N2) hn)) (snd (hy (suc k)) n (≤-trans (≤-+-l N1 N2) hn)) (halves k)
  where
  N1 N2 : ℕ
  N1 = fst (hx (suc k))
  N2 = fst (hy (suc k))

radd-comm : (x y : RExpr) → rEq (radd x y) (radd y x)
radd-comm x y = rEq-of-seq (radd x y) (radd y x) (λ n → qadd-comm (seq x n) (seq y n))

radd-assoc : (x y z : RExpr) → rEq (radd (radd x y) z) (radd x (radd y z))
radd-assoc x y z = rEq-of-seq (radd (radd x y) z) (radd x (radd y z)) (λ n → qadd-assoc (seq x n) (seq y n) (seq z n))

radd-zero : (x : RExpr) → rEq (radd x rzero) x
radd-zero x = rEq-of-seq (radd x rzero) x (λ n → qadd-zero (seq x n))

rzero-add : (x : RExpr) → rEq (radd rzero x) x
rzero-add x = rEq-of-seq (radd rzero x) x (λ n → qzero-add (seq x n))

radd-neg : (x : RExpr) → rEq (radd x (rneg x)) rzero
radd-neg x = rEq-of-seq (radd x (rneg x)) rzero (λ n → qadd-neg (seq x n))

------------------------------------------------------------------------
-- Part 3: bounds by powers of two

open OCRN intocr using () renaming (le-of-cert to ilin)
open Norm intcsr using () renaming (eval to evalI)

one-le-vpow2 : (k : ℕ) → vle (succ base) (vpow2 k)
one-le-vpow2 zero = vle-refl (succ base)
one-le-vpow2 (suc k) = vle-trans (one-le-vpow2 k) (vpow2 k , refl)

vle-O-vpow2 : (k : ℕ) → vle (O k) (vpow2 k)
vle-O-vpow2 zero = vle-zero-left (vpow2 zero)
vle-O-vpow2 (suc k) =
  vle-trans (vle-add-right (succ base) (vle-O-vpow2 k))
    (vle-congr (T1-vadd-comm (succ base) (vpow2 k)) refl (vle-add-right (vpow2 k) (one-le-vpow2 k)))

-- The bits COMPUTED for an integer pair a − b: O-inv (a + b) (addendum 48).
ibits : IntExpr → ℕ
ibits (mk a b) = O-inv (vadd a b)

-- K1: −2^B ≤ e ≤ 2^B with B = ibits e found, not supplied.
intExpr-bits : (e : IntExpr) → intLe e (pow2 (ibits e)) × intLe (ineg (pow2 (ibits e))) e
intExpr-bits (mk a b) =
  vle-trans (b , refl) (vle-trans hv (b , T1-vadd-comm P b)) ,
  vle-congr (sym (vadd-zero-left b)) refl (vle-trans (a , T1-vadd-comm b a) (vle-trans hv (a , refl)))
  where
  P : VRObj
  P = vpow2 (O-inv (vadd a b))
  hv : vle (vadd a b) P
  hv = vle-congr (O-right-inv (vadd a b)) refl (vle-O-vpow2 (O-inv (vadd a b)))

-- Every integer pair lies between −2^B and 2^B for some B (a corollary of intExpr-bits).
intExpr-bound : (e : IntExpr) → Σ ℕ (λ B → intLe e (pow2 B) × intLe (ineg (pow2 B)) e)
intExpr-bound e = ibits e , intExpr-bits e

qofInt-le : (e f : IntExpr) → intLe e f → qle (qofInt e) (qofInt f)
qofInt-le e f h = intLe-respects e (imul e oneI) f (imul f oneI) (intEq-symm (imul e oneI) e (imul-one e)) (intEq-symm (imul f oneI) f (imul-one f)) h

one-le-den : (x : QExpr) → intLe oneI (den x)
one-le-den x with to (intPos-iff (den x)) (den-pos x)
... | n , hn = intLe-respects oneI oneI (mk (succ n) base) (den x) (intEq-refl oneI) (intEq-symm (den x) (mk (succ n) base) hn)
                 (vle-congr refl (sym (vadd-zero-left (succ n))) (from vle-succ-succ-iff (vle-zero-left n)))

-- The bits COMPUTED for a pre-rational: those of its numerator (the denominator is ≥ 1).
qbits : QExpr → ℕ
qbits q = ibits (num q)

-- K2: |q| ≤ 2^(qbits q).
qexpr-bits : (q : QExpr) → qclose q qzero (qofInt (pow2 (qbits q)))
qexpr-bits q =
  ilin env ((atom 0 , atom 2) ∷ (pmul pone (atom 2) , pmul (atom 1) (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pmul (padd (pmul (atom 0) pone) (pmul (pneg pzero) (atom 1))) pone) (pmul (atom 2) (pmul (atom 1) pone)) (hu , h1 , tt) refl ,
  ilin env ((pneg (atom 2) , atom 0) ∷ (pmul pone (atom 2) , pmul (atom 1) (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pmul (pneg (atom 2)) (pmul (atom 1) pone)) (pmul (padd (pmul (atom 0) pone) (pmul (pneg pzero) (atom 1))) pone) (hl , h1 , tt) refl
  where
  B : ℕ
  B = qbits q
  hu : intLe (num q) (pow2 B)
  hu = fst (intExpr-bits (num q))
  hl : intLe (ineg (pow2 B)) (num q)
  hl = snd (intExpr-bits (num q))
  h1 : intLe (imul oneI (pow2 B)) (imul (den q) (pow2 B))
  h1 = intLe-mul-right oneI (den q) (pow2 B) (pow2-pos B) (one-le-den q)
  env : ℕ → IntExpr
  env = envI (num q ∷ den q ∷ pow2 B ∷ [])

-- Every pre-rational lies between −2^B and 2^B for some B (a corollary of qexpr-bits).
qexpr-bound : (q : QExpr) → Σ ℕ (λ B → qclose q qzero (qofInt (pow2 B)))
qexpr-bound q = qbits q , qexpr-bits q

-- Every pre-real is eventually bounded by a power of two.
rbounded : (x : RExpr) → Σ ℕ (λ B → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qclose (seq x n) qzero (qofInt (pow2 B))))
rbounded x = suc B0 , N , λ n hn → bnd n (snd (cauchy x 0) n N hn ≤-refl)
  where
  N B0 : ℕ
  N = fst (cauchy x 0)
  B0 = fst (qexpr-bound (seq x N))
  P0 Pb : QExpr
  P0 = qofInt (pow2 B0)
  Pb = qofInt (pow2 (suc B0))
  hsum : qle (qadd P0 P0) Pb
  hsum = qle-of-qEq (qadd P0 P0) Pb (qEq-symm Pb (qadd P0 P0)
           (qEq-trans Pb (qofInt (iadd (pow2 B0) (pow2 B0))) (qadd P0 P0)
             (qofInt-respects (pow2 (suc B0)) (iadd (pow2 B0) (pow2 B0)) (pow2-succ B0)) (qofInt-add (pow2 B0) (pow2 B0))))
  hone : qle qone P0
  hone = qofInt-le oneI (pow2 B0) (one-le-pow2 B0)
  bnd : (n : ℕ) → qclose (seq x n) (seq x N) (qeps 0) → qclose (seq x n) qzero Pb
  bnd n (h1 , h2) =
    lin env ((q₀ ⊟ q₁ , q₄) ∷ (q₁ ⊟ pzero , q₂) ∷ (q₂ ⊞ q₂ , q₃) ∷ (q₄ , q₅) ∷ (q₅ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
      (q₀ ⊟ pzero) q₃ (h1 , fst (snd (qexpr-bound (seq x N))) , hsum , qle-refl qone , hone , tt) refl ,
    lin env ((⊟ q₄ , q₀ ⊟ q₁) ∷ (⊟ q₂ , q₁ ⊟ pzero) ∷ (q₂ ⊞ q₂ , q₃) ∷ (q₄ , q₅) ∷ (q₅ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
      (⊟ q₃) (q₀ ⊟ pzero) (h2 , snd (snd (qexpr-bound (seq x N))) , hsum , qle-refl qone , hone , tt) refl
    where
    env : ℕ → QExpr
    env = envR (seq x n ∷ seq x N ∷ P0 ∷ Pb ∷ qeps 0 ∷ qone ∷ [])

qmul-nonneg : (a b : QExpr) → qle qzero a → qle qzero b → qle qzero (qmul a b)
qmul-nonneg a b ha hb = from (qnonneg-iff (qmul a b)) (intNonneg-mul (num a) (num b) (to (qnonneg-iff a) ha) (to (qnonneg-iff b) hb))

------------------------------------------------------------------------
-- Part 3b: multiplication of pre-reals

q₈ q₉ : PE
q₈ = atom 8
q₉ = atom 9

-- |a| ≤ P, |c| ≤ Q ⊢ |a·c| ≤ P·Q. Certificate: 2(PQ − ac) = (P−a)(Q+c) + (P+a)(Q−c), and 2(ac + PQ) = (P−a)(Q−c) + (P+a)(Q+c).
qmul-abs-bound : (a c P Q : QExpr) → qclose a qzero P → qclose c qzero Q → qclose (qmul a c) qzero (qmul P Q)
qmul-abs-bound a c P Q (ha1 , ha2) (hc1 , hc2) =
  lin env ((pzero , pmul (q₂ ⊟ q₀) (q₃ ⊞ q₁)) ∷ (pzero , pmul (q₂ ⊞ q₀) (q₃ ⊟ q₁)) ∷ []) (1 ∷ 1 ∷ []) 1 0
    (pmul q₀ q₁ ⊟ pzero) (pmul q₂ q₃) (m3 , m4 , tt) refl ,
  lin env ((pzero , pmul (q₂ ⊟ q₀) (q₃ ⊟ q₁)) ∷ (pzero , pmul (q₂ ⊞ q₀) (q₃ ⊞ q₁)) ∷ []) (1 ∷ 1 ∷ []) 1 0
    (⊟ pmul q₂ q₃) (pmul q₀ q₁ ⊟ pzero) (m1 , m2 , tt) refl
  where
  env : ℕ → QExpr
  env = envR (a ∷ c ∷ P ∷ Q ∷ [])
  hPa : qle qzero (qsub P a)
  hPa = lin env ((q₀ ⊟ pzero , q₂) ∷ []) (1 ∷ []) 0 0 pzero (q₂ ⊟ q₀) (ha1 , tt) refl
  hPa' : qle qzero (qadd P a)
  hPa' = lin env ((⊟ q₂ , q₀ ⊟ pzero) ∷ []) (1 ∷ []) 0 0 pzero (q₂ ⊞ q₀) (ha2 , tt) refl
  hQc : qle qzero (qsub Q c)
  hQc = lin env ((q₁ ⊟ pzero , q₃) ∷ []) (1 ∷ []) 0 0 pzero (q₃ ⊟ q₁) (hc1 , tt) refl
  hQc' : qle qzero (qadd Q c)
  hQc' = lin env ((⊟ q₃ , q₁ ⊟ pzero) ∷ []) (1 ∷ []) 0 0 pzero (q₃ ⊞ q₁) (hc2 , tt) refl
  m1 = qmul-nonneg (qsub P a) (qsub Q c) hPa hQc
  m2 = qmul-nonneg (qadd P a) (qadd Q c) hPa' hQc'
  m3 = qmul-nonneg (qsub P a) (qadd Q c) hPa hQc'
  m4 = qmul-nonneg (qadd P a) (qsub Q c) hPa' hQc

-- |u − v| ≤ e ⊢ |(u − v) − 0| ≤ e
close-zero : (u v e : QExpr) → qclose u v e → qclose (qsub u v) qzero e
close-zero u v e (h1 , h2) =
  lin env ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊟ q₁) ⊟ pzero) q₂ (h1 , tt) refl ,
  lin env ((⊟ q₂ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) ((q₀ ⊟ q₁) ⊟ pzero) (h2 , tt) refl
  where
  env : ℕ → QExpr
  env = envR (u ∷ v ∷ e ∷ [])

-- The product estimate: xm·ym − xn·yn = xm(ym − yn) + yn(xm − xn), each part ≤ ε_{k+1}.
mul-close : (xm xn ym yn Px Py ey ex e1 e0 : QExpr) →
  qclose (qmul xm (qsub ym yn)) qzero (qmul Px ey) → qclose (qmul yn (qsub xm xn)) qzero (qmul Py ex) →
  qle (qmul Px ey) e1 → qle (qmul Py ex) e1 → qle (qadd e1 e1) e0 → qclose (qmul xm ym) (qmul xn yn) e0
mul-close xm xn ym yn Px Py ey ex e1 e0 (p11 , p12) (p21 , p22) hq1 hq2 he =
  lin env ((pmul q₀ (q₂ ⊟ q₃) ⊟ pzero , pmul q₄ q₆) ∷ (pmul q₃ (q₀ ⊟ q₁) ⊟ pzero , pmul q₅ q₇) ∷ (pmul q₄ q₆ , q₈) ∷ (pmul q₅ q₇ , q₈) ∷ (q₈ ⊞ q₈ , q₉) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul q₀ q₂ ⊟ pmul q₁ q₃) q₉ (p11 , p21 , hq1 , hq2 , he , tt) refl ,
  lin env ((⊟ pmul q₄ q₆ , pmul q₀ (q₂ ⊟ q₃) ⊟ pzero) ∷ (⊟ pmul q₅ q₇ , pmul q₃ (q₀ ⊟ q₁) ⊟ pzero) ∷ (pmul q₄ q₆ , q₈) ∷ (pmul q₅ q₇ , q₈) ∷ (q₈ ⊞ q₈ , q₉) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₉) (pmul q₀ q₂ ⊟ pmul q₁ q₃) (p12 , p22 , hq1 , hq2 , he , tt) refl
  where
  env : ℕ → QExpr
  env = envR (xm ∷ xn ∷ ym ∷ yn ∷ Px ∷ Py ∷ ey ∷ ex ∷ e1 ∷ e0 ∷ [])

le4a : (a b c d : ℕ) → a ≤ a + b + c + d
le4a a b c d = ≤-trans (≤-+-r a b) (≤-trans (≤-+-r (a + b) c) (≤-+-r (a + b + c) d))
le4b : (a b c d : ℕ) → b ≤ a + b + c + d
le4b a b c d = ≤-trans (≤-+-l a b) (≤-trans (≤-+-r (a + b) c) (≤-+-r (a + b + c) d))
le4c : (a b c d : ℕ) → c ≤ a + b + c + d
le4c a b c d = ≤-trans (≤-+-l (a + b) c) (≤-+-r (a + b + c) d)
le4d : (a b c d : ℕ) → d ≤ a + b + c + d
le4d a b c d = ≤-+-l (a + b + c) d

rmul : RExpr → RExpr → RExpr
rmul x y = rexpr (λ n → qmul (seq x n) (seq y n)) cy
  where
  Bx Nx By Ny : ℕ
  Bx = fst (rbounded x)
  Nx = fst (snd (rbounded x))
  By = fst (rbounded y)
  Ny = fst (snd (rbounded y))
  cy : (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (qmul (seq x m) (seq y m)) (qmul (seq x n) (seq y n)) (qeps k))
  cy k = S , λ m n hm hn →
    mul-close (seq x m) (seq x n) (seq y m) (seq y n) (qofInt (pow2 Bx)) (qofInt (pow2 By)) (qeps (suc k + Bx)) (qeps (suc k + By))
      (qeps (suc k)) (qeps k)
      (qmul-abs-bound (seq x m) (qsub (seq y m) (seq y n)) (qofInt (pow2 Bx)) (qeps (suc k + Bx))
        (snd (snd (rbounded x)) m (≤-trans (le4a Nx Ny N1 N2) hm))
        (close-zero (seq y m) (seq y n) (qeps (suc k + Bx)) (snd (cauchy y (suc k + Bx)) m n (≤-trans (le4d Nx Ny N1 N2) hm) (≤-trans (le4d Nx Ny N1 N2) hn))))
      (qmul-abs-bound (seq y n) (qsub (seq x m) (seq x n)) (qofInt (pow2 By)) (qeps (suc k + By))
        (snd (snd (rbounded y)) n (≤-trans (le4b Nx Ny N1 N2) hn))
        (close-zero (seq x m) (seq x n) (qeps (suc k + By)) (snd (cauchy x (suc k + By)) m n (≤-trans (le4c Nx Ny N1 N2) hm) (≤-trans (le4c Nx Ny N1 N2) hn))))
      (qle-of-qEq (qmul (qofInt (pow2 Bx)) (qeps (suc k + Bx))) (qeps (suc k)) (qpow2-mul-eps Bx (suc k)))
      (qle-of-qEq (qmul (qofInt (pow2 By)) (qeps (suc k + By))) (qeps (suc k)) (qpow2-mul-eps By (suc k)))
      (halves k)
    where
    N1 N2 S : ℕ
    N1 = fst (cauchy x (suc k + By))
    N2 = fst (cauchy y (suc k + Bx))
    S = Nx + Ny + N1 + N2

rmul-respects : (x x' y y' : RExpr) → rEq x x' → rEq y y' → rEq (rmul x y) (rmul x' y')
rmul-respects x x' y y' hx hy k = S , λ n hn →
  mul-close (seq x n) (seq x' n) (seq y n) (seq y' n) (qofInt (pow2 Bx)) (qofInt (pow2 By)) (qeps (suc k + Bx)) (qeps (suc k + By))
    (qeps (suc k)) (qeps k)
    (qmul-abs-bound (seq x n) (qsub (seq y n) (seq y' n)) (qofInt (pow2 Bx)) (qeps (suc k + Bx))
      (snd (snd (rbounded x)) n (≤-trans (le4a Nx Ny N1 N2) hn))
      (close-zero (seq y n) (seq y' n) (qeps (suc k + Bx)) (snd (hy (suc k + Bx)) n (≤-trans (le4d Nx Ny N1 N2) hn))))
    (qmul-abs-bound (seq y' n) (qsub (seq x n) (seq x' n)) (qofInt (pow2 By)) (qeps (suc k + By))
      (snd (snd (rbounded y')) n (≤-trans (le4b Nx Ny N1 N2) hn))
      (close-zero (seq x n) (seq x' n) (qeps (suc k + By)) (snd (hx (suc k + By)) n (≤-trans (le4c Nx Ny N1 N2) hn))))
    (qle-of-qEq (qmul (qofInt (pow2 Bx)) (qeps (suc k + Bx))) (qeps (suc k)) (qpow2-mul-eps Bx (suc k)))
    (qle-of-qEq (qmul (qofInt (pow2 By)) (qeps (suc k + By))) (qeps (suc k)) (qpow2-mul-eps By (suc k)))
    (halves k)
  where
  Bx Nx By Ny N1 N2 S : ℕ
  Bx = fst (rbounded x)
  Nx = fst (snd (rbounded x))
  By = fst (rbounded y')
  Ny = fst (snd (rbounded y'))
  N1 = fst (hx (suc k + By))
  N2 = fst (hy (suc k + Bx))
  S = Nx + Ny + N1 + N2

rmul-comm : (x y : RExpr) → rEq (rmul x y) (rmul y x)
rmul-comm x y = rEq-of-seq (rmul x y) (rmul y x) (λ n → qmul-comm (seq x n) (seq y n))

rmul-assoc : (x y z : RExpr) → rEq (rmul (rmul x y) z) (rmul x (rmul y z))
rmul-assoc x y z = rEq-of-seq (rmul (rmul x y) z) (rmul x (rmul y z)) (λ n → qmul-assoc (seq x n) (seq y n) (seq z n))

rmul-one : (x : RExpr) → rEq (rmul x rone) x
rmul-one x = rEq-of-seq (rmul x rone) x (λ n → qmul-one (seq x n))

rone-mul : (x : RExpr) → rEq (rmul rone x) x
rone-mul x = rEq-of-seq (rmul rone x) x (λ n → qone-mul (seq x n))

rzero-mul : (x : RExpr) → rEq (rmul rzero x) rzero
rzero-mul x = rEq-of-seq (rmul rzero x) rzero (λ n → qzero-mul (seq x n))

rmul-zero : (x : RExpr) → rEq (rmul x rzero) rzero
rmul-zero x = rEq-of-seq (rmul x rzero) rzero (λ n → qmul-zero (seq x n))

rmul-add : (x y z : RExpr) → rEq (rmul x (radd y z)) (radd (rmul x y) (rmul x z))
rmul-add x y z = rEq-of-seq (rmul x (radd y z)) (radd (rmul x y) (rmul x z)) (λ n → qmul-add (seq x n) (seq y n) (seq z n))

radd-mul : (x y z : RExpr) → rEq (rmul (radd x y) z) (radd (rmul x z) (rmul y z))
radd-mul x y z = rEq-of-seq (rmul (radd x y) z) (radd (rmul x z) (rmul y z)) (λ n → qadd-mul (seq x n) (seq y n) (seq z n))

-- 0 ≉ 1: at precision 1, |0 − 1| ≤ 1/2 is refuted. Certificate: −1 = 2(ε₁ − 1) + (ε₀ − 2ε₁) + (1 − ε₀).
rzero-ne-one : ¬ rEq rzero rone
rzero-ne-one h = snd (to (qlt-iff-le-not-le qzero qone) qone-pos)
  (lin env ((⊟ q₀ , pzero ⊟ q₁) ∷ (q₀ ⊞ q₀ , q₂) ∷ (q₂ , q₁) ∷ []) (2 ∷ 1 ∷ 1 ∷ []) 0 0 q₁ pzero
    (snd (snd (h 1) (fst (h 1)) ≤-refl) , halves 0 , qle-refl qone , tt) refl)
  where
  env : ℕ → QExpr
  env = envR (qeps 1 ∷ qone ∷ qeps 0 ∷ [])

-- Pre-reals as a commutative ring up to rEq, with cancellation.
rcsr : CSR RExpr
rcsr = record
  { r = rEq ; r-refl = rEq-refl ; r-symm = λ {a} {b} → rEq-symm a b ; r-trans = λ {a} {b} {c} → rEq-trans a b c
  ; add = radd ; mul = rmul ; neg = rneg ; zer = rzero ; one = rone
  ; add-congr = λ {a} {a'} {b} {b'} → radd-respects a a' b b' ; mul-congr = λ {a} {a'} {b} {b'} → rmul-respects a a' b b'
  ; neg-congr = λ {a} {a'} → rneg-respects a a'
  ; add-comm = radd-comm ; add-assoc = radd-assoc ; zero-add = rzero-add
  ; mul-comm = rmul-comm ; mul-assoc = rmul-assoc ; one-mul = rone-mul ; zero-mul = rzero-mul ; mul-add = rmul-add
  ; neg-add = λ x y → rEq-of-seq (rneg (radd x y)) (radd (rneg x) (rneg y)) (λ n → CSR.neg-add qcsr (seq x n) (seq y n))
  ; neg-mul = λ x y → rEq-of-seq (rmul (rneg x) y) (rneg (rmul x y)) (λ n → CSR.neg-mul qcsr (seq x n) (seq y n))
  ; neg-neg = λ x → rEq-of-seq (rneg (rneg x)) x (λ n → CSR.neg-neg qcsr (seq x n))
  ; neg-zero = rEq-of-seq (rneg rzero) rzero (λ n → CSR.neg-zero qcsr) }

rcr : CR RExpr
rcr = record { csr = rcsr ; add-neg = radd-neg }

------------------------------------------------------------------------
-- Part 4: the order on pre-reals

-- x ≤ y: x_n − y_n ≤ ε_k eventually, for every k (with a computable N).
rle : RExpr → RExpr → Set
rle x y = (k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qsub (seq x n) (seq y n)) (qeps k))

-- x < y: y_n − x_n ≥ ε_k eventually, for some k — a positive separation with a witness.
rlt : RExpr → RExpr → Set
rlt x y = Σ ℕ (λ k → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qeps k) (qsub (seq y n) (seq x n))))

rapart : RExpr → RExpr → Set
rapart x y = rlt x y ⊎ rlt y x

rle-refl : (x : RExpr) → rle x x
rle-refl x k = 0 , λ n _ → lin (envR (seq x n ∷ qeps k ∷ [])) ((pzero , q₁) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₀) q₁ (qeps-nonneg k , tt) refl

rle-trans : (x y z : RExpr) → rle x y → rle y z → rle x z
rle-trans x y z hxy hyz k = (N1 + N2) , λ n hn →
  lin (envR (seq x n ∷ seq y n ∷ seq z n ∷ qeps (suc k) ∷ qeps k ∷ [])) ((q₀ ⊟ q₁ , q₃) ∷ (q₁ ⊟ q₂ , q₃) ∷ (q₃ ⊞ q₃ , q₄) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₂) q₄
    (snd (hxy (suc k)) n (≤-trans (≤-+-r N1 N2) hn) , snd (hyz (suc k)) n (≤-trans (≤-+-l N1 N2) hn) , halves k , tt) refl
  where
  N1 N2 : ℕ
  N1 = fst (hxy (suc k))
  N2 = fst (hyz (suc k))

rle-of-rEq : (x y : RExpr) → rEq x y → rle x y
rle-of-rEq x y h k = fst (h k) , λ n hn → fst (snd (h k) n hn)

rle-antisymm : (x y : RExpr) → rle x y → rle y x → rEq x y
rle-antisymm x y hxy hyx k = (N1 + N2) , λ n hn →
  snd (hxy k) n (≤-trans (≤-+-r N1 N2) hn) ,
  lin (envR (seq x n ∷ seq y n ∷ qeps k ∷ [])) ((q₁ ⊟ q₀ , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) (q₀ ⊟ q₁)
    (snd (hyx k) n (≤-trans (≤-+-l N1 N2) hn) , tt) refl
  where
  N1 N2 : ℕ
  N1 = fst (hxy k)
  N2 = fst (hyx k)

rle-respects : (x x' y y' : RExpr) → rEq x x' → rEq y y' → rle x y → rle x' y'
rle-respects x x' y y' hx hy h = rle-trans x' x y' (rle-of-rEq x' x (rEq-symm x x' hx)) (rle-trans x y y' h (rle-of-rEq y y' hy))

-- ε_k ≤ x − x is refuted (x − x cancels in the normal form).
rlt-irrefl : (x : RExpr) → ¬ rlt x x
rlt-irrefl x (k , N , h) = snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k))
  (lin (envR (seq x N ∷ qeps k ∷ [])) ((q₁ , q₀ ⊟ q₀) ∷ []) (1 ∷ []) 0 0 q₁ pzero (h N ≤-refl , tt) refl)

rle-of-rlt : (x y : RExpr) → rlt x y → rle x y
rle-of-rlt x y (k , N , hN) k' = N , λ n hn →
  lin (envR (seq x n ∷ seq y n ∷ qeps k ∷ qeps k' ∷ [])) ((pzero , q₃) ∷ (q₂ , q₁ ⊟ q₀) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (q₀ ⊟ q₁) q₃ (qeps-nonneg k' , hN n hn , qeps-nonneg k , tt) refl

rlt-respects : (x x' y y' : RExpr) → rEq x x' → rEq y y' → rlt x y → rlt x' y'
rlt-respects x x' y y' hx hy (k , N , hN) = suc k , (N + N1 + N2) , λ n hn →
  lin (envR (seq x n ∷ seq y n ∷ seq x' n ∷ seq y' n ∷ qeps k ∷ qeps (suc k) ∷ qeps (suc (suc k)) ∷ []))
    ((q₄ , q₁ ⊟ q₀) ∷ (q₁ ⊟ q₃ , q₆) ∷ (⊟ q₆ , q₀ ⊟ q₂) ∷ (q₅ ⊞ q₅ , q₄) ∷ (q₆ ⊞ q₆ , q₅) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
    q₅ (q₃ ⊟ q₂)
    (hN n (≤-trans (≤-+-r N N1) (≤-trans (≤-+-r (N + N1) N2) hn)) ,
     fst (snd (hy (suc (suc k))) n (≤-trans (≤-+-l (N + N1) N2) hn)) ,
     snd (snd (hx (suc (suc k))) n (≤-trans (≤-+-l N N1) (≤-trans (≤-+-r (N + N1) N2) hn))) ,
     halves k , halves (suc k) , tt) refl
  where
  N1 N2 : ℕ
  N1 = fst (hx (suc (suc k)))
  N2 = fst (hy (suc (suc k)))

rapart-symm : (x y : RExpr) → rapart x y → rapart y x
rapart-symm x y (inl h) = inr h
rapart-symm x y (inr h) = inl h

rapart-irrefl : (x : RExpr) → ¬ rapart x x
rapart-irrefl x (inl h) = rlt-irrefl x h
rapart-irrefl x (inr h) = rlt-irrefl x h

-- Positivity witness: ε_k ≤ x_n for all n ≥ N.
PosWitness : RExpr → ℕ → ℕ → Set
PosWitness x k N = (n : ℕ) → N ≤ n → qle (qeps k) (seq x n)

rlt-zero-iff : (x : RExpr) → rlt rzero x ↔ Σ ℕ (λ k → Σ ℕ (λ N → PosWitness x k N))
rlt-zero-iff x = mk↔
  (λ { (k , N , h) → k , N , λ n hn → lin (envR (seq x n ∷ qeps k ∷ [])) ((q₁ , q₀ ⊟ pzero) ∷ []) (1 ∷ []) 0 0 q₁ q₀ (h n hn , tt) refl })
  (λ { (k , N , h) → k , N , λ n hn → lin (envR (seq x n ∷ qeps k ∷ [])) ((q₁ , q₀) ∷ []) (1 ∷ []) 0 0 q₁ (q₀ ⊟ pzero) (h n hn , tt) refl })

qmul-le-mul-of-nonneg : (a b c : QExpr) → qle a b → qle qzero c → qle (qmul a c) (qmul b c)
qmul-le-mul-of-nonneg a b c h hc =
  lin env ((pzero , pmul (q₁ ⊟ q₀) q₂) ∷ []) (1 ∷ []) 0 0 (pmul q₀ q₂) (pmul q₁ q₂)
    (qmul-nonneg (qsub b a) c (lin env ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (h , tt) refl) hc , tt) refl
  where
  env : ℕ → QExpr
  env = envR (a ∷ b ∷ c ∷ [])

ne-zero-of-eps-le : (x : QExpr) (k : ℕ) → qle (qeps k) x → ¬ qEq x qzero
ne-zero-of-eps-le x k h h0 = snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k)) (qle-respects (qeps k) (qeps k) x qzero (qEq-refl (qeps k)) h0 h)

qinv'-nonneg-of-pos : (x : QExpr) → qlt qzero x → qle qzero (qinv' x)
qinv'-nonneg-of-pos x h with intEq-dec (num x) zeroI
... | yes e = ⊥-elim (ne-zero-of-intPos (num x) (to (qpos-iff x) h) e)
... | no h0 with intPos-dec (num x)
...   | yes hp = intLe-respects zeroI (imul zeroI (num x)) (den x) (imul (den x) oneI)
                   (intEq-symm (imul zeroI (num x)) zeroI (zero-imul (num x))) (intEq-symm (imul (den x) oneI) (den x) (imul-one (den x)))
                   (intNonneg-of-pos (den x) (den-pos x))
...   | no hp = ⊥-elim (hp (to (qpos-iff x) h))

-- ε_k ≤ x gives 0 ≤ 1/x ≤ 2^k. Certificate over monomials: P − i = (P − x·i·P) + (x·P·i − ε·P·i) + (ε·P·i − i).
qinv'-bound : (x : QExpr) (k : ℕ) → qle (qeps k) x → qle qzero (qinv' x) × qle (qinv' x) (qofInt (pow2 k))
qinv'-bound x k h = hi0 ,
  lin (envR (x ∷ i ∷ P ∷ qeps k ∷ []))
    ((pmul pone q₁ , pmul (pmul q₂ q₃) q₁) ∷ (pmul q₃ (pmul q₂ q₁) , pmul q₀ (pmul q₂ q₁)) ∷ (pmul (pmul q₀ q₁) q₂ , pmul pone q₂) ∷ [])
    (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₁ q₂ (hA , hB , hC , tt) refl
  where
  i P : QExpr
  i = qinv' x
  P = qofInt (pow2 k)
  hpos : qlt qzero x
  hpos = from (qlt-iff-le-not-le qzero x)
    (qle-trans qzero (qeps k) x (qeps-nonneg k) h , λ hle → snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k)) (qle-trans (qeps k) x qzero h hle))
  hi0 : qle qzero i
  hi0 = qinv'-nonneg-of-pos x hpos
  hc : qEq (qmul x i) qone
  hc = qmul-inv'-cancel x (ne-zero-of-eps-le x k h)
  hp : qle qzero P
  hp = qofInt-le zeroI (pow2 k) (pow2-nonneg k)
  hm : qEq (qmul P (qeps k)) qone
  hm = qEq-trans (qmul P (qeps k)) (qeps 0) qone (qpow2-mul-eps k 0) qeps-zero
  hA : qle (qmul qone i) (qmul (qmul P (qeps k)) i)
  hA = qle-of-qEq (qmul qone i) (qmul (qmul P (qeps k)) i)
         (qEq-symm (qmul (qmul P (qeps k)) i) (qmul qone i) (qmul-respects (qmul P (qeps k)) qone i i hm (qEq-refl i)))
  hB : qle (qmul (qeps k) (qmul P i)) (qmul x (qmul P i))
  hB = qmul-le-mul-of-nonneg (qeps k) x (qmul P i) h (qmul-nonneg P i hp hi0)
  hC : qle (qmul (qmul x i) P) (qmul qone P)
  hC = qle-of-qEq (qmul (qmul x i) P) (qmul qone P) (qmul-respects (qmul x i) qone P P hc (qEq-refl P))

------------------------------------------------------------------------
-- Part 5: the reciprocal of a positive pre-real

open Norm qcsr using () renaming (eq-of-norm to qring)

-- Reciprocal of a positive pre-real, termwise (qinv'), given a positivity witness.
rinvPos : (x : RExpr) (k N : ℕ) → PosWitness x k N → RExpr
rinvPos x k N hw = rexpr (λ n → qinv' (seq x n)) cy
  where
  P : QExpr
  P = qofInt (pow2 k)
  cy : (k' : ℕ) → Σ ℕ (λ M → (m n : ℕ) → M ≤ m → M ≤ n → qclose (qinv' (seq x m)) (qinv' (seq x n)) (qeps k'))
  cy k' = (N + Nc) , λ m n hm hn → step m n (≤-trans (≤-+-r N Nc) hm) (≤-trans (≤-+-r N Nc) hn) (≤-trans (≤-+-l N Nc) hm) (≤-trans (≤-+-l N Nc) hn)
    where
    K Nc : ℕ
    K = k' + (k + k)
    Nc = fst (cauchy x K)
    hE : qEq (qmul (qeps K) (qmul P P)) (qeps k')
    hE = qEq-trans (qmul (qeps K) (qmul P P)) (qmul P (qmul P (qeps K))) (qeps k')
           (qring (envR (qeps K ∷ P ∷ [])) (pmul q₀ (pmul q₁ q₁)) (pmul q₁ (pmul q₁ q₀)) refl)
           (qEq-trans (qmul P (qmul P (qeps K))) (qmul P (qeps (k' + k))) (qeps k')
             (qmul-respects P P (qmul P (qeps K)) (qeps (k' + k)) (qEq-refl P)
               (subst (λ t → qEq (qmul P (qeps t)) (qeps (k' + k))) (+-assoc k' k k) (qpow2-mul-eps k (k' + k))))
             (qpow2-mul-eps k k'))
    step : (m n : ℕ) → N ≤ m → N ≤ n → Nc ≤ m → Nc ≤ n → qclose (qinv' (seq x m)) (qinv' (seq x n)) (qeps k')
    step m n hmN hnN hmC hnC =
      lin env ((pmul q₄ (pmul q₅ q₅) , q₆) ∷ (pmul (q₁ ⊟ q₀) (pmul q₂ q₃) ⊟ pzero , pmul q₄ (pmul q₅ q₅)) ∷
               (q₂ , pmul q₂ (pmul q₁ q₃)) ∷ (pmul q₃ (pmul q₀ q₂) , q₃) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₂ ⊟ q₃) q₆
        (hEle , fst hprod , qle-of-qEq im (qmul im (qmul xn iN)) e1 , qle-of-qEq (qmul iN (qmul xm im)) iN (qEq-symm iN (qmul iN (qmul xm im)) e2) , tt) refl ,
      lin env ((pmul q₄ (pmul q₅ q₅) , q₆) ∷ (⊟ pmul q₄ (pmul q₅ q₅) , pmul (q₁ ⊟ q₀) (pmul q₂ q₃) ⊟ pzero) ∷
               (pmul q₂ (pmul q₁ q₃) , q₂) ∷ (q₃ , pmul q₃ (pmul q₀ q₂)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₆) (q₂ ⊟ q₃)
        (hEle , snd hprod , qle-of-qEq (qmul im (qmul xn iN)) im (qEq-symm im (qmul im (qmul xn iN)) e1) , qle-of-qEq iN (qmul iN (qmul xm im)) e2 , tt) refl
      where
      xm xn im iN : QExpr
      xm = seq x m
      xn = seq x n
      im = qinv' xm
      iN = qinv' xn
      env : ℕ → QExpr
      env = envR (xm ∷ xn ∷ im ∷ iN ∷ qeps K ∷ P ∷ qeps k' ∷ [])
      bm = qinv'-bound xm k (hw m hmN)
      bn = qinv'-bound xn k (hw n hnN)
      hcm : qEq (qmul xm im) qone
      hcm = qmul-inv'-cancel xm (ne-zero-of-eps-le xm k (hw m hmN))
      hcn : qEq (qmul xn iN) qone
      hcn = qmul-inv'-cancel xn (ne-zero-of-eps-le xn k (hw n hnN))
      e1 : qEq im (qmul im (qmul xn iN))
      e1 = qEq-symm (qmul im (qmul xn iN)) im
             (qEq-trans (qmul im (qmul xn iN)) (qmul im qone) im (qmul-respects im im (qmul xn iN) qone (qEq-refl im) hcn) (qmul-one im))
      e2 : qEq iN (qmul iN (qmul xm im))
      e2 = qEq-symm (qmul iN (qmul xm im)) iN
             (qEq-trans (qmul iN (qmul xm im)) (qmul iN qone) iN (qmul-respects iN iN (qmul xm im) qone (qEq-refl iN) hcm) (qmul-one iN))
      cl : (i : QExpr) → qle qzero i → qle i P → qclose i qzero P
      cl i h0 h1 =
        lin (envR (i ∷ P ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ pzero) q₁ (h1 , tt) refl ,
        lin (envR (i ∷ P ∷ [])) ((pzero , q₀) ∷ (q₀ , q₁) ∷ []) (2 ∷ 1 ∷ []) 0 0 (⊟ q₁) (q₀ ⊟ pzero) (h0 , h1 , tt) refl
      hP : qclose (qmul im iN) qzero (qmul P P)
      hP = qmul-abs-bound im iN P P (cl im (fst bm) (snd bm)) (cl iN (fst bn) (snd bn))
      dd = snd (cauchy x K) m n hmC hnC
      hD : qclose (qsub xn xm) qzero (qeps K)
      hD = lin (envR (xm ∷ xn ∷ qeps K ∷ [])) ((⊟ q₂ , q₀ ⊟ q₁) ∷ []) (1 ∷ []) 0 0 ((q₁ ⊟ q₀) ⊟ pzero) q₂ (snd dd , tt) refl ,
           lin (envR (xm ∷ xn ∷ qeps K ∷ [])) ((q₀ ⊟ q₁ , q₂) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) ((q₁ ⊟ q₀) ⊟ pzero) (fst dd , tt) refl
      hprod : qclose (qmul (qsub xn xm) (qmul im iN)) qzero (qmul (qeps K) (qmul P P))
      hprod = qmul-abs-bound (qsub xn xm) (qmul im iN) (qeps K) (qmul P P) hD hP
      hEle : qle (qmul (qeps K) (qmul P P)) (qeps k')
      hEle = qle-of-qEq (qmul (qeps K) (qmul P P)) (qeps k') hE

-- The reciprocal cancels: x · (1/x) ≈ 1.
rinvPos-mul : (x : RExpr) (k N : ℕ) (hw : PosWitness x k N) → rEq (rmul x (rinvPos x k N hw)) rone
rinvPos-mul x k N hw k' = N , λ n hn →
  qclose-respects qone (qmul (seq x n) (qinv' (seq x n))) qone qone (qeps k') (qeps k')
    (qEq-symm (qmul (seq x n) (qinv' (seq x n))) qone (qmul-inv'-cancel (seq x n) (ne-zero-of-eps-le (seq x n) k (hw n hn))))
    (qEq-refl qone) (qEq-refl (qeps k')) (qclose-refl qone (qeps k') (qeps-nonneg k'))
