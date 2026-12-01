-- VR.Numbers.ZExp — exp on VR's operational reals: the series and its terms. Twin of ../ZTL/lean/ZExp.lean (part 1,
-- 2026-11-27; the curator: «сначала части, целое в конце»). Under VR/ by the layer rule. --safe --without-K.
-- Part 1: qnat, scale, the terms t_k(x) = x^k/k! and the partial sums S x n, t_{k+1}·(k+1) = t_k·x, monotone sums,
-- the halving of terms past 2x ≤ k + 1. (Lean's rat_linarith steps are written out with the order lemmas below.)
module VR.Numbers.ZExp where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; subst; +-assoc)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.Integers using (iadd)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.IntegersOrd using (pow2; pow2-succ; pow2-nonneg)
open import VR.Numbers.RealsOp using (qmul-nonneg; qinv'-nonneg-of-pos; qsub; qclose; qeps; qeps-nonneg; qeps-le-add;
  qeps-zero; qeps-succ-add; qpow2-mul-eps; qofInt-le; qexpr-bound; RExpr; rexpr; qclose-symm; qmul-abs-bound;
  seq; cauchy; rofQ; rle; rbounded; qclose-trans; qclose-mono)

open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open CRN qcr using (numeral; eq-of-normC; numeral-add)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
-- `lin` is our rat_linarith: a linear certificate (found by tools/lincert.py, checked here by normalisation + refl)

-- ── order helpers (the rat_linarith steps, by hand) ─────────────────────────
qle-add-left : (x y z : QExpr) → qle x y → qle (qadd z x) (qadd z y)
qle-add-left x y z h = qle-respects (qadd x z) (qadd z x) (qadd y z) (qadd z y) (qadd-comm x z) (qadd-comm y z) (qle-add-right x y z h)

qadd-le-add : {a b c d : QExpr} → qle a b → qle c d → qle (qadd a c) (qadd b d)
qadd-le-add {a} {b} {c} {d} h1 h2 = qle-trans (qadd a c) (qadd b c) (qadd b d) (qle-add-right a b c h1) (qle-add-left c d b h2)

qle-step : (x t : QExpr) → qle qzero t → qle x (qadd x t)
qle-step x t h = qle-respects (qadd x qzero) x (qadd x t) (qadd x t) (qadd-zero x) (qEq-refl (qadd x t)) (qle-add-left qzero t x h)

-- ── naturals ────────────────────────────────────────────────────────────────
qnat : ℕ → QExpr
qnat = numeral

qnat-succ : (n : ℕ) → qEq (qnat (suc n)) (qadd (qnat n) qone)
qnat-succ n = qadd-comm qone (qnat n)

qnat-nonneg : (n : ℕ) → qle qzero (qnat n)
qnat-nonneg zero = qle-refl qzero
qnat-nonneg (suc n) = qle-trans qzero qone (qnat (suc n)) (qle-of-qlt qzero qone qone-pos)
  (qle-respects (qadd qone qzero) qone (qnat (suc n)) (qnat (suc n)) (qadd-zero qone) (qEq-refl (qnat (suc n)))
    (qle-add-left qzero (qnat n) qone (qnat-nonneg n)))

qnat-succ-pos : (n : ℕ) → qlt qzero (qnat (suc n))
qnat-succ-pos n = qadd-pos-of-pos-of-nonneg qone (qnat n) qone-pos (qnat-nonneg n)

qnat-ne-zero : (n : ℕ) → ¬ qEq (qnat (suc n)) qzero
qnat-ne-zero n h = qlt-irrefl qzero (qlt-respects qzero qzero (qnat (suc n)) qzero (qEq-refl qzero) h (qnat-succ-pos n))

qnat-mono : {m n : ℕ} → m ≤ n → qle (qnat m) (qnat n)
qnat-mono {zero} {n} _ = qnat-nonneg n
qnat-mono {suc m} {suc n} (s≤s h) = qle-add-left (qnat m) (qnat n) qone (qnat-mono h)

-- x ≤ y, d ≥ 0 ⇒ x·d ≤ y·d ;  y ≤ z, c ≥ 0 ⇒ c·y ≤ c·z
scale : {x y d : QExpr} → qle x y → qle qzero d → qle (qmul x d) (qmul y d)
scale {x} {y} {d} h hd = VR.Numbers.RealsOp.qmul-le-mul-of-nonneg x y d h hd

scale-l : {y z c : QExpr} → qle y z → qle qzero c → qle (qmul c y) (qmul c z)
scale-l {y} {z} {c} h hc = qle-respects (qmul y c) (qmul c y) (qmul z c) (qmul c z) (qmul-comm y c) (qmul-comm z c) (scale {y} {z} {c} h hc)

-- ── the series ──────────────────────────────────────────────────────────────
tm : QExpr → ℕ → QExpr
tm x zero = qone
tm x (suc k) = qmul (qmul (tm x k) x) (qinv' (qnat (suc k)))

S : QExpr → ℕ → QExpr
S x zero = qzero
S x (suc n) = qadd (S x n) (tm x n)

tm-succ : (x : QExpr) (k : ℕ) → qEq (qmul (qnat (suc k)) (tm x (suc k))) (qmul (tm x k) x)
tm-succ x k = qEq-trans (qmul (qnat (suc k)) (tm x (suc k))) M (qmul (tm x k) x) e (qEq-trans M (qmul (qmul (tm x k) x) qone) (qmul (tm x k) x)
  (qmul-respects (qmul (tm x k) x) (qmul (tm x k) x) (qmul (qnat (suc k)) (qinv' (qnat (suc k)))) qone (qEq-refl (qmul (tm x k) x)) hc) (qmul-one (qmul (tm x k) x)))
  where
  M = qmul (qmul (tm x k) x) (qmul (qnat (suc k)) (qinv' (qnat (suc k))))
  hc : qEq (qmul (qnat (suc k)) (qinv' (qnat (suc k)))) qone
  hc = qmul-inv'-cancel (qnat (suc k)) (qnat-ne-zero k)
  e : qEq (qmul (qnat (suc k)) (qmul (qmul (tm x k) x) (qinv' (qnat (suc k)))))
          (qmul (qmul (tm x k) x) (qmul (qnat (suc k)) (qinv' (qnat (suc k)))))
  e = eq-of-normC (envOf qzero (qnat (suc k) ∷ tm x k ∷ x ∷ qinv' (qnat (suc k)) ∷ []))
        (pmul (atom 0) (pmul (pmul (atom 1) (atom 2)) (atom 3))) (pmul (pmul (atom 1) (atom 2)) (pmul (atom 0) (atom 3))) refl

tm-nonneg : {x : QExpr} → qle qzero x → (k : ℕ) → qle qzero (tm x k)
tm-nonneg hx zero = qle-of-qlt qzero qone qone-pos
tm-nonneg {x} hx (suc k) = qmul-nonneg (qmul (tm x k) x) (qinv' (qnat (suc k))) (qmul-nonneg (tm x k) x (tm-nonneg hx k) hx)
  (qinv'-nonneg-of-pos (qnat (suc k)) (qnat-succ-pos k))

S-mono : {x : QExpr} → qle qzero x → (n j : ℕ) → qle (S x n) (S x (n + j))
S-mono {x} hx n zero rewrite Prelude.Nat.+-zero n = qle-refl (S x n)
S-mono {x} hx n (suc j) rewrite Prelude.Nat.+-suc n j =
  qle-trans (S x n) (S x (n + j)) (S x (suc (n + j))) (S-mono hx n j) (qle-step (S x (n + j)) (tm x (n + j)) (tm-nonneg hx (n + j)))

-- c > 0 and c·a ≤ c·b ⇒ a ≤ b
le-cancel : (c a b : QExpr) → qlt qzero c → qle (qmul c a) (qmul c b) → qle a b
le-cancel c a b hc h =
  qle-respects (qmul i (qmul c a)) a (qmul i (qmul c b)) b (back a) (back b) (scale-l {qmul c a} {qmul c b} {i} h hi)
  where
  i = qinv' c
  hi : qle qzero i
  hi = qinv'-nonneg-of-pos c hc
  hne : ¬ qEq c qzero
  hne e = qlt-irrefl qzero (qlt-respects qzero qzero c qzero (qEq-refl qzero) e hc)
  back : (y : QExpr) → qEq (qmul i (qmul c y)) y
  back y = qEq-trans (qmul i (qmul c y)) (qmul (qmul c i) y) y
             (eq-of-normC (envOf qzero (i ∷ c ∷ y ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (pmul (atom 1) (atom 0)) (atom 2)) refl)
             (qEq-trans (qmul (qmul c i) y) (qmul qone y) y (qmul-respects (qmul c i) qone y y (qmul-inv'-cancel c hne) (qEq-refl y)) (qone-mul y))

-- past 2x ≤ k + 1 each term is at most half the one before
tm-half : {x : QExpr} → qle qzero x → {k : ℕ} → qle (qadd x x) (qnat (suc k)) → qle (qadd (tm x (suc k)) (tm x (suc k))) (tm x k)
tm-half {x} hx {k} hk = le-cancel (qnat (suc k)) T2 (tm x k) (qnat-succ-pos k) chain
  where
  N = qnat (suc k) ; t1 = tm x (suc k) ; t0 = tm x k
  T2 = qadd t1 t1
  eA : qEq (qmul N T2) (qmul t0 (qadd x x))
  eA = qEq-trans (qmul N T2) (qadd (qmul N t1) (qmul N t1)) (qmul t0 (qadd x x)) (qmul-add N t1 t1)
         (qEq-trans (qadd (qmul N t1) (qmul N t1)) (qadd (qmul t0 x) (qmul t0 x)) (qmul t0 (qadd x x))
           (qadd-respects (qmul N t1) (qmul t0 x) (qmul N t1) (qmul t0 x) (tm-succ x k) (tm-succ x k))
           (qEq-symm (qmul t0 (qadd x x)) (qadd (qmul t0 x) (qmul t0 x)) (qmul-add t0 x x)))
  chain : qle (qmul N T2) (qmul N t0)
  chain = qle-respects (qmul t0 (qadd x x)) (qmul N T2) (qmul t0 N) (qmul N t0)
            (qEq-symm (qmul N T2) (qmul t0 (qadd x x)) eA) (qmul-comm t0 N)
            (scale-l {qadd x x} {N} {t0} hk (tm-nonneg hx k))

Good : QExpr → ℕ → Set
Good x K = qle (qadd x x) (qnat (suc K))

good-mono : {x : QExpr} {K n : ℕ} → Good x K → K ≤ n → Good x n
good-mono {x} {K} {n} h hn = qle-trans (qadd x x) (qnat (suc K)) (qnat (suc n)) h (qnat-mono (s≤s hn))

≤-+r : (n j : ℕ) → n ≤ n + j
≤-+r zero j = z≤n
≤-+r (suc n) j = s≤s (≤-+r n j)

-- the tail, telescoped: S_{n+j} + 2·t_{n+j} ≤ S_n + 2·t_n once good
tail-tele : {x : QExpr} → qle qzero x → {n : ℕ} → Good x n → (j : ℕ) →
  qle (qadd (S x (n + j)) (qadd (tm x (n + j)) (tm x (n + j)))) (qadd (S x n) (qadd (tm x n) (tm x n)))
tail-tele {x} hx {n} hg zero rewrite Prelude.Nat.+-zero n = qle-refl (qadd (S x n) (qadd (tm x n) (tm x n)))
tail-tele {x} hx {n} hg (suc j) rewrite Prelude.Nat.+-suc n j =
  qle-trans L M R step (tail-tele {x} hx {n} hg j)
  where
  a = S x (n + j) ; t = tm x (n + j) ; u = tm x (suc (n + j))
  L = qadd (qadd a t) (qadd u u)
  M = qadd a (qadd t t)
  R = qadd (S x n) (qadd (tm x n) (tm x n))
  hh : qle (qadd u u) t
  hh = tm-half {x} hx {n + j} (good-mono {x} {n} {n + j} hg (≤-+r n j))
  step : qle L M
  step = qle-respects (qadd (qadd a t) (qadd u u)) L (qadd (qadd a t) t) M (qEq-refl L)
           (eq-of-normC (envOf qzero (a ∷ t ∷ [])) (padd (padd (atom 0) (atom 1)) (atom 1)) (padd (atom 0) (padd (atom 1) (atom 1))) refl)
           (qle-add-left (qadd u u) t (qadd a t) hh)

-- ── part 3: geometric decay, the modulus, Cauchy ────────────────────────────
-- 2^j · t_{n+j} ≤ t_n once good
tm-decay : {x : QExpr} → qle qzero x → {n : ℕ} → Good x n → (j : ℕ) →
  qle (qmul (qofInt (pow2 j)) (tm x (n + j))) (tm x n)
tm-decay {x} hx {n} hg zero rewrite Prelude.Nat.+-zero n = qle-of-qEq (qmul qone (tm x n)) (tm x n) (qone-mul (tm x n))
tm-decay {x} hx {n} hg (suc j) rewrite Prelude.Nat.+-suc n j =
  qle-trans L (qmul P t) (tm x n) step (tm-decay {x} hx {n} hg j)
  where
  P = qofInt (pow2 j) ; t = tm x (n + j) ; u = tm x (suc (n + j))
  L = qmul (qofInt (pow2 (suc j))) u
  hP : qle qzero P
  hP = qofInt-le zeroI (pow2 j) (pow2-nonneg j)
  hp : qEq (qofInt (pow2 (suc j))) (qadd P P)
  hp = qEq-trans (qofInt (pow2 (suc j))) (qofInt (iadd (pow2 j) (pow2 j))) (qadd P P)
         (qofInt-respects (pow2 (suc j)) (iadd (pow2 j) (pow2 j)) (pow2-succ j)) (qofInt-add (pow2 j) (pow2 j))
  e : qEq L (qmul P (qadd u u))
  e = qEq-trans L (qmul (qadd P P) u) (qmul P (qadd u u)) (qmul-respects (qofInt (pow2 (suc j))) (qadd P P) u u hp (qEq-refl u))
        (eq-of-normC (envOf qzero (P ∷ u ∷ [])) (pmul (padd (atom 0) (atom 0)) (atom 1)) (pmul (atom 0) (padd (atom 1) (atom 1))) refl)
  hh : qle (qadd u u) t
  hh = tm-half {x} hx {n + j} (good-mono {x} {n} {n + j} hg (≤-+r n j))
  step : qle L (qmul P t)
  step = qle-respects (qmul P (qadd u u)) L (qmul P t) (qmul P t) (qEq-symm L (qmul P (qadd u u)) e) (qEq-refl (qmul P t))
           (scale-l {qadd u u} {t} {P} hh hP)

-- m ≤ n as a witnessed difference; totality
le-ex : {m n : ℕ} → m ≤ n → Σ ℕ (λ k → n ≡ m + k)
le-ex {zero} {n} z≤n = n , refl
le-ex (s≤s h) with le-ex h
... | k , e = k , cong suc e

≤-total : (m n : ℕ) → (m ≤ n) ⊎ (n ≤ m)
≤-total zero n = inl z≤n
≤-total (suc m) zero = inr z≤n
≤-total (suc m) (suc n) with ≤-total m n
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

qnat-add : (a b : ℕ) → qEq (qnat (a + b)) (qadd (qnat a) (qnat b))
qnat-add = numeral-add

-- 2^B as a natural, and qofInt (pow2 B) as that numeral
npow2 : ℕ → ℕ
npow2 zero = suc zero
npow2 (suc b) = npow2 b + npow2 b

pow2-qnat : (B : ℕ) → qEq (qofInt (pow2 B)) (qnat (npow2 B))
pow2-qnat zero = qEq-symm (qadd qone qzero) qone (qadd-zero qone)
pow2-qnat (suc B) =
  qEq-trans (qofInt (pow2 (suc B))) (qofInt (iadd p p)) (qnat (M + M)) (qofInt-respects (pow2 (suc B)) (iadd p p) (pow2-succ B))
    (qEq-trans (qofInt (iadd p p)) (qadd (qofInt p) (qofInt p)) (qnat (M + M)) (qofInt-add p p)
      (qEq-trans (qadd (qofInt p) (qofInt p)) (qadd (qnat M) (qnat M)) (qnat (M + M))
        (qadd-respects (qofInt p) (qnat M) (qofInt p) (qnat M) (pow2-qnat B) (pow2-qnat B))
        (qEq-symm (qnat (M + M)) (qadd (qnat M) (qnat M)) (qnat-add M M))))
  where
  p = pow2 B ; M = npow2 B

sub0 : (y : QExpr) → qEq (qsub y qzero) y
sub0 y = eq-of-normC (envOf qzero (y ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl

-- every rational is below a natural (Lean's exists_nat_bound, upper side)
nat-above : (x : QExpr) → Σ ℕ (λ M → qle x (qnat M))
nat-above x = npow2 B , qle-respects (qsub x qzero) x (qofInt (pow2 B)) (qnat (npow2 B)) (sub0 x) (pow2-qnat B)
                          (fst (snd (qexpr-bound x)))
  where
  B = fst (qexpr-bound x)

good-exists : (x : QExpr) → Σ ℕ (Good x)
good-exists x = (M + M) ,
  qle-trans (qadd x x) (qadd (qnat M) (qnat M)) (qnat (suc (M + M))) (qadd-le-add {x} {qnat M} {x} {qnat M} h h)
    (qle-trans (qadd (qnat M) (qnat M)) (qnat (M + M)) (qnat (suc (M + M)))
      (qle-of-qEq (qadd (qnat M) (qnat M)) (qnat (M + M)) (qEq-symm (qnat (M + M)) (qadd (qnat M) (qnat M)) (qnat-add M M)))
      (qnat-mono {M + M} {suc (M + M)} ≤-suc))
  where
  M = fst (nat-above x) ; h = snd (nat-above x)

-- twice a term is eventually below any precision
tm-small : {x : QExpr} → qle qzero x → {K : ℕ} → Good x K → (k : ℕ) →
  Σ ℕ (λ N → (K ≤ N) × ((n : ℕ) → N ≤ n → qle (qadd (tm x n) (tm x n)) (qeps k)))
tm-small {x} hx {K} hg k = (K + (suc k + C)) , (≤-+r K (suc k + C) , go)
  where
  C = fst (qexpr-bound (tm x K))
  PC = qofInt (pow2 C)
  hC : qle (tm x K) PC
  hC = qle-respects (qsub (tm x K) qzero) (tm x K) PC PC (sub0 (tm x K)) (qEq-refl PC) (fst (snd (qexpr-bound (tm x K))))
  hPC : qle qzero PC
  hPC = qofInt-le zeroI (pow2 C) (pow2-nonneg C)
  at : (r : ℕ) → qle (qadd (tm x (K + ((suc k + C) + r))) (tm x (K + ((suc k + C) + r)))) (qeps k)
  at r = qle-respects (qadd t t) (qadd t t) (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qEq-refl (qadd t t)) (qeps-succ-add k)
           (qadd-le-add {t} {qeps (suc k)} {t} {qeps (suc k)} ht ht)
    where
    D = (suc k + C) + r
    t = tm x (K + D) ; PD = qofInt (pow2 D) ; ε = qeps D
    heD : qle qzero ε
    heD = qeps-nonneg D
    f1 : qle (qmul (qmul PD t) ε) (qmul (tm x K) ε)
    f1 = scale {qmul PD t} {tm x K} {ε} (tm-decay {x} hx {K} hg D) heD
    f2 : qle (qmul (tm x K) ε) (qmul PC ε)
    f2 = scale {tm x K} {PC} {ε} hC heD
    f3 : qle (qmul PC ε) (qmul PC (qeps (suc k + C)))
    f3 = scale-l {ε} {qeps (suc k + C)} {PC} (qeps-le-add (suc k + C) r) hPC
    lhs : qEq (qmul (qmul PD t) ε) t
    lhs = qEq-trans (qmul (qmul PD t) ε) (qmul t (qmul PD ε)) t
            (eq-of-normC (envOf qzero (PD ∷ t ∷ ε ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl)
            (qEq-trans (qmul t (qmul PD ε)) (qmul t qone) t
              (qmul-respects t t (qmul PD ε) qone (qEq-refl t) (qEq-trans (qmul PD ε) (qeps 0) qone (qpow2-mul-eps D 0) qeps-zero))
              (qmul-one t))
    ht : qle t (qeps (suc k))
    ht = qle-respects (qmul (qmul PD t) ε) t (qmul PC (qeps (suc k + C))) (qeps (suc k)) lhs (qpow2-mul-eps C (suc k))
           (qle-trans (qmul (qmul PD t) ε) (qmul (tm x K) ε) (qmul PC (qeps (suc k + C))) f1
             (qle-trans (qmul (tm x K) ε) (qmul PC ε) (qmul PC (qeps (suc k + C))) f2 f3))
  go : (n : ℕ) → K + (suc k + C) ≤ n → qle (qadd (tm x n) (tm x n)) (qeps k)
  go n hn with le-ex hn
  ... | r , e = subst (λ m → qle (qadd (tm x m) (tm x m)) (qeps k)) (sym (trans e (+-assoc K (suc k + C) r))) (at r)

-- a ≤ b + e and b ≤ a + e make a, b e-close
close-of : {a b e : QExpr} → qle a (qadd b e) → qle b (qadd a e) → qclose a b e
close-of {a} {b} {e} h1 h2 =
  qle-respects (qadd a (qneg b)) (qadd a (qneg b)) (qadd (qadd b e) (qneg b)) e (qEq-refl (qadd a (qneg b)))
    (eq-of-normC (envOf qzero (b ∷ e ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) refl)
    (qle-add-right a (qadd b e) (qneg b) h1) ,
  qle-respects (qadd b (qadd (qneg b) (qneg e))) (qneg e) (qadd (qadd a e) (qadd (qneg b) (qneg e))) (qadd a (qneg b))
    (eq-of-normC (envOf qzero (b ∷ e ∷ [])) (padd (atom 0) (padd (pneg (atom 0)) (pneg (atom 1)))) (pneg (atom 1)) refl)
    (eq-of-normC (envOf qzero (a ∷ b ∷ e ∷ [])) (padd (padd (atom 0) (atom 2)) (padd (pneg (atom 1)) (pneg (atom 2))))
                 (padd (atom 0) (pneg (atom 1))) refl)
    (qle-add-right b (qadd a e) (qadd (qneg b) (qneg e)) h2)

-- the partial sums of a non-negative argument are Cauchy, with the modulus tm-small gives
S-cauchy : {x : QExpr} → qle qzero x → (k : ℕ) →
  Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (S x m) (S x n) (qeps k))
S-cauchy {x} hx k = N , close
  where
  K = fst (good-exists x)
  hg : Good x K
  hg = snd (good-exists x)
  N = fst (tm-small {x} hx {K} hg k)
  hKN : K ≤ N
  hKN = fst (snd (tm-small {x} hx {K} hg k))
  hN : (n : ℕ) → N ≤ n → qle (qadd (tm x n) (tm x n)) (qeps k)
  hN = snd (snd (tm-small {x} hx {K} hg k))
  ε = qeps k
  he : qle qzero ε
  he = qeps-nonneg k
  up : (a j : ℕ) → N ≤ a → qle (S x (a + j)) (qadd (S x a) ε)
  up a j ha =
    qle-trans (S x (a + j)) (qadd (S x (a + j)) (qadd t t)) (qadd (S x a) ε) (qle-step (S x (a + j)) (qadd t t) t2)
      (qle-trans (qadd (S x (a + j)) (qadd t t)) (qadd (S x a) (qadd ta ta)) (qadd (S x a) ε)
        (tail-tele {x} hx {a} g j) (qle-add-left (qadd ta ta) ε (S x a) (hN a ha)))
    where
    t = tm x (a + j) ; ta = tm x a
    g : Good x a
    g = good-mono {x} {K} {a} hg (≤-trans hKN ha)
    t2 : qle qzero (qadd t t)
    t2 = qle-respects (qadd qzero qzero) qzero (qadd t t) (qadd t t) (qadd-zero qzero) (qEq-refl (qadd t t))
           (qadd-le-add {qzero} {t} {qzero} {t} (tm-nonneg {x} hx (a + j)) (tm-nonneg {x} hx (a + j)))
  key : (a b : ℕ) → N ≤ a → a ≤ b → qle (S x a) (qadd (S x b) ε) × qle (S x b) (qadd (S x a) ε)
  key a b ha hab with le-ex hab
  ... | j , refl = qle-trans (S x a) (S x (a + j)) (qadd (S x (a + j)) ε) (S-mono hx a j) (qle-step (S x (a + j)) ε he) , up a j ha
  close : (m n : ℕ) → N ≤ m → N ≤ n → qclose (S x m) (S x n) ε
  close m n hm hn with ≤-total m n
  ... | inl h = close-of {S x m} {S x n} {ε} (fst (key m n hm h)) (snd (key m n hm h))
  ... | inr h = close-of {S x m} {S x n} {ε} (snd (key n m hn h)) (fst (key n m hn h))

-- exp x for x ≥ 0: the series, as an operational real of VR
rexpPos : (x : QExpr) → qle qzero x → RExpr
rexpPos x hx = rexpr (S x) (S-cauchy hx)

-- ── part 4: negative arguments, E(x) = 1 / E(−x) ────────────────────────────
S-ge-one : {y : QExpr} → qle qzero y → (n : ℕ) → qle qone (S y (suc n))
S-ge-one {y} hy n = qle-respects (qadd qzero qone) qone (S y (suc n)) (S y (suc n)) (qzero-add qone) (qEq-refl (S y (suc n)))
                      (S-mono hy (suc zero) n)

S-ge-one' : {y : QExpr} → qle qzero y → {m : ℕ} → suc zero ≤ m → qle qone (S y m)
S-ge-one' {y} hy {suc n} (s≤s z≤n) = S-ge-one hy n

-- a ≥ 1: its inverse lies in [0, 1] and cancels it
inv-facts : {a : QExpr} → qle qone a → qle qzero (qinv' a) × (qle (qinv' a) qone × qEq (qmul a (qinv' a)) qone)
inv-facts {a} ha = h0 , (h1 , hc)
  where
  hp : qlt qzero a
  hp = from (qlt-iff-le-not-le qzero a)
         (qle-trans qzero qone a (qle-of-qlt qzero qone qone-pos) ha ,
          λ h → snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (qle-trans qone a qzero ha h))
  hne : ¬ qEq a qzero
  hne e = qlt-irrefl qzero (qlt-respects qzero qzero a qzero (qEq-refl qzero) e hp)
  h0 : qle qzero (qinv' a)
  h0 = qinv'-nonneg-of-pos a hp
  hc : qEq (qmul a (qinv' a)) qone
  hc = qmul-inv'-cancel a hne
  h1 : qle (qinv' a) qone
  h1 = qle-respects (qmul qone (qinv' a)) (qinv' a) (qmul a (qinv' a)) qone (qone-mul (qinv' a)) hc
         (scale {qone} {a} {qinv' a} ha h0)

-- on [1, ∞) the inverse is 1-Lipschitz: |1/a − 1/b| ≤ |a − b|
inv-lip : {a b e : QExpr} → qle qone a → qle qone b → qclose a b e → qclose (qinv' a) (qinv' b) e
inv-lip {a} {b} {e} ha hb h =
  qle-respects (qsub X qzero) (qsub ia ib) (qmul e qone) e eX (qmul-one e) (fst hm) ,
  qle-respects (qneg (qmul e qone)) (qneg e) (qsub X qzero) (qsub ia ib) (qneg-respects (qmul e qone) e (qmul-one e)) eX (snd hm)
  where
  ia = qinv' a ; ib = qinv' b
  a0 = fst (inv-facts ha) ; b0 = fst (inv-facts hb)
  b1 = fst (snd (inv-facts hb))
  ac = snd (snd (inv-facts ha)) ; bc = snd (snd (inv-facts hb))
  P = qmul ia ib
  hP : qclose P qzero qone
  hP = qle-respects P (qsub P qzero) qone qone (qEq-symm (qsub P qzero) P (sub0 P)) (qEq-refl qone)
         (qle-trans P (qmul ia qone) qone (scale-l {ib} {qone} {ia} b1 a0)
           (qle-respects ia (qmul ia qone) qone qone (qEq-symm (qmul ia qone) ia (qmul-one ia)) (qEq-refl qone) (fst (snd (inv-facts ha))))) ,
       qle-respects (qneg qone) (qneg qone) P (qsub P qzero) (qEq-refl (qneg qone)) (qEq-symm (qsub P qzero) P (sub0 P))
         (qle-trans (qneg qone) qzero P nq (qmul-nonneg ia ib a0 b0))
    where
    nq : qle (qneg qone) qzero
    nq = qle-respects (qadd (qneg qone) qzero) (qneg qone) (qadd (qneg qone) qone) qzero (qadd-zero (qneg qone))
           (qEq-trans (qadd (qneg qone) qone) (qadd qone (qneg qone)) qzero (qadd-comm (qneg qone) qone) (qadd-neg qone))
           (qle-add-left qzero qone (qneg qone) (qle-of-qlt qzero qone qone-pos))
  hba : qclose b a e
  hba = qclose-symm a b e h
  hd : qclose (qsub b a) qzero e
  hd = qle-respects (qsub b a) (qsub (qsub b a) qzero) e e (qEq-symm (qsub (qsub b a) qzero) (qsub b a) (sub0 (qsub b a))) (qEq-refl e) (fst hba) ,
       qle-respects (qneg e) (qneg e) (qsub b a) (qsub (qsub b a) qzero) (qEq-refl (qneg e)) (qEq-symm (qsub (qsub b a) qzero) (qsub b a) (sub0 (qsub b a))) (snd hba)
  hm : qclose (qmul (qsub b a) P) qzero (qmul e qone)
  hm = qmul-abs-bound (qsub b a) P e qone hd hP
  X = qmul (qsub b a) P
  -- (b − a)·(1/a)(1/b) = (b·1/b)·1/a − (a·1/a)·1/b = 1/a − 1/b
  e1 : qEq X (qadd (qmul (qmul b ib) ia) (qneg (qmul (qmul a ia) ib)))
  e1 = eq-of-normC (envOf qzero (a ∷ b ∷ ia ∷ ib ∷ []))
         (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 2) (atom 3)))
         (padd (pmul (pmul (atom 1) (atom 3)) (atom 2)) (pneg (pmul (pmul (atom 0) (atom 2)) (atom 3)))) refl
  e2 : qEq (qadd (qmul (qmul b ib) ia) (qneg (qmul (qmul a ia) ib))) (qsub ia ib)
  e2 = qadd-respects (qmul (qmul b ib) ia) ia (qneg (qmul (qmul a ia) ib)) (qneg ib)
         (qEq-trans (qmul (qmul b ib) ia) (qmul qone ia) ia (qmul-respects (qmul b ib) qone ia ia bc (qEq-refl ia)) (qone-mul ia))
         (qneg-respects (qmul (qmul a ia) ib) ib
           (qEq-trans (qmul (qmul a ia) ib) (qmul qone ib) ib (qmul-respects (qmul a ia) qone ib ib ac (qEq-refl ib)) (qone-mul ib)))
  eX : qEq (qsub X qzero) (qsub ia ib)
  eX = qEq-trans (qsub X qzero) X (qsub ia ib) (sub0 X)
         (qEq-trans X (qadd (qmul (qmul b ib) ia) (qneg (qmul (qmul a ia) ib))) (qsub ia ib) e1 e2)

-- the sequence of exp x: the series for x ≥ 0, the inverse of the series of −x below
eseqD : (x : QExpr) → Dec (qle qzero x) → ℕ → QExpr
eseqD x (yes _) n = S x n
eseqD x (no _) n = qinv' (S (qneg x) n)

eseq : QExpr → ℕ → QExpr
eseq x = eseqD x (qle-dec qzero x)

eseq-pos : {x : QExpr} → qle qzero x → (n : ℕ) → eseq x n ≡ S x n
eseq-pos {x} hx n with qle-dec qzero x
... | yes _ = refl
... | no h = ⊥-elim (h hx)

eseq-neg : {x : QExpr} → ¬ qle qzero x → (n : ℕ) → eseq x n ≡ qinv' (S (qneg x) n)
eseq-neg {x} hx n with qle-dec qzero x
... | yes h = ⊥-elim (hx h)
... | no _ = refl

neg-nonneg-of-not : {x : QExpr} → ¬ qle qzero x → qle qzero (qneg x)
neg-nonneg-of-not {x} hx with qle-total qzero x
... | inl h = ⊥-elim (hx h)
... | inr h = qle-respects (qadd x (qneg x)) qzero (qadd qzero (qneg x)) (qneg x) (qadd-neg x) (qzero-add (qneg x))
                (qle-add-right x qzero (qneg x) h)

eseqD-cauchy : (x : QExpr) (d : Dec (qle qzero x)) (k : ℕ) →
  Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (eseqD x d m) (eseqD x d n) (qeps k))
eseqD-cauchy x (yes hx) k = S-cauchy hx k
eseqD-cauchy x (no hx) k = suc N , λ m n hm hn →
  inv-lip {S (qneg x) m} {S (qneg x) n} {qeps k} (S-ge-one' {qneg x} hy (≤-trans (s≤s z≤n) hm)) (S-ge-one' {qneg x} hy (≤-trans (s≤s z≤n) hn))
    (snd (S-cauchy {qneg x} hy k) m n (Prelude.Nat.≤-pred hm) (Prelude.Nat.≤-pred hn))
  where
  hy : qle qzero (qneg x)
  hy = neg-nonneg-of-not {x} hx
  N = fst (S-cauchy {qneg x} hy k)

eseq-cauchy : (x : QExpr) (k : ℕ) → Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (eseq x m) (eseq x n) (qeps k))
eseq-cauchy x = eseqD-cauchy x (qle-dec qzero x)

-- exp x of a pre-rational, as an operational real of VR
rexp : QExpr → RExpr
rexp x = rexpr (eseq x) (eseq-cauchy x)

-- ── part 5: the bracket — a rational [lo, hi] with a checkable certificate contains exp x ──
-- What the kernel checks: a good index n and, from L = S_n(|x|) and H = L + 2·t_n(|x|), lo ≤ L, H ≤ hi when x ≥ 0;
-- when x < 0, lo·H ≤ 1 ≤ hi·L at n + 1 (the bracket of 1/E(|x|), division-free).
ExpCert : QExpr → QExpr → QExpr → Set
ExpCert x lo hi =
  (qle qzero x × Σ ℕ (λ n → Good x n × (qle lo (S x n) × qle (qadd (S x n) (qadd (tm x n) (tm x n))) hi))) ⊎
  (¬ qle qzero x × Σ ℕ (λ n → Good (qneg x) n ×
    (qle (qmul lo (qadd (S (qneg x) (suc n)) (qadd (tm (qneg x) (suc n)) (tm (qneg x) (suc n))))) qone ×
     qle qone (qmul hi (S (qneg x) (suc n))))))

sub-nonpos : {a b : QExpr} → qle a b → qle (qsub a b) qzero
sub-nonpos {a} {b} h = qle-respects (qadd a (qneg b)) (qsub a b) (qadd b (qneg b)) qzero (qEq-refl (qsub a b)) (qadd-neg b)
                         (qle-add-right a b (qneg b) h)

-- eventually below: the comparison rle asks for, from a termwise one
rle-of-eventually : {a b : RExpr} (N : ℕ) → ((n : ℕ) → N ≤ n → qle (seq a n) (seq b n)) → rle a b
rle-of-eventually {a} {b} N h k = N , λ n hn →
  qle-trans (qsub (seq a n) (seq b n)) qzero (qeps k) (sub-nonpos {seq a n} {seq b n} (h n hn)) (qeps-nonneg k)

two-nonneg : {x : QExpr} → qle qzero x → (n : ℕ) → qle qzero (qadd (tm x n) (tm x n))
two-nonneg {x} hx n = qle-respects (qadd qzero qzero) qzero (qadd (tm x n) (tm x n)) (qadd (tm x n) (tm x n)) (qadd-zero qzero)
  (qEq-refl (qadd (tm x n) (tm x n))) (qadd-le-add {qzero} {tm x n} {qzero} {tm x n} (tm-nonneg hx n) (tm-nonneg hx n))

-- bounds of the series of a non-negative argument at every later index
S-between : {y : QExpr} → qle qzero y → {n : ℕ} → Good y n → (m : ℕ) → n ≤ m →
  qle (S y n) (S y m) × qle (S y m) (qadd (S y n) (qadd (tm y n) (tm y n)))
S-between {y} hy {n} hg m hm with le-ex hm
... | j , refl = S-mono hy n j ,
  qle-trans (S y (n + j)) (qadd (S y (n + j)) (qadd (tm y (n + j)) (tm y (n + j)))) (qadd (S y n) (qadd (tm y n) (tm y n)))
    (qle-step (S y (n + j)) (qadd (tm y (n + j)) (tm y (n + j))) (two-nonneg hy (n + j))) (tail-tele {y} hx' {n} hg j)
  where
  hx' = hy

-- (c·a)·i = c when a·i = 1
cancel-r : (c a i : QExpr) → qEq (qmul a i) qone → qEq (qmul (qmul c a) i) c
cancel-r c a i h = qEq-trans (qmul (qmul c a) i) (qmul c (qmul a i)) c (qmul-assoc c a i)
                     (qEq-trans (qmul c (qmul a i)) (qmul c qone) c (qmul-respects c c (qmul a i) qone (qEq-refl c) h) (qmul-one c))

-- THE BRACKET IS SOUND: a certified [lo, hi] contains exp x
bracket-sound : {x lo hi : QExpr} → ExpCert x lo hi → rle (rofQ lo) (rexp x) × rle (rexp x) (rofQ hi)
bracket-sound {x} {lo} {hi} (inl (hx , (n , (hg , (hlo , hhi))))) =
  rle-of-eventually {rofQ lo} {rexp x} n (λ m hm → subst (λ z → qle lo z) (sym (eseq-pos hx m))
    (qle-trans lo (S x n) (S x m) hlo (fst (S-between hx hg m hm)))) ,
  rle-of-eventually {rexp x} {rofQ hi} n (λ m hm → subst (λ z → qle z hi) (sym (eseq-pos hx m))
    (qle-trans (S x m) (qadd (S x n) (qadd (tm x n) (tm x n))) hi (snd (S-between hx hg m hm)) hhi))
bracket-sound {x} {lo} {hi} (inr (hx , (n , (hg , (hlo , hhi))))) =
  rle-of-eventually {rofQ lo} {rexp x} (suc n) (λ m hm → subst (λ z → qle lo z) (sym (eseq-neg hx m)) (low m hm)) ,
  rle-of-eventually {rexp x} {rofQ hi} (suc n) (λ m hm → subst (λ z → qle z hi) (sym (eseq-neg hx m)) (high m hm))
  where
  y = qneg x
  hy : qle qzero y
  hy = neg-nonneg-of-not {x} hx
  hg1 : Good y (suc n)
  hg1 = good-mono {y} {n} {suc n} hg ≤-suc
  L = S y (suc n)
  H = qadd L (qadd (tm y (suc n)) (tm y (suc n)))
  one : qle qone L
  one = S-ge-one hy n
  L0 : qle qzero L
  L0 = qle-trans qzero qone L (qle-of-qlt qzero qone qone-pos) one
  hpos : qle qzero hi
  hpos with qle-total qzero hi
  ... | inl h = h
  ... | inr h = ⊥-elim (snd (to (qlt-iff-le-not-le qzero qone) qone-pos)
                  (qle-trans qone (qmul hi L) qzero hhi
                    (qle-respects (qmul hi L) (qmul hi L) (qmul qzero L) qzero (qEq-refl (qmul hi L)) (qzero-mul' L)
                      (scale {hi} {qzero} {L} h L0))))
    where
    qzero-mul' : (z : QExpr) → qEq (qmul qzero z) qzero
    qzero-mul' z = eq-of-normC (envOf qzero (z ∷ [])) (pmul pzero (atom 0)) pzero refl
  low : (m : ℕ) → suc n ≤ m → qle lo (qinv' (S y m))
  low m hm with qle-total lo qzero
  ... | inl hl = qle-trans lo qzero (qinv' (S y m)) hl (fst (inv-facts am))
    where
    am : qle qone (S y m)
    am = qle-trans qone L (S y m) one (fst (S-between hy hg1 m hm))
  ... | inr hl =
    qle-respects (qmul (qmul lo a) i) lo (qmul qone i) i (cancel-r lo a i (snd (snd (inv-facts am)))) (qone-mul i)
      (scale {qmul lo a} {qone} {i} (qle-trans (qmul lo a) (qmul lo H) qone (scale-l {a} {H} {lo} (snd (S-between hy hg1 m hm)) hl) hlo)
        (fst (inv-facts am)))
    where
    a = S y m ; i = qinv' a
    am : qle qone a
    am = qle-trans qone L a one (fst (S-between hy hg1 m hm))
  high : (m : ℕ) → suc n ≤ m → qle (qinv' (S y m)) hi
  high m hm =
    qle-respects (qmul qone i) i (qmul (qmul hi a) i) hi (qone-mul i) (cancel-r hi a i (snd (snd (inv-facts am))))
      (scale {qone} {qmul hi a} {i} (qle-trans qone (qmul hi L) (qmul hi a) hhi (scale-l {L} {a} {hi} (fst (S-between hy hg1 m hm)) hpos))
        (fst (inv-facts am)))
    where
    a = S y m ; i = qinv' a
    am : qle qone a
    am = qle-trans qone L a one (fst (S-between hy hg1 m hm))

-- ── part 6: slopes of the terms and partial sums — exact at every index ─────
eq-cancel : (c a b : QExpr) → qlt qzero c → qEq (qmul c a) (qmul c b) → qEq a b
eq-cancel c a b hc h = qle-antisymm a b (le-cancel c a b hc (qle-of-qEq (qmul c a) (qmul c b) h))
                         (le-cancel c b a hc (qle-of-qEq (qmul c b) (qmul c a) (qEq-symm (qmul c a) (qmul c b) h)))

tm-one : (x : QExpr) → qEq (tm x (suc zero)) x
tm-one x = eq-cancel (qnat (suc zero)) (tm x (suc zero)) x (qnat-succ-pos zero)
  (qEq-trans (qmul (qnat (suc zero)) (tm x (suc zero))) (qmul qone x) (qmul (qnat (suc zero)) x) (tm-succ x zero)
    (qmul-respects qone (qnat (suc zero)) x x (qEq-symm (qadd qone qzero) qone (qadd-zero qone)) (qEq-refl x)))

-- terms grow with a non-negative argument
tm-mono : {a b : QExpr} → qle qzero a → qle a b → (k : ℕ) → qle (tm a k) (tm b k)
tm-mono ha hab zero = qle-refl qone
tm-mono {a} {b} ha hab (suc k) = le-cancel N (tm a (suc k)) (tm b (suc k)) (qnat-succ-pos k)
  (qle-respects (qmul (tm a k) a) (qmul N (tm a (suc k))) (qmul (tm b k) b) (qmul N (tm b (suc k)))
    (qEq-symm (qmul N (tm a (suc k))) (qmul (tm a k) a) (tm-succ a k)) (qEq-symm (qmul N (tm b (suc k))) (qmul (tm b k) b) (tm-succ b k))
    (qle-trans (qmul (tm a k) a) (qmul (tm a k) b) (qmul (tm b k) b) (scale-l {a} {b} {tm a k} hab (tm-nonneg ha k))
      (scale {tm a k} {tm b k} {b} (tm-mono ha hab k) (qle-trans qzero a b ha hab))))
  where
  N = qnat (suc k)

-- THE TERM SLOPE. 0 ≤ a ≤ b, d = b − a: d·t_k(a) ≤ t_{k+1}(b) − t_{k+1}(a) ≤ d·t_k(b)
tm-slope : {a b : QExpr} → qle qzero a → qle a b → (k : ℕ) →
  qle (qmul (qsub b a) (tm a k)) (qsub (tm b (suc k)) (tm a (suc k))) × qle (qsub (tm b (suc k)) (tm a (suc k))) (qmul (qsub b a) (tm b k))
tm-slope {a} {b} ha hab zero =
  lin (envOf qzero (a ∷ b ∷ A1 ∷ B1 ∷ [])) (((atom 2) , (atom 0)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pmul (padd (atom 1) (pneg (atom 0))) pone) (padd (atom 3) (pneg (atom 2))) (a1 , b2 , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ A1 ∷ B1 ∷ [])) (((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (atom 3) (pneg (atom 2))) (pmul (padd (atom 1) (pneg (atom 0))) pone) (a2 , b1 , tt) refl
  where
  A1 = tm a (suc zero) ; B1 = tm b (suc zero)
  a1 : qle A1 a
  a1 = qle-of-qEq A1 a (tm-one a)
  a2 : qle a A1
  a2 = qle-of-qEq a A1 (qEq-symm A1 a (tm-one a))
  b1 : qle B1 b
  b1 = qle-of-qEq B1 b (tm-one b)
  b2 : qle b B1
  b2 = qle-of-qEq b B1 (qEq-symm B1 b (tm-one b))
tm-slope {a} {b} ha hab (suc k) =
  le-cancel N2 (qmul d T1a) (qsub T2b T2a) (qnat-succ-pos (suc k))
    (lin (envOf qzero (N1 ∷ a ∷ b ∷ T0a ∷ T0b ∷ T1a ∷ T1b ∷ T2a ∷ T2b ∷ [])) (((pmul (padd pone (atom 0)) (atom 7)) , (pmul (atom 5) (atom 1))) ∷ ((pmul (atom 6) (atom 2)) , (pmul (padd pone (atom 0)) (atom 8))) ∷ ((pmul (padd (atom 2) (pneg (atom 1))) (pmul (atom 0) (atom 5))) , (pmul (padd (atom 2) (pneg (atom 1))) (pmul (atom 3) (atom 1)))) ∷ ((pmul (pmul (padd (atom 2) (pneg (atom 1))) (atom 3)) (atom 2)) , (pmul (padd (atom 6) (pneg (atom 5))) (atom 2))) ∷ ((pmul (pmul (padd (atom 2) (pneg (atom 1))) (atom 3)) (atom 1)) , (pmul (pmul (padd (atom 2) (pneg (atom 1))) (atom 3)) (atom 2))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
      (pmul (padd pone (atom 0)) (pmul (padd (atom 2) (pneg (atom 1))) (atom 5)))
      (pmul (padd pone (atom 0)) (padd (atom 8) (pneg (atom 7))))
      (ea1 , eb2 , r3a , f1 , f2 , tt) refl) ,
  le-cancel N2 (qsub T2b T2a) (qmul d T1b) (qnat-succ-pos (suc k))
    (lin (envOf qzero (N1 ∷ a ∷ b ∷ T0a ∷ T0b ∷ T1a ∷ T1b ∷ T2a ∷ T2b ∷ [])) (((pmul (atom 5) (atom 1)) , (pmul (padd pone (atom 0)) (atom 7))) ∷ ((pmul (padd pone (atom 0)) (atom 8)) , (pmul (atom 6) (atom 2))) ∷ ((pmul (padd (atom 2) (pneg (atom 1))) (pmul (atom 4) (atom 2))) , (pmul (padd (atom 2) (pneg (atom 1))) (pmul (atom 0) (atom 6)))) ∷ ((pmul (padd (atom 6) (pneg (atom 5))) (atom 2)) , (pmul (pmul (padd (atom 2) (pneg (atom 1))) (atom 4)) (atom 2))) ∷ ((pmul (atom 5) (padd (atom 2) (pneg (atom 1)))) , (pmul (atom 6) (padd (atom 2) (pneg (atom 1))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
      (pmul (padd pone (atom 0)) (padd (atom 8) (pneg (atom 7))))
      (pmul (padd pone (atom 0)) (pmul (padd (atom 2) (pneg (atom 1))) (atom 6)))
      (ea2 , eb1 , r4b , f3 , f4 , tt) refl)
  where
  N1 = qnat (suc k) ; N2 = qnat (suc (suc k))
  d = qsub b a
  T0a = tm a k ; T0b = tm b k ; T1a = tm a (suc k) ; T1b = tm b (suc k) ; T2a = tm a (suc (suc k)) ; T2b = tm b (suc (suc k))
  hb : qle qzero b
  hb = qle-trans qzero a b ha hab
  hd : qle qzero d
  hd = qle-respects (qsub a a) qzero (qsub b a) d (qadd-neg a) (qEq-refl d) (qle-add-right a b (qneg a) hab)
  ih = tm-slope {a} {b} ha hab k
  ea1 : qle (qmul N2 T2a) (qmul T1a a)
  ea1 = qle-of-qEq (qmul N2 T2a) (qmul T1a a) (tm-succ a (suc k))
  ea2 : qle (qmul T1a a) (qmul N2 T2a)
  ea2 = qle-of-qEq (qmul T1a a) (qmul N2 T2a) (qEq-symm (qmul N2 T2a) (qmul T1a a) (tm-succ a (suc k)))
  eb1 : qle (qmul N2 T2b) (qmul T1b b)
  eb1 = qle-of-qEq (qmul N2 T2b) (qmul T1b b) (tm-succ b (suc k))
  eb2 : qle (qmul T1b b) (qmul N2 T2b)
  eb2 = qle-of-qEq (qmul T1b b) (qmul N2 T2b) (qEq-symm (qmul N2 T2b) (qmul T1b b) (tm-succ b (suc k)))
  r3a : qle (qmul d (qmul N1 T1a)) (qmul d (qmul T0a a))
  r3a = qle-of-qEq (qmul d (qmul N1 T1a)) (qmul d (qmul T0a a)) (qmul-respects d d (qmul N1 T1a) (qmul T0a a) (qEq-refl d) (tm-succ a k))
  r4b : qle (qmul d (qmul T0b b)) (qmul d (qmul N1 T1b))
  r4b = qle-of-qEq (qmul d (qmul T0b b)) (qmul d (qmul N1 T1b))
          (qmul-respects d d (qmul T0b b) (qmul N1 T1b) (qEq-refl d) (qEq-symm (qmul N1 T1b) (qmul T0b b) (tm-succ b k)))
  f1 : qle (qmul (qmul d T0a) b) (qmul (qsub T1b T1a) b)
  f1 = scale {qmul d T0a} {qsub T1b T1a} {b} (fst ih) hb
  f2 : qle (qmul (qmul d T0a) a) (qmul (qmul d T0a) b)
  f2 = scale-l {a} {b} {qmul d T0a} hab (qmul-nonneg d T0a hd (tm-nonneg ha k))
  f3 : qle (qmul (qsub T1b T1a) b) (qmul (qmul d T0b) b)
  f3 = scale {qsub T1b T1a} {qmul d T0b} {b} (snd ih) hb
  f4 : qle (qmul T1a d) (qmul T1b d)
  f4 = scale {T1a} {T1b} {d} (tm-mono ha hab (suc k)) hd

-- THE SUM SLOPE. 0 ≤ a ≤ b: d·S_n(a) ≤ S_{n+1}(b) − S_{n+1}(a) ≤ d·S_n(b)
S-slope : {a b : QExpr} → qle qzero a → qle a b → (n : ℕ) →
  qle (qmul (qsub b a) (S a n)) (qsub (S b (suc n)) (S a (suc n))) × qle (qsub (S b (suc n)) (S a (suc n))) (qmul (qsub b a) (S b n))
S-slope {a} {b} ha hab zero =
  lin (envOf qzero (a ∷ b ∷ [])) [] [] 0 0 (pmul (padd (atom 1) (pneg (atom 0))) pzero) (padd (padd pzero pone) (pneg (padd pzero pone))) tt refl ,
  lin (envOf qzero (a ∷ b ∷ [])) [] [] 0 0 (padd (padd pzero pone) (pneg (padd pzero pone))) (pmul (padd (atom 1) (pneg (atom 0))) pzero) tt refl
S-slope {a} {b} ha hab (suc n) =
  lin env (((pmul D (atom 2)) , (padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4))))) ∷ ((pmul D (atom 4)) , (padd (atom 7) (pneg (atom 6)))) ∷ [])
    (1 ∷ 1 ∷ []) 0 0 (pmul D (padd (atom 2) (atom 4))) (padd (padd (padd (atom 3) (atom 5)) (atom 7)) (pneg (padd (padd (atom 2) (atom 4)) (atom 6))))
    (fst ihS , fst ihT , tt) refl ,
  lin env (((padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4)))) , (pmul D (atom 3))) ∷ ((padd (atom 7) (pneg (atom 6))) , (pmul D (atom 5))) ∷ [])
    (1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (atom 3) (atom 5)) (atom 7)) (pneg (padd (padd (atom 2) (atom 4)) (atom 6)))) (pmul D (padd (atom 3) (atom 5)))
    (snd ihS , snd ihT , tt) refl
  where
  env = envOf qzero (a ∷ b ∷ S a n ∷ S b n ∷ tm a n ∷ tm b n ∷ tm a (suc n) ∷ tm b (suc n) ∷ [])
  D = padd (atom 1) (pneg (atom 0))
  ihS = S-slope {a} {b} ha hab n
  ihT = tm-slope {a} {b} ha hab n

tm-zero-succ : (k : ℕ) → qEq (tm qzero (suc k)) qzero
tm-zero-succ k = eq-of-normC (envOf qzero (tm qzero k ∷ qinv' (qnat (suc k)) ∷ [])) (pmul (pmul (atom 0) pzero) (atom 1)) pzero refl

S-zero : (n : ℕ) → qEq (S qzero (suc n)) qone
S-zero zero = qzero-add qone
S-zero (suc n) = qEq-trans (S qzero (suc (suc n))) (qadd qone qzero) qone
  (qadd-respects (S qzero (suc n)) qone (tm qzero (suc n)) qzero (S-zero n) (tm-zero-succ n)) (qadd-zero qone)

-- 1/B − 1/A = (A − B)·(1/A)(1/B) for A, B ≥ 1
inv-diff : {A B : QExpr} → qle qone A → qle qone B → qEq (qsub (qinv' B) (qinv' A)) (qmul (qsub A B) (qmul (qinv' A) (qinv' B)))
inv-diff {A} {B} hA hB = qEq-symm (qmul (qsub A B) (qmul iA iB)) (qsub iB iA)
  (qEq-trans (qmul (qsub A B) (qmul iA iB)) (qadd (qmul (qmul A iA) iB) (qneg (qmul (qmul B iB) iA))) (qsub iB iA) e1 e2)
  where
  iA = qinv' A ; iB = qinv' B
  ac = snd (snd (inv-facts hA)) ; bc = snd (snd (inv-facts hB))
  e1 : qEq (qmul (qsub A B) (qmul iA iB)) (qadd (qmul (qmul A iA) iB) (qneg (qmul (qmul B iB) iA)))
  e1 = eq-of-normC (envOf qzero (A ∷ B ∷ iA ∷ iB ∷ []))
         (pmul (padd (atom 0) (pneg (atom 1))) (pmul (atom 2) (atom 3)))
         (padd (pmul (pmul (atom 0) (atom 2)) (atom 3)) (pneg (pmul (pmul (atom 1) (atom 3)) (atom 2)))) refl
  e2 : qEq (qadd (qmul (qmul A iA) iB) (qneg (qmul (qmul B iB) iA))) (qsub iB iA)
  e2 = qadd-respects (qmul (qmul A iA) iB) iB (qneg (qmul (qmul B iB) iA)) (qneg iA)
         (qEq-trans (qmul (qmul A iA) iB) (qmul qone iB) iB (qmul-respects (qmul A iA) qone iB iB ac (qEq-refl iB)) (qone-mul iB))
         (qneg-respects (qmul (qmul B iB) iA) iA
           (qEq-trans (qmul (qmul B iB) iA) (qmul qone iA) iA (qmul-respects (qmul B iB) qone iA iA bc (qEq-refl iA)) (qone-mul iA)))

-- ── part 7: THE SLOPE OF E_(n+1), any signs ────────────────────────────────
-- a ≤ b, both within R of zero: (b − a)·(E(a) − t_n(R)) ≤ E(b) − E(a) ≤ (b − a)·E(b) at index n + 1 — exact, the error
-- t_n(R) uniform over the interval. Three cases by the signs; each goal is one `lin` certificate (tools/lincert.py) over
-- the products prepared here.
E-slope-pp : {a b R : QExpr} → qle qzero a → qle a b → qclose a qzero R → (n : ℕ) →
  qle (qmul (qsub b a) (qsub (S a (suc n)) (tm R n))) (qsub (S b (suc n)) (S a (suc n))) ×
  qle (qsub (S b (suc n)) (S a (suc n))) (qmul (qsub b a) (S b (suc n)))
E-slope-pp {a} {b} {R} ha hab haR n =
  lin (envOf qzero (a ∷ b ∷ San ∷ Sbn ∷ tan ∷ tbn ∷ TRn ∷ [])) (((pmul (padd (atom 1) (pneg (atom 0))) (atom 2)) , (padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4))))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (padd (padd (atom 2) (atom 4)) (pneg (atom 6)))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (pmul (padd (atom 1) (pneg (atom 0))) (padd (padd (atom 2) (atom 4)) (pneg (atom 6))))
    (padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4))))
    ((fst sl) , f1 , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ San ∷ Sbn ∷ tan ∷ tbn ∷ TRn ∷ [])) (((padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4)))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 3))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (atom 3)) , (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 3) (atom 5)))) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4))))
    (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 3) (atom 5)))
    ((snd sl) , f2 , tt) refl
  where
  San = S a n ; Sbn = S b n ; tan = tm a n ; tbn = tm b n ; TRn = tm R n
  sl = S-slope {a} {b} ha hab n
  hd = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      pzero
      (padd (atom 1) (pneg (atom 0)))
      (hab , tt) refl
  aRle = lin (envOf qzero (a ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      (atom 0)
      (atom 1)
      ((fst haR) , tt) refl
  tR = tm-mono {a} {R} ha aRle n
  f1 = scale-l {qsub (qadd San tan) TRn} {San} {qsub b a} (lin (envOf qzero (San ∷ tan ∷ TRn ∷ [])) (((atom 1) , (atom 2)) ∷ []) (1 ∷ []) 0 0
      (padd (padd (atom 0) (atom 1)) (pneg (atom 2)))
      (atom 0)
      (tR , tt) refl) hd
  f2 = scale-l {Sbn} {qadd Sbn tbn} {qsub b a} (qle-step Sbn tbn (tm-nonneg (qle-trans qzero a b ha hab) n)) hd

E-slope-nn : {a b R : QExpr} → ¬ qle qzero a → ¬ qle qzero b → qle a b → qclose b qzero R → (n : ℕ) →
  qle (qmul (qsub b a) (qsub (qinv' (S (qneg a) (suc n))) (tm R n))) (qsub (qinv' (S (qneg b) (suc n))) (qinv' (S (qneg a) (suc n)))) ×
  qle (qsub (qinv' (S (qneg b) (suc n))) (qinv' (S (qneg a) (suc n)))) (qmul (qsub b a) (qinv' (S (qneg b) (suc n))))
E-slope-nn {a} {b} {R} ha hb hab hbR n =
  lin (envOf qzero (a ∷ b ∷ R ∷ iA ∷ iB ∷ Sa ∷ ta ∷ Sb ∷ tb ∷ TRn ∷ [])) (((pmul (padd (padd (atom 5) (atom 6)) (pneg (padd (atom 7) (atom 8)))) (pmul (atom 3) (atom 4))) , (padd (atom 4) (pneg (atom 3)))) ∷ ((pmul (pmul (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 7)) (pmul (atom 3) (atom 4))) , (pmul (padd (padd (atom 5) (atom 6)) (pneg (padd (atom 7) (atom 8)))) (pmul (atom 3) (atom 4)))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 8) (pmul (atom 3) (atom 4)))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 9))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (atom 3)) , (pmul (padd (atom 1) (pneg (atom 0))) (pmul (atom 3) (pmul (padd (atom 7) (atom 8)) (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
    (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 3) (pneg (atom 9))))
    (padd (atom 4) (pneg (atom 3)))
    (eD2 , g1 , F1 , F2b , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ R ∷ iA ∷ iB ∷ Sa ∷ ta ∷ Sb ∷ tb ∷ TRn ∷ [])) (((padd (atom 4) (pneg (atom 3))) , (pmul (padd (padd (atom 5) (atom 6)) (pneg (padd (atom 7) (atom 8)))) (pmul (atom 3) (atom 4)))) ∷ ((pmul (padd (padd (atom 5) (atom 6)) (pneg (padd (atom 7) (atom 8)))) (pmul (atom 3) (atom 4))) , (pmul (pmul (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 5)) (pmul (atom 3) (atom 4)))) ∷ ((pmul (pmul (padd (atom 1) (pneg (atom 0))) (atom 5)) (pmul (atom 3) (atom 4))) , (pmul (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 5) (atom 6))) (pmul (atom 3) (atom 4)))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (pmul (pmul (padd (atom 5) (atom 6)) (atom 3)) (atom 4))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 4))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
    (padd (atom 4) (pneg (atom 3)))
    (pmul (padd (atom 1) (pneg (atom 0))) (atom 4))
    (eD1 , g2 , U2 , U4a , tt) refl
  where
  Sa = S (qneg a) n ; ta = tm (qneg a) n ; Sb = S (qneg b) n ; tb = tm (qneg b) n ; TRn = tm R n
  A = S (qneg a) (suc n) ; B = S (qneg b) (suc n) ; iA = qinv' A ; iB = qinv' B
  d = qsub b a
  na = neg-nonneg-of-not {a} ha
  nb = neg-nonneg-of-not {b} hb
  hab' = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      (pneg (atom 1))
      (pneg (atom 0))
      (hab , tt) refl
  sl = S-slope {qneg b} {qneg a} nb hab' n
  hA = S-ge-one na n
  hB = S-ge-one nb n
  iA0 = fst (inv-facts hA) ; iA1 = fst (snd (inv-facts hA)) ; ac = snd (snd (inv-facts hA))
  iB0 = fst (inv-facts hB) ; iB1 = fst (snd (inv-facts hB)) ; bc = snd (snd (inv-facts hB))
  pAB = qmul-nonneg iA iB iA0 iB0
  eD = inv-diff hA hB
  eD1 = qle-of-qEq (qsub iB iA) (qmul (qsub A B) (qmul iA iB)) eD
  eD2 = qle-of-qEq (qmul (qsub A B) (qmul iA iB)) (qsub iB iA) (qEq-symm (qsub iB iA) (qmul (qsub A B) (qmul iA iB)) eD)
  g1 = scale {qmul (qsub (qneg a) (qneg b)) Sb} {qsub A B} {qmul iA iB} (fst sl) pAB
  g2 = scale {qsub A B} {qmul (qsub (qneg a) (qneg b)) Sa} {qmul iA iB} (snd sl) pAB
  hd = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      pzero
      (padd (atom 1) (pneg (atom 0)))
      (hab , tt) refl
  nbRle = lin (envOf qzero (b ∷ R ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0
      (pneg (atom 0))
      (atom 1)
      ((snd hbR) , tt) refl
  tR = tm-mono {qneg b} {R} nb nbRle n
  q1 = scale-l {iB} {qone} {iA} iB1 iA0
  pAB1 = lin (envOf qzero (iA ∷ iB ∷ [])) (((pmul (atom 0) (atom 1)) , (pmul (atom 0) pone)) ∷ ((atom 0) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (pmul (atom 0) (atom 1))
      pone
      (q1 , iA1 , tt) refl
  p1 = scale-l {qmul iA iB} {qone} {tb} pAB1 (tm-nonneg nb n)
  L4 = lin (envOf qzero (iA ∷ iB ∷ tb ∷ TRn ∷ [])) (((pmul (atom 2) (pmul (atom 0) (atom 1))) , (pmul (atom 2) pone)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (pmul (atom 2) (pmul (atom 0) (atom 1)))
      (atom 3)
      (p1 , tR , tt) refl
  F1 = scale-l {qmul tb (qmul iA iB)} {TRn} {d} L4 hd
  F2b = qle-of-qEq (qmul d iA) (qmul d (qmul iA (qmul B iB)))
          (qmul-respects d d iA (qmul iA (qmul B iB)) (qEq-refl d)
            (qEq-symm (qmul iA (qmul B iB)) iA (qEq-trans (qmul iA (qmul B iB)) (qmul iA qone) iA (qmul-respects iA iA (qmul B iB) qone (qEq-refl iA) bc) (qmul-one iA))))
  U2 = scale {qmul d Sa} {qmul d A} {qmul iA iB} (scale-l {Sa} {A} {d} (qle-step Sa ta (tm-nonneg na n)) hd) pAB
  U4a = qle-of-qEq (qmul d (qmul (qmul A iA) iB)) (qmul d iB)
          (qmul-respects d d (qmul (qmul A iA) iB) iB (qEq-refl d)
            (qEq-trans (qmul (qmul A iA) iB) (qmul qone iB) iB (qmul-respects (qmul A iA) qone iB iB ac (qEq-refl iB)) (qone-mul iB)))

E-slope-np : {a b R : QExpr} → ¬ qle qzero a → qle qzero b → qclose a qzero R → (n : ℕ) →
  qle (qmul (qsub b a) (qsub (qinv' (S (qneg a) (suc n))) (tm R n))) (qsub (S b (suc n)) (qinv' (S (qneg a) (suc n)))) ×
  qle (qsub (S b (suc n)) (qinv' (S (qneg a) (suc n)))) (qmul (qsub b a) (S b (suc n)))
E-slope-np {a} {b} {R} ha hb haR n =
  lin (envOf qzero (a ∷ b ∷ R ∷ iN ∷ Sa ∷ ta ∷ Sbn ∷ tbn ∷ S0n ∷ t0n ∷ TRn ∷ [])) (((pmul (padd (atom 1) (pneg pzero)) (atom 8)) , (padd (padd (atom 6) (atom 7)) (pneg (padd (atom 8) (atom 9))))) ∷ ((padd (atom 8) (atom 9)) , pone) ∷ (pone , (padd (atom 8) (atom 9))) ∷ ((pmul (atom 1) (padd pone (pneg (atom 10)))) , (pmul (atom 1) (atom 8))) ∷ ((pmul (padd (atom 4) (atom 5)) (atom 3)) , pone) ∷ (pone , (pmul (padd (atom 4) (atom 5)) (atom 3))) ∷ ((pmul (pmul (padd (pneg (atom 0)) (pneg pzero)) (atom 8)) (atom 3)) , (pmul (padd (padd (atom 4) (atom 5)) (pneg (padd (atom 8) (atom 9)))) (atom 3))) ∷ ((pmul (padd (atom 8) (atom 9)) (atom 3)) , (pmul pone (atom 3))) ∷ ((pmul pone (atom 3)) , (pmul (padd (atom 8) (atom 9)) (atom 3))) ∷ ((pmul (pmul (pneg (atom 0)) (padd pone (pneg (atom 10)))) (atom 3)) , (pmul (pmul (pneg (atom 0)) (atom 8)) (atom 3))) ∷ ((pmul (pneg (atom 0)) (pmul (atom 10) (atom 3))) , (pmul (pneg (atom 0)) (atom 10))) ∷ ((pmul (atom 1) (atom 3)) , (pmul (atom 1) pone)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0
    (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 3) (pneg (atom 10))))
    (padd (padd (atom 6) (atom 7)) (pneg (atom 3)))
    (pl , z1 , z2 , m1 , ic1 , ic2 , m3 , zi1 , zi2 , m11 , r6 , m6 , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ R ∷ iN ∷ Sa ∷ ta ∷ Sbn ∷ tbn ∷ S0n ∷ t0n ∷ TRn ∷ [])) (((padd (padd (atom 6) (atom 7)) (pneg (padd (atom 8) (atom 9)))) , (pmul (padd (atom 1) (pneg pzero)) (atom 6))) ∷ ((pmul (atom 1) (atom 6)) , (pmul (atom 1) (padd (atom 6) (atom 7)))) ∷ ((padd (atom 8) (atom 9)) , pone) ∷ (pone , (padd (atom 8) (atom 9))) ∷ ((pmul (padd (atom 8) (atom 9)) (atom 3)) , (pmul pone (atom 3))) ∷ ((pmul pone (atom 3)) , (pmul (padd (atom 8) (atom 9)) (atom 3))) ∷ ((pmul (padd (atom 4) (atom 5)) (atom 3)) , pone) ∷ (pone , (pmul (padd (atom 4) (atom 5)) (atom 3))) ∷ ((pmul (padd (padd (atom 4) (atom 5)) (pneg (padd (atom 8) (atom 9)))) (atom 3)) , (pmul (pmul (padd (pneg (atom 0)) (pneg pzero)) (atom 4)) (atom 3))) ∷ ((pmul (pmul (pneg (atom 0)) (atom 4)) (atom 3)) , (pmul (pmul (pneg (atom 0)) (padd (atom 4) (atom 5))) (atom 3))) ∷ ((pmul (pneg (atom 0)) (pmul (padd (atom 4) (atom 5)) (atom 3))) , (pmul (pneg (atom 0)) pone)) ∷ ((pmul (pneg (atom 0)) pone) , (pmul (pneg (atom 0)) (pmul (padd (atom 4) (atom 5)) (atom 3)))) ∷ ((pmul (pneg (atom 0)) pone) , (pmul (pneg (atom 0)) (padd (atom 6) (atom 7)))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0
    (padd (padd (atom 6) (atom 7)) (pneg (atom 3)))
    (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 6) (atom 7)))
    (pu , m8 , z1 , z2 , zi1 , zi2 , ic1 , ic2 , m4 , m5 , r2a , r2b , m7 , tt) refl
  where
  Sa = S (qneg a) n ; ta = tm (qneg a) n ; Sbn = S b n ; tbn = tm b n ; S0n = S qzero n ; t0n = tm qzero n ; TRn = tm R n
  N = S (qneg a) (suc n) ; iN = qinv' N
  h0 = qle-refl qzero
  hR = lin (envOf qzero (a ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 0
      pzero
      (atom 1)
      ((fst haR) , (snd haR) , tt) refl
  na = neg-nonneg-of-not {a} ha
  psl = S-slope {qzero} {b} h0 hb n
  qsl = S-slope {qzero} {qneg a} h0 na n
  pl = fst psl ; pu = snd psl
  z = S-zero n
  z1 = qle-of-qEq (S qzero (suc n)) qone z
  z2 = qle-of-qEq qone (S qzero (suc n)) (qEq-symm (S qzero (suc n)) qone z)
  hN = S-ge-one na n
  hP = S-ge-one hb n
  i0 = fst (inv-facts hN) ; i1 = fst (snd (inv-facts hN)) ; ic = snd (snd (inv-facts hN))
  ic1 = qle-of-qEq (qmul N iN) qone ic
  ic2 = qle-of-qEq qone (qmul N iN) (qEq-symm (qmul N iN) qone ic)
  t0R = tm-mono {qzero} {R} h0 hR n
  tR0 = tm-nonneg hR n
  oneT = lin (envOf qzero (S0n ∷ t0n ∷ TRn ∷ [])) ((pone , (padd (atom 0) (atom 1))) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (padd pone (pneg (atom 2)))
      (atom 0)
      (z2 , t0R , tt) refl
  m1 = scale-l {qsub qone TRn} {S0n} {b} oneT hb
  m2 = scale-l {qsub qone TRn} {S0n} {qneg a} oneT na
  m11 = scale {qmul (qneg a) (qsub qone TRn)} {qmul (qneg a) S0n} {iN} m2 i0
  m3 = scale {qmul (qsub (qneg a) qzero) S0n} {qsub N (S qzero (suc n))} {iN} (fst qsl) i0
  m4 = scale {qsub N (S qzero (suc n))} {qmul (qsub (qneg a) qzero) Sa} {iN} (snd qsl) i0
  zi = qmul-respects (S qzero (suc n)) qone iN iN z (qEq-refl iN)
  zi1 = qle-of-qEq (qmul (S qzero (suc n)) iN) (qmul qone iN) zi
  zi2 = qle-of-qEq (qmul qone iN) (qmul (S qzero (suc n)) iN) (qEq-symm (qmul (S qzero (suc n)) iN) (qmul qone iN) zi)
  m5 = scale {qmul (qneg a) Sa} {qmul (qneg a) N} {iN} (scale-l {Sa} {N} {qneg a} (qle-step Sa ta (tm-nonneg na n)) na) i0
  m6 = scale-l {iN} {qone} {b} i1 hb
  m7 = scale-l {qone} {qadd Sbn tbn} {qneg a} hP na
  m8 = scale-l {Sbn} {qadd Sbn tbn} {b} (qle-step Sbn tbn (tm-nonneg hb n)) hb
  q = scale-l {iN} {qone} {TRn} i1 tR0
  TRi = lin (envOf qzero (TRn ∷ iN ∷ [])) (((pmul (atom 0) (atom 1)) , (pmul (atom 0) pone)) ∷ []) (1 ∷ []) 0 0
      (pmul (atom 0) (atom 1))
      (atom 0)
      (q , tt) refl
  r6 = scale-l {qmul TRn iN} {TRn} {qneg a} TRi na
  r2 = qmul-respects (qneg a) (qneg a) (qmul N iN) qone (qEq-refl (qneg a)) ic
  r2a = qle-of-qEq (qmul (qneg a) (qmul N iN)) (qmul (qneg a) qone) r2
  r2b = qle-of-qEq (qmul (qneg a) qone) (qmul (qneg a) (qmul N iN)) (qEq-symm (qmul (qneg a) (qmul N iN)) (qmul (qneg a) qone) r2)

E-slope : {a b R : QExpr} → qle a b → qclose a qzero R → qclose b qzero R → (n : ℕ) →
  qle (qmul (qsub b a) (qsub (eseq a (suc n)) (tm R n))) (qsub (eseq b (suc n)) (eseq a (suc n))) ×
  qle (qsub (eseq b (suc n)) (eseq a (suc n))) (qmul (qsub b a) (eseq b (suc n)))
E-slope {a} {b} {R} hab haR hbR n with qle-dec qzero a | qle-dec qzero b
... | yes ha | yes hb = E-slope-pp {a} {b} {R} ha hab haR n
... | yes ha | no hb = ⊥-elim (hb (qle-trans qzero a b ha hab))
... | no ha | no hb = E-slope-nn {a} {b} {R} ha hb hab hbR n
... | no ha | yes hb = E-slope-np {a} {b} {R} ha hb haR n

-- ── part 8: continuity — monotone, uniformly convergent on [−R, R], Lipschitz; exp of a REAL ──
S-nonneg : {y : QExpr} → qle qzero y → (n : ℕ) → qle qzero (S y n)
S-nonneg hy zero = qle-refl qzero
S-nonneg {y} hy (suc n) = qle-trans qzero (S y n) (S y (suc n)) (S-nonneg hy n) (qle-step (S y n) (tm y n) (tm-nonneg hy n))

E-mono : {a b : QExpr} → qle a b → (n : ℕ) → qle (eseq a (suc n)) (eseq b (suc n))
E-mono {a} {b} hab n with qle-dec qzero a | qle-dec qzero b
... | yes ha | yes hb =
  lin (envOf qzero (a ∷ b ∷ San ∷ Sbn ∷ tan ∷ tbn ∷ [])) (((pmul (padd (atom 1) (pneg (atom 0))) (atom 2)) , (padd (padd (atom 3) (atom 5)) (pneg (padd (atom 2) (atom 4))))) ∷ (pzero , (pmul (padd (atom 1) (pneg (atom 0))) (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0
    (padd (atom 2) (atom 4))
    (padd (atom 3) (atom 5))
    (l , p , tt) refl
  where
  San = S a n ; Sbn = S b n ; tan = tm a n ; tbn = tm b n
  l = fst (S-slope {a} {b} ha hab n)
  hd = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      pzero
      (padd (atom 1) (pneg (atom 0)))
      (hab , tt) refl
  p = qmul-nonneg (qsub b a) San hd (S-nonneg ha n)
... | yes ha | no hb = ⊥-elim (hb (qle-trans qzero a b ha hab))
... | no ha | yes hb = qle-trans (qinv' (S (qneg a) (suc n))) qone (S b (suc n))
                         (fst (snd (inv-facts (S-ge-one (neg-nonneg-of-not {a} ha) n)))) (S-ge-one hb n)
... | no ha | no hb =
  lin (envOf qzero (a ∷ b ∷ iA ∷ iB ∷ Sa ∷ ta ∷ Sb ∷ tb ∷ [])) (((pmul (padd (padd (atom 4) (atom 5)) (pneg (padd (atom 6) (atom 7)))) (pmul (atom 2) (atom 3))) , (padd (atom 3) (pneg (atom 2)))) ∷ ((pmul (pmul (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 6)) (pmul (atom 2) (atom 3))) , (pmul (padd (padd (atom 4) (atom 5)) (pneg (padd (atom 6) (atom 7)))) (pmul (atom 2) (atom 3)))) ∷ (pzero , (pmul (pmul (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 6)) (pmul (atom 2) (atom 3)))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (atom 2)
    (atom 3)
    (eD2 , g2 , g , tt) refl
  where
  Sa = S (qneg a) n ; ta = tm (qneg a) n ; Sb = S (qneg b) n ; tb = tm (qneg b) n
  A = S (qneg a) (suc n) ; B = S (qneg b) (suc n) ; iA = qinv' A ; iB = qinv' B
  na = neg-nonneg-of-not {a} ha
  nb = neg-nonneg-of-not {b} hb
  hab' = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      (pneg (atom 1))
      (pneg (atom 0))
      (hab , tt) refl
  hA = S-ge-one na n
  hB = S-ge-one nb n
  pAB = qmul-nonneg iA iB (fst (inv-facts hA)) (fst (inv-facts hB))
  eD = inv-diff hA hB
  eD2 = qle-of-qEq (qmul (qsub A B) (qmul iA iB)) (qsub iB iA) (qEq-symm (qsub iB iA) (qmul (qsub A B) (qmul iA iB)) eD)
  g2 = scale {qmul (qsub (qneg a) (qneg b)) Sb} {qsub A B} {qmul iA iB} (fst (S-slope {qneg b} {qneg a} nb hab' n)) pAB
  hd' = lin (envOf qzero (a ∷ b ∷ [])) (((pneg (atom 1)) , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0
      pzero
      (padd (pneg (atom 0)) (pneg (pneg (atom 1))))
      (hab' , tt) refl
  g = qmul-nonneg (qmul (qsub (qneg a) (qneg b)) Sb) (qmul iA iB) (qmul-nonneg (qsub (qneg a) (qneg b)) Sb hd' (S-nonneg nb n)) pAB

E-nonneg : (x : QExpr) (n : ℕ) → qle qzero (eseq x (suc n))
E-nonneg x n with qle-dec qzero x
... | yes hx = qle-trans qzero qone (S x (suc n)) (qle-of-qlt qzero qone qone-pos) (S-ge-one hx n)
... | no hx = fst (inv-facts (S-ge-one (neg-nonneg-of-not {x} hx) n))

-- within R of zero, E_(n+1)(x) ≤ S_(n+1)(R)
E-le-SR : {x R : QExpr} → qclose x qzero R → (n : ℕ) → qle (eseq x (suc n)) (S R (suc n))
E-le-SR {x} {R} h n = subst (λ z → qle (eseq x (suc n)) z) (eseq-pos hR (suc n)) (E-mono {x} {R} xR n)
  where
  hR = lin (envOf qzero (x ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ ((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ 1 ∷ []) 1 0
      pzero
      (atom 1)
      ((fst h) , (snd h) , tt) refl
  xR = lin (envOf qzero (x ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0
      (atom 0)
      (atom 1)
      ((fst h) , tt) refl

-- the partial sums of R ≥ 0 are bounded, all of them
S-bounded : {R : QExpr} → qle qzero R → Σ QExpr (λ H → (n : ℕ) → qle (S R n) H)
S-bounded {R} hR = qadd (S R K) (qadd (tm R K) (tm R K)) , bnd
  where
  K = fst (good-exists R)
  hg : Good R K
  hg = snd (good-exists R)
  at : (n j : ℕ) → qle (S R n) (qadd (S R (n + j)) (qadd (tm R (n + j)) (tm R (n + j))))
  at n j =
    lin (envOf qzero (Sn ∷ Snj ∷ tnj ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (padd (atom 2) (atom 2))) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (atom 0)
      (padd (atom 1) (padd (atom 2) (atom 2)))
      (sm , tw , tt) refl
    where
    Sn = S R n ; Snj = S R (n + j) ; tnj = tm R (n + j)
    sm = S-mono hR n j
    tw = two-nonneg hR (n + j)
  bnd : (n : ℕ) → qle (S R n) (qadd (S R K) (qadd (tm R K) (tm R K)))
  bnd n with ≤-total K n
  ... | inl h = snd (S-between hR hg n h)
  ... | inr h with le-ex h
  ... | j , e = subst (λ m → qle (S R n) (qadd (S R m) (qadd (tm R m) (tm R m)))) (sym e) (at n j)

-- UNIFORM CONVERGENCE on [−R, R]: one index serves every argument there
E-unif : {R : QExpr} → qle qzero R → (k : ℕ) →
  Σ ℕ (λ N → (y : QExpr) → qclose y qzero R → (m n : ℕ) → N ≤ m → N ≤ n → qclose (eseq y m) (eseq y n) (qeps k))
E-unif {R} hR k = suc N , (λ y hy m n hm hn → at y hy (qle-dec qzero y) m n hm hn)
  where
  K = fst (good-exists R)
  hg : Good R K
  hg = snd (good-exists R)
  N = fst (tm-small hR {K} hg k)
  hKN : K ≤ N
  hKN = fst (snd (tm-small hR {K} hg k))
  hN : (n : ℕ) → N ≤ n → qle (qadd (tm R n) (tm R n)) (qeps k)
  hN = snd (snd (tm-small hR {K} hg k))
  ek = qeps k
  hek : qle qzero ek
  hek = qeps-nonneg k
  key : (z : QExpr) → qle qzero z → qle z R → (a b : ℕ) → N ≤ a → a ≤ b →
    qle (S z a) (qadd (S z b) ek) × qle (S z b) (qadd (S z a) ek)
  key z hz hzR a b ha hab with le-ex hab
  ... | j , refl = qle-trans (S z a) (S z (a + j)) (qadd (S z (a + j)) ek) (S-mono hz a j) (qle-step (S z (a + j)) ek hek) ,
    lin (envOf qzero (Sa ∷ Sab ∷ tza ∷ tzab ∷ tRa ∷ ek ∷ [])) (((padd (atom 1) (padd (atom 3) (atom 3))) , (padd (atom 0) (padd (atom 2) (atom 2)))) ∷ (pzero , (atom 3)) ∷ ((atom 2) , (atom 4)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 2 ∷ 2 ∷ 1 ∷ []) 0 0
      (atom 1)
      (padd (atom 0) (atom 5))
      (t1 , t2 , t4 , t3 , tt) refl
    where
    Sa = S z a ; Sab = S z (a + j) ; tza = tm z a ; tzab = tm z (a + j) ; tRa = tm R a
    gz : Good z a
    gz = qle-trans (qadd z z) (qadd R R) (qnat (suc a)) (qadd-le-add {z} {R} {z} {R} hzR hzR) (good-mono {R} {K} {a} hg (≤-trans hKN ha))
    t1 = tail-tele {z} hz {a} gz j
    t2 = tm-nonneg hz (a + j)
    t3 = hN a ha
    t4 = tm-mono {z} {R} hz hzR a
  keyc : (z : QExpr) → qle qzero z → qle z R → (m n : ℕ) → N ≤ m → N ≤ n → qclose (S z m) (S z n) ek
  keyc z hz hzR m n hm hn with ≤-total m n
  ... | inl h = close-of {S z m} {S z n} {ek} (fst (key z hz hzR m n hm h)) (snd (key z hz hzR m n hm h))
  ... | inr h = close-of {S z m} {S z n} {ek} (snd (key z hz hzR n m hn h)) (fst (key z hz hzR n m hn h))
  at : (y : QExpr) → qclose y qzero R → (d : Dec (qle qzero y)) → (m n : ℕ) → suc N ≤ m → suc N ≤ n →
    qclose (eseqD y d m) (eseqD y d n) ek
  at y hy (yes h) m n hm hn = keyc y h (lin (envOf qzero (y ∷ R ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0
        (atom 0)
        (atom 1)
        ((fst hy) , tt) refl) m n (Prelude.Nat.≤-pred hm) (Prelude.Nat.≤-pred hn)
  at y hy (no h) m n hm hn =
    inv-lip {S (qneg y) m} {S (qneg y) n} {ek} (S-ge-one' {qneg y} nh (≤-trans (s≤s z≤n) hm)) (S-ge-one' {qneg y} nh (≤-trans (s≤s z≤n) hn))
      (keyc (qneg y) nh (lin (envOf qzero (y ∷ R ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0
        (pneg (atom 0))
        (atom 1)
        ((snd hy) , tt) refl) m n (Prelude.Nat.≤-pred hm) (Prelude.Nat.≤-pred hn))
    where
    nh : qle qzero (qneg y)
    nh = neg-nonneg-of-not {y} h

-- LIPSCHITZ on [−R, R]: |E(a) − E(b)| ≤ |a − b|·S_(n+1)(R)
E-lip : {a b R e : QExpr} → qclose a qzero R → qclose b qzero R → qclose a b e → (n : ℕ) →
  qclose (eseq a (suc n)) (eseq b (suc n)) (qmul e (S R (suc n)))
E-lip {a} {b} {R} {e} ha hb h n with qle-total a b
... | inl hab =
  lin (envOf qzero (a ∷ b ∷ e ∷ Ea ∷ Eb ∷ SR ∷ [])) (((atom 3) , (atom 4)) ∷ ((pmul (atom 2) (atom 4)) , (pmul (atom 2) (atom 5))) ∷ (pzero , (pmul (atom 2) (atom 4))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (padd (atom 3) (pneg (atom 4)))
    (pmul (atom 2) (atom 5))
    (m , f2 , p , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ e ∷ Ea ∷ Eb ∷ SR ∷ [])) (((padd (atom 4) (pneg (atom 3))) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 4))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (atom 4)) , (pmul (atom 2) (atom 4))) ∷ ((pmul (atom 2) (atom 4)) , (pmul (atom 2) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (pneg (pmul (atom 2) (atom 5)))
    (padd (atom 3) (pneg (atom 4)))
    (u , f1 , f2 , tt) refl
  where
  Ea = eseq a (suc n) ; Eb = eseq b (suc n) ; SR = S R (suc n)
  he = lin (envOf qzero (a ∷ b ∷ e ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 1 ∷ []) 1 0
      pzero
      (atom 2)
      ((fst h) , (snd h) , tt) refl
  u = snd (E-slope {a} {b} {R} hab ha hb n)
  m = E-mono {a} {b} hab n
  f1 = scale {qsub b a} {e} {Eb} (lin (envOf qzero (a ∷ b ∷ e ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0
      (padd (atom 1) (pneg (atom 0)))
      (atom 2)
      ((snd h) , tt) refl) (E-nonneg b n)
  f2 = scale-l {Eb} {SR} {e} (E-le-SR {b} {R} hb n) he
  p = qmul-nonneg e Eb he (E-nonneg b n)
... | inr hba =
  lin (envOf qzero (a ∷ b ∷ e ∷ Ea ∷ Eb ∷ SR ∷ [])) (((padd (atom 3) (pneg (atom 4))) , (pmul (padd (atom 0) (pneg (atom 1))) (atom 3))) ∷ ((pmul (padd (atom 0) (pneg (atom 1))) (atom 3)) , (pmul (atom 2) (atom 3))) ∷ ((pmul (atom 2) (atom 3)) , (pmul (atom 2) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (padd (atom 3) (pneg (atom 4)))
    (pmul (atom 2) (atom 5))
    (u , f1 , f2 , tt) refl ,
  lin (envOf qzero (a ∷ b ∷ e ∷ Ea ∷ Eb ∷ SR ∷ [])) (((atom 4) , (atom 3)) ∷ ((pmul (atom 2) (atom 3)) , (pmul (atom 2) (atom 5))) ∷ (pzero , (pmul (atom 2) (atom 3))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    (pneg (pmul (atom 2) (atom 5)))
    (padd (atom 3) (pneg (atom 4)))
    (m , f2 , p , tt) refl
  where
  Ea = eseq a (suc n) ; Eb = eseq b (suc n) ; SR = S R (suc n)
  he = lin (envOf qzero (a ∷ b ∷ e ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 1 ∷ []) 1 0
      pzero
      (atom 2)
      ((fst h) , (snd h) , tt) refl
  u = snd (E-slope {b} {a} {R} hba hb ha n)
  m = E-mono {b} {a} hba n
  f1 = scale {qsub a b} {e} {Ea} (lin (envOf qzero (a ∷ b ∷ e ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0
      (padd (atom 0) (pneg (atom 1)))
      (atom 2)
      ((fst h) , tt) refl) (E-nonneg a n)
  f2 = scale-l {Ea} {SR} {e} (E-le-SR {a} {R} ha n) he
  p = qmul-nonneg e Ea he (E-nonneg a n)

-- exp of an operational REAL: E_n(x_n), Cauchy by uniform convergence and the Lipschitz bound
rexpR-cauchy : (x : RExpr) (k : ℕ) →
  Σ ℕ (λ N → (m n : ℕ) → N ≤ m → N ≤ n → qclose (eseq (seq x m) m) (eseq (seq x n) n) (qeps k))
rexpR-cauchy x k = suc (N0 + N1 + N2) , go
  where
  B = fst (rbounded x)
  N0 = fst (snd (rbounded x))
  hb : (n : ℕ) → N0 ≤ n → qclose (seq x n) qzero (qofInt (pow2 B))
  hb = snd (snd (rbounded x))
  Rv = qofInt (pow2 B)
  hR : qle qzero Rv
  hR = qofInt-le zeroI (pow2 B) (pow2-nonneg B)
  H = fst (S-bounded {Rv} hR)
  hH : (n : ℕ) → qle (S Rv n) H
  hH = snd (S-bounded {Rv} hR)
  C = fst (qexpr-bound H)
  PC = qofInt (pow2 C)
  hC : qle H PC
  hC = qle-respects (qsub H qzero) H PC PC (sub0 H) (qEq-refl PC) (fst (snd (qexpr-bound H)))
  N1 = fst (E-unif {Rv} hR (suc k))
  hU = snd (E-unif {Rv} hR (suc k))
  N2 = fst (cauchy x (suc k + C))
  hX = snd (cauchy x (suc k + C))
  e1 = qeps (suc k) ; eC = qeps (suc k + C) ; ek = qeps k
  go : (m n : ℕ) → suc (N0 + N1 + N2) ≤ m → suc (N0 + N1 + N2) ≤ n → qclose (eseq (seq x m) m) (eseq (seq x n) n) ek
  go m zero hm ()
  go m (suc n') hm hn =
    qclose-mono (eseq (seq x m) m) (eseq (seq x (suc n')) (suc n')) (qadd e1 (qmul eC SS)) ek
      (qclose-trans (eseq (seq x m) m) (eseq (seq x m) (suc n')) (eseq (seq x (suc n')) (suc n')) e1 (qmul eC SS) u1 l1)
      (lin (envOf qzero (e1 ∷ eC ∷ SS ∷ PC ∷ ek ∷ [])) (((pmul (atom 1) (atom 2)) , (pmul (atom 1) (atom 3))) ∷ ((pmul (atom 3) (atom 1)) , (atom 0)) ∷ ((padd (atom 0) (atom 0)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
        (padd (atom 0) (pmul (atom 1) (atom 2)))
        (atom 4)
        (l2 , e2 , e3 , tt) refl)
    where
    up : suc (N0 + N1 + N2) ≤ m → (N0 + N1 + N2) ≤ m
    up h = ≤-trans ≤-suc h
    m0 = ≤-trans (≤-+r N0 N1) (≤-trans (≤-+r (N0 + N1) N2) (up hm))
    n0 = ≤-trans (≤-+r N0 N1) (≤-trans (≤-+r (N0 + N1) N2) (≤-trans ≤-suc hn))
    m1 = ≤-trans (Prelude.Nat.≤-+-l N0 N1) (≤-trans (≤-+r (N0 + N1) N2) (up hm))
    n1 = ≤-trans (Prelude.Nat.≤-+-l N0 N1) (≤-trans (≤-+r (N0 + N1) N2) (≤-trans ≤-suc hn))
    m2 = ≤-trans (Prelude.Nat.≤-+-l (N0 + N1) N2) (up hm)
    n2 = ≤-trans (Prelude.Nat.≤-+-l (N0 + N1) N2) (≤-trans ≤-suc hn)
    SS = S Rv (suc n')
    u1 = hU (seq x m) (hb m m0) m (suc n') m1 n1
    l1 = E-lip {seq x m} {seq x (suc n')} {Rv} {eC} (hb m m0) (hb (suc n') n0) (hX m (suc n') m2 n2) n'
    l2 = scale-l {SS} {PC} {eC} (qle-trans SS H PC (hH (suc n')) hC) (qeps-nonneg (suc k + C))
    e2 = qle-of-qEq (qmul PC eC) e1 (qpow2-mul-eps C (suc k))
    e3 = qle-of-qEq (qadd e1 e1) ek (qeps-succ-add k)

rexpR : RExpr → RExpr
rexpR x = rexpr (λ n → eseq (seq x n) n) (rexpR-cauchy x)
