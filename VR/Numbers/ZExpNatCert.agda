-- VR.Numbers.ZExpNatCert — a partial sum of exp, computed on naturals, is below exp. Twin of ../ZTL/lean/ZExpNatCert.lean
-- (2026-12-17). QZ's interval certificate (qz_icert.py, Logik1) checks the Gaussian quantile and Hoeffding's bound on
-- naturals: δ·S_N(x) ≥ c, the sum carried as (s, a, q) = ivexp n d N with s/q = S_N(n/d), a/q = t_N(n/d).
-- ivexp-s / ivexp-a: the invariant; S-le-rexp: S_N(x) ≤ exp x for x ≥ 0 at every N; quantile-sound: q·D ≤ s·(M+1) on
-- naturals gives D/(M+1) ≤ exp(n/(d+1)). The probability inequality itself stays a premise. --safe --without-K.
module VR.Numbers.ZExpNatCert where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.CRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qmul-nonneg; qinv'-nonneg-of-pos; RExpr; seq; rofQ; rle; rle-trans)
open import VR.Numbers.RealsMetricLim using (rle-rofQ)
open import VR.Numbers.ZExp using (qnat; qnat-add; qnat-mono; qnat-nonneg; qnat-succ-pos; qnat-ne-zero; tm; S; S-mono;
  eseq; eseq-pos; rexp; rle-of-eventually; le-ex; le-cancel)
open import VR.Numbers.ZLn using (qnat-mul)
open CRN qcr using () renaming (eq-of-normC to qring)

-- the triple, as qz_icert.py writes it (a record, not nested pairs: no tuple to infer)
record Tri : Set where
  constructor tri
  field
    ts ta tq : ℕ
open Tri

ivexp : ℕ → ℕ → ℕ → Tri
ivexp n d zero = tri 0 1 1
ivexp n d (suc k) = tri ((ts t + ta t) * (d * suc k)) (ta t * n) (tq t * (d * suc k))
  where
  t = ivexp n d k

xr : ℕ → ℕ → QExpr
xr n d = qmul (qnat n) (qinv' (qnat d))

-- q · (d·k) as a product of numerals
dk : (q d k : ℕ) → qEq (qnat (q * (suc d * suc k))) (qmul (qnat q) (qmul (qnat (suc d)) (qnat (suc k))))
dk q d k = qEq-trans (qnat (q * (suc d * suc k))) (qmul (qnat q) (qnat (suc d * suc k)))
  (qmul (qnat q) (qmul (qnat (suc d)) (qnat (suc k))))
  (qnat-mul q (suc d * suc k))
  (qmul-respects (qnat q) (qnat q) (qnat (suc d * suc k)) (qmul (qnat (suc d)) (qnat (suc k)))
    (qEq-refl (qnat q)) (qnat-mul (suc d) (suc k)))

-- q > 0
ivexp-q : (n d k : ℕ) → qlt qzero (qnat (tq (ivexp n (suc d) k)))
ivexp-q n d zero = qnat-succ-pos 0
ivexp-q n d (suc k) =
  qlt-respects qzero qzero (qmul (qnat q) (qmul (qnat (suc d)) (qnat (suc k)))) (qnat (q * (suc d * suc k)))
    (qEq-refl qzero) (qEq-symm (qnat (q * (suc d * suc k))) (qmul (qnat q) (qmul (qnat (suc d)) (qnat (suc k)))) (dk q d k))
    (qmul-pos (qnat q) (qmul (qnat (suc d)) (qnat (suc k))) (ivexp-q n d k)
      (qmul-pos (qnat (suc d)) (qnat (suc k)) (qnat-succ-pos d) (qnat-succ-pos k)))
  where
  q = tq (ivexp n (suc d) k)

-- the next term: tm x k · q = a
ivexp-a : (n d k : ℕ) → qEq (qmul (tm (xr n (suc d)) k) (qnat (tq (ivexp n (suc d) k)))) (qnat (ta (ivexp n (suc d) k)))
ivexp-a n d zero = qring (envOf qzero []) (pmul pone (padd pone pzero)) (padd pone pzero) refl
ivexp-a n d (suc k) =
  qEq-trans L (qmul T' (qmul Q (qmul D K))) (qnat (a * n))
    (qmul-respects T' T' (qnat (q * (suc d * suc k))) (qmul Q (qmul D K)) (qEq-refl T') (dk q d k))
    (qEq-trans (qmul T' (qmul Q (qmul D K))) R1 (qnat (a * n)) e1
      (qEq-trans R1 R2 (qnat (a * n)) e2
        (qEq-trans R2 (qmul (qnat a) N) (qnat (a * n)) e3 (qEq-symm (qnat (a * n)) (qmul (qnat a) N) (qnat-mul a n)))))
  where
  x = xr n (suc d)
  Tk = tm x k
  t = ivexp n (suc d) k
  q = tq t
  a = ta t
  Q = qnat q
  N = qnat n
  D = qnat (suc d)
  K = qnat (suc k)
  iD = qinv' D
  iK = qinv' K
  T' = tm x (suc k)
  L = qmul T' (qnat (q * (suc d * suc k)))
  R1 = qmul (qmul (qmul Tk Q) (qmul N (qmul D iD))) (qmul K iK)
  R2 = qmul (qmul (qnat a) (qmul N qone)) qone
  e1 : qEq (qmul T' (qmul Q (qmul D K))) R1
  e1 = qring (envOf qzero (Tk ∷ N ∷ iD ∷ iK ∷ Q ∷ D ∷ K ∷ []))
    (pmul (pmul (pmul (atom 0) (pmul (atom 1) (atom 2))) (atom 3)) (pmul (atom 4) (pmul (atom 5) (atom 6))))
    (pmul (pmul (pmul (atom 0) (atom 4)) (pmul (atom 1) (pmul (atom 5) (atom 2)))) (pmul (atom 6) (atom 3))) refl
  e2 : qEq R1 R2
  e2 = qmul-respects (qmul (qmul Tk Q) (qmul N (qmul D iD))) (qmul (qnat a) (qmul N qone)) (qmul K iK) qone
    (qmul-respects (qmul Tk Q) (qnat a) (qmul N (qmul D iD)) (qmul N qone) (ivexp-a n d k)
      (qmul-respects N N (qmul D iD) qone (qEq-refl N) (qmul-inv'-cancel D (qnat-ne-zero d))))
    (qmul-inv'-cancel K (qnat-ne-zero k))
  e3 : qEq R2 (qmul (qnat a) N)
  e3 = qring (envOf qzero (qnat a ∷ N ∷ [])) (pmul (pmul (atom 0) (pmul (atom 1) pone)) pone) (pmul (atom 0) (atom 1)) refl

-- the partial sum: S x k · q = s
ivexp-s : (n d k : ℕ) → qEq (qmul (S (xr n (suc d)) k) (qnat (tq (ivexp n (suc d) k)))) (qnat (ts (ivexp n (suc d) k)))
ivexp-s n d zero = qring (envOf qzero []) (pmul pzero (padd pone pzero)) pzero refl
ivexp-s n d (suc k) =
  qEq-trans L (qmul (qadd Sk Tk) (qmul Q (qmul D K))) (qnat ((s + a) * (suc d * suc k)))
    (qmul-respects (qadd Sk Tk) (qadd Sk Tk) (qnat (q * (suc d * suc k))) (qmul Q (qmul D K)) (qEq-refl (qadd Sk Tk)) (dk q d k))
    (qEq-trans (qmul (qadd Sk Tk) (qmul Q (qmul D K))) R1 (qnat ((s + a) * (suc d * suc k))) e1
      (qEq-trans R1 R2 (qnat ((s + a) * (suc d * suc k))) e2 (qEq-symm (qnat ((s + a) * (suc d * suc k))) R2 e3)))
  where
  x = xr n (suc d)
  Sk = S x k
  Tk = tm x k
  t = ivexp n (suc d) k
  q = tq t
  s = ts t
  a = ta t
  Q = qnat q
  D = qnat (suc d)
  K = qnat (suc k)
  L = qmul (qadd Sk Tk) (qnat (q * (suc d * suc k)))
  R1 = qmul (qadd (qmul Sk Q) (qmul Tk Q)) (qmul D K)
  R2 = qmul (qadd (qnat s) (qnat a)) (qmul D K)
  e1 : qEq (qmul (qadd Sk Tk) (qmul Q (qmul D K))) R1
  e1 = qring (envOf qzero (Sk ∷ Tk ∷ Q ∷ D ∷ K ∷ []))
    (pmul (padd (atom 0) (atom 1)) (pmul (atom 2) (pmul (atom 3) (atom 4))))
    (pmul (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) (pmul (atom 3) (atom 4))) refl
  e2 : qEq R1 R2
  e2 = qmul-respects (qadd (qmul Sk Q) (qmul Tk Q)) (qadd (qnat s) (qnat a)) (qmul D K) (qmul D K)
    (qadd-respects (qmul Sk Q) (qnat s) (qmul Tk Q) (qnat a) (ivexp-s n d k) (ivexp-a n d k)) (qEq-refl (qmul D K))
  e3 : qEq (qnat ((s + a) * (suc d * suc k))) R2
  e3 = qEq-trans (qnat ((s + a) * (suc d * suc k))) (qmul (qnat (s + a)) (qnat (suc d * suc k))) R2
    (qnat-mul (s + a) (suc d * suc k))
    (qmul-respects (qnat (s + a)) (qadd (qnat s) (qnat a)) (qnat (suc d * suc k)) (qmul D K)
      (qnat-add s a) (qnat-mul (suc d) (suc k)))

-- a partial sum of a non-negative argument is below exp, at every index
S-le-rexp : {x : QExpr} → qle qzero x → (N : ℕ) → rle (rofQ (S x N)) (rexp x)
S-le-rexp {x} hx N = rle-of-eventually {rofQ (S x N)} {rexp x} N step
  where
  step : (m : ℕ) → N ≤ m → qle (S x N) (eseq x m)
  step m hm = subst (λ z → qle (S x N) z) (sym (eseq-pos hx m))
    (subst (λ j → qle (S x N) (S x j)) (sym (Σ.snd (le-ex hm))) (S-mono hx N (Σ.fst (le-ex hm))))

xr-nonneg : (n d : ℕ) → qle qzero (xr n (suc d))
xr-nonneg n d = qmul-nonneg (qnat n) (qinv' (qnat (suc d))) (qnat-nonneg n) (qinv'-nonneg-of-pos (qnat (suc d)) (qnat-succ-pos d))

-- THE QUANTILE CHECK IS SOUND: q·D ≤ s·(M+1) on naturals gives D/(M+1) ≤ exp(n/(d+1)), i.e. exp(−x) ≤ (M+1)/D
quantile-sound : (n d D M N : ℕ) → tq (ivexp n (suc d) N) * D ≤ ts (ivexp n (suc d) N) * suc M →
  rle (rofQ (qmul (qnat D) (qinv' (qnat (suc M))))) (rexp (xr n (suc d)))
quantile-sound n d D M N h =
  rle-trans (rofQ lo) (rofQ Sx) (rexp (xr n (suc d))) (rle-rofQ lo Sx le) (S-le-rexp (xr-nonneg n d) N)
  where
  t = ivexp n (suc d) N
  q = tq t
  s = ts t
  Sx = S (xr n (suc d)) N
  Q = qnat q
  Dn = qnat D
  Mn = qnat (suc M)
  iM = qinv' Mn
  lo = qmul Dn iM
  c = qmul Q Mn
  -- c·lo = (Q·D)·(M·iM) = Q·D ;  c·Sx = (Sx·Q)·M = s·M
  l1 : qEq (qmul c lo) (qnat (q * D))
  l1 = qEq-trans (qmul c lo) (qmul (qmul Q Dn) (qmul Mn iM)) (qnat (q * D))
    (qring (envOf qzero (Q ∷ Mn ∷ Dn ∷ iM ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3)))
      (pmul (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) refl)
    (qEq-trans (qmul (qmul Q Dn) (qmul Mn iM)) (qmul (qmul Q Dn) qone) (qnat (q * D))
      (qmul-respects (qmul Q Dn) (qmul Q Dn) (qmul Mn iM) qone (qEq-refl (qmul Q Dn)) (qmul-inv'-cancel Mn (qnat-ne-zero M)))
      (qEq-trans (qmul (qmul Q Dn) qone) (qmul Q Dn) (qnat (q * D)) (qmul-one (qmul Q Dn)) (qEq-symm (qnat (q * D)) (qmul Q Dn) (qnat-mul q D))))
  l2 : qEq (qnat (s * suc M)) (qmul c Sx)
  l2 = qEq-trans (qnat (s * suc M)) (qmul (qmul Sx Q) Mn) (qmul c Sx)
    (qEq-trans (qnat (s * suc M)) (qmul (qnat s) Mn) (qmul (qmul Sx Q) Mn) (qnat-mul s (suc M))
      (qmul-respects (qnat s) (qmul Sx Q) Mn Mn (qEq-symm (qmul Sx Q) (qnat s) (ivexp-s n d N)) (qEq-refl Mn)))
    (qring (envOf qzero (Sx ∷ Q ∷ Mn ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (pmul (atom 1) (atom 2)) (atom 0)) refl)
  cle : qle (qmul c lo) (qmul c Sx)
  cle = qle-respects (qnat (q * D)) (qmul c lo) (qnat (s * suc M)) (qmul c Sx)
    (qEq-symm (qmul c lo) (qnat (q * D)) l1) l2 (qnat-mono h)
  le : qle lo Sx
  le = le-cancel c lo Sx (qmul-pos Q Mn (ivexp-q n d N) (qnat-succ-pos M)) cle
