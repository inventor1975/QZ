-- VR.Numbers.ZRealCF — VR's operational reals are a constructive ordered field, so check_none holds on VR's continuum.
-- Twin of ../ZTL/lean/ZRealCF.lean (2026-11-27). VR's pre-reals RExpr (sequences of pre-rationals with a Cauchy
-- modulus, VR.Numbers.RealsOp) with rle, rlt satisfy every law of ZField.CFLaws. Each law is proved at ONE well-chosen
-- index of the sequences, where the comparison of two pre-rationals is decidable (qle-total), and carried to the tail by
-- the modulus — no excluded middle on reals. Part 1: VR's ordered ring with a half. --safe --without-K, no postulates.
-- Written with AI.
module VR.Numbers.ZRealCF where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; ≤-refl; ≤-trans; ≤-+-r; ≤-+-l)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.IntegersOrd using (pow2)
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RealsOp
open import VR.Numbers.ZLn using (qeps-mul)
open import VR.Numbers.ZNumBin using (D)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZIv using (Box)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZNone using (Sys; Cert; All)
import VR.Numbers.ZNone as ZN

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

numeral-seq-nonneg : (c m : ℕ) → qle qzero (seq (CRN.numeral rcr c) m)
numeral-seq-nonneg zero m = qle-refl qzero
numeral-seq-nonneg (suc c) m = lin (envOf qzero (seq (CRN.numeral rcr c) m ∷ [])) ((pzero , atom 0) ∷ (pzero , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (padd pone (atom 0))
  (numeral-seq-nonneg c m , (qle-of-qlt qzero qone qone-pos , tt)) refl

numeral-seq-ge-one : (c m : ℕ) → qle qone (seq (CRN.numeral rcr (suc c)) m)
numeral-seq-ge-one c m = lin (envOf qzero (seq (CRN.numeral rcr c) m ∷ [])) ((pzero , atom 0) ∷ []) (1 ∷ []) 0 0 pone (padd pone (atom 0))
  (numeral-seq-nonneg c m , tt) refl

-- VR's pre-reals as an ordered ring (lt is that structure's a + 1 ≤ b, unused here)
rle-add-right : {a b : RExpr} (c : RExpr) → rle a b → rle (radd a c) (radd b c)
rle-add-right {a} {b} c h k = fst (h k) , go
  where
  go : (n : ℕ) → fst (h k) ≤ n → qle (qsub (qadd (seq a n) (seq c n)) (qadd (seq b n) (seq c n))) (qeps k)
  go n hn = (lin (envOf qzero (Aa ∷ Bb ∷ Cc ∷ e ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (atom 2)) (pneg (padd (atom 1) (atom 2)))) (atom 3) ((snd (h k) n hn) , tt) refl)
    where Aa = seq a n ; Bb = seq b n ; Cc = seq c n ; e = qeps k

rzero-le-one : rle rzero rone
rzero-le-one k = 0 , λ n _ → (lin (envOf qzero (e ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 (padd pzero (pneg pone)) (atom 0) ((qeps-nonneg k) , tt) refl)
  where e = qeps k

rone-pos : ¬ rle rone rzero
rone-pos h = OCR.one-pos qocr (lin (envOf qzero (e1 ∷ [])) (((padd pone (pneg pzero)) , (atom 0)) ∷ ((padd (atom 0) (atom 0)) , pone) ∷ []) (2 ∷ 1 ∷ []) 0 0 pone pzero (h0 , e2 , tt) refl)
  where
  e1 = qeps 1
  h0 = snd (h 1) (fst (h 1)) ≤-refl
  e2 = qle-of-qEq (qadd (qeps 1) (qeps 1)) qone (qEq-trans (qadd (qeps 1) (qeps 1)) (qeps 0) qone (qeps-succ-add 0) qeps-zero)

rle-of-smul : (c : ℕ) {x : RExpr} → rle rzero (rmul (CRN.numeral rcr (suc c)) x) → rle rzero x
rle-of-smul c {x} h k = fst (h k) , λ n hn → go n hn (qle-total qzero (seq x n))
  where
  go : (n : ℕ) → fst (h k) ≤ n → (qle qzero (seq x n) ⊎ qle (seq x n) qzero) → qle (qsub qzero (seq x n)) (qeps k)
  go n hn (inl hx) = (lin (envOf qzero (X ∷ e ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (atom 0))) (atom 1) (hx , (qeps-nonneg k) , tt) refl)
    where X = seq x n ; e = qeps k
  go n hn (inr hx) = (lin (envOf qzero (X ∷ Cn ∷ e ∷ [])) (((padd pzero (pneg (pmul (atom 1) (atom 0)))) , (atom 2)) ∷ (pzero , (pmul (padd (atom 1) (pneg pone)) (pneg (atom 0)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (atom 0))) (atom 2) (h0 , m , tt) refl)
    where
    X = seq x n ; e = qeps k ; Cn = seq (CRN.numeral rcr (suc c)) n
    h0 = snd (h k) n hn
    hc = numeral-seq-ge-one c n
    m = qmul-nonneg (qadd Cn (qneg qone)) (qneg X) (lin (envOf qzero (Cn ∷ [])) ((pone , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg pone)) (hc , tt) refl) (lin (envOf qzero (X ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (hx , tt) refl)

rocr : OCR RExpr
rocr = record
  { cr = rcr ; le = rle ; lt = λ a b → rle (radd a rone) b ; lt-def = λ a b → mk↔ (λ h → h) (λ h → h)
  ; le-respects = λ {a} {a'} {b} {b'} → rle-respects a a' b b' ; le-refl = rle-refl
  ; le-trans = λ {a} {b} {c} → rle-trans a b c ; le-add-right = λ {a} {b} c → rle-add-right {a} {b} c
  ; zero-le-one = rzero-le-one ; one-pos = rone-pos ; le-of-smul = λ c {x} → rle-of-smul c {x} }

-- the half and the products of non-negatives
rhalf : RExpr
rhalf = rofQ (qeps 1)

rhalf-spec : rEq (radd rhalf rhalf) rone
rhalf-spec = rEq-of-seq (radd rhalf rhalf) rone (λ n → qEq-trans (qadd (qeps 1) (qeps 1)) (qeps 0) qone (qeps-succ-add 0) qeps-zero)

rmul-nonneg : {a b : RExpr} → rle rzero a → rle rzero b → rle rzero (rmul a b)
rmul-nonneg {a} {b} ha hb k = S , λ n hn → go n hn (qle-total qzero (seq a n)) (qle-total qzero (seq b n))
  where
  A = fst (rbounded a) ; Na = fst (snd (rbounded a)) ; hA = snd (snd (rbounded a))
  B = fst (rbounded b) ; Nb = fst (snd (rbounded b)) ; hB = snd (snd (rbounded b))
  N1 = fst (ha (k + B)) ; N2 = fst (hb (k + A))
  S = Na + Nb + N1 + N2
  go : (n : ℕ) → S ≤ n → (qle qzero (seq a n) ⊎ qle (seq a n) qzero) → (qle qzero (seq b n) ⊎ qle (seq b n) qzero) →
    qle (qsub qzero (qmul (seq a n) (seq b n))) (qeps k)
  go n hn (inl a0) (inl b0) = (lin (envOf qzero (x ∷ y ∷ e ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (pmul (atom 0) (atom 1)))) (atom 2) ((qmul-nonneg x y a0 b0) , hk , tt) refl)
    where x = seq a n ; y = seq b n ; e = qeps k ; hk = qeps-nonneg k
  go n hn (inl a0) (inr b0) = (lin (envOf qzero (x ∷ y ∷ e1 ∷ P ∷ e ∷ [])) ((pzero , (pmul (padd (atom 1) (atom 2)) (atom 0))) ∷ ((pmul (atom 0) (atom 2)) , (pmul (atom 3) (atom 2))) ∷ ((pmul (atom 3) (atom 2)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (pmul (atom 0) (atom 1)))) (atom 4) (m1 , m2 , pa , tt) refl)
    where
    x = seq a n ; y = seq b n ; e = qeps k ; e1 = qeps (k + A) ; P = qofInt (pow2 A)
    g1 = ≤-trans (le4a Na Nb N1 N2) hn
    lb = snd (hb (k + A)) n (≤-trans (le4d Na Nb N1 N2) hn)
    m1 = qmul-nonneg (qadd y e1) x (lin (envOf qzero (y ∷ e1 ∷ [])) (((padd pzero (pneg (atom 0))) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (atom 1)) (lb , tt) refl) a0
    m2 = qmul-le-mul-of-nonneg x P e1 (lin (envOf qzero (x ∷ P ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (hA n g1)) , tt) refl) (qeps-nonneg (k + A))
    pa = qle-of-qEq (qmul P e1) e (qpow2-mul-eps A k)
  go n hn (inr a0) (inl b0) = (lin (envOf qzero (x ∷ y ∷ e2 ∷ Q ∷ e ∷ [])) ((pzero , (pmul (padd (atom 0) (atom 2)) (atom 1))) ∷ ((pmul (atom 1) (atom 2)) , (pmul (atom 3) (atom 2))) ∷ ((pmul (atom 3) (atom 2)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (pmul (atom 0) (atom 1)))) (atom 4) (m1 , m2 , pb , tt) refl)
    where
    x = seq a n ; y = seq b n ; e = qeps k ; e2 = qeps (k + B) ; Q = qofInt (pow2 B)
    g2 = ≤-trans (le4b Na Nb N1 N2) hn
    la = snd (ha (k + B)) n (≤-trans (le4c Na Nb N1 N2) hn)
    m1 = qmul-nonneg (qadd x e2) y (lin (envOf qzero (x ∷ e2 ∷ [])) (((padd pzero (pneg (atom 0))) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (atom 1)) (la , tt) refl) b0
    m2 = qmul-le-mul-of-nonneg y Q e2 (lin (envOf qzero (y ∷ Q ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (hB n g2)) , tt) refl) (qeps-nonneg (k + B))
    pb = qle-of-qEq (qmul Q e2) e (qpow2-mul-eps B k)
  go n hn (inr a0) (inr b0) = (lin (envOf qzero (x ∷ y ∷ e ∷ [])) ((pzero , (pmul (pneg (atom 0)) (pneg (atom 1)))) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pzero (pneg (pmul (atom 0) (atom 1)))) (atom 2) ((qmul-nonneg (qneg x) (qneg y) na nb) , hk , tt) refl)
    where x = seq a n ; y = seq b n ; e = qeps k ; hk = qeps-nonneg k ; na = (lin (envOf qzero (x ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (a0 , tt) refl) ; nb = (lin (envOf qzero (y ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (b0 , tt) refl)

-- ── Part 2: the laws of a constructive ordered field ──
epsA : (k : ℕ) → qle (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
epsA k = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)
epsB : (k : ℕ) → qle (qeps k) (qadd (qeps (suc k)) (qeps (suc k)))
epsB k = qle-of-qEq (qeps k) (qadd (qeps (suc k)) (qeps (suc k))) (qEq-symm (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))

eps-pos-not : (k : ℕ) → ¬ qle (qeps k) qzero
eps-pos-not k = snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k))

-- from the modulus at precision k: past an index M ≥ N, the tail is within ε_k of the term at M
close-from : (x : RExpr) (k : ℕ) → Σ ℕ (λ N → (M : ℕ) → N ≤ M → (n : ℕ) → M ≤ n → qclose (seq x n) (seq x M) (qeps k))
close-from x k = fst (cauchy x k) , λ M hM n hn → snd (cauchy x k) n M (≤-trans hM hn) hM

-- ε_{k+1} ≤ x_M at an index where the tail is ε_{k+3}-close: x > 0
pos-at : {x : RExpr} {k M : ℕ} → ((n : ℕ) → M ≤ n → qclose (seq x n) (seq x M) (qeps (suc (suc (suc k))))) →
  qle (qeps (suc k)) (seq x M) → rlt rzero x
pos-at {x} {k} {M} hc h = suc (suc k) , M , go
  where
  go : (n : ℕ) → M ≤ n → qle (qeps (suc (suc k))) (qsub (seq x n) qzero)
  go n hn = (lin (envOf qzero (xn ∷ xM ∷ e1 ∷ e2 ∷ e3 ∷ [])) (((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 3) (padd (atom 0) (pneg pzero)) ((snd (hc n hn)) , h , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , (qeps-nonneg (suc (suc (suc k)))) , tt) refl)
    where xn = seq x n ; xM = seq x M ; e1 = qeps (suc k) ; e2 = qeps (suc (suc k)) ; e3 = qeps (suc (suc (suc k)))

M3 : (a b c : ℕ) → (a ≤ a + b + c) × ((b ≤ a + b + c) × (c ≤ a + b + c))
M3 a b c = ≤-trans (≤-+-r a b) (≤-+-r (a + b) c) , (≤-trans (≤-+-l a b) (≤-+-r (a + b) c) , ≤-+-l (a + b) c)

-- positivity splits over a sum (at one index the larger summand is decided)
split-pos : {a b : RExpr} → rlt rzero (radd a b) → rlt rzero a ⊎ rlt rzero b
split-pos {a} {b} (k , (N , hk)) = go (qle-total (qeps (suc k)) (seq a M))
  where
  Na = fst (close-from a (suc (suc (suc k)))) ; Nb = fst (close-from b (suc (suc (suc k))))
  M = N + Na + Nb
  g = M3 N Na Nb
  s = hk M (fst g)
  aM = seq a M ; bM = seq b M ; e0 = qeps k ; e1 = qeps (suc k)
  go : (qle (qeps (suc k)) (seq a M) ⊎ qle (seq a M) (qeps (suc k))) → rlt rzero a ⊎ rlt rzero b
  go (inl h1) = inl (pos-at {a} {k} {M} (snd (close-from a (suc (suc (suc k)))) M (fst (snd g))) h1)
  go (inr h1) = inr (pos-at {b} {k} {M} (snd (close-from b (suc (suc (suc k)))) M (snd (snd g))) (lin (envOf qzero (aM ∷ bM ∷ e0 ∷ e1 ∷ [])) (((atom 2) , (padd (padd (atom 0) (atom 1)) (pneg pzero))) ∷ ((atom 0) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) (atom 1) (s , h1 , (epsA k) , tt) refl))

-- the bounded case of a product: |a| ≤ ε_{k+1+B}, |b| ≤ 2^B give a·b ≤ ε_{k+1}
prod-small : {a b : QExpr} {k B : ℕ} → qle a (qeps (suc k + B)) → qle (qneg (qeps (suc k + B))) a →
  qclose b qzero (qofInt (pow2 B)) → qle (qmul a b) (qeps (suc k))
prod-small {a} {b} {k} {B} ha1 ha2 hb = (lin (envOf qzero (a ∷ b ∷ ep ∷ P ∷ e1 ∷ [])) (((padd (pmul (atom 0) (atom 1)) (pneg pzero)) , (pmul (atom 2) (atom 3))) ∷ ((pmul (atom 3) (atom 2)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (atom 1)) (atom 4) ((fst m) , p , tt) refl)
  where
  ep = qeps (suc k + B) ; P = qofInt (pow2 B) ; e1 = qeps (suc k)
  m = qmul-abs-bound a b ep P ((lin (envOf qzero (a ∷ ep ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 1) (ha1 , tt) refl) , (lin (envOf qzero (a ∷ ep ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (padd (atom 0) (pneg pzero)) (ha2 , tt) refl)) hb
  p = qle-of-qEq (qmul P ep) e1 (qpow2-mul-eps B (suc k))

-- positivity of a product gives apartness of the first factor
pos-mul-left : {a b : RExpr} → rlt rzero (rmul a b) → rlt rzero a ⊎ rlt rzero (rneg a)
pos-mul-left {a} {b} (k , (N , hk)) = go (qle-total (qeps (suc K)) (seq a M))
  where
  B = fst (rbounded b) ; Nb = fst (snd (rbounded b)) ; hB = snd (snd (rbounded b))
  K = suc k + B
  Na = fst (close-from a (suc (suc (suc K))))
  M = N + Nb + Na
  g = M3 N Nb Na
  s = hk M (fst g)
  ha = snd (close-from a (suc (suc (suc K)))) M (snd (snd g))
  aM = seq a M ; bM = seq b M ; e0 = qeps k ; e1 = qeps (suc k) ; eK1 = qeps (suc K) ; eK = qeps K
  sl = qeps-succ-le K
  go2 : (qle (seq a M) (qneg (qeps (suc K))) ⊎ qle (qneg (qeps (suc K))) (seq a M)) → qle (seq a M) (qeps (suc K)) → rlt rzero a ⊎ rlt rzero (rneg a)
  go2 (inl h2) h1 = inr (pos-at {rneg a} {K} {M} (λ n hn → neg-close (seq a n) (seq a M) (qeps (suc (suc (suc K)))) (ha n hn)) (lin (envOf qzero (aM ∷ eK1 ∷ [])) (((atom 0) , (pneg (atom 1))) ∷ []) (1 ∷ []) 0 0 (atom 1) (pneg (atom 0)) (h2 , tt) refl))
  go2 (inr h2) h1 = ⊥-elim (eps-pos-not (suc k) (lin (envOf qzero (aM ∷ bM ∷ e0 ∷ e1 ∷ [])) (((atom 2) , (padd (pmul (atom 0) (atom 1)) (pneg pzero))) ∷ ((pmul (atom 0) (atom 1)) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) pzero (s , ps , (epsA k) , tt) refl))
    where
    ps = prod-small {aM} {bM} {k} {B} (lin (envOf qzero (aM ∷ eK1 ∷ eK ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) (h1 , sl , tt) refl) (lin (envOf qzero (aM ∷ eK1 ∷ eK ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (atom 0) (h2 , sl , tt) refl) (hB M (fst (snd g)))
  go : (qle (qeps (suc K)) (seq a M) ⊎ qle (seq a M) (qeps (suc K))) → rlt rzero a ⊎ rlt rzero (rneg a)
  go (inl h1) = inl (pos-at {a} {K} {M} ha h1)
  go (inr h1) = go2 (qle-total (seq a M) (qneg (qeps (suc K)))) h1

rpos-not-le : {a : RExpr} → rlt rzero a → rle a rzero → ⊥
rpos-not-le {a} (k , (N , hk)) h' = eps-pos-not (suc k) (lin (envOf qzero (an ∷ e0 ∷ e1 ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ ((padd (atom 0) (pneg pzero)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 2) pzero (s1 , s2 , (epsA k) , tt) refl)
  where
  N' = fst (h' (suc k)) ; n = N + N'
  s1 = hk n (≤-+-r N N') ; s2 = snd (h' (suc k)) n (≤-+-l N N')
  an = seq a n ; e0 = qeps k ; e1 = qeps (suc k)

rpos-mono : {a b : RExpr} → rlt rzero a → rle a b → rlt rzero b
rpos-mono {a} {b} (k , (N , hk)) h' = suc k , (N + fst (h' (suc k)) , go)
  where
  go : (n : ℕ) → N + fst (h' (suc k)) ≤ n → qle (qeps (suc k)) (qsub (seq b n) qzero)
  go n hn = (lin (envOf qzero (an ∷ bn ∷ e0 ∷ e1 ∷ [])) (((atom 2) , (padd (atom 0) (pneg pzero))) ∷ ((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) (padd (atom 1) (pneg pzero)) (s1 , s2 , (epsA k) , tt) refl)
    where
    s1 = hk n (≤-trans (≤-+-r N (fst (h' (suc k)))) hn)
    s2 = snd (h' (suc k)) n (≤-trans (≤-+-l N (fst (h' (suc k)))) hn)
    an = seq a n ; bn = seq b n ; e0 = qeps k ; e1 = qeps (suc k)

rpos-mul : {a b : RExpr} → rlt rzero a → rlt rzero b → rlt rzero (rmul a b)
rpos-mul {a} {b} (k1 , (N1 , h1)) (k2 , (N2 , h2)) = k1 + k2 , (N1 + N2 , go)
  where
  go : (n : ℕ) → N1 + N2 ≤ n → qle (qeps (k1 + k2)) (qsub (qmul (seq a n) (seq b n)) qzero)
  go n hn = (lin (envOf qzero (an ∷ bn ∷ e1 ∷ e2 ∷ E ∷ [])) (((pmul (atom 2) (atom 3)) , (pmul (atom 0) (atom 3))) ∷ ((pmul (atom 3) (atom 0)) , (pmul (atom 1) (atom 0))) ∷ ((atom 4) , (pmul (atom 2) (atom 3))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 4) (padd (pmul (atom 0) (atom 1)) (pneg pzero)) (m1 , m2 , em , tt) refl)
    where
    an = seq a n ; bn = seq b n ; e1 = qeps k1 ; e2 = qeps k2 ; E = qeps (k1 + k2)
    s1 = h1 n (≤-trans (≤-+-r N1 N2) hn)
    s2 = h2 n (≤-trans (≤-+-l N1 N2) hn)
    m1 = qmul-le-mul-of-nonneg e1 an e2 (lin (envOf qzero (an ∷ e1 ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) (s1 , tt) refl) (qeps-nonneg k2)
    m2 = qmul-le-mul-of-nonneg e2 bn an (lin (envOf qzero (bn ∷ e2 ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) (s2 , tt) refl) (lin (envOf qzero (an ∷ e1 ∷ [])) (((atom 1) , (padd (atom 0) (pneg pzero))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (atom 0) (s1 , (qeps-nonneg k1) , tt) refl)
    em = qle-of-qEq E (qmul e1 e2) (qEq-symm (qmul e1 e2) E (qeps-mul k1 k2))

rinv : {a : RExpr} → rlt rzero a ⊎ rlt rzero (rneg a) → Σ RExpr (λ b → rEq (rmul a b) rone)
rinv {a} (inl hp) = rinvPos a k N hw , rinvPos-mul a k N hw
  where
  w = to (rlt-zero-iff a) hp
  k = fst w ; N = fst (snd w) ; hw = snd (snd w)
rinv {a} (inr hn) = rneg y , rEq-trans (rmul a (rneg y)) (rmul (rneg a) y) rone
    (rEq-of-seq (rmul a (rneg y)) (rmul (rneg a) y) (λ n → CRN.eq-of-normC qcr (envOf qzero (seq a n ∷ seq y n ∷ []))
      (pmul (atom 0) (pneg (atom 1))) (pmul (pneg (atom 0)) (atom 1)) refl))
    (rinvPos-mul (rneg a) k N hw)
  where
  w = to (rlt-zero-iff (rneg a)) hn
  k = fst w ; N = fst (snd w) ; hw = snd (snd w)
  y = rinvPos (rneg a) k N hw

-- COTRANSITIVITY: a < b puts every x below b or above a — decided at ONE index, on pre-rationals
rcotrans : {a b : RExpr} → rlt rzero (radd b (rneg a)) → (x : RExpr) → rle x b ⊎ rle a x
rcotrans {a} {b} (k , (N , hk)) x = go (qle-total (qadd xM xM) (qadd aM bM))
  where
  k3 = suc (suc (suc k))
  Nx = fst (close-from x k3) ; Na = fst (close-from a k3) ; Nb = fst (close-from b k3)
  M = N + Nx + Na + Nb
  s = hk M (le4a N Nx Na Nb)
  xM = seq x M ; aM = seq a M ; bM = seq b M
  e0 = qeps k ; e1 = qeps (suc k) ; e2 = qeps (suc (suc k)) ; e3 = qeps k3
  z = qeps-nonneg k3
  go : (qle (qadd xM xM) (qadd aM bM) ⊎ qle (qadd aM bM) (qadd xM xM)) → rle x b ⊎ rle a x
  lft : qle (qadd xM xM) (qadd aM bM) → (j : ℕ) (n : ℕ) → M ≤ n → qle (qsub (seq x n) (seq b n)) (qeps j)
  lft hm j n hn = (lin (envOf qzero (xn ∷ xM ∷ an ∷ aM ∷ bn ∷ bM ∷ e0 ∷ e1 ∷ e2 ∷ e3 ∷ ej ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 9)) ∷ ((pneg (atom 9)) , (padd (atom 4) (pneg (atom 5)))) ∷ ((padd (atom 1) (atom 1)) , (padd (atom 3) (atom 5))) ∷ ((atom 6) , (padd (padd (atom 5) (pneg (atom 3))) (pneg pzero))) ∷ ((padd (atom 7) (atom 7)) , (atom 6)) ∷ ((atom 6) , (padd (atom 7) (atom 7))) ∷ ((padd (atom 8) (atom 8)) , (atom 7)) ∷ ((atom 7) , (padd (atom 8) (atom 8))) ∷ ((padd (atom 9) (atom 9)) , (atom 8)) ∷ ((atom 8) , (padd (atom 9) (atom 9))) ∷ (pzero , (atom 9)) ∷ (pzero , (atom 10)) ∷ []) (2 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 4 ∷ 0 ∷ 4 ∷ 2 ∷ []) 1 0 (padd (atom 0) (pneg (atom 4))) (atom 10) ((fst cx) , (snd cb) , hm , s , (epsA k) , (epsB k) , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , z , zj , tt) refl)
    where
    xn = seq x n ; bn = seq b n ; an = seq a n ; ej = qeps j ; zj = qeps-nonneg j
    cx = snd (close-from x k3) M (le4b N Nx Na Nb) n hn ; cb = snd (close-from b k3) M (le4d N Nx Na Nb) n hn
  rgt : qle (qadd aM bM) (qadd xM xM) → (j : ℕ) (n : ℕ) → M ≤ n → qle (qsub (seq a n) (seq x n)) (qeps j)
  rgt hm j n hn = (lin (envOf qzero (xn ∷ xM ∷ an ∷ aM ∷ bn ∷ bM ∷ e0 ∷ e1 ∷ e2 ∷ e3 ∷ ej ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 9)) ∷ ((pneg (atom 9)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 3) (atom 5)) , (padd (atom 1) (atom 1))) ∷ ((atom 6) , (padd (padd (atom 5) (pneg (atom 3))) (pneg pzero))) ∷ ((padd (atom 7) (atom 7)) , (atom 6)) ∷ ((atom 6) , (padd (atom 7) (atom 7))) ∷ ((padd (atom 8) (atom 8)) , (atom 7)) ∷ ((atom 7) , (padd (atom 8) (atom 8))) ∷ ((padd (atom 9) (atom 9)) , (atom 8)) ∷ ((atom 8) , (padd (atom 9) (atom 9))) ∷ (pzero , (atom 9)) ∷ (pzero , (atom 10)) ∷ []) (2 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 4 ∷ 0 ∷ 4 ∷ 2 ∷ []) 1 0 (padd (atom 2) (pneg (atom 0))) (atom 10) ((fst ca) , (snd cx) , hm , s , (epsA k) , (epsB k) , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , z , zj , tt) refl)
    where
    xn = seq x n ; bn = seq b n ; an = seq a n ; ej = qeps j ; zj = qeps-nonneg j
    cx = snd (close-from x k3) M (le4b N Nx Na Nb) n hn ; ca = snd (close-from a k3) M (le4c N Nx Na Nb) n hn
  go (inl hm) = inl λ j → M , lft hm j
  go (inr hm) = inr λ j → M , rgt hm j

-- ≤ from "not >": at one index the difference is decided; the large case would make it positive
rle-of-not-pos : {a b : RExpr} → ¬ rlt rzero (radd a (rneg b)) → rle a b
rle-of-not-pos {a} {b} h k = go (qle-total (qsub aM bM) (qeps (suc k)))
  where
  k4 = suc (suc (suc (suc k)))
  Na = fst (close-from a k4) ; Nb = fst (close-from b k4)
  M = Na + Nb
  aM = seq a M ; bM = seq b M
  e0 = qeps k ; e1 = qeps (suc k) ; e2 = qeps (suc (suc k)) ; e3 = qeps (suc (suc (suc k))) ; e4 = qeps k4
  z = qeps-nonneg k4
  go : (qle (qsub aM bM) (qeps (suc k)) ⊎ qle (qeps (suc k)) (qsub aM bM)) → Σ ℕ (λ N' → (n : ℕ) → N' ≤ n → qle (qsub (seq a n) (seq b n)) (qeps k))
  go (inl hs) = M , lo
    where
    lo : (n : ℕ) → M ≤ n → qle (qsub (seq a n) (seq b n)) (qeps k)
    lo n hn = (lin (envOf qzero (an ∷ aM ∷ bn ∷ bM ∷ e0 ∷ e1 ∷ e2 ∷ e3 ∷ e4 ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 8)) ∷ ((pneg (atom 8)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((padd (atom 1) (pneg (atom 3))) , (atom 5)) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((atom 4) , (padd (atom 5) (atom 5))) ∷ ((padd (atom 6) (atom 6)) , (atom 5)) ∷ ((atom 5) , (padd (atom 6) (atom 6))) ∷ ((padd (atom 7) (atom 7)) , (atom 6)) ∷ ((atom 6) , (padd (atom 7) (atom 7))) ∷ ((padd (atom 8) (atom 8)) , (atom 7)) ∷ ((atom 7) , (padd (atom 8) (atom 8))) ∷ (pzero , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 4 ∷ 0 ∷ 6 ∷ []) 0 0 (padd (atom 0) (pneg (atom 2))) (atom 4) ((fst ca) , (snd cb) , hs , (epsA k) , (epsB k) , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , (epsA (suc (suc (suc k)))) , (epsB (suc (suc (suc k)))) , z , tt) refl)
      where
      an = seq a n ; bn = seq b n
      ca = snd (close-from a k4) M (≤-+-r Na Nb) n hn ; cb = snd (close-from b k4) M (≤-+-l Na Nb) n hn
  go (inr hs) = ⊥-elim (h (pos-at {radd a (rneg b)} {k} {M} hc hs))
    where
    hc : (n : ℕ) → M ≤ n → qclose (qadd (seq a n) (qneg (seq b n))) (qadd aM (qneg bM)) (qeps (suc (suc (suc k))))
    hc n hn = (lin (envOf qzero (an ∷ aM ∷ bn ∷ bM ∷ e3 ∷ e4 ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 5)) ∷ ((pneg (atom 5)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((atom 4) , (padd (atom 5) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 2))) (pneg (padd (atom 1) (pneg (atom 3))))) (atom 4) ((fst ca) , (snd cb) , (epsA (suc (suc (suc k)))) , (epsB (suc (suc (suc k)))) , tt) refl) , (lin (envOf qzero (an ∷ aM ∷ bn ∷ bM ∷ e3 ∷ e4 ∷ [])) (((pneg (atom 5)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 5)) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((atom 4) , (padd (atom 5) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (atom 4)) (padd (padd (atom 0) (pneg (atom 2))) (pneg (padd (atom 1) (pneg (atom 3))))) ((snd ca) , (fst cb) , (epsA (suc (suc (suc k)))) , (epsB (suc (suc (suc k)))) , tt) refl)
      where
      an = seq a n ; bn = seq b n
      ca = snd (close-from a k4) M (≤-+-r Na Nb) n hn ; cb = snd (close-from b k4) M (≤-+-l Na Nb) n hn

-- tightness: not apart from 0 means equal to 0 — decided at one index per precision
rap-tight : {a : RExpr} → ¬ (rlt rzero a ⊎ rlt rzero (rneg a)) → rEq a rzero
rap-tight {a} h k = go (qle-total (qeps (suc k)) aN)
  where
  k3 = suc (suc (suc k))
  N = fst (close-from a k3)
  ha = snd (close-from a k3) N ≤-refl
  aN = seq a N
  e0 = qeps k ; e1 = qeps (suc k) ; e2 = qeps (suc (suc k)) ; e3 = qeps k3
  z = qeps-nonneg k3
  go2 : (qle aN (qneg (qeps (suc k))) ⊎ qle (qneg (qeps (suc k))) aN) → qle aN (qeps (suc k)) →
    Σ ℕ (λ N' → (n : ℕ) → N' ≤ n → qclose (seq a n) qzero (qeps k))
  go2 (inl h2) h1 = ⊥-elim (h (inr (pos-at {rneg a} {k} {N} (λ n hn → neg-close (seq a n) aN e3 (ha n hn)) (lin (envOf qzero (aN ∷ e1 ∷ [])) (((atom 0) , (pneg (atom 1))) ∷ []) (1 ∷ []) 0 0 (atom 1) (pneg (atom 0)) (h2 , tt) refl))))
  go2 (inr h2) h1 = N , cl
    where
    cl : (n : ℕ) → N ≤ n → qclose (seq a n) qzero (qeps k)
    cl n hn = (lin (envOf qzero (an ∷ aN ∷ e0 ∷ e1 ∷ e2 ∷ e3 ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 5)) ∷ ((atom 1) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((atom 4) , (padd (atom 5) (atom 5))) ∷ (pzero , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 3 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) (atom 2) ((fst c) , h1 , (epsA k) , (epsB k) , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , z , tt) refl) , (lin (envOf qzero (an ∷ aN ∷ e0 ∷ e1 ∷ e2 ∷ e3 ∷ [])) (((pneg (atom 5)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((pneg (atom 3)) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((atom 3) , (padd (atom 4) (atom 4))) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((atom 4) , (padd (atom 5) (atom 5))) ∷ (pzero , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 3 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg pzero)) ((snd c) , h2 , (epsA k) , (epsB k) , (epsA (suc k)) , (epsB (suc k)) , (epsA (suc (suc k))) , (epsB (suc (suc k))) , z , tt) refl)
      where an = seq a n ; c = ha n hn
  go : (qle (qeps (suc k)) aN ⊎ qle aN (qeps (suc k))) → Σ ℕ (λ N' → (n : ℕ) → N' ≤ n → qclose (seq a n) qzero (qeps k))
  go (inl h1) = ⊥-elim (h (inl (pos-at {a} {k} {N} ha h1)))
  go (inr h1) = go2 (qle-total aN (qneg (qeps (suc k)))) h1

-- ── VR'S OPERATIONAL REALS ARE A CONSTRUCTIVE ORDERED FIELD ──
rCF : ZF.CFLaws rocr rhalf
rCF = record
  { pos = λ x → rlt rzero x
  ; pos-congr = λ {a} {b} e hp → rlt-respects rzero rzero a b (rEq-refl rzero) e hp
  ; pos-nonneg = λ {a} h → rle-of-rlt rzero a h
  ; pos-not-le = λ {a} h h' → rpos-not-le {a} h h'
  ; pos-mono = λ {a} {b} h h' → rpos-mono {a} {b} h h'
  ; pos-mul = λ {a} {b} h1 h2 → rpos-mul {a} {b} h1 h2
  ; pos-half = 1 , (0 , λ n _ → ph)
  ; ap-add = λ {a} {b} → ap-add' {a} {b}
  ; ap-mul = λ {a} {b} → ap-mul' {a} {b}
  ; inv = λ {a} h → rinv {a} h
  ; cotrans = λ {a} {b} h x → rcotrans {a} {b} h x
  ; le-of-not-pos = λ {a} {b} h → rle-of-not-pos {a} {b} h
  ; ap-tight = λ {a} h → rap-tight {a} h }
  where
  ph : qle (qeps 1) (qsub (qeps 1) qzero)
  ph = (lin (envOf qzero (e1 ∷ [])) ((pzero , (atom 0)) ∷ []) (0 ∷ []) 0 0 (atom 0) (padd (atom 0) (pneg pzero)) ((qeps-nonneg 1) , tt) refl)
    where e1 = qeps 1
  ap-add' : {a b : RExpr} → (rlt rzero (radd a b) ⊎ rlt rzero (rneg (radd a b))) → (rlt rzero a ⊎ rlt rzero (rneg a)) ⊎ (rlt rzero b ⊎ rlt rzero (rneg b))
  ap-add' {a} {b} (inl hp) = pick (split-pos {a} {b} hp)
    where
    pick : rlt rzero a ⊎ rlt rzero b → (rlt rzero a ⊎ rlt rzero (rneg a)) ⊎ (rlt rzero b ⊎ rlt rzero (rneg b))
    pick (inl ha) = inl (inl ha)
    pick (inr hb) = inr (inl hb)
  ap-add' {a} {b} (inr hn) = pick (split-pos {rneg a} {rneg b} (rlt-respects rzero rzero (rneg (radd a b)) (radd (rneg a) (rneg b)) (rEq-refl rzero) e hn))
    where
    e = rEq-of-seq (rneg (radd a b)) (radd (rneg a) (rneg b)) (λ n → CSR.neg-add qcsr (seq a n) (seq b n))
    pick : rlt rzero (rneg a) ⊎ rlt rzero (rneg b) → (rlt rzero a ⊎ rlt rzero (rneg a)) ⊎ (rlt rzero b ⊎ rlt rzero (rneg b))
    pick (inl ha) = inl (inr ha)
    pick (inr hb) = inr (inr hb)
  ap-mul' : {a b : RExpr} → (rlt rzero (rmul a b) ⊎ rlt rzero (rneg (rmul a b))) → (rlt rzero a ⊎ rlt rzero (rneg a))
  ap-mul' {a} {b} (inl hp) = pos-mul-left {a} {b} hp
  ap-mul' {a} {b} (inr hn) = pick (pos-mul-left {rneg a} {b} (rlt-respects rzero rzero (rneg (rmul a b)) (rmul (rneg a) b) (rEq-refl rzero) e hn))
    where
    e = rEq-of-seq (rneg (rmul a b)) (rmul (rneg a) b) (λ n → qEq-symm (qmul (qneg (seq a n)) (seq b n)) (qneg (qmul (seq a n) (seq b n))) (CSR.neg-mul qcsr (seq a n) (seq b n)))
    e2 = rEq-of-seq (rneg (rneg a)) a (λ n → CSR.neg-neg qcsr (seq a n))
    pick : rlt rzero (rneg a) ⊎ rlt rzero (rneg (rneg a)) → rlt rzero a ⊎ rlt rzero (rneg a)
    pick (inl h1) = inr h1
    pick (inr h1) = inl (rlt-respects rzero rzero (rneg (rneg a)) a (rEq-refl rzero) e2 h1)

rmn : {a b : RExpr} → rle rzero a → rle rzero b → rle rzero (rmul a b)
rmn {a} {b} = rmul-nonneg {a} {b}

-- CHECK_NONE ON VR'S CONTINUUM: an accepted certificate leaves no point of the box, in VR's operational reals, and
-- no values of the expressions there (a quotient's value needs its divisor apart from 0 — the reciprocal is partial
-- on the continuum), where every equation is 0 and every condition apart from 0. The untrusted steps of the readings
-- (rounding, reciprocal, exp / ln candidates) are parameters; the rounding comes with its soundness.
module OnVR (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D)
            (rd-le : (d : D) → rle (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) (rd d)) (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) d))
            (le-ru : (d : D) → rle (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) d) (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) (ru d)))
            (rA-le : (d : D) → rle (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) (rA d)) (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) d))
            (le-rB : (d : D) → rle (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) d) (NB.Read.dv rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) (rB d)))
            (ex atn sn cs : RExpr → RExpr) (mn : RExpr → RExpr → RExpr) where
  open ZN.Sound.Sys-sound rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) rCF rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB ex atn sn cs mn
    using (ZeroAt; ApAt; chk-sound) public

  vr-no-solution : (c : Cert) (Sy : Sys) (B : Box) (p : ℕ → RExpr) → ZN.Reading.chk rd ru g1 g2 ordN divL divU rA rB lnG Sy B c ≡ true →
    ZI.Sound.InBox rocr rhalf rhalf-spec (λ {a} {b} → rmul-nonneg {a} {b}) rCF rd ru B p → All (ZeroAt p) (Sys.eqs Sy) → All (ApAt p) (Sys.neqs Sy) → ⊥
  vr-no-solution = chk-sound
