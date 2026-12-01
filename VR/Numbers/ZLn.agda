-- VR.Numbers.ZLn — twin of ../ZTL/lean/ZLn.lean, PART 1 (2026-11-27): E_n respects equality of its argument
-- (tm-respects, S-respects, eseq-respects). Part 2: S_n(x) ≥ 1 + x, the grid of step ε_n, the count of grid points
-- where E_n ≤ y (count-spec: an initial run, for any downward-closed decided predicate), lnseq. Part 3–5: the bracket at each index
-- (ln-bracket, uniform), the answer's range, the gap and the trap, and ln-cauchy — the grid answers of a Cauchy argument
-- clear of zero are Cauchy. Parts 6–8: the certificate readings with ln — Ev-ln
-- (the value), ln-sigma-pt and Ev-ln-slope (the slope). ZLn is complete. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZLn where

open import Prelude.Base
open import VR.Numbers.RationalsOp
open import Prelude.Nat using (_+_; _*_; _^_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-split; suc≰; subst; ≤-+-r; ≤-+-l; +-comm)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.Integers using (iadd)
open import VR.Numbers.IntegersOrd using (pow2; pow2-succ; pow2-nonneg)
open import VR.Numbers.IntegersOp using (zeroI)
open import VR.Numbers.RealsOp using (qeps; qeps-nonneg; qeps-zero; qpow2-mul-eps; qmul-nonneg; qsub; qclose; qeps-le-add; qeps-succ-add; qexpr-bound; qinv'-nonneg-of-pos; qeps-pos; qofInt-le)
open import VR.Numbers.ZExp using (ExpCert; bracket-sound; qnat; qnat-add; qnat-mono; qnat-nonneg; qnat-succ-pos; tm; tm-one; S; S-mono; eseq; eseqD; E-mono; scale;
  scale-l; le-ex; ≤-+r; eseq-pos; eseq-neg; inv-facts; nat-above; neg-nonneg-of-not; E-slope; S-ge-one; S-bounded; good-exists;
  tm-small; tm-nonneg; E-unif; le-cancel; E-lip)
open import VR.Numbers.ZRecip using (ne-zero-of-lt; not-le; inv-unique; lv-floor; Cauchy; lt-of-lt-le; recip-near; RecipOK)
open import VR.Numbers.ZSlopeExp using (eps-le-one; Ev; bound4; approx-corner; eps-scale)
open import VR.Numbers.ZSlope using (Corners)

open CRN qcr using () renaming (eq-of-normC to qring)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

tm-respects : {x x' : QExpr} → qEq x x' → (k : ℕ) → qEq (tm x k) (tm x' k)
tm-respects h zero = qEq-refl qone
tm-respects {x} {x'} h (suc k) =
  qmul-respects (qmul (tm x k) x) (qmul (tm x' k) x') (qinv' (qnat (suc k))) (qinv' (qnat (suc k)))
    (qmul-respects (tm x k) (tm x' k) x x' (tm-respects h k) h) (qEq-refl (qinv' (qnat (suc k))))

S-respects : {x x' : QExpr} → qEq x x' → (n : ℕ) → qEq (S x n) (S x' n)
S-respects h zero = qEq-refl qzero
S-respects {x} {x'} h (suc n) = qadd-respects (S x n) (S x' n) (tm x n) (tm x' n) (S-respects h n) (tm-respects h n)

eseqD-respects : (x x' : QExpr) → qEq x x' → (d : Dec (qle qzero x)) (d' : Dec (qle qzero x')) (n : ℕ) →
  qEq (eseqD x d n) (eseqD x' d' n)
eseqD-respects x x' h (yes hx) (yes hx') n = S-respects h n
eseqD-respects x x' h (yes hx) (no hx') n = ⊥-elim (hx' (qle-respects qzero qzero x x' (qEq-refl qzero) h hx))
eseqD-respects x x' h (no hx) (yes hx') n = ⊥-elim (hx (qle-respects qzero qzero x' x (qEq-refl qzero) (qEq-symm x x' h) hx'))
eseqD-respects x x' h (no hx) (no hx') n =
  qinv'-respects (S (qneg x) n) (S (qneg x') n) (S-respects (qneg-respects x x' h) n)

eseq-respects : {x x' : QExpr} → qEq x x' → (n : ℕ) → qEq (eseq x n) (eseq x' n)
eseq-respects {x} {x'} h n = eseqD-respects x x' h (qle-dec qzero x) (qle-dec qzero x') n

-- ── part 2: S_n(x) ≥ 1 + x, naturals and powers of two, the grid and the count ──
-- from index 2 on, S_n(x) ≥ 1 + x for x ≥ 0
S-ge-lin : {x : QExpr} → qle qzero x → (n : ℕ) → qle (qadd qone x) (S x (suc (suc n)))
S-ge-lin {x} hx n = lin (envOf qzero (T1 ∷ x ∷ Sn ∷ [])) (((padd (padd pzero pone) (atom 0)) , (atom 2)) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pone (atom 1)) (atom 2) (h , e2 , tt) refl
  where
  T1 = tm x (suc zero) ; Sn = S x (suc (suc n))
  h = S-mono hx (suc (suc zero)) n
  e2 = qle-of-qEq x T1 (qEq-symm T1 x (tm-one x))

qnat-mul : (a b : ℕ) → qEq (qnat (a * b)) (qmul (qnat a) (qnat b))
qnat-mul zero b = qEq-symm (qmul qzero (qnat b)) qzero (qzero-mul (qnat b))
qnat-mul (suc a) b =
  qEq-trans (qnat (b + a * b)) (qadd (qnat b) (qnat (a * b))) (qmul (qnat (suc a)) (qnat b)) (qnat-add b (a * b))
    (qEq-trans (qadd (qnat b) (qnat (a * b))) (qadd (qnat b) (qmul (qnat a) (qnat b))) (qmul (qnat (suc a)) (qnat b))
      (qadd-respects (qnat b) (qnat b) (qnat (a * b)) (qmul (qnat a) (qnat b)) (qEq-refl (qnat b)) (qnat-mul a b))
      (qring (envOf qzero (qnat a ∷ qnat b ∷ [])) (padd (atom 1) (pmul (atom 0) (atom 1))) (pmul (padd pone (atom 0)) (atom 1)) refl))

qnat-pow2 : (n : ℕ) → qEq (qnat (2 ^ n)) (qofInt (pow2 n))
qnat-pow2 zero = qadd-zero qone
qnat-pow2 (suc n) =
  qEq-trans (qnat (2 ^ n * 2)) (qmul X (qnat 2)) (qofInt (pow2 (suc n))) (qnat-mul (2 ^ n) 2)
    (qEq-trans (qmul X (qnat 2)) (qadd X X) (qofInt (pow2 (suc n)))
      (qring (envOf qzero (X ∷ [])) (pmul (atom 0) (padd pone (padd pone pzero))) (padd (atom 0) (atom 0)) refl)
      (qEq-trans (qadd X X) (qadd P P) (qofInt (pow2 (suc n))) (qadd-respects X P X P (qnat-pow2 n) (qnat-pow2 n))
        (qEq-symm (qofInt (pow2 (suc n))) (qadd P P)
          (qEq-trans (qofInt (pow2 (suc n))) (qofInt (iadd (pow2 n) (pow2 n))) (qadd P P)
            (qofInt-respects (pow2 (suc n)) (iadd (pow2 n) (pow2 n)) (pow2-succ n)) (qofInt-add (pow2 n) (pow2 n))))))
  where
  X = qnat (2 ^ n) ; P = qofInt (pow2 n)

-- the j-th point of the grid of step ε_n from −n; its last index: gpt n (gridK n) = n
gpt : ℕ → ℕ → QExpr
gpt n j = qadd (qneg (qnat n)) (qmul (qnat j) (qeps n))

gridK : ℕ → ℕ
gridK n = 2 ^ n * (n + n)

gpt-succ : (n j : ℕ) → qEq (gpt n (suc j)) (qadd (gpt n j) (qeps n))
gpt-succ n j = qring (envOf qzero (qnat n ∷ qnat j ∷ qeps n ∷ [])) (padd (pneg (atom 0)) (pmul (padd pone (atom 1)) (atom 2)))
  (padd (padd (pneg (atom 0)) (pmul (atom 1) (atom 2))) (atom 2)) refl

gpt-zero : (n : ℕ) → qEq (gpt n 0) (qneg (qnat n))
gpt-zero n = qring (envOf qzero (qnat n ∷ qeps n ∷ [])) (padd (pneg (atom 0)) (pmul pzero (atom 1))) (pneg (atom 0)) refl

gpt-last : (n : ℕ) → qEq (gpt n (gridK n)) (qnat n)
gpt-last n =
  qEq-trans (gpt n (gridK n)) (qadd (qneg N) (qmul (qmul P NN) e)) N
    (qadd-respects (qneg N) (qneg N) (qmul (qnat (gridK n)) e) (qmul (qmul P NN) e) (qEq-refl (qneg N))
      (qmul-respects (qnat (gridK n)) (qmul P NN) e e
        (qEq-trans (qnat (gridK n)) (qmul (qnat (2 ^ n)) (qnat (n + n))) (qmul P NN) (qnat-mul (2 ^ n) (n + n))
          (qmul-respects (qnat (2 ^ n)) P (qnat (n + n)) NN (qnat-pow2 n) (qnat-add n n))) (qEq-refl e)))
    (qEq-trans (qadd (qneg N) (qmul (qmul P NN) e)) (qadd (qneg N) (qmul (qmul P e) NN)) N
      (qring (envOf qzero (N ∷ P ∷ e ∷ [])) (padd (pneg (atom 0)) (pmul (pmul (atom 1) (padd (atom 0) (atom 0))) (atom 2)))
        (padd (pneg (atom 0)) (pmul (pmul (atom 1) (atom 2)) (padd (atom 0) (atom 0)))) refl)
      (qEq-trans (qadd (qneg N) (qmul (qmul P e) NN)) (qadd (qneg N) (qmul qone NN)) N
        (qadd-respects (qneg N) (qneg N) (qmul (qmul P e) NN) (qmul qone NN) (qEq-refl (qneg N))
          (qmul-respects (qmul P e) qone NN NN (qEq-trans (qmul P e) (qeps 0) qone (qpow2-mul-eps n 0) qeps-zero) (qEq-refl NN)))
        (qring (envOf qzero (N ∷ [])) (padd (pneg (atom 0)) (pmul pone (padd (atom 0) (atom 0)))) (atom 0) refl)))
  where
  N = qnat n ; NN = qadd N N ; P = qofInt (pow2 n) ; e = qeps n

-- how many grid points 1..j have E_n ≤ y
cntD : {P : Set} → Dec P → ℕ → ℕ
cntD (yes _) c = suc c
cntD (no _) c = c

-- the count of 1..j where a decided predicate holds (generic: nothing to normalise inside)
count : {Q : ℕ → Set} → ((i : ℕ) → Dec (Q i)) → ℕ → ℕ
count dq zero = 0
count dq (suc j) = cntD (dq (suc j)) (count dq j)

cnt : QExpr → ℕ → ℕ → ℕ
cnt y n = count (λ i → qle-dec (eseq (gpt n i) n) y)

cntD-yes : {P : Set} (d : Dec P) (c : ℕ) → P → cntD d c ≡ suc c
cntD-yes (yes _) c _ = refl
cntD-yes (no np) c p = ⊥-elim (np p)

cntD-no : {P : Set} (d : Dec P) (c : ℕ) → ¬ P → cntD d c ≡ c
cntD-no (yes p) c np = ⊥-elim (np p)
cntD-no (no _) c _ = refl

-- one step of the count, the decision passed as an argument (a `with` on it made Agda normalise the comparison of
-- rationals and run out of memory, measured 2026-11-27: killed at 8 GB and at 20 GB)
cnt-true : {y : QExpr} {n j : ℕ} → qle (eseq (gpt n (suc j)) n) y → cnt y n (suc j) ≡ suc (cnt y n j)
cnt-true {y} {n} {j} h = cntD-yes (qle-dec (eseq (gpt n (suc j)) n) y) (cnt y n j) h

cnt-false : {y : QExpr} {n j : ℕ} → ¬ qle (eseq (gpt n (suc j)) n) y → cnt y n (suc j) ≡ cnt y n j
cnt-false {y} {n} {j} h = cntD-no (qle-dec (eseq (gpt n (suc j)) n) y) (cnt y n j) h

-- ln y at index n: the last grid point where E_n ≤ y
lnseq : QExpr → ℕ → QExpr
lnseq y n = gpt n (cnt y n (gridK n))

-- E_(n+1) along the grid is monotone: a point where E ≤ y has every earlier point so
P-down : {y : QExpr} {n i j : ℕ} → i ≤ j → qle (eseq (gpt (suc n) j) (suc n)) y → qle (eseq (gpt (suc n) i) (suc n)) y
P-down {y} {n} {i} {j} hij h =
  P-down' (fst (le-ex hij)) (subst (λ z → qle (eseq (gpt (suc n) z) (suc n)) y) (snd (le-ex hij)) h)
  where
  -- (a `with` on le-ex here made Agda normalise the goal's eseq and run out of memory, measured 2026-11-27)
  P-down' : (k : ℕ) → qle (eseq (gpt (suc n) (i + k)) (suc n)) y → qle (eseq (gpt (suc n) i) (suc n)) y
  P-down' k h' = qle-trans (eseq (gpt (suc n) i) (suc n)) (eseq (gpt (suc n) (i + k)) (suc n)) y (E-mono {gpt (suc n) i} {gpt (suc n) (i + k)} hg n) h'
    where
    N = qnat (suc n) ; Ii = qnat i ; Iik = qnat (i + k) ; e = qeps (suc n)
    sc = scale {Ii} {Iik} {e} (qnat-mono {i} {i + k} (≤-+r i k)) (qeps-nonneg (suc n))
    hg : qle (gpt (suc n) i) (gpt (suc n) (i + k))
    hg = lin (envOf qzero (N ∷ Ii ∷ Iik ∷ e ∷ [])) (((pmul (atom 1) (atom 3)) , (pmul (atom 2) (atom 3))) ∷ []) (1 ∷ []) 0 0 (padd (pneg (atom 0)) (pmul (atom 1) (atom 3))) (padd (pneg (atom 0)) (pmul (atom 2) (atom 3))) (sc , tt) refl

no-s≤z : {n : ℕ} → ¬ (suc n ≤ zero)
no-s≤z ()

-- THE COUNT, generically: for a predicate closed downwards, the true points of 1..j are an initial run —
-- all up to the count, and the next one false
count-spec : {Q : ℕ → Set} (dq : (i : ℕ) → Dec (Q i)) → ({i j : ℕ} → i ≤ j → Q j → Q i) → (j : ℕ) →
  (count dq j ≤ j) × (((i : ℕ) → suc zero ≤ i → i ≤ count dq j → Q i) × (suc (count dq j) ≤ j → ¬ Q (suc (count dq j))))
count-spec dq down zero = z≤n , ((λ i h1 h2 → ⊥-elim (no-s≤z (≤-trans h1 h2))) , (λ h → ⊥-elim (no-s≤z h)))
count-spec {Q} dq down (suc j) = go (dq (suc j)) (count-spec dq down j)
  where
  c = count dq j
  go : (d : Dec (Q (suc j))) → (c ≤ j) × (((i : ℕ) → suc zero ≤ i → i ≤ c → Q i) × (suc c ≤ j → ¬ Q (suc c))) →
    (cntD d c ≤ suc j) × (((i : ℕ) → suc zero ≤ i → i ≤ cntD d c → Q i) × (suc (cntD d c) ≤ suc j → ¬ Q (suc (cntD d c))))
  go (yes hp) (c1 , (c2 , c3)) = s≤s c1 , ((λ i _ hi → down (subst (λ z → i ≤ suc z) hc hi) hp) ,
      (λ h → ⊥-elim (suc≰ (subst (λ z → suc z ≤ j) hc (pred≤ h)))))
    where
    pred≤ : {a b : ℕ} → suc a ≤ suc b → a ≤ b
    pred≤ (s≤s h) = h
    pick : (c ≡ j) ⊎ (suc c ≤ j) → c ≡ j
    pick (inl e) = e
    pick (inr lt) = ⊥-elim (c3 lt (down (≤-trans lt ≤-suc) hp))
    hc : c ≡ j
    hc = pick (≤-split c1)
  go (no hp) (c1 , (c2 , c3)) = ≤-trans c1 ≤-suc , (c2 , λ lt → last (≤-split c1) lt)
    where
    last : (c ≡ j) ⊎ (suc c ≤ j) → suc c ≤ suc j → ¬ Q (suc c)
    last (inl e) _ = subst (λ z → ¬ Q (suc z)) (sym e) hp
    last (inr lt) _ = c3 lt

-- THE COUNT for the grid: over 1..j the points where E ≤ y are an initial run
cnt-spec : (y : QExpr) (n j : ℕ) →
  (cnt y (suc n) j ≤ j) ×
  (((i : ℕ) → suc zero ≤ i → i ≤ cnt y (suc n) j → qle (eseq (gpt (suc n) i) (suc n)) y) ×
   (suc (cnt y (suc n) j) ≤ j → ¬ qle (eseq (gpt (suc n) (suc (cnt y (suc n) j))) (suc n)) y))
cnt-spec y n j = count-spec (λ i → qle-dec (eseq (gpt (suc n) i) (suc n)) y) (λ {i} {j'} hij h → P-down {y} {n} {i} {j'} hij h) j

-- ── part 3: at each index the grid brackets y; uniform in y ∈ [ylo, yhi] ─────
one-le-mul : {a b : ℕ} → suc zero ≤ a → suc zero ≤ b → suc zero ≤ a * b
one-le-mul {suc a} {b} _ hb = ≤-trans hb (≤-+r b (a * b))

one-le-pow2N : (m : ℕ) → suc zero ≤ 2 ^ m
one-le-pow2N zero = s≤s z≤n
one-le-pow2N (suc m) = one-le-mul {2 ^ m} {2} (one-le-pow2N m) (s≤s z≤n)

-- lnseq unfolded, as an equation: comparing types that differ only by lnseq made Agda unfold qle down to the
-- comparison of rationals (measured 2026-11-27: no answer in 10 min); with this the types match word for word
lnseq-def : (y : QExpr) (n : ℕ) → lnseq y n ≡ gpt n (cnt y n (gridK n))
lnseq-def y n = refl

-- AT EACH INDEX, THE GRID BRACKETS y: E_n(x_n) ≤ y < E_n(x_n + ε_n), once 1 ≤ y·(1 + n) and y < 1 + n
ln-bracket : {y : QExpr} {n : ℕ} → qle qone (qmul y (qadd qone (qnat (suc (suc n))))) → qlt y (qadd qone (qnat (suc (suc n)))) →
  qle (eseq (lnseq y (suc (suc n))) (suc (suc n))) y × ¬ qle (eseq (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n)))) (suc (suc n))) y
ln-bracket {y} {n} h1 h2 =
  subst (λ z → qle (eseq z (suc (suc n))) y) (sym (lnseq-def y (suc (suc n)))) (below (cnt y (suc (suc n)) (gridK (suc (suc n)))) refl) ,
  subst (λ z → ¬ qle (eseq (qadd z (qeps (suc (suc n)))) (suc (suc n))) y) (sym (lnseq-def y (suc (suc n)))) above
  where
  N = qnat (suc (suc n)) ; SN = S N (suc (suc n))
  sp = cnt-spec y (suc n) (gridK (suc (suc n)))
  c1 = fst sp ; c2 = fst (snd sp) ; c3 = snd (snd sp)
  hN : qle qzero N
  hN = qnat-nonneg (suc (suc n))
  lin1 = S-ge-lin {N} hN n
  last : ¬ qle (eseq (gpt (suc (suc n)) (gridK (suc (suc n)))) (suc (suc n))) y
  last h = snd (to (qlt-iff-le-not-le y (qadd qone N)) h2) (lin (envOf qzero (SN ∷ N ∷ y ∷ [])) (((atom 0) , (atom 2)) ∷ ((padd pone (atom 1)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd pone (atom 1)) (atom 2) (hS , lin1 , tt) refl)
    where
    eK : qEq (eseq (gpt (suc (suc n)) (gridK (suc (suc n)))) (suc (suc n))) SN
    eK = subst (λ z → qEq (eseq (gpt (suc (suc n)) (gridK (suc (suc n)))) (suc (suc n))) z) (eseq-pos hN (suc (suc n))) (eseq-respects {gpt (suc (suc n)) (gridK (suc (suc n)))} {N} (gpt-last (suc (suc n))) (suc (suc n)))
    hS = qle-respects (eseq (gpt (suc (suc n)) (gridK (suc (suc n)))) (suc (suc n))) SN y y eK (qEq-refl y) h
  Kpos : suc zero ≤ (gridK (suc (suc n)))
  Kpos = one-le-mul {2 ^ (suc (suc n))} {(suc (suc n)) + (suc (suc n))} (one-le-pow2N (suc (suc n))) (s≤s z≤n)
  ltf : ((cnt y (suc (suc n)) (gridK (suc (suc n)))) ≡ (gridK (suc (suc n)))) ⊎ (suc (cnt y (suc (suc n)) (gridK (suc (suc n)))) ≤ (gridK (suc (suc n)))) → suc (cnt y (suc (suc n)) (gridK (suc (suc n)))) ≤ (gridK (suc (suc n)))
  ltf (inl e) = ⊥-elim (last (c2 (gridK (suc (suc n))) Kpos (subst (λ z → (gridK (suc (suc n))) ≤ z) (sym e) ≤-refl)))
  ltf (inr l) = l
  lt = ltf (≤-split c1)
  -- the count is 0: x_n = −n, and E_n(−n) = 1/S_n(n) ≤ 1/(1+n) ≤ y
  zero-case : qle (eseq (gpt (suc (suc n)) 0) (suc (suc n))) y
  zero-case = qle-respects iS (eseq (gpt (suc (suc n)) 0) (suc (suc n))) y y (qEq-symm (eseq (gpt (suc (suc n)) 0) (suc (suc n))) iS eZ) (qEq-refl y) (lin (envOf qzero (y ∷ SN ∷ iS ∷ [])) (((pmul pone (atom 2)) , (pmul (pmul (atom 0) (atom 1)) (atom 2))) ∷ ((pmul (atom 0) (pmul (atom 1) (atom 2))) , (pmul (atom 0) pone)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (atom 0) (f2 , e4a , tt) refl)
    where
    hn : ¬ qle qzero (qneg N)
    hn h = snd (to (qlt-iff-le-not-le qzero N) (qnat-succ-pos (suc n))) (lin (envOf qzero (N ∷ [])) ((pzero , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) pzero (h , tt) refl)
    iS = qinv' SN
    nn : qEq (qneg (qneg N)) N
    nn = qring (envOf qzero (N ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl
    eZ : qEq (eseq (gpt (suc (suc n)) 0) (suc (suc n))) iS
    eZ = qEq-trans (eseq (gpt (suc (suc n)) 0) (suc (suc n))) (qinv' (S (qneg (qneg N)) (suc (suc n)))) iS
      (subst (λ z → qEq (eseq (gpt (suc (suc n)) 0) (suc (suc n))) z) (eseq-neg {qneg N} hn (suc (suc n))) (eseq-respects {gpt (suc (suc n)) 0} {qneg N} (gpt-zero (suc (suc n))) (suc (suc n))))
      (qinv'-respects (S (qneg (qneg N)) (suc (suc n))) SN (S-respects {qneg (qneg N)} {N} nn (suc (suc n))))
    onef : qle qone SN
    onef = lin (envOf qzero (SN ∷ N ∷ [])) (((padd pone (atom 1)) , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone (atom 0) (lin1 , hN , tt) refl
    i0 = fst (inv-facts onef) ; ic = snd (snd (inv-facts onef))
    hy0 : qle qzero y
    hy0 = pickY (qle-total qzero y)
      where
      pickY : (qle qzero y ⊎ qle y qzero) → qle qzero y
      pickY (inl h) = h
      pickY (inr h) = ⊥-elim (snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (lin (envOf qzero (y ∷ N ∷ [])) ((pone , (pmul (atom 0) (padd pone (atom 1)))) ∷ (pzero , (pmul (pneg (atom 0)) (padd pone (atom 1)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone pzero (h1 , f , tt) refl))
        where
        f = qmul-nonneg (qneg y) (qadd qone N) (lin (envOf qzero (y ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (h , tt) refl) (lin (envOf qzero (N ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 pzero (padd pone (atom 0)) (hN , tt) refl)
    f1 = scale-l {qadd qone N} {SN} {y} lin1 hy0
    f2 = scale {qone} {qmul y SN} {iS} (qle-trans qone (qmul y (qadd qone N)) (qmul y SN) h1 f1) i0
    e4a = qle-of-qEq (qmul y (qmul SN iS)) (qmul y qone) (qmul-respects y y (qmul SN iS) qone (qEq-refl y) ic)
  below : (z : ℕ) → (cnt y (suc (suc n)) (gridK (suc (suc n)))) ≡ z → qle (eseq (gpt (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (suc (suc n))) y
  below zero e = subst (λ t → qle (eseq (gpt (suc (suc n)) t) (suc (suc n))) y) (sym e) zero-case
  below (suc z) e = c2 (cnt y (suc (suc n)) (gridK (suc (suc n)))) (subst (λ t → suc zero ≤ t) (sym e) (s≤s z≤n)) ≤-refl
  -- the next point is false
  above : ¬ qle (eseq (qadd (gpt (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (qeps (suc (suc n)))) (suc (suc n))) y
  above h = c3 lt (qle-respects (eseq (qadd (gpt (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (qeps (suc (suc n)))) (suc (suc n))) (eseq (gpt (suc (suc n)) (suc (cnt y (suc (suc n)) (gridK (suc (suc n)))))) (suc (suc n))) y y
    (qEq-symm (eseq (gpt (suc (suc n)) (suc (cnt y (suc (suc n)) (gridK (suc (suc n)))))) (suc (suc n))) (eseq (qadd (gpt (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (qeps (suc (suc n)))) (suc (suc n))) (eseq-respects {gpt (suc (suc n)) (suc (cnt y (suc (suc n)) (gridK (suc (suc n)))))} {qadd (gpt (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (qeps (suc (suc n)))} (gpt-succ (suc (suc n)) (cnt y (suc (suc n)) (gridK (suc (suc n))))) (suc (suc n))))
    (qEq-refl y) h)

-- uniform in y ∈ [ylo, yhi], ylo > 0
ln-bracket-unif : {ylo yhi : QExpr} → qlt qzero ylo →
  Σ ℕ (λ N0 → (y : QExpr) → qle ylo y → qle y yhi → (n : ℕ) → N0 ≤ n →
    qle (eseq (lnseq y (suc (suc n))) (suc (suc n))) y × ¬ qle (eseq (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n)))) (suc (suc n))) y)
ln-bracket-unif {ylo} {yhi} hlo = (K1 + K2) , λ y h1 h2 n hn → ln-bracket {y} {n} (b1 y h1 n hn) (b2 y h2 n hn)
  where
  K1 = fst (nat-above yhi) ; k1 = snd (nat-above yhi)
  K2 = fst (nat-above (qinv' ylo)) ; k2 = snd (nat-above (qinv' ylo))
  il = qinv' ylo
  lo0 = qle-of-qlt qzero ylo hlo
  c = qle-of-qEq qone (qmul ylo il) (qEq-symm (qmul ylo il) qone (qmul-inv'-cancel ylo (ne-zero-of-lt {ylo} hlo)))
  b1 : (y : QExpr) → qle ylo y → (n : ℕ) → K1 + K2 ≤ n → qle qone (qmul y (qadd qone (qnat (suc (suc n)))))
  b1 y h1 n hn = lin (envOf qzero (y ∷ N ∷ ylo ∷ il ∷ [])) ((pone , (pmul (atom 2) (atom 3))) ∷ ((pmul (atom 2) (atom 3)) , (pmul (atom 2) (atom 1))) ∷ ((pmul (atom 2) (atom 1)) , (pmul (atom 0) (atom 1))) ∷ (pzero , (atom 0)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 pone (pmul (atom 0) (padd pone (atom 1))) (c , f1 , f2 , y0 , tt) refl
    where
    N = qnat (suc (suc n))
    m = qnat-mono {K2} {suc (suc n)} (≤-trans (≤-trans (≤-+-l K1 K2) hn) (≤-trans ≤-suc ≤-suc))
    f1 = scale-l {il} {N} {ylo} (qle-trans il (qnat K2) N k2 m) lo0
    f2 = scale {ylo} {y} {N} h1 (qnat-nonneg (suc (suc n)))
    y0 = qle-trans qzero ylo y lo0 h1
  b2 : (y : QExpr) → qle y yhi → (n : ℕ) → K1 + K2 ≤ n → qlt y (qadd qone (qnat (suc (suc n))))
  b2 y h2 n hn = from (qlt-iff-le-not-le y (qadd qone N)) ((lin (envOf qzero (y ∷ yhi ∷ K1q ∷ N ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 1 (atom 0) (padd pone (atom 3)) (h2 , k1 , m , tt) refl) , λ h → snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (lin (envOf qzero (y ∷ yhi ∷ K1q ∷ N ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ ((padd pone (atom 3)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 pone pzero (h2 , k1 , m , h , tt) refl))
    where
    N = qnat (suc (suc n)) ; K1q = qnat K1
    m = qnat-mono {K1} {suc (suc n)} (≤-trans (≤-trans (≤-+-r K1 K2) hn) (≤-trans ≤-suc ≤-suc))

-- 1 ≤ A ≤ B: 1/B ≤ 1/A
inv-anti : {A B : QExpr} → qle qone A → qle A B → qle (qinv' B) (qinv' A)
inv-anti {A} {B} hA hAB = lin (envOf qzero (A ∷ B ∷ iA ∷ iB ∷ [])) (((pmul (pmul (atom 2) (atom 0)) (atom 3)) , (pmul (pmul (atom 2) (atom 1)) (atom 3))) ∷ ((pmul pone (atom 3)) , (pmul (pmul (atom 0) (atom 2)) (atom 3))) ∷ ((pmul (atom 2) (pmul (atom 1) (atom 3))) , (pmul (atom 2) pone)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) (atom 2) (f , e3a , e4a , tt) refl
  where
  hB = qle-trans qone A B hA hAB
  iA = qinv' A ; iB = qinv' B
  a0 = fst (inv-facts hA) ; ac = snd (snd (inv-facts hA))
  b0 = fst (inv-facts hB) ; bc = snd (snd (inv-facts hB))
  f = scale {qmul iA A} {qmul iA B} {iB} (scale-l {A} {B} {iA} hAB a0) b0
  e3a = qle-of-qEq (qmul qone iB) (qmul (qmul A iA) iB) (qEq-symm (qmul (qmul A iA) iB) (qmul qone iB) (qmul-respects (qmul A iA) qone iB iB ac (qEq-refl iB)))
  e4a = qle-of-qEq (qmul iA (qmul B iB)) (qmul iA qone) (qmul-respects iA iA (qmul B iB) qone (qEq-refl iA) bc)

-- ── part 4: the range of the answer, the gap, the trap ──────────────────────
-- (types holding eseq are written out in full: see lnseq-def)
-- the grid's answer stays in [−(1/ylo + 1), yhi]
ln-range : {ylo yhi y : QExpr} {n : ℕ} → qlt qzero ylo → qle ylo y → qle y yhi →
  qle (eseq (lnseq y (suc (suc n))) (suc (suc n))) y × ¬ qle (eseq (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n)))) (suc (suc n))) y →
  qle (qneg (qadd (qinv' ylo) qone)) (lnseq y (suc (suc n))) × qle (lnseq y (suc (suc n))) yhi
ln-range {ylo} {yhi} {y} {n} hlo h1 h2 hb = lower (qle-dec qzero (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))) , upper (qle-dec qzero (lnseq y (suc (suc n))))
  where
  il = qinv' ylo
  lo0 = qle-of-qlt qzero ylo hlo
  y0 = qle-trans qzero ylo y lo0 h1
  il0 = qinv'-nonneg-of-pos ylo hlo
  cl = qmul-inv'-cancel ylo (ne-zero-of-lt {ylo} hlo)
  e1 = eps-le-one (suc (suc n))
  e0 = qeps-nonneg (suc (suc n))
  lower : Dec (qle qzero (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))) → qle (qneg (qadd il qone)) (lnseq y (suc (suc n)))
  lower (yes hz) = let Lx = (lnseq y (suc (suc n))) ; e = (qeps (suc (suc n))) in lin (envOf qzero (Lx ∷ e ∷ il ∷ [])) ((pzero , (padd (atom 0) (atom 1))) ∷ ((atom 1) , pone) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 2) pone)) (atom 0) (hz , e1 , il0 , tt) refl
  lower (no hz) = let Lx = (lnseq y (suc (suc n))) ; e = (qeps (suc (suc n))) in lin (envOf qzero (Lx ∷ e ∷ il ∷ ylo ∷ [])) (((pmul (pmul (padd pone (pneg (padd (atom 0) (atom 1)))) (atom 3)) (atom 2)) , (pmul pone (atom 2))) ∷ ((pmul (padd pone (pneg (padd (atom 0) (atom 1)))) pone) , (pmul (padd pone (pneg (padd (atom 0) (atom 1)))) (pmul (atom 3) (atom 2)))) ∷ ((atom 1) , pone) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 1 (pneg (padd (atom 2) pone)) (atom 0) (g2 , r4b , e1 , e0 , tt) refl
    where
    z = (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))
    nz = neg-nonneg-of-not {(qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))} hz
    A = S (qneg (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))) (suc (suc n))
    iA = qinv' A
    lin1 = S-ge-lin {qneg (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))} nz n
    yz0 : qle y (eseq (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n)))) (suc (suc n)))
    yz0 = not-le {eseq (qadd (lnseq y (suc (suc n))) (qeps (suc (suc n)))) (suc (suc n))} {y} (snd hb)
    yz : qle y iA
    yz = subst (λ t → qle y t) (eseq-neg {(qadd (lnseq y (suc (suc n))) (qeps (suc (suc n))))} hz (suc (suc n))) yz0
    A1 : qle qone A
    A1 = lin (envOf qzero (z ∷ A ∷ [])) (((padd pone (pneg (atom 0))) , (atom 1)) ∷ (pzero , (pneg (atom 0))) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone (atom 1) (lin1 , nz , tt) refl
    i0 = fst (inv-facts {A} A1)
    ic0 = snd (snd (inv-facts {A} A1))
    ic = qle-of-qEq (qmul A iA) qone ic0
    f1 = scale {y} {iA} {A} yz (qle-trans qzero qone A (qle-of-qlt qzero qone qone-pos) A1)
    f2 = scale-l {qadd qone (qneg z)} {A} {y} lin1 y0
    f3 = scale {ylo} {y} {qadd qone (qneg z)} h1 (lin (envOf qzero (z ∷ [])) ((pzero , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 1 pzero (padd pone (pneg (atom 0))) (nz , tt) refl)
    g : qle (qmul (qadd qone (qneg z)) ylo) qone
    g = lin (envOf qzero (ylo ∷ y ∷ z ∷ A ∷ iA ∷ [])) (((pmul (atom 1) (atom 3)) , (pmul (atom 4) (atom 3))) ∷ ((pmul (atom 3) (atom 4)) , pone) ∷ ((pmul (atom 1) (padd pone (pneg (atom 2)))) , (pmul (atom 1) (atom 3))) ∷ ((pmul (atom 0) (padd pone (pneg (atom 2)))) , (pmul (atom 1) (padd pone (pneg (atom 2))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (padd pone (pneg (atom 2))) (atom 0)) pone (f1 , ic , f2 , f3 , tt) refl
    g2 = scale {qmul (qadd qone (qneg z)) ylo} {qone} {il} g il0
    r4 = qmul-respects (qadd qone (qneg z)) (qadd qone (qneg z)) (qmul ylo il) qone (qEq-refl (qadd qone (qneg z))) cl
    r4b = qle-of-qEq (qmul (qadd qone (qneg z)) qone) (qmul (qadd qone (qneg z)) (qmul ylo il)) (qEq-symm (qmul (qadd qone (qneg z)) (qmul ylo il)) (qmul (qadd qone (qneg z)) qone) r4)
  upper : Dec (qle qzero (lnseq y (suc (suc n)))) → qle (lnseq y (suc (suc n))) yhi
  upper (yes hx) = let Lx = (lnseq y (suc (suc n))) ; SL = S (lnseq y (suc (suc n))) (suc (suc n)) in lin (envOf qzero (Lx ∷ SL ∷ y ∷ yhi ∷ [])) (((padd pone (atom 0)) , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 1 (atom 0) (atom 3) (lin1 , b1' , h2 , tt) refl
    where
    lin1 = S-ge-lin {(lnseq y (suc (suc n)))} hx n
    b1' : qle (S (lnseq y (suc (suc n))) (suc (suc n))) y
    b1' = subst (λ t → qle t y) (eseq-pos {(lnseq y (suc (suc n)))} hx (suc (suc n))) (fst hb)
  upper (no hx) = let Lx = (lnseq y (suc (suc n))) in lin (envOf qzero (Lx ∷ ylo ∷ y ∷ yhi ∷ [])) ((pzero , (pneg (atom 0))) ∷ (pzero , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 3) (nx , lo0 , h1 , h2 , tt) refl
    where
    nx = neg-nonneg-of-not {(lnseq y (suc (suc n)))} hx

-- THE GAP: on [−R, R], R ≥ 1, at index n + 1: E(b) − E(a) ≥ (b − a)·(1/S_(n+1)(R) − t_n(R))
E-gap : {a b R : QExpr} → qle qone R → qclose a qzero R → qclose b qzero R → qle a b → (n : ℕ) →
  qle (qmul (qsub b a) (qsub (qinv' (S R (suc n))) (tm R n))) (qsub (eseq b (suc n)) (eseq a (suc n)))
E-gap {a} {b} {R} hR ha hb hab n =
  qle-trans (qmul (qsub b a) (qsub iS t)) (qmul (qsub b a) (qsub (eseq a (suc n)) (tm R n))) (qsub (eseq b (suc n)) (eseq a (suc n)))
    (scale-l {qsub iS t} {qsub (eseq a (suc n)) (tm R n)} {qsub b a}
      (lin (envOf qzero (iS ∷ t ∷ eseq a (suc n) ∷ [])) (((atom 0) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 1))) (m' , tt) refl)
      (lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) (hab , tt) refl))
    (fst (E-slope {a} {b} {R} hab ha hb n))
  where
  iS = qinv' (S R (suc n)) ; t = tm R n
  nR : ¬ qle qzero (qneg R)
  nR h = snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (lin (envOf qzero (R ∷ [])) ((pone , (atom 0)) ∷ (pzero , (pneg (atom 0))) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone pzero (hR , h , tt) refl)
  m0 : qle (eseq (qneg R) (suc n)) (eseq a (suc n))
  m0 = E-mono {qneg R} {a} (lin (envOf qzero (a ∷ R ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((snd ha) , tt) refl) n
  m1 : qle (qinv' (S (qneg (qneg R)) (suc n))) (eseq a (suc n))
  m1 = subst (λ z → qle z (eseq a (suc n))) (eseq-neg {qneg R} nR (suc n)) m0
  m' : qle iS (eseq a (suc n))
  m' = qle-respects (qinv' (S (qneg (qneg R)) (suc n))) iS (eseq a (suc n)) (eseq a (suc n))
    (qinv'-respects (S (qneg (qneg R)) (suc n)) (S R (suc n)) (S-respects {qneg (qneg R)} {R} (qring (envOf qzero (R ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl) (suc n)))
    (qEq-refl (eseq a (suc n))) m1

-- ε_a·ε_b = ε_(a+b)
qeps-mul : (a b : ℕ) → qEq (qmul (qeps a) (qeps b)) (qeps (a + b))
qeps-mul a b =
  qEq-trans (qmul (qeps a) (qeps b)) (qmul (qmul Pb eab) (qeps b)) (qeps (a + b))
    (qmul-respects (qeps a) (qmul Pb eab) (qeps b) (qeps b) (qEq-symm (qmul Pb eab) (qeps a) (qpow2-mul-eps b a)) (qEq-refl (qeps b)))
    (qEq-trans (qmul (qmul Pb eab) (qeps b)) (qmul eab (qmul Pb (qeps b))) (qeps (a + b))
      (qring (envOf qzero (Pb ∷ eab ∷ qeps b ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl)
      (qEq-trans (qmul eab (qmul Pb (qeps b))) (qmul eab qone) (qeps (a + b))
        (qmul-respects eab eab (qmul Pb (qeps b)) qone (qEq-refl eab) (qEq-trans (qmul Pb (qeps b)) (qeps 0) qone (qpow2-mul-eps b 0) qeps-zero))
        (qmul-one eab)))
  where
  Pb = qofInt (pow2 b) ; eab = qeps (a + b)

-- the gap's constant: on [−R, R], R ≥ 1, eventually 1/S_(n+1)(R) − t_n(R) ≥ ε_C
gap-const : {R : QExpr} → qle qone R → Σ ℕ (λ C → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qeps C) (qsub (qinv' (S R (suc n))) (tm R n))))
gap-const {R} hR = suc C0 , (N , at)
  where
  hR0 = qle-trans qzero qone R (qle-of-qlt qzero qone qone-pos) hR
  H = fst (S-bounded {R} hR0) ; hH = snd (S-bounded {R} hR0)
  C0 = fst (qexpr-bound H) ; P0 = qofInt (pow2 C0)
  hC : qle H P0
  hC = lin (envOf qzero (H ∷ P0 ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (snd (qexpr-bound H))) , tt) refl
  Kg = fst (good-exists R) ; hg = snd (good-exists R)
  ts = tm-small {R} hR0 {Kg} hg (suc C0)
  N = fst ts ; hN = snd (snd ts)
  e1 = qeps (suc C0) ; e0 = qeps C0 ; iP = qinv' P0
  sc = qle-of-qEq e0 (qadd e1 e1) (qEq-symm (qadd e1 e1) e0 (qeps-succ-add C0))
  sc2 = qle-of-qEq (qadd e1 e1) e0 (qeps-succ-add C0)
  at : (n : ℕ) → N ≤ n → qle e1 (qsub (qinv' (S R (suc n))) (tm R n))
  at n hn = let iS = qinv' (S R (suc n)) ; t = tm R n in lin (envOf qzero (iS ∷ iP ∷ t ∷ e1 ∷ e0 ∷ [])) (((atom 1) , (atom 0)) ∷ ((atom 4) , (atom 1)) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ ((atom 4) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 3) (padd (atom 0) (pneg (atom 2))) (ia , pinv1 , t2 , t0 , sc , sc2 , tt) refl
    where
    s1 = S-ge-one hR0 n
    sH = hH (suc n)
    one = qle-trans qone (S R (suc n)) P0 s1 (qle-trans (S R (suc n)) H P0 sH hC)
    ne : ¬ qEq P0 qzero
    ne e0' = snd (to (qlt-iff-le-not-le qzero qone) qone-pos) (lin (envOf qzero (P0 ∷ [])) ((pone , (atom 0)) ∷ ((atom 0) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 pone pzero (one , (qle-of-qEq P0 qzero e0') , tt) refl)
    pinv : qEq iP e0
    pinv = qEq-symm e0 iP (inv-unique {P0} {e0} ne (qEq-trans (qmul P0 e0) (qeps 0) qone (qpow2-mul-eps C0 0) qeps-zero))
    pinv1 = qle-of-qEq e0 iP (qEq-symm iP e0 pinv)
    ia = inv-anti {S R (suc n)} {P0} s1 (qle-trans (S R (suc n)) H P0 sH hC)
    t2 = hN n hn
    t0 = tm-nonneg hR0 n

-- THE TRAP: a + δ ≤ x, both in [−R, R], 0 ≤ g ≤ 1/S_(n+1)(R) − t_n(R): E(a) + δ·g ≤ E(x)
trap : {a x d R g : QExpr} {n : ℕ} → qle qone R → qclose a qzero R → qclose x qzero R → qle qzero d → qle qzero g →
  qle g (qsub (qinv' (S R (suc n))) (tm R n)) → qle (qadd a d) x → qle (qadd (eseq a (suc n)) (qmul d g)) (eseq x (suc n))
trap {a} {x} {d} {R} {g} {n} hR ha hx hd0 hg0 hg h =
  lin (envOf qzero (a ∷ x ∷ d ∷ g ∷ iS ∷ t ∷ eseq a (suc n) ∷ eseq x (suc n) ∷ [])) (((pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 4) (pneg (atom 5)))) , (padd (atom 7) (pneg (atom 6)))) ∷ ((pmul (padd (atom 1) (pneg (atom 0))) (atom 3)) , (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 4) (pneg (atom 5))))) ∷ ((pmul (atom 2) (atom 3)) , (pmul (padd (atom 1) (pneg (atom 0))) (atom 3))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 6) (pmul (atom 2) (atom 3))) (atom 7) (gp , f1 , f2 , tt) refl
  where
  iS = qinv' (S R (suc n)) ; t = tm R n
  hdx : qle d (qsub x a)
  hdx = lin (envOf qzero (a ∷ x ∷ d ∷ [])) (((padd (atom 0) (atom 2)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 2) (padd (atom 1) (pneg (atom 0))) (h , tt) refl
  hd = qle-trans qzero d (qsub x a) hd0 hdx
  gp = E-gap {a} {x} {R} hR ha hx (lin (envOf qzero (a ∷ x ∷ [])) ((pzero , (padd (atom 1) (pneg (atom 0)))) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) (hd , tt) refl) n
  f1 = scale-l {g} {qsub iS t} {qsub x a} hg hd
  f2 = scale {d} {qsub x a} {g} hdx hg0

eps-anti : {a b : ℕ} → a ≤ b → qle (qeps b) (qeps a)
eps-anti {a} {b} h = subst (λ z → qle (qeps z) (qeps a)) (sym (snd (le-ex h))) (qeps-le-add a (fst (le-ex h)))

-- ── part 5: one side of the trap, and THE LOGARITHM OF AN OPERATIONAL REAL is Cauchy ──
ln-side : {Xm Xn ym yn R g D d : QExpr} {m n : ℕ} → qle qone R →
  qclose (qadd Xn (qeps (suc (suc n)))) qzero R → qclose Xm qzero R → qle qzero g →
  qle g (qsub (qinv' (S R (suc (suc m)))) (tm R (suc m))) →
  qle (eseq Xm (suc (suc m))) ym → qle yn (eseq (qadd Xn (qeps (suc (suc n)))) (suc (suc n))) → qclose (eseq (qadd Xn (qeps (suc (suc n)))) (suc (suc m))) (eseq (qadd Xn (qeps (suc (suc n)))) (suc (suc n))) d → qclose ym yn d →
  qle qzero D → qlt (qadd d d) (qmul D g) → qle Xm (qadd (qadd Xn (qeps (suc (suc n)))) D)
ln-side {Xm} {Xn} {ym} {yn} {R} {g} {D} {d} {m} {n} hR hXn hXm hg0 hg bm bn unif cy hD0 hD = go (qle-total (qadd (qadd Xn (qeps (suc (suc n)))) D) Xm)
  where
  go : (qle (qadd (qadd Xn (qeps (suc (suc n)))) D) Xm ⊎ qle Xm (qadd (qadd Xn (qeps (suc (suc n)))) D)) → qle Xm (qadd (qadd Xn (qeps (suc (suc n)))) D)
  go (inr h) = h
  go (inl h) = ⊥-elim (snd (to (qlt-iff-le-not-le (qadd d d) (qmul D g)) hD) (lin (envOf qzero (Xm ∷ Xn ∷ qeps (suc (suc n)) ∷ D ∷ g ∷ d ∷ ym ∷ yn ∷ (eseq (qadd Xn (qeps (suc (suc n)))) (suc (suc m))) ∷ (eseq (qadd Xn (qeps (suc (suc n)))) (suc (suc n))) ∷ (eseq Xm (suc (suc m))) ∷ [])) (((padd (atom 8) (pmul (atom 3) (atom 4))) , (atom 10)) ∷ ((atom 10) , (atom 6)) ∷ ((atom 7) , (atom 9)) ∷ ((pneg (atom 5)) , (padd (atom 8) (pneg (atom 9)))) ∷ ((padd (atom 6) (pneg (atom 7))) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (atom 3) (atom 4)) (padd (atom 5) (atom 5)) (t , bm , bn , (snd unif) , (fst cy) , tt) refl))
    where
    t = trap {qadd Xn (qeps (suc (suc n)))} {Xm} {D} {R} {g} {suc m} hR hXn hXm hD0 hg0 hg h

-- THE LOGARITHM OF AN OPERATIONAL REAL: a Cauchy argument eventually in [lu, hu], lu > 0, has Cauchy grid answers
ln-cauchy : {y : ℕ → QExpr} {lu hu : QExpr} → Cauchy y → Ev y lu hu → qlt qzero lu → Cauchy (λ n → lnseq (y n) n)
ln-cauchy {y} {lu} {hu} hc hy hlo k = suc (suc S6) , go
  where
  ilu = qinv' lu
  c0e = qmul-inv'-cancel lu (ne-zero-of-lt {lu} hlo)
  c0 = qle-of-qEq (qmul lu ilu) qone c0e ; c0' = qle-of-qEq qone (qmul lu ilu) (qEq-symm (qmul lu ilu) qone c0e)
  lvf = lv-floor {ilu} {lu} hlo (lin (envOf qzero (ilu ∷ lu ∷ [])) (((pmul (atom 1) (atom 0)) , pone) ∷ (pone , (pmul (atom 1) (atom 0))) ∷ []) (0 ∷ 1 ∷ []) 0 0 pone (pmul (atom 0) (atom 1)) (c0 , c0' , tt) refl)
  B = fst lvf ; hB = snd lvf
  e1 = qeps (suc B) ; eB = qeps B ; il = qinv' e1
  ylo0 = qeps-pos (suc B)
  sB = qle-of-qEq (qadd e1 e1) eB (qeps-succ-add B)
  e1o = eps-le-one (suc B)
  Na = fst (hy (suc B))
  bu = ln-bracket-unif {e1} {qadd hu qone} ylo0
  N0 = fst bu ; hN0 = snd bu
  bd = bound4 (qadd il qone) (qadd hu qone) qzero qzero
  Mr = fst bd ; hMr0 = fst (snd (snd bd))
  r1 = fst (snd (snd (snd (snd bd)))) ; r2 = fst (snd (snd (snd (snd (snd bd)))))
  hR1 : qle qone (qadd (qadd Mr qone) qone)
  hR1 = lin (envOf qzero (Mr ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 pone (padd (padd (atom 0) pone) pone) (hMr0 , tt) refl
  hR0 = qle-trans qzero qone (qadd (qadd Mr qone) qone) (qle-of-qlt qzero qone qone-pos) hR1
  gc = gap-const {(qadd (qadd Mr qone) qone)} hR1
  C = fst gc ; Ng = fst (snd gc) ; hgC = snd (snd gc)
  KC = suc k + C ; K2 = suc (suc KC)
  eu = E-unif {(qadd (qadd Mr qone) qone)} hR0 K2
  Nu = fst eu ; hNu = snd eu
  Ny = fst (hc K2) ; hNy = snd (hc K2)
  S6 = N0 + Na + Nu + Ny + Ng + k
  iN0 : N0 ≤ S6
  iN0 = ≤-trans (≤-+-r N0 Na) (≤-trans (≤-+-r (N0 + Na) Nu) (≤-trans (≤-+-r (N0 + Na + Nu) Ny) (≤-trans (≤-+-r (N0 + Na + Nu + Ny) Ng) (≤-+-r (N0 + Na + Nu + Ny + Ng) k))))
  iNa : Na ≤ S6
  iNa = ≤-trans (≤-+-l N0 Na) (≤-trans (≤-+-r (N0 + Na) Nu) (≤-trans (≤-+-r (N0 + Na + Nu) Ny) (≤-trans (≤-+-r (N0 + Na + Nu + Ny) Ng) (≤-+-r (N0 + Na + Nu + Ny + Ng) k))))
  iNu : Nu ≤ S6
  iNu = ≤-trans (≤-+-l (N0 + Na) Nu) (≤-trans (≤-+-r (N0 + Na + Nu) Ny) (≤-trans (≤-+-r (N0 + Na + Nu + Ny) Ng) (≤-+-r (N0 + Na + Nu + Ny + Ng) k)))
  iNy : Ny ≤ S6
  iNy = ≤-trans (≤-+-l (N0 + Na + Nu) Ny) (≤-trans (≤-+-r (N0 + Na + Nu + Ny) Ng) (≤-+-r (N0 + Na + Nu + Ny + Ng) k))
  iNg : Ng ≤ S6
  iNg = ≤-trans (≤-+-l (N0 + Na + Nu + Ny) Ng) (≤-+-r (N0 + Na + Nu + Ny + Ng) k)
  ik : k ≤ S6
  ik = ≤-+-l (N0 + Na + Nu + Ny + Ng) k
  D = qeps (suc k) ; g = qeps C ; d = qeps K2 ; ek = qeps k
  ek2 = qle-of-qEq (qadd D D) ek (qeps-succ-add k)
  hD : qlt (qadd d d) (qmul D g)
  hD = qlt-respects (qadd d d) (qadd d d) (qeps KC) (qmul D g) (qEq-refl (qadd d d)) (qEq-symm (qmul D g) (qeps KC) (qeps-mul (suc k) C))
    (from (qlt-iff-le-not-le (qadd d d) (qeps KC)) ((lin (envOf qzero (e0 ∷ e1' ∷ e2 ∷ [])) (((padd (atom 1) (atom 1)) , (atom 0)) ∷ ((atom 0) , (padd (atom 1) (atom 1))) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((atom 1) , (padd (atom 2) (atom 2))) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 0 ∷ 2 ∷ 0 ∷ 2 ∷ []) 0 0 (padd (atom 2) (atom 2)) (atom 0) (s1 , s1' , s2 , s2' , pp , tt) refl) , λ h' → snd (to (qlt-iff-le-not-le qzero e2) (qeps-pos K2)) (lin (envOf qzero (e0 ∷ e1' ∷ e2 ∷ [])) (((atom 0) , (padd (atom 2) (atom 2))) ∷ ((atom 0) , (padd (atom 1) (atom 1))) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 2 ∷ []) 1 0 (atom 2) pzero (h' , s1' , s1 , s2 , tt) refl)))
    where
    e0 = qeps KC ; e1' = qeps (suc KC) ; e2 = qeps K2
    s1 = qle-of-qEq (qadd e1' e1') e0 (qeps-succ-add KC) ; s1' = qle-of-qEq e0 (qadd e1' e1') (qEq-symm (qadd e1' e1') e0 (qeps-succ-add KC))
    s2 = qle-of-qEq (qadd e2 e2) e1' (qeps-succ-add (suc KC)) ; s2' = qle-of-qEq e1' (qadd e2 e2) (qEq-symm (qadd e2 e2) e1' (qeps-succ-add (suc KC)))
    pp = qeps-nonneg K2
  gC0 = qeps-nonneg C ; d0 = qeps-nonneg (suc k)
  -- the bracket's facts at an index, and the core for abstract answers
  core : (m' n' : ℕ) → S6 ≤ m' → S6 ≤ n' → (Xm Xn : QExpr) →
    qle (eseq Xm (suc (suc m'))) (y (suc (suc m'))) → qle (y (suc (suc m'))) (eseq (qadd Xm (qeps (suc (suc m')))) (suc (suc m'))) →
    qle (qneg (qadd il qone)) Xm → qle Xm (qadd hu qone) →
    qle (eseq Xn (suc (suc n'))) (y (suc (suc n'))) → qle (y (suc (suc n'))) (eseq (qadd Xn (qeps (suc (suc n')))) (suc (suc n'))) →
    qle (qneg (qadd il qone)) Xn → qle Xn (qadd hu qone) → qclose Xm Xn ek
  core m' n' hm' hn' Xm Xn bm1 bm2 rm1 rm2 bn1 bn2 rn1 rn2 = (lin (envOf qzero (Xm ∷ Xn ∷ em ∷ en ∷ D ∷ ek ∷ [])) (((atom 0) , (padd (padd (atom 1) (atom 3)) (atom 4))) ∷ ((atom 1) , (padd (padd (atom 0) (atom 2)) (atom 4))) ∷ ((atom 2) , (atom 4)) ∷ ((atom 3) , (atom 4)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 5) (sideA , sideB , ema , ena , ek2 , tt) refl) , (lin (envOf qzero (Xm ∷ Xn ∷ em ∷ en ∷ D ∷ ek ∷ [])) (((atom 0) , (padd (padd (atom 1) (atom 3)) (atom 4))) ∷ ((atom 1) , (padd (padd (atom 0) (atom 2)) (atom 4))) ∷ ((atom 2) , (atom 4)) ∷ ((atom 3) , (atom 4)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (atom 5)) (padd (atom 0) (pneg (atom 1))) (sideA , sideB , ema , ena , ek2 , tt) refl)
    where
    upm : {X : ℕ} → X ≤ S6 → X ≤ suc (suc m')
    upm h = ≤-trans h (≤-trans hm' (≤-trans ≤-suc ≤-suc))
    upn : {X : ℕ} → X ≤ S6 → X ≤ suc (suc n')
    upn h = ≤-trans h (≤-trans hn' (≤-trans ≤-suc ≤-suc))
    em = qeps (suc (suc m')) ; en = qeps (suc (suc n'))
    rm = rm1 , rm2 ; rn = rn1 , rn2
    XmR : qclose Xm qzero (qadd (qadd Mr qone) qone)
    XmR = (lin (envOf qzero (Xm ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (padd (atom 0) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rm) , (snd rm) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl) , (lin (envOf qzero (Xm ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (atom 0) (pneg pzero)) ((fst rm) , (snd rm) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl)
    XnR : qclose Xn qzero (qadd (qadd Mr qone) qone)
    XnR = (lin (envOf qzero (Xn ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (padd (atom 0) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rn) , (snd rn) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl) , (lin (envOf qzero (Xn ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (atom 0) (pneg pzero)) ((fst rn) , (snd rn) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl)
    XmeR : qclose (qadd Xm em) qzero (qadd (qadd Mr qone) qone)
    XmeR = let ex = em ; e0x = qeps-nonneg (suc (suc m')) ; e1x = eps-le-one (suc (suc m')) in (lin (envOf qzero (Xm ∷ il ∷ hu ∷ Mr ∷ ex ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (padd (atom 0) (atom 4)) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rm) , (snd rm) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , e0x , e1x , tt) refl) , (lin (envOf qzero (Xm ∷ il ∷ hu ∷ Mr ∷ ex ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (padd (atom 0) (atom 4)) (pneg pzero)) ((fst rm) , (snd rm) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , e0x , e1x , tt) refl)
    XneR : qclose (qadd Xn en) qzero (qadd (qadd Mr qone) qone)
    XneR = let ex = en ; e0x = qeps-nonneg (suc (suc n')) ; e1x = eps-le-one (suc (suc n')) in
      (lin (envOf qzero (Xn ∷ il ∷ hu ∷ Mr ∷ ex ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (padd (atom 0) (atom 4)) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rn) , (snd rn) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , e0x , e1x , tt) refl) , (lin (envOf qzero (Xn ∷ il ∷ hu ∷ Mr ∷ ex ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (padd (atom 0) (atom 4)) (pneg pzero)) ((fst rn) , (snd rn) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , e0x , e1x , tt) refl)
    gm = hgC (suc m') (≤-trans iNg (≤-trans hm' ≤-suc))
    gn = hgC (suc n') (≤-trans iNg (≤-trans hn' ≤-suc))
    uA = hNu (qadd Xn en) XneR (suc (suc m')) (suc (suc n')) (upm iNu) (upn iNu)
    uB = hNu (qadd Xm em) XmeR (suc (suc n')) (suc (suc m')) (upn iNu) (upm iNu)
    cyA = hNy (suc (suc m')) (suc (suc n')) (upm iNy) (upn iNy)
    cyB = hNy (suc (suc n')) (suc (suc m')) (upn iNy) (upm iNy)
    sideA = ln-side {Xm} {Xn} {y (suc (suc m'))} {y (suc (suc n'))} {(qadd (qadd Mr qone) qone)} {g} {D} {d} {m'} {n'} hR1 XneR XmR gC0 gm bm1 bn2 uA cyA d0 hD
    sideB = ln-side {Xn} {Xm} {y (suc (suc n'))} {y (suc (suc m'))} {(qadd (qadd Mr qone) qone)} {g} {D} {d} {n'} {m'} hR1 XmeR XnR gC0 gn bn1 bm2 uB cyB d0 hD
    ema = eps-anti {suc k} {suc (suc m')} (s≤s (≤-trans ik (≤-trans hm' ≤-suc)))
    ena = eps-anti {suc k} {suc (suc n')} (s≤s (≤-trans ik (≤-trans hn' ≤-suc)))
  -- the facts at one index: y in [ε_(B+1), hu + 1], the bracket and the range
  yfacts : (p : ℕ) → Na ≤ p → qle e1 (y p) × qle (y p) (qadd hu qone)
  yfacts p hp = let am = snd (hy (suc B)) p hp ; yv = y p in (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ yv ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) ((fst am) , hB , sB , tt) refl) , (lin (envOf qzero (hu ∷ e1 ∷ yv ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 0) pone) ((snd am) , e1o , tt) refl)
  go : (m n : ℕ) → suc (suc S6) ≤ m → suc (suc S6) ≤ n → qclose (lnseq (y m) m) (lnseq (y n) n) ek
  go zero n () hn
  go (suc zero) n (s≤s ()) hn
  go (suc (suc m')) zero hm ()
  go (suc (suc m')) (suc zero) hm (s≤s ())
  go (suc (suc m')) (suc (suc n')) (s≤s (s≤s hm')) (s≤s (s≤s hn')) =
    core m' n' hm' hn' (lnseq (y (suc (suc m'))) (suc (suc m'))) (lnseq (y (suc (suc n'))) (suc (suc n')))
      (fst bm) (not-le {eseq (qadd (lnseq (y (suc (suc m'))) (suc (suc m'))) (qeps (suc (suc m')))) (suc (suc m'))} {y (suc (suc m'))} (snd bm))
      (fst rm) (snd rm)
      (fst bn) (not-le {eseq (qadd (lnseq (y (suc (suc n'))) (suc (suc n'))) (qeps (suc (suc n')))) (suc (suc n'))} {y (suc (suc n'))} (snd bn))
      (fst rn) (snd rn)
    where
    ym = yfacts (suc (suc m')) (≤-trans iNa (≤-trans hm' (≤-trans ≤-suc ≤-suc)))
    yn = yfacts (suc (suc n')) (≤-trans iNa (≤-trans hn' (≤-trans ≤-suc ≤-suc)))
    bm = hN0 (y (suc (suc m'))) (fst ym) (snd ym) m' (≤-trans iN0 hm')
    bn = hN0 (y (suc (suc n'))) (fst yn) (snd yn) n' (≤-trans iN0 hn')
    rm = ln-range {e1} {qadd hu qone} {y (suc (suc m'))} {m'} ylo0 (fst ym) (snd ym) bm
    rn = ln-range {e1} {qadd hu qone} {y (suc (suc n'))} {n'} ylo0 (fst yn) (snd yn) bn

-- ── part 6: THE VALUE OF ln, read from a certificate ────────────────────────
-- the argument eventually in [lu, hu], lu > 0; the reading's ends certified through exp's brackets — exp(Ll) ≤ wl ≤ lu
-- and exp(Lh) ≥ wh ≥ hu: the grid's answer is eventually in [Ll, Lh]
Ev-ln : {y : ℕ → QExpr} {lu hu Ll Lh zl wl zh wh : QExpr} → Ev y lu hu → qlt qzero lu →
  ExpCert Ll zl wl → qle wl lu → ExpCert Lh wh zh → qle hu wh → Ev (λ n → lnseq (y n) n) Ll Lh
Ev-ln {y} {lu} {hu} {Ll} {Lh} {zl} {wl} {zh} {wh} hy hlo cl hwl ch hwh k = suc (suc S7) , go
  where
  ilu = qinv' lu
  c0e = qmul-inv'-cancel lu (ne-zero-of-lt {lu} hlo)
  c0 = qle-of-qEq (qmul lu ilu) qone c0e ; c0' = qle-of-qEq qone (qmul lu ilu) (qEq-symm (qmul lu ilu) qone c0e)
  lvf = lv-floor {ilu} {lu} hlo (lin (envOf qzero (ilu ∷ lu ∷ [])) (((pmul (atom 1) (atom 0)) , pone) ∷ (pone , (pmul (atom 1) (atom 0))) ∷ []) (0 ∷ 1 ∷ []) 0 0 pone (pmul (atom 0) (atom 1)) (c0 , c0' , tt) refl)
  B = fst lvf ; hB = snd lvf
  e1 = qeps (suc B) ; eB = qeps B ; il = qinv' e1
  ylo0 = qeps-pos (suc B)
  sB = qle-of-qEq (qadd e1 e1) eB (qeps-succ-add B)
  e1o = eps-le-one (suc B)
  Na = fst (hy (suc B))
  bu = ln-bracket-unif {e1} {qadd hu qone} ylo0
  N0 = fst bu ; hN0 = snd bu
  bd = bound4 (qadd il qone) (qadd hu qone) Ll Lh
  M = fst bd ; hM0 = fst (snd (snd bd))
  m1 = fst (snd (snd (snd (snd bd)))) ; m2 = fst (snd (snd (snd (snd (snd bd)))))
  m3 = fst (snd (snd (snd (snd (snd (snd bd)))))) ; m4 = snd (snd (snd (snd (snd (snd (snd bd))))))
  hR : qle qone (qadd M qone)
  hR = lin (envOf qzero (M ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 pone (padd (atom 0) pone) (hM0 , tt) refl
  gc = gap-const {qadd M qone} hR
  C = fst gc ; Ng = fst (snd gc) ; hgC = snd (snd gc)
  KC = suc k + C ; K2 = suc (suc KC)
  bl = snd (bracket-sound {Ll} {zl} {wl} cl) ; bh = fst (bracket-sound {Lh} {wh} {zh} ch)
  Nl = fst (bl K2) ; Nh = fst (bh K2) ; Ny = fst (hy K2)
  S7 = N0 + Na + Ny + Nl + Nh + Ng + k
  i1 : N0 ≤ S7
  i1 = ≤-trans (≤-+-r N0 Na) (≤-trans (≤-+-r (N0 + Na) Ny) (≤-trans (≤-+-r (N0 + Na + Ny) Nl) (≤-trans (≤-+-r (N0 + Na + Ny + Nl) Nh) (≤-trans (≤-+-r (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k)))))
  i2 : Na ≤ S7
  i2 = ≤-trans (≤-+-l N0 Na) (≤-trans (≤-+-r (N0 + Na) Ny) (≤-trans (≤-+-r (N0 + Na + Ny) Nl) (≤-trans (≤-+-r (N0 + Na + Ny + Nl) Nh) (≤-trans (≤-+-r (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k)))))
  i3 : Ny ≤ S7
  i3 = ≤-trans (≤-+-l (N0 + Na) Ny) (≤-trans (≤-+-r (N0 + Na + Ny) Nl) (≤-trans (≤-+-r (N0 + Na + Ny + Nl) Nh) (≤-trans (≤-+-r (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k))))
  i4 : Nl ≤ S7
  i4 = ≤-trans (≤-+-l (N0 + Na + Ny) Nl) (≤-trans (≤-+-r (N0 + Na + Ny + Nl) Nh) (≤-trans (≤-+-r (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k)))
  i5 : Nh ≤ S7
  i5 = ≤-trans (≤-+-l (N0 + Na + Ny + Nl) Nh) (≤-trans (≤-+-r (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k))
  i6 : Ng ≤ S7
  i6 = ≤-trans (≤-+-l (N0 + Na + Ny + Nl + Nh) Ng) (≤-+-r (N0 + Na + Ny + Nl + Nh + Ng) k)
  i7 : k ≤ S7
  i7 = ≤-+-l (N0 + Na + Ny + Nl + Nh + Ng) k
  d = qeps (suc k) ; ek = qeps k ; eC = qeps C ; eKC = qeps KC ; e1p = qeps (suc KC) ; e2 = qeps K2
  d0 = qeps-nonneg (suc k) ; gC0 = qeps-nonneg C ; ep0 = qeps-nonneg K2
  dk = qle-of-qEq (qadd d d) ek (qeps-succ-add k)
  pm1 = qle-of-qEq eKC (qmul d eC) (qEq-symm (qmul d eC) eKC (qeps-mul (suc k) C))
  s1 = qle-of-qEq (qadd e1p e1p) eKC (qeps-succ-add KC)
  s2 = qle-of-qEq (qadd e2 e2) e1p (qeps-succ-add (suc KC))
  -- the core, for an abstract answer X at index m + 2
  core : (m : ℕ) → S7 ≤ m → (X : QExpr) →
    qle (eseq X (suc (suc m))) (y (suc (suc m))) → ¬ qle (eseq (qadd X (qeps (suc (suc m)))) (suc (suc m))) (y (suc (suc m))) →
    qle (qneg (qadd il qone)) X → qle X (qadd hu qone) → qle (qsub Ll ek) X × qle X (qadd Lh ek)
  core m hm X b1 b2 r1 r2 = low (qle-total (qadd (qadd X e) d) Ll) , high (qle-total (qadd Lh d) X)
    where
    n = suc (suc m) ; e = qeps (suc (suc m)) ; yv = y (suc (suc m))
    r1' = r1 , r2
    up : {Z : ℕ} → Z ≤ S7 → Z ≤ suc (suc m)
    up h = ≤-trans h (≤-trans hm (≤-trans ≤-suc ≤-suc))
    yc = fst (snd (hy K2) (suc (suc m)) (up i3)) ; yd = snd (snd (hy K2) (suc (suc m)) (up i3))
    gl : qle (qsub (eseq Ll (suc (suc m))) wl) e2
    gl = snd (bl K2) (suc (suc m)) (up i4)
    gh : qle (qsub wh (eseq Lh (suc (suc m)))) e2
    gh = snd (bh K2) (suc (suc m)) (up i5)
    gC = hgC (suc m) (≤-trans i6 (≤-trans hm ≤-suc))
    en = eps-le-one (suc (suc m)) ; en0 = qeps-nonneg (suc (suc m))
    ed = eps-anti {suc k} {suc (suc m)} (s≤s (≤-trans i7 (≤-trans hm ≤-suc)))
    xR : qclose X qzero (qadd M qone)
    xR = (lin (envOf qzero (X ∷ il ∷ hu ∷ M ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (atom 3) pone) ((fst r1') , (snd r1') , (fst m1) , (snd m1) , (fst m2) , (snd m2) , tt) refl) , (lin (envOf qzero (X ∷ il ∷ hu ∷ M ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 1 (pneg (padd (atom 3) pone)) (padd (atom 0) (pneg pzero)) ((fst r1') , (snd r1') , (fst m1) , (snd m1) , (fst m2) , (snd m2) , tt) refl)
    low : (qle (qadd (qadd X e) d) Ll ⊎ qle Ll (qadd (qadd X e) d)) → qle (qsub Ll ek) X
    low (inl hA) = ⊥-elim (b2 (lin (envOf qzero (eseq (qadd X (qeps (suc (suc m)))) (suc (suc m)) ∷ eseq Ll (suc (suc m)) ∷ wl ∷ lu ∷ yv ∷ d ∷ eC ∷ eKC ∷ e1p ∷ e2 ∷ [])) (((padd (atom 0) (pmul (atom 5) (atom 6))) , (atom 1)) ∷ ((padd (atom 1) (pneg (atom 2))) , (atom 9)) ∷ ((atom 2) , (atom 3)) ∷ ((padd (atom 3) (pneg (atom 9))) , (atom 4)) ∷ ((atom 7) , (pmul (atom 5) (atom 6))) ∷ ((padd (atom 8) (atom 8)) , (atom 7)) ∷ ((padd (atom 9) (atom 9)) , (atom 8)) ∷ (pzero , (atom 9)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ []) 0 0 (atom 0) (atom 4) (t , gl , hwl , yc , pm1 , s1 , s2 , ep0 , tt) refl))
      where
      aR : qclose (qadd X e) qzero (qadd M qone)
      aR = (lin (envOf qzero (X ∷ il ∷ hu ∷ M ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 4)) (pneg pzero)) (padd (atom 3) pone) ((fst r1') , (snd r1') , (fst m1) , (snd m1) , (fst m2) , (snd m2) , en0 , en , tt) refl) , (lin (envOf qzero (X ∷ il ∷ hu ∷ M ∷ e ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 1 (pneg (padd (atom 3) pone)) (padd (padd (atom 0) (atom 4)) (pneg pzero)) ((fst r1') , (snd r1') , (fst m1) , (snd m1) , (fst m2) , (snd m2) , en0 , en , tt) refl)
      LRv : qclose Ll qzero (qadd M qone)
      LRv = (lin (envOf qzero (Ll ∷ M ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (atom 1) pone) ((fst m3) , tt) refl) , (lin (envOf qzero (Ll ∷ M ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (atom 0) (pneg pzero)) ((snd m3) , tt) refl)
      t = trap {qadd X e} {Ll} {d} {qadd M qone} {eC} {suc m} hR aR LRv d0 gC0 gC hA
    low (inr hB') = lin (envOf qzero (Ll ∷ X ∷ e ∷ d ∷ ek ∷ [])) (((atom 0) , (padd (padd (atom 1) (atom 2)) (atom 3))) ∷ ((atom 2) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 4))) (atom 1) (hB' , ed , dk , tt) refl
    high : (qle (qadd Lh d) X ⊎ qle X (qadd Lh d)) → qle X (qadd Lh ek)
    high (inl hA) = ⊥-elim (snd (to (qlt-iff-le-not-le qzero e2) (qeps-pos K2)) (lin (envOf qzero (eseq X (suc (suc m)) ∷ eseq Lh (suc (suc m)) ∷ wh ∷ hu ∷ yv ∷ d ∷ eC ∷ eKC ∷ e1p ∷ e2 ∷ [])) (((padd (atom 1) (pmul (atom 5) (atom 6))) , (atom 0)) ∷ ((atom 0) , (atom 4)) ∷ ((atom 4) , (padd (atom 3) (atom 9))) ∷ ((atom 3) , (atom 2)) ∷ ((padd (atom 2) (pneg (atom 1))) , (atom 9)) ∷ ((atom 7) , (pmul (atom 5) (atom 6))) ∷ ((padd (atom 8) (atom 8)) , (atom 7)) ∷ ((padd (atom 9) (atom 9)) , (atom 8)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ []) 1 0 (atom 9) pzero (t , b1 , yd , hwh , gh , pm1 , s1 , s2 , tt) refl))
      where
      LRv : qclose Lh qzero (qadd M qone)
      LRv = (lin (envOf qzero (Lh ∷ M ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 1 (padd (atom 0) (pneg pzero)) (padd (atom 1) pone) ((fst m4) , tt) refl) , (lin (envOf qzero (Lh ∷ M ∷ [])) (((pneg (atom 1)) , (padd (atom 0) (pneg pzero))) ∷ []) (1 ∷ []) 0 1 (pneg (padd (atom 1) pone)) (padd (atom 0) (pneg pzero)) ((snd m4) , tt) refl)
      t = trap {Lh} {X} {d} {qadd M qone} {eC} {suc m} hR LRv xR d0 gC0 gC hA
    high (inr hB') = lin (envOf qzero (Lh ∷ X ∷ d ∷ ek ∷ [])) (((atom 1) , (padd (atom 0) (atom 2))) ∷ ((padd (atom 2) (atom 2)) , (atom 3)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 3)) (hB' , dk , d0 , tt) refl
  yfacts : (p : ℕ) → Na ≤ p → qle e1 (y p) × qle (y p) (qadd hu qone)
  yfacts p hp = let ya = fst (snd (hy (suc B)) p hp) ; yb = snd (snd (hy (suc B)) p hp) ; yv = y p in (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ yv ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) (ya , hB , sB , tt) refl) , (lin (envOf qzero (hu ∷ e1 ∷ yv ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 0) pone) (yb , e1o , tt) refl)
  go : (n : ℕ) → suc (suc S7) ≤ n → qle (qsub Ll ek) (lnseq (y n) n) × qle (lnseq (y n) n) (qadd Lh ek)
  go zero ()
  go (suc zero) (s≤s ())
  go (suc (suc m)) (s≤s (s≤s hm)) =
    core m hm (lnseq (y (suc (suc m))) (suc (suc m))) (fst bb) (snd bb) (fst rg) (snd rg)
    where
    yy = yfacts (suc (suc m)) (≤-trans i2 (≤-trans hm (≤-trans ≤-suc ≤-suc)))
    bb = hN0 (y (suc (suc m))) (fst yy) (snd yy) m (≤-trans i1 hm)
    rg = ln-range {e1} {qadd hu qone} {y (suc (suc m))} {m} ylo0 (fst yy) (snd yy) bb

-- ── part 7: the slope of ln at one index ────────────────────────────────────
-- the grid's answers X (for a) and Y (for b ≥ a), both bracketed, inside [−R, R]:
-- (b − a)/E(Y+ε) ≤ Y − X + ε  and  Y − X ≤ (b − a)/(E(X+ε) − t) + ε
ln-sigma-pt : {X Y a b R g : QExpr} {n : ℕ} → qle qone R →
  qclose X qzero R → qclose Y qzero R → qclose (qadd X (qeps (suc n))) qzero R → qclose (qadd Y (qeps (suc n))) qzero R →
  qle (eseq X (suc n)) a → qle a (eseq (qadd X (qeps (suc n))) (suc n)) → qle (eseq Y (suc n)) b → qle b (eseq (qadd Y (qeps (suc n))) (suc n)) → qle a b → qlt qzero b → qlt qzero g →
  qle g (qsub (qinv' (S R (suc n))) (tm R n)) → qlt qzero (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) →
  qle (qmul (qsub b a) (qinv' (eseq (qadd Y (qeps (suc n))) (suc n)))) (qadd (qsub Y X) (qeps (suc n))) ×
  qle (qsub Y X) (qadd (qmul (qsub b a) (qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)))) (qeps (suc n)))
ln-sigma-pt {X} {Y} {a} {b} {R} {g} {n} hR hX hY hXe hYe bX1 bX2 bY1 bY2 hab hb0 hg hgS hD = part1 , part2 (qle-total (qadd X (qeps (suc n))) Y)
  where
  hdv : qle qzero (qsub b a)
  hdv = lin (envOf qzero (a ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) (hab , tt) refl
  -- X ≤ Y + ε, by the gap
  XY : qle X (qadd Y (qeps (suc n)))
  XY = pick (qle-total X (qadd Y (qeps (suc n))))
    where
    pick : (qle X (qadd Y (qeps (suc n))) ⊎ qle (qadd Y (qeps (suc n))) X) → qle X (qadd Y (qeps (suc n)))
    pick (inl h) = h
    pick (inr h) = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((padd (atom 0) (pneg (padd (atom 1) (atom 4)))) , pzero) ∷ []) (1 ∷ []) 0 0 (atom 0) (padd (atom 1) (atom 4)) (np , tt) refl
      where
      gp = E-gap {qadd Y (qeps (suc n))} {X} {R} hR hYe hX h n
      pos : qlt qzero (qsub (qinv' (S R (suc n))) (tm R n))
      pos = lt-of-lt-le {qzero} {g} {qsub (qinv' (S R (suc n))) (tm R n)} hg hgS
      np : qle (qsub X (qadd Y (qeps (suc n)))) qzero
      np = le-cancel (qsub (qinv' (S R (suc n))) (tm R n)) (qsub X (qadd Y (qeps (suc n)))) qzero pos (lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((pmul (padd (atom 0) (pneg (padd (atom 1) (atom 4)))) (padd (atom 5) (pneg (atom 6)))) , (padd (atom 7) (pneg (atom 10)))) ∷ ((atom 7) , (atom 2)) ∷ ((atom 2) , (atom 3)) ∷ ((atom 3) , (atom 10)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 5) (pneg (atom 6))) (padd (atom 0) (pneg (padd (atom 1) (atom 4))))) (pmul (padd (atom 5) (pneg (atom 6))) pzero) (gp , bX1 , hab , bY2 , tt) refl)
  part1 : qle (qmul (qsub b a) (qinv' (eseq (qadd Y (qeps (suc n))) (suc n)))) (qadd (qsub Y X) (qeps (suc n)))
  part1 = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((pmul (padd (atom 3) (pneg (atom 2))) (atom 11)) , (pmul (pmul (padd (padd (atom 1) (atom 4)) (pneg (atom 0))) (atom 10)) (atom 11))) ∷ ((pmul (padd (padd (atom 1) (atom 4)) (pneg (atom 0))) (pmul (atom 10) (atom 11))) , (pmul (padd (padd (atom 1) (atom 4)) (pneg (atom 0))) pone)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 3) (pneg (atom 2))) (atom 11)) (padd (padd (atom 1) (pneg (atom 0))) (atom 4)) (f2 , r2 , tt) refl
    where
    u = snd (E-slope {X} {qadd Y (qeps (suc n))} {R} XY hX hYe n)
    Epos : qlt qzero (eseq (qadd Y (qeps (suc n))) (suc n))
    Epos = lt-of-lt-le {qzero} {b} {(eseq (qadd Y (qeps (suc n))) (suc n))} hb0 bY2
    iE = qinv' (eseq (qadd Y (qeps (suc n))) (suc n))
    i0 = qinv'-nonneg-of-pos (eseq (qadd Y (qeps (suc n))) (suc n)) Epos
    c = qmul-inv'-cancel (eseq (qadd Y (qeps (suc n))) (suc n)) (ne-zero-of-lt {(eseq (qadd Y (qeps (suc n))) (suc n))} Epos)
    f1 : qle (qsub b a) (qmul (qsub (qadd Y (qeps (suc n))) X) (eseq (qadd Y (qeps (suc n))) (suc n)))
    f1 = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((padd (atom 10) (pneg (atom 7))) , (pmul (padd (padd (atom 1) (atom 4)) (pneg (atom 0))) (atom 10))) ∷ ((atom 3) , (atom 10)) ∷ ((atom 7) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 2))) (pmul (padd (padd (atom 1) (atom 4)) (pneg (atom 0))) (atom 10)) (u , bY2 , bX1 , tt) refl
    f2 = scale {qsub b a} {qmul (qsub (qadd Y (qeps (suc n))) X) (eseq (qadd Y (qeps (suc n))) (suc n))} {iE} f1 i0
    r2 = qle-of-qEq (qmul (qsub (qadd Y (qeps (suc n))) X) (qmul (eseq (qadd Y (qeps (suc n))) (suc n)) iE)) (qmul (qsub (qadd Y (qeps (suc n))) X) qone)
      (qmul-respects (qsub (qadd Y (qeps (suc n))) X) (qsub (qadd Y (qeps (suc n))) X) (qmul (eseq (qadd Y (qeps (suc n))) (suc n)) iE) qone (qEq-refl (qsub (qadd Y (qeps (suc n))) X)) c)
  D = qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ; iD = qinv' D
  iD0 = qinv'-nonneg-of-pos D hD
  cD = qmul-inv'-cancel D (ne-zero-of-lt {D} hD)
  p0 = qmul-nonneg (qsub b a) iD hdv iD0
  part2 : (qle (qadd X (qeps (suc n))) Y ⊎ qle Y (qadd X (qeps (suc n)))) → qle (qsub Y X) (qadd (qmul (qsub b a) iD) (qeps (suc n)))
  part2 (inr h) = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((atom 1) , (padd (atom 0) (atom 4))) ∷ (pzero , (pmul (padd (atom 3) (pneg (atom 2))) (atom 13))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (padd (pmul (padd (atom 3) (pneg (atom 2))) (atom 13)) (atom 4)) (h , p0 , tt) refl
  part2 (inl h) = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((pmul (pmul (padd (atom 1) (pneg (padd (atom 0) (atom 4)))) (padd (atom 9) (pneg (atom 6)))) (atom 13)) , (pmul (padd (atom 3) (pneg (atom 2))) (atom 13))) ∷ ((pmul (padd (atom 1) (pneg (padd (atom 0) (atom 4)))) pone) , (pmul (padd (atom 1) (pneg (padd (atom 0) (atom 4)))) (pmul (padd (atom 9) (pneg (atom 6))) (atom 13)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (padd (pmul (padd (atom 3) (pneg (atom 2))) (atom 13)) (atom 4)) (f2 , r2 , tt) refl
    where
    l = fst (E-slope {qadd X (qeps (suc n))} {Y} {R} h hXe hY n)
    f1 : qle (qmul (qsub Y (qadd X (qeps (suc n)))) D) (qsub b a)
    f1 = lin (envOf qzero (X ∷ Y ∷ a ∷ b ∷ (qeps (suc n)) ∷ qinv' (S R (suc n)) ∷ tm R n ∷ (eseq X (suc n)) ∷ (eseq Y (suc n)) ∷ (eseq (qadd X (qeps (suc n))) (suc n)) ∷ (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qinv' (eseq (qadd Y (qeps (suc n))) (suc n)) ∷ qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n) ∷ qinv' (qsub (eseq (qadd X (qeps (suc n))) (suc n)) (tm R n)) ∷ [])) (((pmul (padd (atom 1) (pneg (padd (atom 0) (atom 4)))) (padd (atom 9) (pneg (atom 6)))) , (padd (atom 8) (pneg (atom 9)))) ∷ ((atom 8) , (atom 3)) ∷ ((atom 2) , (atom 9)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 1) (pneg (padd (atom 0) (atom 4)))) (padd (atom 9) (pneg (atom 6)))) (padd (atom 3) (pneg (atom 2))) (l , bY1 , bX2 , tt) refl
    f2 = scale {qmul (qsub Y (qadd X (qeps (suc n)))) D} {qsub b a} {iD} f1 iD0
    r2 = qle-of-qEq (qmul (qsub Y (qadd X (qeps (suc n)))) qone) (qmul (qsub Y (qadd X (qeps (suc n)))) (qmul D iD))
      (qEq-symm (qmul (qsub Y (qadd X (qeps (suc n)))) (qmul D iD)) (qmul (qsub Y (qadd X (qeps (suc n)))) qone)
        (qmul-respects (qsub Y (qadd X (qeps (suc n)))) (qsub Y (qadd X (qeps (suc n)))) (qmul D iD) qone (qEq-refl (qsub Y (qadd X (qeps (suc n))))) cD))

-- ── part 8: THE SLOPE OF ln, read from a certificate ────────────────────────
-- the arguments at two points eventually in [lu, hu], lu > 0, the kernel's reciprocal reading [Li, Hi] of 1/U, the
-- arguments' difference eventually in [t1, t2], the corners of [Li, Hi] × [t1, t2] between m and M: the difference of
-- the logarithms is eventually in [m, M]
Ev-ln-slope : {a b : ℕ → QExpr} {lu hu Li Hi t1 t2 m M : QExpr} → Ev a lu hu → Ev b lu hu → qlt qzero lu →
  RecipOK Li Hi lu hu → Ev (λ n → qsub (b n) (a n)) t1 t2 → Corners m M Li Hi t1 t2 →
  Ev (λ n → qsub (lnseq (b n) n) (lnseq (a n) n)) m M
Ev-ln-slope {a} {b} {lu} {hu} {Li} {Hi} {t1} {t2} {m} {M} ha hb hlo hR hΔ hc k = suc (suc Ssum) , go
  where
  bd = bound4 Li Hi t1 t2
  Mc = fst bd ; Bc = fst (snd bd) ; hMc0 = fst (snd (snd bd)) ; hMcB = fst (snd (snd (snd bd)))
  c1 = fst (snd (snd (snd (snd bd)))) ; c2 = fst (snd (snd (snd (snd (snd bd)))))
  c3 = fst (snd (snd (snd (snd (snd (snd bd)))))) ; c4 = snd (snd (snd (snd (snd (snd (snd bd))))))
  KK = suc k + suc (suc Bc)
  rn = recip-near {Li} {Hi} {lu} {hu} hR KK
  J = fst rn ; hJ = snd rn
  ilu = qinv' lu
  c0e = qmul-inv'-cancel lu (ne-zero-of-lt {lu} hlo)
  c0 = qle-of-qEq (qmul lu ilu) qone c0e ; c0' = qle-of-qEq qone (qmul lu ilu) (qEq-symm (qmul lu ilu) qone c0e)
  lvf = lv-floor {ilu} {lu} hlo (lin (envOf qzero (ilu ∷ lu ∷ [])) (((pmul (atom 1) (atom 0)) , pone) ∷ (pone , (pmul (atom 1) (atom 0))) ∷ []) (0 ∷ 1 ∷ []) 0 0 pone (pmul (atom 0) (atom 1)) (c0 , c0' , tt) refl)
  B = fst lvf ; hB = snd lvf
  J' = J + suc B
  e1 = qeps (suc B) ; eB = qeps B ; il = qinv' e1 ; eJp = qeps J' ; eJ1 = qeps (suc J') ; eJ = qeps J
  ylo0 = qeps-pos (suc B)
  pe1 = qeps-nonneg (suc B) ; pJ0 = qeps-nonneg (suc J')
  sB = qle-of-qEq (qadd e1 e1) eB (qeps-succ-add B)
  sJ = qle-of-qEq (qadd eJ1 eJ1) eJp (qeps-succ-add J') ; sJ' = qle-of-qEq eJp (qadd eJ1 eJ1) (qEq-symm (qadd eJ1 eJ1) eJp (qeps-succ-add J'))
  e1o = eps-le-one (suc B)
  eJB : qle eJp e1
  eJB = subst (λ z → qle (qeps z) e1) (+-comm (suc B) J) (qeps-le-add (suc B) J)
  eJ' : qle eJp eJ
  eJ' = eps-anti {J} {J'} (≤-+r J (suc B))
  bu = ln-bracket-unif {e1} {qadd hu qone} ylo0
  N0 = fst bu ; hN0 = snd bu
  bd2 = bound4 (qadd il qone) (qadd hu qone) qzero qzero
  Mr = fst bd2 ; hMr0 = fst (snd (snd bd2))
  r1 = fst (snd (snd (snd (snd bd2)))) ; r2 = fst (snd (snd (snd (snd (snd bd2)))))
  hR1 : qle qone (qadd (qadd Mr qone) qone)
  hR1 = lin (envOf qzero (Mr ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 pone (padd (padd (atom 0) pone) pone) (hMr0 , tt) refl
  hR0 = qle-trans qzero qone (qadd (qadd Mr qone) qone) (qle-of-qlt qzero qone qone-pos) hR1
  gc = gap-const {(qadd (qadd Mr qone) qone)} hR1
  Cg = fst gc ; Ng = fst (snd gc) ; hgC = snd (snd gc)
  H = fst (S-bounded {(qadd (qadd Mr qone) qone)} hR0) ; hH = snd (S-bounded {(qadd (qadd Mr qone) qone)} hR0)
  CH = fst (qexpr-bound H) ; PC = qofInt (pow2 CH)
  hCH : qle H PC
  hCH = lin (envOf qzero (H ∷ PC ∷ [])) (((padd (atom 0) (pneg pzero)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((fst (snd (qexpr-bound H))) , tt) refl
  Kg = fst (good-exists (qadd (qadd Mr qone) qone)) ; hgK = snd (good-exists (qadd (qadd Mr qone) qone))
  ts = tm-small {(qadd (qadd Mr qone) qone)} hR0 {Kg} hgK (suc J')
  Nt = fst ts ; hNt = snd (snd ts)
  Na1 = fst (ha (suc B)) ; Nb1 = fst (hb (suc B)) ; Na2 = fst (ha (suc J')) ; Nb2 = fst (hb (suc J')) ; Nd = fst (hΔ KK)
  Ssum = N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k + (suc J' + CH)
  -- each summand is below the sum
  sm : ℕ → ℕ
  sm _ = Ssum
  ix1 : N0 ≤ Ssum
  ix1 = ≤-trans (≤-+-r N0 Na1) (≤-trans (≤-+-r (N0 + Na1) Nb1) (≤-trans (≤-+-r (N0 + Na1 + Nb1) Na2) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2) Nb2) (ix-from6 (N0 + Na1 + Nb1 + Na2 + Nb2) ≤-refl))))
    where
    ix-from6 : (Z : ℕ) → N0 + Na1 + Nb1 + Na2 + Nb2 ≤ Z → N0 + Na1 + Nb1 + Na2 + Nb2 ≤ Ssum
    ix-from6 _ _ = ≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2) Nd) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd) Ng) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng) Nt) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt) k) (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH)))))
  tail5 : N0 + Na1 + Nb1 + Na2 + Nb2 ≤ Ssum
  tail5 = ≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2) Nd) tail6
    where
    tail6 : N0 + Na1 + Nb1 + Na2 + Nb2 + Nd ≤ Ssum
    tail6 = ≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd) Ng) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng) Nt) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt) k) (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH))))
  t7 : N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng ≤ Ssum
  t7 = ≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng) Nt) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt) k) (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH)))
  iNa1 : Na1 ≤ Ssum
  iNa1 = ≤-trans (≤-+-l N0 Na1) (≤-trans (≤-+-r (N0 + Na1) Nb1) (≤-trans (≤-+-r (N0 + Na1 + Nb1) Na2) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2) Nb2) tail5)))
  iNb1 : Nb1 ≤ Ssum
  iNb1 = ≤-trans (≤-+-l (N0 + Na1) Nb1) (≤-trans (≤-+-r (N0 + Na1 + Nb1) Na2) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2) Nb2) tail5))
  iNa2 : Na2 ≤ Ssum
  iNa2 = ≤-trans (≤-+-l (N0 + Na1 + Nb1) Na2) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2) Nb2) tail5)
  iNb2 : Nb2 ≤ Ssum
  iNb2 = ≤-trans (≤-+-l (N0 + Na1 + Nb1 + Na2) Nb2) tail5
  iNd : Nd ≤ Ssum
  iNd = ≤-trans (≤-+-l (N0 + Na1 + Nb1 + Na2 + Nb2) Nd) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd) Ng) t7)
  iNg : Ng ≤ Ssum
  iNg = ≤-trans (≤-+-l (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd) Ng) t7
  iNt : Nt ≤ Ssum
  iNt = ≤-trans (≤-+-l (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng) Nt) (≤-trans (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt) k) (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH)))
  ik : k ≤ Ssum
  ik = ≤-trans (≤-+-l (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt) k) (≤-+-r (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH))
  iT : suc J' + CH ≤ Ssum
  iT = ≤-+-l (N0 + Na1 + Nb1 + Na2 + Nb2 + Nd + Ng + Nt + k) (suc J' + CH)
  eKK = qeps KK ; ek1 = qeps (suc k) ; ek = qeps k ; gC0 = qeps-pos Cg
  he = qeps-nonneg KK ; he1 = eps-le-one KK
  es = eps-scale {Mc} {Bc} hMc0 hMcB (suc k)
  dk = qle-of-qEq (qadd ek1 ek1) ek (qeps-succ-add k)
  -- the core over abstract answers X (for a) and Y (for b) at index m' + 2
  core : (m' : ℕ) → Ssum ≤ m' → (X Y : QExpr) →
    qle (eseq X (suc (suc m'))) (a (suc (suc m'))) → ¬ qle (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (a (suc (suc m'))) → qle (qneg (qadd il qone)) X → qle X (qadd hu qone) →
    qle (eseq Y (suc (suc m'))) (b (suc (suc m'))) → ¬ qle (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (b (suc (suc m'))) → qle (qneg (qadd il qone)) Y → qle Y (qadd hu qone) →
    qle (qsub m ek) (qsub Y X) × qle (qsub Y X) (qadd M ek)
  core m' hm X Y xa1 xa2 ra1 ra2 xb1 xb2 rb1 rb2 = fin (qle-total av bv)
    where
    up : {Z : ℕ} → Z ≤ Ssum → Z ≤ (suc (suc m'))
    up h = ≤-trans h (≤-trans hm (≤-trans ≤-suc ≤-suc))
    av = a (suc (suc m')) ; bv = b (suc (suc m'))
    a3 = fst (snd (ha (suc J')) (suc (suc m')) (up iNa2)) ; a4 = snd (snd (ha (suc J')) (suc (suc m')) (up iNa2))
    b3 = fst (snd (hb (suc J')) (suc (suc m')) (up iNb2)) ; b4 = snd (snd (hb (suc J')) (suc (suc m')) (up iNb2))
    a1' = fst (snd (ha (suc B)) (suc (suc m')) (up iNa1)) ; b1' = fst (snd (hb (suc B)) (suc (suc m')) (up iNb1))
    d12 = snd (hΔ KK) (suc (suc m')) (up iNd)
    gC = hgC (suc m') (≤-trans iNg (≤-trans hm ≤-suc))
    hT = hNt (suc m') (≤-trans iNt (≤-trans hm ≤-suc))
    t0 = tm-nonneg hR0 (suc m')
    en0 = qeps-nonneg (suc (suc m')) ; en1 = eps-le-one (suc (suc m'))
    rX = ra1 , ra2
    XR : qclose X qzero (qadd (qadd Mr qone) qone)
    XR = (lin (envOf qzero (X ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (padd (atom 0) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rX) , (snd rX) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl) , (lin (envOf qzero (X ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (atom 0) (pneg pzero)) ((fst rX) , (snd rX) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl)
    XeR : qclose (qadd X (qeps (suc (suc m')))) qzero (qadd (qadd Mr qone) qone)
    XeR = (lin (envOf qzero (X ∷ il ∷ hu ∷ Mr ∷ (qeps (suc (suc m'))) ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (padd (atom 0) (atom 4)) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst rX) , (snd rX) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , en0 , en1 , tt) refl) , (lin (envOf qzero (X ∷ il ∷ hu ∷ Mr ∷ (qeps (suc (suc m'))) ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (padd (atom 0) (atom 4)) (pneg pzero)) ((fst rX) , (snd rX) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , en0 , en1 , tt) refl)
    YR : qclose Y qzero (qadd (qadd Mr qone) qone)
    YR = let rX = rb1 , rb2 in (lin (envOf qzero (Y ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (padd (atom 0) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst (rb1 , rb2)) , (snd (rb1 , rb2)) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl) , (lin (envOf qzero (Y ∷ il ∷ hu ∷ Mr ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (atom 0) (pneg pzero)) ((fst (rb1 , rb2)) , (snd (rb1 , rb2)) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , tt) refl)
    YeR : qclose (qadd Y (qeps (suc (suc m')))) qzero (qadd (qadd Mr qone) qone)
    YeR = (lin (envOf qzero (Y ∷ il ∷ hu ∷ Mr ∷ (qeps (suc (suc m'))) ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 1 (padd (padd (atom 0) (atom 4)) (pneg pzero)) (padd (padd (atom 3) pone) pone) ((fst (rb1 , rb2)) , (snd (rb1 , rb2)) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , en0 , en1 , tt) refl) , (lin (envOf qzero (Y ∷ il ∷ hu ∷ Mr ∷ (qeps (suc (suc m'))) ∷ [])) (((pneg (padd (atom 1) pone)) , (atom 0)) ∷ ((atom 0) , (padd (atom 2) pone)) ∷ ((padd (padd (atom 1) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 1) pone) (pneg pzero))) ∷ ((padd (padd (atom 2) pone) (pneg pzero)) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (padd (atom 2) pone) (pneg pzero))) ∷ (pzero , (atom 4)) ∷ ((atom 4) , pone) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 2 (pneg (padd (padd (atom 3) pone) pone)) (padd (padd (atom 0) (atom 4)) (pneg pzero)) ((fst (rb1 , rb2)) , (snd (rb1 , rb2)) , (fst r1) , (snd r1) , (fst r2) , (snd r2) , en0 , en1 , tt) refl)
    xa2' = not-le {(eseq (qadd X (qeps (suc (suc m')))) (suc (suc m')))} {av} xa2
    xb2' = not-le {(eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m')))} {bv} xb2
    clX : qclose (qadd X (qeps (suc (suc m')))) X (qeps (suc (suc m')))
    clX = (lin (envOf qzero (X ∷ (qeps (suc (suc m'))) ∷ [])) ((pzero , (atom 1)) ∷ []) (0 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) (en0 , tt) refl) , (lin (envOf qzero (X ∷ (qeps (suc (suc m'))) ∷ [])) ((pzero , (atom 1)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 1)) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (en0 , tt) refl)
    clY : qclose (qadd Y (qeps (suc (suc m')))) Y (qeps (suc (suc m')))
    clY = (lin (envOf qzero (Y ∷ (qeps (suc (suc m'))) ∷ [])) ((pzero , (atom 1)) ∷ []) (0 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) (en0 , tt) refl) , (lin (envOf qzero (Y ∷ (qeps (suc (suc m'))) ∷ [])) ((pzero , (atom 1)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 1)) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (en0 , tt) refl)
    Sv = S (qadd (qadd Mr qone) qone) (suc (suc m'))
    eS = qmul (qeps (suc (suc m'))) Sv
    la = fst (E-lip {qadd X (qeps (suc (suc m')))} {X} {(qadd (qadd Mr qone) qone)} {(qeps (suc (suc m')))} XeR XR clX (suc m'))
    lb = fst (E-lip {qadd Y (qeps (suc (suc m')))} {Y} {(qadd (qadd Mr qone) qone)} {(qeps (suc (suc m')))} YeR YR clY (suc m'))
    w1 = scale-l {Sv} {PC} {(qeps (suc (suc m')))} (qle-trans Sv H PC (hH (suc (suc m'))) hCH) en0
    w3 = scale {(qeps (suc (suc m')))} {qeps (suc J' + CH)} {PC} (eps-anti {suc J' + CH} {(suc (suc m'))} (up iT)) (qofInt-le zeroI (pow2 CH) (pow2-nonneg CH))
    w4 = qle-of-qEq (qmul PC (qeps (suc J' + CH))) eJ1 (qpow2-mul-eps CH (suc J'))
    cX : qle eS eJ1
    cX = lin (envOf qzero ((qeps (suc (suc m'))) ∷ Sv ∷ PC ∷ qeps (suc J' + CH) ∷ eJ1 ∷ [])) (((pmul (atom 0) (atom 1)) , (pmul (atom 0) (atom 2))) ∷ ((pmul (atom 0) (atom 2)) , (pmul (atom 3) (atom 2))) ∷ ((pmul (atom 2) (atom 3)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (atom 1)) (atom 4) (w1 , w3 , w4 , tt) refl
    uX1 = lin (envOf qzero ((eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) ∷ (eseq X (suc (suc m'))) ∷ av ∷ hu ∷ eJ1 ∷ eJp ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eS ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 7)) ∷ ((atom 7) , (atom 4)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (atom 0) (padd (atom 3) (atom 5)) (la , cX , xa1 , a4 , sJ , t0 , tt) refl
    uX2 = lin (envOf qzero ((eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) ∷ (eseq X (suc (suc m'))) ∷ av ∷ hu ∷ eJ1 ∷ eJp ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eS ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 7)) ∷ ((atom 7) , (atom 4)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 5)) (la , cX , xa1 , a4 , sJ , t0 , tt) refl
    uY1 = lin (envOf qzero ((eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ∷ (eseq Y (suc (suc m'))) ∷ bv ∷ hu ∷ eJ1 ∷ eJp ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eS ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 7)) ∷ ((atom 7) , (atom 4)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (atom 0) (padd (atom 3) (atom 5)) (lb , cX , xb1 , b4 , sJ , t0 , tt) refl
    uY2 = lin (envOf qzero ((eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ∷ (eseq Y (suc (suc m'))) ∷ bv ∷ hu ∷ eJ1 ∷ eJp ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eS ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 7)) ∷ ((atom 7) , (atom 4)) ∷ ((atom 1) , (atom 2)) ∷ ((atom 2) , (padd (atom 3) (atom 4))) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 6))) (padd (atom 3) (atom 5)) (lb , cX , xb1 , b4 , sJ , t0 , tt) refl
    lX1 = lin (envOf qzero ((eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) ∷ av ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 (padd (atom 2) (pneg (atom 5))) (atom 0) (xa2' , a3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    lX2 = lin (envOf qzero ((eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) ∷ av ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (2 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) 1 0 (padd (atom 2) (pneg (atom 5))) (padd (atom 0) (pneg (atom 3))) (xa2' , a3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    hDX0 = lin (envOf qzero ((eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) ∷ av ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (4 ∷ 4 ∷ 2 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 3 ∷ 1 ∷ []) 3 0 (atom 6) (padd (atom 0) (pneg (atom 3))) (xa2' , a3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    lY1 = lin (envOf qzero ((eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ∷ bv ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 (padd (atom 2) (pneg (atom 5))) (atom 0) (xb2' , b3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    lY2 = lin (envOf qzero ((eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ∷ bv ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (2 ∷ 2 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) 1 0 (padd (atom 2) (pneg (atom 5))) (padd (atom 0) (pneg (atom 3))) (xb2' , b3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    hDY0 = lin (envOf qzero ((eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ∷ bv ∷ lu ∷ (tm (qadd (qadd Mr qone) qone) (suc m')) ∷ eJ1 ∷ eJp ∷ e1 ∷ eB ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 2) (pneg (atom 4))) , (atom 1)) ∷ ((padd (atom 3) (atom 3)) , (atom 4)) ∷ (pzero , (atom 3)) ∷ ((padd (atom 4) (atom 4)) , (atom 5)) ∷ ((atom 5) , (padd (atom 4) (atom 4))) ∷ (pzero , (atom 4)) ∷ ((atom 7) , (atom 2)) ∷ ((padd (atom 6) (atom 6)) , (atom 7)) ∷ ((atom 5) , (atom 6)) ∷ (pzero , (atom 6)) ∷ []) (4 ∷ 4 ∷ 2 ∷ 0 ∷ 3 ∷ 0 ∷ 0 ∷ 4 ∷ 4 ∷ 3 ∷ 1 ∷ []) 3 0 (atom 6) (padd (atom 0) (pneg (atom 3))) (xb2' , b3 , hT , t0 , sJ , sJ' , pJ0 , hB , sB , eJB , pe1 , tt) refl
    hDX : qlt qzero (qsub (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m')))
    hDX = lt-of-lt-le {qzero} {e1} {qsub (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))} ylo0 hDX0
    hDY : qlt qzero (qsub (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m')))
    hDY = lt-of-lt-le {qzero} {e1} {qsub (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))} ylo0 hDY0
    near : (x : QExpr) → qle (qsub lu eJp) x → qle x (qadd hu eJp) → qle (qsub Li eKK) (qinv' x) × qle (qinv' x) (qadd Hi eKK)
    near x h1 h2 = snd (hJ x (lin (envOf qzero (x ∷ lu ∷ eJp ∷ eJ ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 3))) (atom 0) (h1 , eJ' , tt) refl) (lin (envOf qzero (x ∷ hu ∷ eJp ∷ eJ ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 1) (atom 3)) (h2 , eJ' , tt) refl))
    sX = near (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) lX1 uX1 ; sY = near (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) lY1 uY1
    tX = near (qsub (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))) lX2 uX2 ; tY = near (qsub (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))) lY2 uY2
    pa = lt-of-lt-le {qzero} {e1} {av} ylo0 (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ av ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) (a1' , hB , sB , tt) refl)
    pb = lt-of-lt-le {qzero} {e1} {bv} ylo0 (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ bv ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) (b1' , hB , sB , tt) refl)
    ekk = eps-anti {suc k} {(suc (suc m'))} (s≤s (≤-trans ik (≤-trans hm ≤-suc)))
    AC : (sg : QExpr) → qle (qsub Li eKK) sg → qle sg (qadd Hi eKK) →
      qle (qsub m (qmul eKK (qadd (qadd Mc Mc) qone))) (qmul sg (qsub bv av)) × qle (qmul sg (qsub bv av)) (qadd M (qmul eKK (qadd (qadd Mc Mc) qone)))
    AC sg h1 h2 = approx-corner {Li} {Hi} {t1} {t2} {m} {M} {eKK} {Mc} {sg} {qsub bv av} hc c1 c2 c3 c4 he he1 h1 h2 (fst d12) (snd d12)
    fin : (qle av bv ⊎ qle bv av) → qle (qsub m ek) (qsub Y X) × qle (qsub Y X) (qadd M ek)
    fin (inl hab) = let e = (qeps (suc (suc m'))) ; sL = qinv' (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) ; sU = qinv' (qsub (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))) in (lin (envOf qzero (X ∷ Y ∷ av ∷ bv ∷ (qeps (suc (suc m'))) ∷ m ∷ M ∷ eKK ∷ Mc ∷ sL ∷ sU ∷ ek1 ∷ ek ∷ [])) (((pmul (padd (atom 3) (pneg (atom 2))) (atom 9)) , (padd (padd (atom 1) (pneg (atom 0))) (atom 4))) ∷ ((padd (atom 1) (pneg (atom 0))) , (padd (pmul (padd (atom 3) (pneg (atom 2))) (atom 10)) (atom 4))) ∷ ((padd (atom 5) (pneg (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) , (pmul (atom 9) (padd (atom 3) (pneg (atom 2))))) ∷ ((pmul (atom 10) (padd (atom 3) (pneg (atom 2)))) , (padd (atom 6) (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) ∷ ((pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)) , (atom 11)) ∷ ((atom 4) , (atom 11)) ∷ ((padd (atom 11) (atom 11)) , (atom 12)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 5) (pneg (atom 12))) (padd (atom 1) (pneg (atom 0))) (L0 , U0 , p1 , p2 , es , ekk , dk , tt) refl) , (lin (envOf qzero (X ∷ Y ∷ av ∷ bv ∷ (qeps (suc (suc m'))) ∷ m ∷ M ∷ eKK ∷ Mc ∷ sL ∷ sU ∷ ek1 ∷ ek ∷ [])) (((pmul (padd (atom 3) (pneg (atom 2))) (atom 9)) , (padd (padd (atom 1) (pneg (atom 0))) (atom 4))) ∷ ((padd (atom 1) (pneg (atom 0))) , (padd (pmul (padd (atom 3) (pneg (atom 2))) (atom 10)) (atom 4))) ∷ ((padd (atom 5) (pneg (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) , (pmul (atom 9) (padd (atom 3) (pneg (atom 2))))) ∷ ((pmul (atom 10) (padd (atom 3) (pneg (atom 2)))) , (padd (atom 6) (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) ∷ ((pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)) , (atom 11)) ∷ ((atom 4) , (atom 11)) ∷ ((padd (atom 11) (atom 11)) , (atom 12)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (padd (atom 6) (atom 12)) (L0 , U0 , p1 , p2 , es , ekk , dk , tt) refl)
      where
      sp = ln-sigma-pt {X} {Y} {av} {bv} {(qadd (qadd Mr qone) qone)} {qeps Cg} {suc m'} hR1 XR YR XeR YeR xa1 xa2' xb1 xb2' hab pb gC0 gC hDX
      L0 = fst sp ; U0 = snd sp
      p1 = fst (AC (qinv' (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m')))) (fst sY) (snd sY))
      p2 = snd (AC (qinv' (qsub (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m')))) (fst tX) (snd tX))
    fin (inr hba) = let e = (qeps (suc (suc m'))) ; sL = qinv' (qsub (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m'))) ; sU = qinv' (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m'))) in (lin (envOf qzero (X ∷ Y ∷ av ∷ bv ∷ (qeps (suc (suc m'))) ∷ m ∷ M ∷ eKK ∷ Mc ∷ sL ∷ sU ∷ ek1 ∷ ek ∷ [])) (((pmul (padd (atom 2) (pneg (atom 3))) (atom 10)) , (padd (padd (atom 0) (pneg (atom 1))) (atom 4))) ∷ ((padd (atom 0) (pneg (atom 1))) , (padd (pmul (padd (atom 2) (pneg (atom 3))) (atom 9)) (atom 4))) ∷ ((padd (atom 5) (pneg (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) , (pmul (atom 9) (padd (atom 3) (pneg (atom 2))))) ∷ ((pmul (atom 10) (padd (atom 3) (pneg (atom 2)))) , (padd (atom 6) (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) ∷ ((pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)) , (atom 11)) ∷ ((atom 4) , (atom 11)) ∷ ((padd (atom 11) (atom 11)) , (atom 12)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 5) (pneg (atom 12))) (padd (atom 1) (pneg (atom 0))) (L0 , U0 , p1 , p2 , es , ekk , dk , tt) refl) , (lin (envOf qzero (X ∷ Y ∷ av ∷ bv ∷ (qeps (suc (suc m'))) ∷ m ∷ M ∷ eKK ∷ Mc ∷ sL ∷ sU ∷ ek1 ∷ ek ∷ [])) (((pmul (padd (atom 2) (pneg (atom 3))) (atom 10)) , (padd (padd (atom 0) (pneg (atom 1))) (atom 4))) ∷ ((padd (atom 0) (pneg (atom 1))) , (padd (pmul (padd (atom 2) (pneg (atom 3))) (atom 9)) (atom 4))) ∷ ((padd (atom 5) (pneg (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) , (pmul (atom 9) (padd (atom 3) (pneg (atom 2))))) ∷ ((pmul (atom 10) (padd (atom 3) (pneg (atom 2)))) , (padd (atom 6) (pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)))) ∷ ((pmul (atom 7) (padd (padd (atom 8) (atom 8)) pone)) , (atom 11)) ∷ ((atom 4) , (atom 11)) ∷ ((padd (atom 11) (atom 11)) , (atom 12)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (atom 0))) (padd (atom 6) (atom 12)) (L0 , U0 , p1 , p2 , es , ekk , dk , tt) refl)
      where
      sp = ln-sigma-pt {Y} {X} {bv} {av} {(qadd (qadd Mr qone) qone)} {qeps Cg} {suc m'} hR1 YR XR YeR XeR xb1 xb2' xa1 xa2' hba pa gC0 gC hDY
      L0 = fst sp ; U0 = snd sp
      p1 = fst (AC (qinv' (qsub (eseq (qadd Y (qeps (suc (suc m')))) (suc (suc m'))) (tm (qadd (qadd Mr qone) qone) (suc m')))) (fst tY) (snd tY))
      p2 = snd (AC (qinv' (eseq (qadd X (qeps (suc (suc m')))) (suc (suc m')))) (fst sX) (snd sX))
  yfacts : (p : ℕ) → Na1 ≤ p → qle e1 (a p) × qle (a p) (qadd hu qone)
  yfacts p hp = let p1 = fst (snd (ha (suc B)) p hp) ; p2 = snd (snd (ha (suc B)) p hp) ; yv = a p in (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ yv ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) (p1 , hB , sB , tt) refl) , (lin (envOf qzero (hu ∷ e1 ∷ yv ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 0) pone) (p2 , e1o , tt) refl)
  yfactsb : (p : ℕ) → Nb1 ≤ p → qle e1 (b p) × qle (b p) (qadd hu qone)
  yfactsb p hp = let p1 = fst (snd (hb (suc B)) p hp) ; p2 = snd (snd (hb (suc B)) p hp) ; yv = b p in (lin (envOf qzero (lu ∷ e1 ∷ eB ∷ yv ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 3)) ∷ ((atom 2) , (atom 0)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 3) (p1 , hB , sB , tt) refl) , (lin (envOf qzero (hu ∷ e1 ∷ yv ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) (padd (atom 0) pone) (p2 , e1o , tt) refl)
  go : (n : ℕ) → suc (suc Ssum) ≤ n → qle (qsub m ek) (qsub (lnseq (b n) n) (lnseq (a n) n)) × qle (qsub (lnseq (b n) n) (lnseq (a n) n)) (qadd M ek)
  go zero ()
  go (suc zero) (s≤s ())
  go (suc (suc m')) (s≤s (s≤s hm)) =
    core m' hm (lnseq (a (suc (suc m'))) (suc (suc m'))) (lnseq (b (suc (suc m'))) (suc (suc m'))) (fst xa) (snd xa) (fst ra) (snd ra) (fst xb) (snd xb) (fst rb) (snd rb)
    where
    ya = yfacts (suc (suc m')) (≤-trans iNa1 (≤-trans hm (≤-trans ≤-suc ≤-suc)))
    yb = yfactsb (suc (suc m')) (≤-trans iNb1 (≤-trans hm (≤-trans ≤-suc ≤-suc)))
    xa = hN0 (a (suc (suc m'))) (fst ya) (snd ya) m' (≤-trans ix1 hm)
    xb = hN0 (b (suc (suc m'))) (fst yb) (snd yb) m' (≤-trans ix1 hm)
    ra = ln-range {e1} {qadd hu qone} {a (suc (suc m'))} {m'} ylo0 (fst ya) (snd ya) xa
    rb = ln-range {e1} {qadd hu qone} {b (suc (suc m'))} {m'} ylo0 (fst yb) (snd yb) xb
