-- VR.Numbers.ZPowTaylor — Taylor's bound for a monomial, exactly, over any ordered commutative ring. Twin of
-- ../ZTL/lean/ZPowTaylor.lean (2026-11-27): T_e(x, m) = x^e − m^e − e·m^(e−1)(x − m), T_{e+1} = x·T_e + e·m^(e−1)(x − m)²,
-- |T_e| ≤ Bd_e·(x − m)² for |x|, |m| ≤ R. Two laws of the instance as parameters: products of non-negatives,
-- squares non-negative (both true in every ordered field; Lean's instance, VR's pre-rationals, proves them).
-- --safe --without-K, no postulates. Ported whole: the monomial, taylor-sum (every partial sum), tail-halving.
module VR.Numbers.ZPowTaylor where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (_+_; +-zero; +-suc)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

module _ {A : Set} (S : OCR A) (mul-nonneg : {a b : A} → OCR.le S (CSR.zer (CR.csr (OCR.cr S))) a →
                                 OCR.le S (CSR.zer (CR.csr (OCR.cr S))) b →
                                 OCR.le S (CSR.zer (CR.csr (OCR.cr S))) (CSR.mul (CR.csr (OCR.cr S)) a b))
                         (sq-nonneg : (y : A) → OCR.le S (CSR.zer (CR.csr (OCR.cr S))) (CSR.mul (CR.csr (OCR.cr S)) y y)) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC; numeral)
  open OCRN S using (sub-nonneg-of-le; le-of-sub-nonneg; nonneg-add; nonneg-numeral)

  sub : A → A → A
  sub a b = add a (neg b)

  Abs : A → A → Set
  Abs a R = le (neg R) a × le a R

  E : List A → ℕ → A
  E l = envOf zer l

  -- 0 ≤ a + (−(−R)) from −R ≤ a, written 0 ≤ R + a
  plus-nonneg : {a R : A} → le (neg R) a → le zer (add R a)
  plus-nonneg {a} {R} h = le-respects (r-refl _) (eq-of-normC (E (a ∷ R ∷ [])) (padd (atom 0) (pneg (pneg (atom 1)))) (padd (atom 1) (atom 0)) refl)
                            (sub-nonneg-of-le h)

  minus-nonneg : {a R : A} → le a R → le zer (add R (neg a))
  minus-nonneg h = sub-nonneg-of-le h

  half : {x : A} → le zer (add x x) → le zer x
  half {x} h = le-of-smul 1 (le-respects (r-refl _) (eq-of-normC (E (x ∷ [])) (padd (atom 0) (atom 0))
                 (pmul (padd pone (padd pone pzero)) (atom 0)) refl) h)

  -- |a| ≤ P, |c| ≤ Q ⇒ |a·c| ≤ P·Q
  abs-mul : {a c P Q : A} → Abs a P → Abs c Q → Abs (mul a c) (mul P Q)
  abs-mul {a} {c} {P} {Q} (a1 , a2) (c1 , c2) = lower , upper
    where
    pa- = minus-nonneg a2 ; pa+ = plus-nonneg a1 ; qc- = minus-nonneg c2 ; qc+ = plus-nonneg c1
    env = E (a ∷ c ∷ P ∷ Q ∷ [])
    -- (P + a)(Q + c) + (P − a)(Q − c) = (PQ + ac) + (PQ + ac)
    s1 : le zer (add (add (mul P Q) (mul a c)) (add (mul P Q) (mul a c)))
    s1 = le-respects (r-refl _) (eq-of-normC env
           (padd (pmul (padd (atom 2) (atom 0)) (padd (atom 3) (atom 1))) (pmul (padd (atom 2) (pneg (atom 0))) (padd (atom 3) (pneg (atom 1)))))
           (padd (padd (pmul (atom 2) (atom 3)) (pmul (atom 0) (atom 1))) (padd (pmul (atom 2) (atom 3)) (pmul (atom 0) (atom 1)))) refl)
           (nonneg-add (mul-nonneg pa+ qc+) (mul-nonneg pa- qc-))
    -- (P − a)(Q + c) + (P + a)(Q − c) = (PQ − ac) + (PQ − ac)
    s2 : le zer (add (add (mul P Q) (neg (mul a c))) (add (mul P Q) (neg (mul a c))))
    s2 = le-respects (r-refl _) (eq-of-normC env
           (padd (pmul (padd (atom 2) (pneg (atom 0))) (padd (atom 3) (atom 1))) (pmul (padd (atom 2) (atom 0)) (padd (atom 3) (pneg (atom 1)))))
           (padd (padd (pmul (atom 2) (atom 3)) (pneg (pmul (atom 0) (atom 1)))) (padd (pmul (atom 2) (atom 3)) (pneg (pmul (atom 0) (atom 1))))) refl)
           (nonneg-add (mul-nonneg pa- qc+) (mul-nonneg pa+ qc-))
    lower : le (neg (mul P Q)) (mul a c)
    lower = le-of-sub-nonneg (le-respects (r-refl _) (eq-of-normC env (padd (pmul (atom 2) (atom 3)) (pmul (atom 0) (atom 1)))
              (padd (pmul (atom 0) (atom 1)) (pneg (pneg (pmul (atom 2) (atom 3))))) refl) (half s1))
    upper : le (mul a c) (mul P Q)
    upper = le-of-sub-nonneg (half s2)

  abs-add : {a b P Q : A} → Abs a P → Abs b Q → Abs (add a b) (add P Q)
  abs-add {a} {b} {P} {Q} (a1 , a2) (b1 , b2) =
    le-trans (le-respects (eq-of-normC (E (P ∷ Q ∷ [])) (padd (pneg (atom 0)) (pneg (atom 1))) (pneg (padd (atom 0) (atom 1))) refl) (r-refl _)
               (le-add-right (neg Q) a1))
             (le-respects (add-comm _ _) (add-comm _ _) (le-add-right a b1)) ,
    le-trans (le-add-right b a2) (le-respects (add-comm _ _) (add-comm _ _) (le-add-right P b2))

  abs-self : {a : A} → le zer a → Abs a a
  abs-self {a} h = le-trans (le-respects (zero-add (neg a)) (CR.add-neg cr a) (le-add-right (neg a) h)) h , le-refl a

  abs-respects : {a a' P P' : A} → r a a' → r P P' → Abs a P → Abs a' P'
  abs-respects ea eP (h1 , h2) = le-respects (neg-congr eP) ea h1 , le-respects ea eP h2

  -- ── powers and the monomial's Taylor remainder ───────────────────────────
  pw : A → ℕ → A
  pw x zero = one
  pw x (suc k) = mul x (pw x k)

  Dm : A → ℕ → A
  Dm m zero = zer
  Dm m (suc e) = mul (numeral (suc e)) (pw m e)

  T : A → A → ℕ → A
  T x m e = sub (sub (pw x e) (pw m e)) (mul (Dm m e) (sub x m))

  m-Dm : (m : A) (e : ℕ) → r (mul m (Dm m e)) (mul (numeral e) (pw m e))
  m-Dm m zero = eq-of-normC (E (m ∷ [])) (pmul (atom 0) pzero) (pmul pzero pone) refl
  m-Dm m (suc e) = eq-of-normC (E (m ∷ numeral (suc e) ∷ pw m e ∷ []))
                     (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl

  -- THE RECURSION
  T-succ : (x m : A) (e : ℕ) → r (T x m (suc e)) (add (mul x (T x m e)) (mul (Dm m e) (mul (sub x m) (sub x m))))
  T-succ x m e = r-trans s12 (r-trans s3 s4)
    where
    env = E (x ∷ m ∷ pw x e ∷ pw m e ∷ Dm m e ∷ numeral e ∷ [])
    X = atom 0 ; M = atom 1 ; PX = atom 2 ; PM = atom 3 ; D = atom 4 ; N = atom 5
    -- T(e+1) = (x·PX − m·PM) − ((1 + N)·PM)(x − m) = (x·PX − x·PM) − (N·PM)(x − m)
    s12 : r (T x m (suc e)) (sub (sub (mul x (pw x e)) (mul x (pw m e))) (mul (mul (numeral e) (pw m e)) (sub x m)))
    s12 = eq-of-normC env
            (padd (padd (pmul X PX) (pneg (pmul M PM))) (pneg (pmul (pmul (padd pone N) PM) (padd X (pneg M)))))
            (padd (padd (pmul X PX) (pneg (pmul X PM))) (pneg (pmul (pmul N PM) (padd X (pneg M))))) refl
    s3 : r (sub (sub (mul x (pw x e)) (mul x (pw m e))) (mul (mul (numeral e) (pw m e)) (sub x m)))
           (sub (sub (mul x (pw x e)) (mul x (pw m e))) (mul (mul m (Dm m e)) (sub x m)))
    s3 = add-congr (r-refl _) (neg-congr (mul-congr (r-symm (m-Dm m e)) (r-refl _)))
    s4 : r (sub (sub (mul x (pw x e)) (mul x (pw m e))) (mul (mul m (Dm m e)) (sub x m)))
           (add (mul x (T x m e)) (mul (Dm m e) (mul (sub x m) (sub x m))))
    s4 = eq-of-normC env
            (padd (padd (pmul X PX) (pneg (pmul X PM))) (pneg (pmul (pmul M D) (padd X (pneg M)))))
            (padd (pmul X (padd (padd PX (pneg PM)) (pneg (pmul D (padd X (pneg M)))))) (pmul D (pmul (padd X (pneg M)) (padd X (pneg M))))) refl

  DR : A → ℕ → A
  DR R zero = zer
  DR R (suc e) = mul (numeral (suc e)) (pw R e)

  Bd : A → ℕ → A
  Bd R zero = zer
  Bd R (suc e) = add (mul R (Bd R e)) (DR R e)

  pw-bound : {m R : A} → Abs m R → (e : ℕ) → Abs (pw m e) (pw R e)
  pw-bound hm zero = abs-self zero-le-one
  pw-bound hm (suc e) = abs-mul hm (pw-bound hm e)

  Dm-bound : {m R : A} → Abs m R → (e : ℕ) → Abs (Dm m e) (DR R e)
  Dm-bound hm zero = abs-self (le-refl zer)
  Dm-bound hm (suc e) = abs-mul (abs-self (nonneg-numeral (suc e))) (pw-bound hm e)

  -- TAYLOR FOR A MONOMIAL
  taylor-mono : {x m R : A} → Abs x R → Abs m R → (e : ℕ) → Abs (T x m e) (mul (Bd R e) (mul (sub x m) (sub x m)))
  taylor-mono {x} {m} {R} hx hm zero =
    abs-respects (r-symm (eq-of-normC (E (x ∷ m ∷ [])) (padd (padd pone (pneg pone)) (pneg (pmul pzero (padd (atom 0) (pneg (atom 1)))))) pzero refl))
                 (r-symm (eq-of-normC (E (x ∷ m ∷ [])) (pmul pzero (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (pneg (atom 1))))) pzero refl))
                 (abs-self (le-refl zer))
  taylor-mono {x} {m} {R} hx hm (suc e) =
    abs-respects (r-symm (T-succ x m e)) eB
      (abs-add (abs-mul hx (taylor-mono hx hm e)) (abs-mul (Dm-bound hm e) (abs-self (sq-nonneg (sub x m)))))
    where
    eB : r (add (mul R (mul (Bd R e) (mul (sub x m) (sub x m)))) (mul (DR R e) (mul (sub x m) (sub x m))))
           (mul (Bd R (suc e)) (mul (sub x m) (sub x m)))
    eB = eq-of-normC (E (R ∷ Bd R e ∷ DR R e ∷ mul (sub x m) (sub x m) ∷ []))
           (padd (pmul (atom 0) (pmul (atom 1) (atom 3))) (pmul (atom 2) (atom 3)))
           (pmul (padd (pmul (atom 0) (atom 1)) (atom 2)) (atom 3)) refl

  -- ── a power series' partial sum ────────────────────────────────────────
  sumTo : (ℕ → A) → ℕ → A
  sumTo g zero = zer
  sumTo g (suc k) = add (sumTo g k) (g k)

  P P' : (ℕ → A) → (ℕ → ℕ) → A → ℕ → A
  P c e x N = sumTo (λ k → mul (c k) (pw x (e k))) N
  P' c e m N = sumTo (λ k → mul (c k) (Dm m (e k))) N

  Q : (ℕ → A) → (ℕ → ℕ) → A → ℕ → A
  Q a e R N = sumTo (λ k → mul (a k) (Bd R (e k))) N

  -- |P_N(x) − P_N(m) − P'_N(m)(x − m)| ≤ (Σ a_k Bd_{e_k}(R))·(x − m)², |c_k| ≤ a_k
  taylor-sum : (c a : ℕ → A) (e : ℕ → ℕ) {x m R : A} → Abs x R → Abs m R → ((k : ℕ) → Abs (c k) (a k)) → (N : ℕ) →
    Abs (sub (sub (P c e x N) (P c e m N)) (mul (P' c e m N) (sub x m))) (mul (Q a e R N) (mul (sub x m) (sub x m)))
  taylor-sum c a e {x} {m} {R} hx hm hca zero =
    abs-respects (r-symm (eq-of-normC (E (x ∷ m ∷ [])) (padd (padd pzero (pneg pzero)) (pneg (pmul pzero (padd (atom 0) (pneg (atom 1)))))) pzero refl))
                 (r-symm (eq-of-normC (E (x ∷ m ∷ [])) (pmul pzero (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (pneg (atom 1))))) pzero refl))
                 (abs-self (le-refl zer))
  taylor-sum c a e {x} {m} {R} hx hm hca (suc N) =
    abs-respects (r-symm hs) (r-symm hb)
      (abs-add (taylor-sum c a e hx hm hca N) (abs-mul (hca N) (taylor-mono hx hm (e N))))
    where
    env = E (P c e x N ∷ P c e m N ∷ P' c e m N ∷ c N ∷ pw x (e N) ∷ pw m (e N) ∷ Dm m (e N) ∷ x ∷ m ∷ [])
    hs : r (sub (sub (P c e x (suc N)) (P c e m (suc N))) (mul (P' c e m (suc N)) (sub x m)))
           (add (sub (sub (P c e x N) (P c e m N)) (mul (P' c e m N) (sub x m))) (mul (c N) (T x m (e N))))
    hs = eq-of-normC env
      (padd (padd (padd (atom 0) (pmul (atom 3) (atom 4))) (pneg (padd (atom 1) (pmul (atom 3) (atom 5)))))
            (pneg (pmul (padd (atom 2) (pmul (atom 3) (atom 6))) (padd (atom 7) (pneg (atom 8))))))
      (padd (padd (padd (atom 0) (pneg (atom 1))) (pneg (pmul (atom 2) (padd (atom 7) (pneg (atom 8))))))
            (pmul (atom 3) (padd (padd (atom 4) (pneg (atom 5))) (pneg (pmul (atom 6) (padd (atom 7) (pneg (atom 8))))))))
      refl
    sq = mul (sub x m) (sub x m)
    hb : r (mul (Q a e R (suc N)) sq) (add (mul (Q a e R N) sq) (mul (a N) (mul (Bd R (e N)) sq)))
    hb = eq-of-normC (E (Q a e R N ∷ a N ∷ Bd R (e N) ∷ sq ∷ []))
           (pmul (padd (atom 0) (pmul (atom 1) (atom 2))) (atom 3))
           (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (pmul (atom 2) (atom 3)))) refl

  -- the positive series' tail: halving terms from k on, every partial tail stays below a_k
  tail-halving : (a : ℕ → A) (k : ℕ) → ((j : ℕ) → le zer (a j)) →
    ((j : ℕ) → le (add (a (suc (k + j))) (a (suc (k + j)))) (a (k + j))) →
    (d : ℕ) → le (sumTo (λ i → a (suc (k + i))) d) (a k)
  tail-halving a k ha hh d = le-trans (le-respects (add-zero' (sumTo (λ i → a (suc (k + i))) d)) (r-refl _)
                                          (le-add-left' {y = sumTo (λ i → a (suc (k + i))) d} (ha (k + d)))) (key d)
    where
    add-zero' : (y : A) → r (add y zer) y
    add-zero' y = r-trans (add-comm y zer) (zero-add y)
    le-add-left' : {b : A} {y : A} → le zer b → le (add y zer) (add y b)
    le-add-left' {b} {y} h = le-respects (add-comm zer y) (add-comm b y) (le-add-right y h)
    key : (d : ℕ) → le (add (sumTo (λ i → a (suc (k + i))) d) (a (k + d))) (a k)
    key zero rewrite +-zero k = le-respects (r-symm (zero-add (a k))) (r-refl _) (le-refl _)
    key (suc d) rewrite +-suc k d =
      le-trans (le-respects (eq-of-normC (E (sumTo (λ i → a (suc (k + i))) d ∷ a (suc (k + d)) ∷ []))
                               (padd (atom 0) (padd (atom 1) (atom 1))) (padd (padd (atom 0) (atom 1)) (atom 1)) refl)
                            (r-refl _)
                 (le-respects (add-comm _ _) (add-comm _ _) (le-add-right (sumTo (λ i → a (suc (k + i))) d) (hh d))))
               (key d)
