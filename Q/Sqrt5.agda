-- Q.Sqrt5 — √5 is not a fraction: over the canonical rationals QC, x·x = (1+1+1+1+1)·(y·y) forces y = 0. Twin of
-- ../ZTL/lean/Sqrt5.lean (Logik2, 2026-11-29). Part 1, the descent on ℕ (desc5: m·m = 5·(n·n) → n = 0): the residue
-- mod 5 by recursion (r5; the tables add5, mul5 written out), squares mod 5 are 0, 1, 4, so a square is 0 mod 5 only
-- if its root is (root5, through fifths), five-fold multiplication is injective, recursion on a fuel bound. Part 2,
-- the bridge: as in Q.Sqrt2 / Q.Sqrt3. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Sqrt5 where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.NatRing using (*-comm; *-assoc)
open import Prelude.List using ()
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import Q.Canon using (QC; toQ; val)
open import Q.RatQ using (_≈_; w≈; _∙_; sy; rf; mulR; addR; vC; valW; eqW; cadd; cmul; cone; czero)
open import Q.Sqrt2 using (E; qN; qN-mul; qN-add; qN-one; qN-inj; sgq; sgq-sq; toQ-cross; mul-succ-zero; num0)
open _≈_

open CRN qcr using (eq-of-normC)

-- ═══ Part 1: the descent on ℕ ═══

-- a residue mod 5
data R5 : Set where
  r0 r1 r2 r3 r4 : R5

nx : R5 → R5
nx r0 = r1
nx r1 = r2
nx r2 = r3
nx r3 = r4
nx r4 = r0

add5 : R5 → R5 → R5
add5 r0 r0 = r0
add5 r0 r1 = r1
add5 r0 r2 = r2
add5 r0 r3 = r3
add5 r0 r4 = r4
add5 r1 r0 = r1
add5 r1 r1 = r2
add5 r1 r2 = r3
add5 r1 r3 = r4
add5 r1 r4 = r0
add5 r2 r0 = r2
add5 r2 r1 = r3
add5 r2 r2 = r4
add5 r2 r3 = r0
add5 r2 r4 = r1
add5 r3 r0 = r3
add5 r3 r1 = r4
add5 r3 r2 = r0
add5 r3 r3 = r1
add5 r3 r4 = r2
add5 r4 r0 = r4
add5 r4 r1 = r0
add5 r4 r2 = r1
add5 r4 r3 = r2
add5 r4 r4 = r3

mul5 : R5 → R5 → R5
mul5 r0 r0 = r0
mul5 r0 r1 = r0
mul5 r0 r2 = r0
mul5 r0 r3 = r0
mul5 r0 r4 = r0
mul5 r1 r0 = r0
mul5 r1 r1 = r1
mul5 r1 r2 = r2
mul5 r1 r3 = r3
mul5 r1 r4 = r4
mul5 r2 r0 = r0
mul5 r2 r1 = r2
mul5 r2 r2 = r4
mul5 r2 r3 = r1
mul5 r2 r4 = r3
mul5 r3 r0 = r0
mul5 r3 r1 = r3
mul5 r3 r2 = r1
mul5 r3 r3 = r4
mul5 r3 r4 = r2
mul5 r4 r0 = r0
mul5 r4 r1 = r4
mul5 r4 r2 = r3
mul5 r4 r3 = r2
mul5 r4 r4 = r1

-- the residue mod 5, by recursion
r5 : ℕ → R5
r5 zero = r0
r5 (suc n) = nx (r5 n)

add5-nx : (x y : R5) → add5 (nx x) y ≡ nx (add5 x y)
add5-nx r0 r0 = refl
add5-nx r0 r1 = refl
add5-nx r0 r2 = refl
add5-nx r0 r3 = refl
add5-nx r0 r4 = refl
add5-nx r1 r0 = refl
add5-nx r1 r1 = refl
add5-nx r1 r2 = refl
add5-nx r1 r3 = refl
add5-nx r1 r4 = refl
add5-nx r2 r0 = refl
add5-nx r2 r1 = refl
add5-nx r2 r2 = refl
add5-nx r2 r3 = refl
add5-nx r2 r4 = refl
add5-nx r3 r0 = refl
add5-nx r3 r1 = refl
add5-nx r3 r2 = refl
add5-nx r3 r3 = refl
add5-nx r3 r4 = refl
add5-nx r4 r0 = refl
add5-nx r4 r1 = refl
add5-nx r4 r2 = refl
add5-nx r4 r3 = refl
add5-nx r4 r4 = refl

mul5-nx : (x y : R5) → add5 y (mul5 x y) ≡ mul5 (nx x) y
mul5-nx r0 r0 = refl
mul5-nx r0 r1 = refl
mul5-nx r0 r2 = refl
mul5-nx r0 r3 = refl
mul5-nx r0 r4 = refl
mul5-nx r1 r0 = refl
mul5-nx r1 r1 = refl
mul5-nx r1 r2 = refl
mul5-nx r1 r3 = refl
mul5-nx r1 r4 = refl
mul5-nx r2 r0 = refl
mul5-nx r2 r1 = refl
mul5-nx r2 r2 = refl
mul5-nx r2 r3 = refl
mul5-nx r2 r4 = refl
mul5-nx r3 r0 = refl
mul5-nx r3 r1 = refl
mul5-nx r3 r2 = refl
mul5-nx r3 r3 = refl
mul5-nx r3 r4 = refl
mul5-nx r4 r0 = refl
mul5-nx r4 r1 = refl
mul5-nx r4 r2 = refl
mul5-nx r4 r3 = refl
mul5-nx r4 r4 = refl

-- squares mod 5 are 0, 1, 4: a square is 0 only if its root is
sq5 : (x : R5) → mul5 x x ≡ r0 → x ≡ r0
sq5 r0 _ = refl
sq5 r1 ()
sq5 r2 ()
sq5 r3 ()
sq5 r4 ()

add5-r0 : (y : R5) → add5 r0 y ≡ y
add5-r0 r0 = refl
add5-r0 r1 = refl
add5-r0 r2 = refl
add5-r0 r3 = refl
add5-r0 r4 = refl

mul5-r0 : (y : R5) → mul5 r0 y ≡ r0
mul5-r0 r0 = refl
mul5-r0 r1 = refl
mul5-r0 r2 = refl
mul5-r0 r3 = refl
mul5-r0 r4 = refl

r5-add : (a b : ℕ) → r5 (a + b) ≡ add5 (r5 a) (r5 b)
r5-add zero b = sym (add5-r0 (r5 b))
r5-add (suc a) b = trans (cong nx (r5-add a b)) (sym (add5-nx (r5 a) (r5 b)))

r5-mul : (a b : ℕ) → r5 (a * b) ≡ mul5 (r5 a) (r5 b)
r5-mul zero b = sym (mul5-r0 (r5 b))
r5-mul (suc a) b = trans (r5-add b (a * b)) (trans (cong (add5 (r5 b)) (r5-mul a b)) (mul5-nx (r5 a) (r5 b)))

five-suc : (c : ℕ) → 5 * suc c ≡ suc (suc (suc (suc (suc (5 * c)))))
five-suc c = trans (*-comm 5 (suc c)) (cong (λ u → suc (suc (suc (suc (suc u))))) (*-comm c 5))

S5 : ℕ → ℕ
S5 k = suc (suc (suc (suc (suc k))))

-- the five classes: m = 5c + k for k = r5 m
cls : R5 → ℕ
cls r0 = 0
cls r1 = 1
cls r2 = 2
cls r3 = 3
cls r4 = 4

fifths : (m : ℕ) → Σ ℕ (λ c → m ≡ cls (r5 m) + 5 * c)
fifths zero = 0 , refl
fifths (suc m) = go (r5 m) refl (fifths m)
  where
  go : (x : R5) → r5 m ≡ x → Σ ℕ (λ c → m ≡ cls (r5 m) + 5 * c) → Σ ℕ (λ c → suc m ≡ cls (nx (r5 m)) + 5 * c)
  go r0 e (c , hc) = c , trans (cong suc (trans hc (cong (λ u → cls u + 5 * c) e))) (cong (λ u → cls (nx u) + 5 * c) (sym e))
  go r1 e (c , hc) = c , trans (cong suc (trans hc (cong (λ u → cls u + 5 * c) e))) (cong (λ u → cls (nx u) + 5 * c) (sym e))
  go r2 e (c , hc) = c , trans (cong suc (trans hc (cong (λ u → cls u + 5 * c) e))) (cong (λ u → cls (nx u) + 5 * c) (sym e))
  go r3 e (c , hc) = c , trans (cong suc (trans hc (cong (λ u → cls u + 5 * c) e))) (cong (λ u → cls (nx u) + 5 * c) (sym e))
  go r4 e (c , hc) = suc c , trans (cong suc (trans hc (cong (λ u → cls u + 5 * c) e)))
    (trans (sym (five-suc c)) (cong (λ u → cls (nx u) + 5 * suc c) (sym e)))

-- if m·m is a multiple of 5, so is m
root5 : (m k : ℕ) → m * m ≡ 5 * k → Σ ℕ (λ c → m ≡ 5 * c)
root5 m k h = go (fifths m)
  where
  z : r5 m ≡ r0
  z = sq5 (r5 m) (trans (sym (r5-mul m m)) (trans (cong r5 h) (trans (r5-mul 5 k) (mul5-r0 (r5 k)))))
  go : Σ ℕ (λ c → m ≡ cls (r5 m) + 5 * c) → Σ ℕ (λ c → m ≡ 5 * c)
  go (c , hc) = c , trans hc (cong (λ u → cls u + 5 * c) z)

sq-five : (c : ℕ) → (5 * c) * (5 * c) ≡ 5 * (5 * (c * c))
sq-five c = trans (*-assoc 5 c (5 * c)) (cong (5 *_) (trans (sym (*-assoc c 5 c)) (trans (cong (_* c) (*-comm c 5)) (*-assoc 5 c c))))

five-inj : (x y : ℕ) → 5 * x ≡ 5 * y → x ≡ y
five-inj zero zero _ = refl
five-inj zero (suc y) h = ⊥-elim (nz (trans h (five-suc y)))
  where
  nz : ¬ (0 ≡ S5 (5 * y))
  nz ()
five-inj (suc x) zero h = ⊥-elim (nz (trans (sym (five-suc x)) h))
  where
  nz : ¬ (S5 (5 * x) ≡ 0)
  nz ()
five-inj (suc x) (suc y) h = cong suc (five-inj x y (suc-inj (suc-inj (suc-inj (suc-inj (suc-inj
  (trans (sym (five-suc x)) (trans h (five-suc y)))))))))

-- THE DESCENT: m·m = 5·(n·n) forces n = 0 (fuel f bounds n)
desc5 : (f n m : ℕ) → n ≤ f → m * m ≡ 5 * (n * n) → n ≡ 0
desc5 zero zero m hf h = refl
desc5 zero (suc n) m () h
desc5 (suc f) n m hf h with root5 m (n * n) h
... | c , refl = go2 (root5 n (c * c) (sym h2))
  where
  h2 : 5 * (c * c) ≡ n * n
  h2 = five-inj _ _ (trans (sym (sq-five c)) h)
  go2 : Σ ℕ (λ d → n ≡ 5 * d) → n ≡ 0
  go2 (zero , hd) = hd
  go2 (suc d , hd) = ⊥-elim (nz (desc5 f (suc d) c hf' h3))
    where
    nz : ¬ (suc d ≡ 0)
    nz ()
    h3 : c * c ≡ 5 * (suc d * suc d)
    h3 = five-inj _ _ (trans h2 (trans (cong (λ u → u * u) hd) (sq-five (suc d))))
    ≤-unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
    ≤-unsuc (s≤s k) = k
    -- suc d ≤ suc⁴ (5d) ≤ f, from n = 5·(d+1) = suc⁵ (5d) ≤ suc f
    hf' : suc d ≤ f
    hf' = ≤-trans (s≤s (≤-trans (≤-+-r d (d + (d + (d + (d + 0))))) (≤-trans ≤-suc (≤-trans ≤-suc ≤-suc))))
      (≤-unsuc (subst (λ u → u ≤ suc f) (trans hd (five-suc d)) hf))

-- ═══ Part 2: from the canonical rationals to the descent ═══

five : QExpr
five = qadd (qadd (qadd (qadd qone qone) qone) qone) qone

-- one step per lemma, the ends written out (a nested chain made Agda infer the middles through qadd — 8 GB+, MEASURED)
qN-2 : qN 2 ≈ qadd qone qone
qN-2 = _∙_ {qN 2} {qadd (qN 1) (qN 1)} {qadd qone qone} (qN-add 1 1) (addR {qN 1} {qone} {qN 1} {qone} qN-one qN-one)

qN-3 : qN 3 ≈ qadd (qadd qone qone) qone
qN-3 = _∙_ {qN 3} {qadd (qN 2) (qN 1)} {qadd (qadd qone qone) qone} (qN-add 2 1) (addR {qN 2} {qadd qone qone} {qN 1} {qone} qN-2 qN-one)

qN-4 : qN 4 ≈ qadd (qadd (qadd qone qone) qone) qone
qN-4 = _∙_ {qN 4} {qadd (qN 3) (qN 1)} {qadd (qadd (qadd qone qone) qone) qone} (qN-add 3 1)
  (addR {qN 3} {qadd (qadd qone qone) qone} {qN 1} {qone} qN-3 qN-one)

qN-five : qN 5 ≈ five
qN-five = _∙_ {qN 5} {qadd (qN 4) (qN 1)} {five} (qN-add 4 1) (addR {qN 4} {qadd (qadd (qadd qone qone) qone) qone} {qN 1} {qone} qN-4 qN-one)

-- the cleared equation: X² = 5Y² with X·B = ±A, Y·D = ±C gives A²D² = 5·C²B²
cleared : (X Y A B C D SX SY : QExpr) → qmul X B ≈ SX → qmul Y D ≈ SY → qmul SX SX ≈ qmul A A → qmul SY SY ≈ qmul C C →
  qmul X X ≈ qmul five (qmul Y Y) → qmul (qmul A A) (qmul D D) ≈ qmul five (qmul (qmul C C) (qmul B B))
cleared X Y A B C D SX SY cx cy sx2 sy2 H =
  mulR (sy sx2) (rf (qmul D D)) ∙ (mulR (mulR (sy cx) (sy cx)) (rf (qmul D D)) ∙ (k1 ∙ (mulR H (rf (qmul (qmul B B) (qmul D D))) ∙
    (sy k2 ∙ (mulR (rf five) (mulR (mulR cy cy) (rf (qmul B B))) ∙ mulR (rf five) (mulR sy2 (rf (qmul B B))))))))
  where
  k1 : qmul (qmul (qmul X B) (qmul X B)) (qmul D D) ≈ qmul (qmul X X) (qmul (qmul B B) (qmul D D))
  k1 = w≈ (eq-of-normC (E ((X) ∷ (B) ∷ (D) ∷ [])) (pmul (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (atom 2) (atom 2))) (pmul (pmul (atom 0) (atom 0)) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)
  k2 : qmul five (qmul (qmul (qmul Y D) (qmul Y D)) (qmul B B)) ≈ qmul (qmul five (qmul Y Y)) (qmul (qmul B B) (qmul D D))
  k2 = w≈ (eq-of-normC (E ((Y) ∷ (B) ∷ (D) ∷ [])) (pmul (padd (padd (padd (padd pone pone) pone) pone) pone) (pmul (pmul (pmul (atom 0) (atom 2)) (pmul (atom 0) (atom 2))) (pmul (atom 1) (atom 1)))) (pmul (pmul (padd (padd (padd (padd pone pone) pone) pone) pone) (pmul (atom 0) (atom 0))) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)

em-lemma : (kx dy : ℕ) → qN ((kx * suc dy) * (kx * suc dy)) ≈ qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy)))
em-lemma kx dy = qN-mul (kx * suc dy) (kx * suc dy) ∙ (mulR (qN-mul kx (suc dy)) (qN-mul kx (suc dy)) ∙
  w≈ (eq-of-normC (E ((qN kx) ∷ (qN (suc dy)) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) refl))

en-lemma : (ky dx : ℕ) → qN (5 * ((ky * suc dx) * (ky * suc dx))) ≈
  qmul five (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
en-lemma ky dx = qN-mul 5 n2 ∙ (mulR qN-five e ∙ w≈ (eq-of-normC (E ((qN ky) ∷ (qN (suc dx)) ∷ [])) (pmul (padd (padd (padd (padd pone pone) pone) pone) pone) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1)))) (pmul (padd (padd (padd (padd pone pone) pone) pone) pone) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1)))) refl))
  where
  n2 = (ky * suc dx) * (ky * suc dx)
  e : qN n2 ≈ qmul (qmul (qN ky) (qN (suc dx))) (qmul (qN ky) (qN (suc dx)))
  e = qN-mul (ky * suc dx) (ky * suc dx) ∙ mulR (qN-mul ky (suc dx)) (qN-mul ky (suc dx))

-- the value of 1 + 1 + 1 + 1 + 1 in QC, step by step, as lemmas of their own (Q.Sqrt2's lesson: kept out of the
-- theorem's where-block, where they cost 51 GB here — MEASURED 2026-11-29)
two-v : val (cadd cone cone) ≈ qadd qone qone
two-v = vC (qadd (val cone) (val cone)) ∙ addR (vC qone) (vC qone)

thr-v : val (cadd (cadd cone cone) cone) ≈ qadd (qadd qone qone) qone
thr-v = vC (qadd (val (cadd cone cone)) (val cone)) ∙ addR two-v (vC qone)

fou-v : val (cadd (cadd (cadd cone cone) cone) cone) ≈ qadd (qadd (qadd qone qone) qone) qone
fou-v = vC (qadd (val (cadd (cadd cone cone) cone)) (val cone)) ∙ addR thr-v (vC qone)

fiv-v : val (cadd (cadd (cadd (cadd cone cone) cone) cone) cone) ≈ five
fiv-v = vC (qadd (val (cadd (cadd (cadd cone cone) cone) cone)) (val cone)) ∙ addR fou-v (vC qone)

-- THE THEOREM: no canonical rational squares to five times a nonzero square — √5 is not in QC
no-sqrt5 : (x y : QC) → cmul x x ≡ cmul (cadd (cadd (cadd (cadd cone cone) cone) cone) cone) (cmul y y) → y ≡ czero
no-sqrt5 ((dx , kx , sx) , px) ((dy , ky , sy') , py) h = eqW (hy0 ky0 ∙ sy (vC qzero))
  where
  X : QExpr
  X = toQ (dx , kx , sx)
  Y : QExpr
  Y = toQ (dy , ky , sy')
  H : qmul X X ≈ qmul five (qmul Y Y)
  H = sy (vC (qmul X X)) ∙ (valW h ∙ (vC (qmul (val (cadd (cadd (cadd (cadd cone cone) cone) cone) cone)) (val (cmul ((dy , ky , sy') , py) ((dy , ky , sy') , py)))) ∙ mulR fiv-v (vC (qmul Y Y))))
  L : qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy))) ≈ qmul five (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
  L = cleared X Y (qN kx) (qN (suc dx)) (qN ky) (qN (suc dy)) (sgq sx (qN kx)) (sgq sy' (qN ky))
        (toQ-cross dx kx sx) (toQ-cross dy ky sy') (sgq-sq sx (qN kx)) (sgq-sq sy' (qN ky)) H
  nat-eq : (kx * suc dy) * (kx * suc dy) ≡ 5 * ((ky * suc dx) * (ky * suc dx))
  nat-eq = qN-inj (em-lemma kx dy ∙ (L ∙ sy (en-lemma ky dx)))
  ky0 : ky ≡ 0
  ky0 = mul-succ-zero ky dx (desc5 (ky * suc dx) (ky * suc dx) (kx * suc dy) ≤-refl nat-eq)
  hy0 : ky ≡ 0 → Y ≈ qzero
  hy0 refl = w≈ {toQ (dy , 0 , sy')} {qzero} (from (qEq-zero-iff (toQ (dy , 0 , sy'))) (num0 dy sy'))

-- ═══ CONTROLS: the residue computes; the descent's first step on a real square ═══
module Controls where
  r5-25 : r5 25 ≡ r0
  r5-25 = refl
  r5-13 : r5 13 ≡ r3
  r5-13 = refl
  -- 10·10 = 100 = 5·20: the root 10 is a multiple of 5, as root5 says
  root-10 : Σ ℕ (λ c → 10 ≡ 5 * c)
  root-10 = root5 10 20 refl
