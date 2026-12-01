-- Q.Sqrt3 — √3 is not a fraction: over the canonical rationals QC, x·x = (1+1+1)·(y·y) forces y = 0. Twin of
-- ../ZTL/lean/Sqrt3.lean (Logik2, 2026-11-28). Part 1, the descent on ℕ (desc3: m·m = 3·(n·n) → n = 0): the residue
-- mod 3 by recursion (r3, three values), a square is 0 mod 3 only if its root is, tripling is injective, recursion on
-- a fuel bound. Part 2, the bridge: as in Q.Sqrt2 (its helpers are reused), with 1 + 1 + 1 in place of 1 + 1.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Sqrt3 where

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

-- a residue mod 3
data R3 : Set where
  z o t : R3

nx : R3 → R3
nx z = o
nx o = t
nx t = z

add3 : R3 → R3 → R3
add3 z y = y
add3 o y = nx y
add3 t y = nx (nx y)

mul3 : R3 → R3 → R3
mul3 z _ = z
mul3 o y = y
mul3 t y = add3 y y

-- the residue mod 3, by recursion
r3 : ℕ → R3
r3 zero = z
r3 (suc n) = nx (r3 n)

add3-nx : (x y : R3) → add3 (nx x) y ≡ nx (add3 x y)
add3-nx z y = refl
add3-nx o y = refl
add3-nx t z = refl
add3-nx t o = refl
add3-nx t t = refl

mul3-nx : (x y : R3) → add3 y (mul3 x y) ≡ mul3 (nx x) y
mul3-nx z z = refl
mul3-nx z o = refl
mul3-nx z t = refl
mul3-nx o z = refl
mul3-nx o o = refl
mul3-nx o t = refl
mul3-nx t z = refl
mul3-nx t o = refl
mul3-nx t t = refl

sq3 : (x : R3) → mul3 x x ≡ z → x ≡ z
sq3 z _ = refl
sq3 o ()
sq3 t ()

r3-add : (a b : ℕ) → r3 (a + b) ≡ add3 (r3 a) (r3 b)
r3-add zero b = refl
r3-add (suc a) b = trans (cong nx (r3-add a b)) (sym (add3-nx (r3 a) (r3 b)))

r3-mul : (a b : ℕ) → r3 (a * b) ≡ mul3 (r3 a) (r3 b)
r3-mul zero b = refl
r3-mul (suc a) b = trans (r3-add b (a * b)) (trans (cong (add3 (r3 b)) (r3-mul a b)) (mul3-nx (r3 a) (r3 b)))

-- the three classes
thirds : (m : ℕ) → ((r3 m ≡ z) → Σ ℕ (λ c → m ≡ 3 * c)) × ((r3 m ≡ o) → Σ ℕ (λ c → m ≡ suc (3 * c))) ×
  ((r3 m ≡ t) → Σ ℕ (λ c → m ≡ suc (suc (3 * c))))
thirds zero = (λ _ → 0 , refl) , (λ ()) , (λ ())
thirds (suc m) = cz (r3 m) refl , co (r3 m) refl , ct (r3 m) refl
  where
  ih = thirds m
  three-suc : (c : ℕ) → 3 * suc c ≡ suc (suc (suc (3 * c)))
  three-suc c = trans (*-comm 3 (suc c)) (cong (λ u → suc (suc (suc u))) (*-comm c 3))
  cz : (x : R3) → r3 m ≡ x → nx x ≡ z → Σ ℕ (λ c → suc m ≡ 3 * c)
  cz t e _ with snd (snd ih) e
  ... | c , hc = suc c , trans (cong suc hc) (sym (three-suc c))
  cz z _ ()
  cz o _ ()
  co : (x : R3) → r3 m ≡ x → nx x ≡ o → Σ ℕ (λ c → suc m ≡ suc (3 * c))
  co z e _ with fst ih e
  ... | c , hc = c , cong suc hc
  co o _ ()
  co t _ ()
  ct : (x : R3) → r3 m ≡ x → nx x ≡ t → Σ ℕ (λ c → suc m ≡ suc (suc (3 * c)))
  ct o e _ with fst (snd ih) e
  ... | c , hc = c , cong suc hc
  ct z _ ()
  ct t _ ()

-- if m·m is a multiple of 3, so is m
root3 : (m k : ℕ) → m * m ≡ 3 * k → Σ ℕ (λ c → m ≡ 3 * c)
root3 m k h = fst (thirds m) (sq3 (r3 m) (trans (sym (r3-mul m m)) (trans (cong r3 h) (r3-mul 3 k))))

sq-three : (c : ℕ) → (3 * c) * (3 * c) ≡ 3 * (3 * (c * c))
sq-three c = trans (*-assoc 3 c (3 * c)) (cong (3 *_) (trans (sym (*-assoc c 3 c)) (trans (cong (_* c) (*-comm c 3)) (*-assoc 3 c c))))

three-suc' : (c : ℕ) → 3 * suc c ≡ suc (suc (suc (3 * c)))
three-suc' c = trans (*-comm 3 (suc c)) (cong (λ u → suc (suc (suc u))) (*-comm c 3))

tri-inj : (x y : ℕ) → 3 * x ≡ 3 * y → x ≡ y
tri-inj zero zero _ = refl
tri-inj zero (suc y) h = ⊥-elim (nz (trans h (three-suc' y)))
  where
  nz : ¬ (0 ≡ suc (suc (suc (3 * y))))
  nz ()
tri-inj (suc x) zero h = ⊥-elim (nz (trans (sym (three-suc' x)) h))
  where
  nz : ¬ (suc (suc (suc (3 * x))) ≡ 0)
  nz ()
tri-inj (suc x) (suc y) h = cong suc (tri-inj x y (suc-inj (suc-inj (suc-inj (trans (sym (three-suc' x)) (trans h (three-suc' y)))))))

-- THE DESCENT: m·m = 3·(n·n) forces n = 0 (fuel f bounds n)
desc3 : (f n m : ℕ) → n ≤ f → m * m ≡ 3 * (n * n) → n ≡ 0
desc3 zero zero m hf h = refl
desc3 zero (suc n) m () h
desc3 (suc f) n m hf h with root3 m (n * n) h
... | c , refl = go2 (root3 n (c * c) (sym h2))
  where
  h2 : 3 * (c * c) ≡ n * n
  h2 = tri-inj _ _ (trans (sym (sq-three c)) h)
  go2 : Σ ℕ (λ d → n ≡ 3 * d) → n ≡ 0
  go2 (zero , hd) = hd
  go2 (suc d , hd) = ⊥-elim (nz (desc3 f (suc d) c hf' h3))
    where
    nz : ¬ (suc d ≡ 0)
    nz ()
    h3 : c * c ≡ 3 * (suc d * suc d)
    h3 = tri-inj _ _ (trans h2 (trans (cong (λ u → u * u) hd) (sq-three (suc d))))
    ≤-unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
    ≤-unsuc (s≤s k) = k
    -- suc d ≤ suc (suc (3d)) ≤ f, from n = 3·(d+1) = suc (suc (suc (3d))) ≤ suc f
    hf' : suc d ≤ f
    hf' = ≤-trans (s≤s (≤-trans (≤-+-r d (d + (d + 0))) ≤-suc))
      (≤-unsuc (subst (λ u → u ≤ suc f) (trans hd (three-suc' d)) hf))

-- ═══ Part 2: from the canonical rationals to the descent ═══

three : QExpr
three = qadd (qadd qone qone) qone

qN-three : qN 3 ≈ three
qN-three = qN-add 2 1 ∙ addR (qN-add 1 1 ∙ addR qN-one qN-one) qN-one

-- the cleared equation: X² = 3Y² with X·B = ±A, Y·D = ±C gives A²D² = 3·C²B²
cleared : (X Y A B C D SX SY : QExpr) → qmul X B ≈ SX → qmul Y D ≈ SY → qmul SX SX ≈ qmul A A → qmul SY SY ≈ qmul C C →
  qmul X X ≈ qmul three (qmul Y Y) → qmul (qmul A A) (qmul D D) ≈ qmul three (qmul (qmul C C) (qmul B B))
cleared X Y A B C D SX SY cx cy sx2 sy2 H =
  mulR (sy sx2) (rf (qmul D D)) ∙ (mulR (mulR (sy cx) (sy cx)) (rf (qmul D D)) ∙ (k1 ∙ (mulR H (rf (qmul (qmul B B) (qmul D D))) ∙
    (sy k2 ∙ (mulR (rf three) (mulR (mulR cy cy) (rf (qmul B B))) ∙ mulR (rf three) (mulR sy2 (rf (qmul B B))))))))
  where
  k1 : qmul (qmul (qmul X B) (qmul X B)) (qmul D D) ≈ qmul (qmul X X) (qmul (qmul B B) (qmul D D))
  k1 = w≈ (eq-of-normC (E ((X) ∷ (B) ∷ (D) ∷ [])) (pmul (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (atom 2) (atom 2))) (pmul (pmul (atom 0) (atom 0)) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)
  k2 : qmul three (qmul (qmul (qmul Y D) (qmul Y D)) (qmul B B)) ≈ qmul (qmul three (qmul Y Y)) (qmul (qmul B B) (qmul D D))
  k2 = w≈ (eq-of-normC (E ((Y) ∷ (B) ∷ (D) ∷ [])) (pmul (padd (padd pone pone) pone) (pmul (pmul (pmul (atom 0) (atom 2)) (pmul (atom 0) (atom 2))) (pmul (atom 1) (atom 1)))) (pmul (pmul (padd (padd pone pone) pone) (pmul (atom 0) (atom 0))) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)

em-lemma : (kx dy : ℕ) → qN ((kx * suc dy) * (kx * suc dy)) ≈ qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy)))
em-lemma kx dy = qN-mul (kx * suc dy) (kx * suc dy) ∙ (mulR (qN-mul kx (suc dy)) (qN-mul kx (suc dy)) ∙
  w≈ (eq-of-normC (E ((qN kx) ∷ (qN (suc dy)) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) refl))

en-lemma : (ky dx : ℕ) → qN (3 * ((ky * suc dx) * (ky * suc dx))) ≈
  qmul three (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
en-lemma ky dx = qN-mul 3 n2 ∙ (mulR qN-three e ∙ w≈ (eq-of-normC (E ((qN ky) ∷ (qN (suc dx)) ∷ [])) (pmul (padd (padd pone pone) pone) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1)))) (pmul (padd (padd pone pone) pone) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1)))) refl))
  where
  n2 = (ky * suc dx) * (ky * suc dx)
  e : qN n2 ≈ qmul (qmul (qN ky) (qN (suc dx))) (qmul (qN ky) (qN (suc dx)))
  e = qN-mul (ky * suc dx) (ky * suc dx) ∙ mulR (qN-mul ky (suc dx)) (qN-mul ky (suc dx))

-- THE THEOREM: no canonical rational squares to three times a nonzero square — √3 is not in QC
no-sqrt3 : (x y : QC) → cmul x x ≡ cmul (cadd (cadd cone cone) cone) (cmul y y) → y ≡ czero
no-sqrt3 ((dx , kx , sx) , px) ((dy , ky , sy') , py) h = eqW (hy0 ky0 ∙ sy (vC qzero))
  where
  X : QExpr
  X = toQ (dx , kx , sx)
  Y : QExpr
  Y = toQ (dy , ky , sy')
  two : val (cadd cone cone) ≈ qadd qone qone
  two = vC (qadd (val cone) (val cone)) ∙ addR (vC qone) (vC qone)
  thr : val (cadd (cadd cone cone) cone) ≈ three
  thr = vC (qadd (val (cadd cone cone)) (val cone)) ∙ addR two (vC qone)
  H : qmul X X ≈ qmul three (qmul Y Y)
  H = sy (vC (qmul X X)) ∙ (valW h ∙ (vC (qmul (val (cadd (cadd cone cone) cone)) (val (cmul ((dy , ky , sy') , py) ((dy , ky , sy') , py)))) ∙ mulR thr (vC (qmul Y Y))))
  L : qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy))) ≈ qmul three (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
  L = cleared X Y (qN kx) (qN (suc dx)) (qN ky) (qN (suc dy)) (sgq sx (qN kx)) (sgq sy' (qN ky))
        (toQ-cross dx kx sx) (toQ-cross dy ky sy') (sgq-sq sx (qN kx)) (sgq-sq sy' (qN ky)) H
  nat-eq : (kx * suc dy) * (kx * suc dy) ≡ 3 * ((ky * suc dx) * (ky * suc dx))
  nat-eq = qN-inj (em-lemma kx dy ∙ (L ∙ sy (en-lemma ky dx)))
  ky0 : ky ≡ 0
  ky0 = mul-succ-zero ky dx (desc3 (ky * suc dx) (ky * suc dx) (kx * suc dy) ≤-refl nat-eq)
  hy0 : ky ≡ 0 → Y ≈ qzero
  hy0 refl = w≈ {toQ (dy , 0 , sy')} {qzero} (from (qEq-zero-iff (toQ (dy , 0 , sy'))) (num0 dy sy'))

-- ═══ CONTROLS: the residue computes; the descent's first step on a real square ═══
module Controls where
  r3-9 : r3 9 ≡ z
  r3-9 = refl
  r3-7 : r3 7 ≡ o
  r3-7 = refl
  -- 6·6 = 36 = 3·12: the root 6 is a multiple of 3, as root3 says
  root-6 : Σ ℕ (λ c → 6 ≡ 3 * c)
  root-6 = root3 6 12 refl
