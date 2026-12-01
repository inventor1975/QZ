-- Q.Sqrt2 — √2 is not a fraction: over the canonical rationals QC, x·x = (1+1)·(y·y) forces y = 0. Twin of
-- research/qz/Sqrt2.lean (Logik2, 2026-11-28). Part 1, the descent on ℕ (desc: m·m = n·n + n·n → n = 0): parity by
-- recursion (ev), doubling is injective, recursion on a fuel bound. Part 2, the bridge: an element of QC carries its
-- fraction ±k/(d+1) as its first component; denominators cleared by VR's normaliser on pre-rationals; the one
-- resulting equation of embedded naturals read back into ℕ (nI-inj). --safe --without-K, no postulates. Written
-- with AI (Logik2).
module Q.Sqrt2 where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.NatRing using (*-comm; *-distribˡ; *-distribʳ)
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
open _≈_

open CRN qcr using (eq-of-normC)

E : List QExpr → ℕ → QExpr
E = envOf qzero

-- ═══ Part 1: the descent on ℕ ═══

ev : ℕ → Bool
ev zero = true
ev (suc n) = not (ev n)

bnot-eq : (x y : Bool) → not (x ==B y) ≡ (x ==B not y)
bnot-eq true true = refl
bnot-eq true false = refl
bnot-eq false true = refl
bnot-eq false false = refl

ev-add : (a b : ℕ) → ev (a + b) ≡ (ev a ==B ev b)
ev-add zero b with ev b
... | true = refl
... | false = refl
ev-add (suc a) b = trans (cong not (ev-add a b)) (go (ev a) (ev b))
  where
  go : (x y : Bool) → not (x ==B y) ≡ (not x ==B y)
  go true true = refl
  go true false = refl
  go false true = refl
  go false false = refl

ev-mul : (a b : ℕ) → ev (a * b) ≡ (ev a || ev b)
ev-mul zero b = refl
ev-mul (suc a) b = trans (ev-add b (a * b)) (trans (cong (λ t → ev b ==B t) (ev-mul a b)) (go (ev a) (ev b)))
  where
  go : (x y : Bool) → (y ==B (x || y)) ≡ (not x || y)
  go true true = refl
  go true false = refl
  go false true = refl
  go false false = refl

ev-sq : (m : ℕ) → ev (m * m) ≡ ev m
ev-sq m = trans (ev-mul m m) (go (ev m))
  where
  go : (x : Bool) → (x || x) ≡ x
  go true = refl
  go false = refl

ev-dbl : (x : ℕ) → ev (x + x) ≡ true
ev-dbl x = trans (ev-add x x) (go (ev x))
  where
  go : (y : Bool) → (y ==B y) ≡ true
  go true = refl
  go false = refl

half : (m : ℕ) → ((ev m ≡ true) → Σ ℕ (λ c → m ≡ c + c)) × ((ev m ≡ false) → Σ ℕ (λ c → m ≡ suc (c + c)))
half zero = (λ _ → 0 , refl) , (λ ())
half (suc m) = up , dn
  where
  up : ev (suc m) ≡ true → Σ ℕ (λ c → suc m ≡ c + c)
  up h with ev m in e | snd (half m)
  ... | false | k with k refl
  ...   | c , hc = suc c , trans (cong suc hc) (cong suc (sym (+-suc c c)))
  up () | true | _
  dn : ev (suc m) ≡ false → Σ ℕ (λ c → suc m ≡ suc (c + c))
  dn h with ev m in e | fst (half m)
  ... | true | k with k refl
  ...   | c , hc = c , cong suc hc
  dn () | false | _

dbl-inj : (x y : ℕ) → x + x ≡ y + y → x ≡ y
dbl-inj zero zero _ = refl
dbl-inj zero (suc y) ()
dbl-inj (suc x) zero ()
dbl-inj (suc x) (suc y) h = cong suc (dbl-inj x y (suc-inj (trans (sym (+-suc x x)) (trans (suc-inj h) (+-suc y y)))))

sqd : (c : ℕ) → (c + c) * (c + c) ≡ (c * c + c * c) + (c * c + c * c)
sqd c = trans (*-distribˡ (c + c) c c) (cong₂ _+_ (*-distribʳ c c c) (*-distribʳ c c c))

≤-addl : (a b : ℕ) → b ≤ a + b
≤-addl = ≤-+-l

-- THE DESCENT: m·m = n·n + n·n forces n = 0 (fuel f bounds n)
desc : (f n m : ℕ) → n ≤ f → m * m ≡ n * n + n * n → n ≡ 0
desc zero zero m hf h = refl
desc (suc f) n m hf h with fst (half m) (trans (sym (ev-sq m)) (trans (cong ev h) (ev-dbl (n * n))))
... | c , refl = go2 (fst (half n) hn)
  where
  h2 : c * c + c * c ≡ n * n
  h2 = dbl-inj _ _ (trans (sym (sqd c)) h)
  hn : ev n ≡ true
  hn = trans (sym (ev-sq n)) (trans (cong ev (sym h2)) (ev-dbl (c * c)))
  go2 : Σ ℕ (λ d → n ≡ d + d) → n ≡ 0
  go2 (zero , hd) = hd
  go2 (suc d , hd) = ⊥-elim (nz (desc f (suc d) c hf' h3))
    where
    nz : ¬ (suc d ≡ 0)
    nz ()
    h3 : c * c ≡ suc d * suc d + suc d * suc d
    h3 = dbl-inj _ _ (trans h2 (trans (cong (λ t → t * t) hd) (sqd (suc d))))
    hf' : suc d ≤ f
    hf' = ≤-trans (≤-addl d (suc d)) (≤-unsuc (subst (λ t → t ≤ suc f) hd hf))
      where
      ≤-unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
      ≤-unsuc (s≤s k) = k

-- ═══ Part 2: from the canonical rationals to the descent ═══

-- a natural number as an integer pair, and as n/1
nI : ℕ → IntExpr
nI a = mk (O a) base

qN : ℕ → QExpr
qN a = qofInt (nI a)

nI-add : (a b : ℕ) → intEq (nI (a + b)) (iadd (nI a) (nI b))
nI-add a b rewrite O-add a b = sym (vadd-zero-left (vadd (O a) (O b)))

nI-mul : (a b : ℕ) → intEq (nI (a * b)) (imul (nI a) (nI b))
nI-mul a b rewrite O-mul a b | vmul-zero-left (O b) = sym (vadd-zero-left (vmul (O a) (O b)))

nI-inj : {a b : ℕ} → intEq (nI a) (nI b) → a ≡ b
nI-inj {a} {b} h = trans (sym (O-left-inv a)) (trans (cong O-inv (trans h (vadd-zero-left (O b)))) (O-left-inv b))

qofInt-inj : (e f : IntExpr) → qEq (qofInt e) (qofInt f) → intEq e f
qofInt-inj e f h = intEq-trans e (imul e oneI) f (intEq-symm (imul e oneI) e (imul-one e)) (intEq-trans (imul e oneI) (imul f oneI) f h (imul-one f))

qN-mul : (a b : ℕ) → qN (a * b) ≈ qmul (qN a) (qN b)
qN-mul a b = w≈ (qEq-trans (qN (a * b)) (qofInt (imul (nI a) (nI b))) (qmul (qN a) (qN b)) (qofInt-respects (nI (a * b)) (imul (nI a) (nI b)) (nI-mul a b)) (qofInt-mul (nI a) (nI b)))

qN-add : (a b : ℕ) → qN (a + b) ≈ qadd (qN a) (qN b)
qN-add a b = w≈ (qEq-trans (qN (a + b)) (qofInt (iadd (nI a) (nI b))) (qadd (qN a) (qN b)) (qofInt-respects (nI (a + b)) (iadd (nI a) (nI b)) (nI-add a b)) (qofInt-add (nI a) (nI b)))

qN-one : qN 1 ≈ qone
qN-one = w≈ {qN 1} {qone} (qEq-refl qone)

qN-inj : {a b : ℕ} → qN a ≈ qN b → a ≡ b
qN-inj {a} {b} h = nI-inj (qofInt-inj (nI a) (nI b) (u≈ h))

-- the sign of an item, as an operation on pre-rationals
sgq : Bool → QExpr → QExpr
sgq true q = q
sgq false q = qneg q

sgq-sq : (s : Bool) (q : QExpr) → qmul (sgq s q) (sgq s q) ≈ qmul q q
sgq-sq true q = rf (qmul q q)
sgq-sq false q = w≈ (eq-of-normC (E ((q) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl)

-- (N·D)·1 ≈ N·(D·1)
cross : (N D : IntExpr) → intEq (imul (imul N D) oneI) (imul N (imul D oneI))
cross N D = intEq-trans (imul (imul N D) oneI) (imul N D) (imul N (imul D oneI)) (imul-one (imul N D))
  (intEq-symm (imul N (imul D oneI)) (imul N D) (imul-congr-right N (imul D oneI) D (imul-one D)))

-- clearing the denominator of an explicit fraction: (±k/(d+1))·(d+1) = ±k
toQ-cross : (d k : ℕ) (s : Bool) → qmul (toQ (d , k , s)) (qN (suc d)) ≈ sgq s (qN k)
toQ-cross d k true = w≈ (cross (mk (O k) base) (mk (succ (O d)) base))
toQ-cross d k false = w≈ (cross (mk base (O k)) (mk (succ (O d)) base))


mul-succ-zero : (a b : ℕ) → a * suc b ≡ 0 → a ≡ 0
mul-succ-zero zero b _ = refl
mul-succ-zero (suc a) b ()

-- the cleared equation: X² = 2Y² with X·B = ±A, Y·D = ±C gives A²D² = 2·C²B²
cleared : (X Y A B C D SX SY : QExpr) → qmul X B ≈ SX → qmul Y D ≈ SY → qmul SX SX ≈ qmul A A → qmul SY SY ≈ qmul C C →
  qmul X X ≈ qmul (qadd qone qone) (qmul Y Y) → qmul (qmul A A) (qmul D D) ≈ qmul (qadd qone qone) (qmul (qmul C C) (qmul B B))
cleared X Y A B C D SX SY cx cy sx2 sy2 H =
  mulR (sy sx2) (rf (qmul D D)) ∙ (mulR (mulR (sy cx) (sy cx)) (rf (qmul D D)) ∙ (k1 ∙ (mulR H (rf (qmul (qmul B B) (qmul D D))) ∙
    (sy k2 ∙ (mulR (rf (qadd qone qone)) (mulR (mulR cy cy) (rf (qmul B B))) ∙ mulR (rf (qadd qone qone)) (mulR sy2 (rf (qmul B B))))))))
  where
  k1 : qmul (qmul (qmul X B) (qmul X B)) (qmul D D) ≈ qmul (qmul X X) (qmul (qmul B B) (qmul D D))
  k1 = w≈ (eq-of-normC (E ((X) ∷ (B) ∷ (D) ∷ [])) (pmul (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (atom 2) (atom 2))) (pmul (pmul (atom 0) (atom 0)) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)
  k2 : qmul (qadd qone qone) (qmul (qmul (qmul Y D) (qmul Y D)) (qmul B B)) ≈ qmul (qmul (qadd qone qone) (qmul Y Y)) (qmul (qmul B B) (qmul D D))
  k2 = w≈ (eq-of-normC (E ((Y) ∷ (B) ∷ (D) ∷ [])) (pmul (padd pone pone) (pmul (pmul (pmul (atom 0) (atom 2)) (pmul (atom 0) (atom 2))) (pmul (atom 1) (atom 1)))) (pmul (pmul (padd pone pone) (pmul (atom 0) (atom 0))) (pmul (pmul (atom 1) (atom 1)) (pmul (atom 2) (atom 2)))) refl)

em-lemma : (kx dy : ℕ) → qN ((kx * suc dy) * (kx * suc dy)) ≈ qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy)))
em-lemma kx dy = qN-mul (kx * suc dy) (kx * suc dy) ∙ (mulR (qN-mul kx (suc dy)) (qN-mul kx (suc dy)) ∙
  w≈ (eq-of-normC (E ((qN kx) ∷ (qN (suc dy)) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) refl))

en-lemma : (ky dx : ℕ) → qN ((ky * suc dx) * (ky * suc dx) + (ky * suc dx) * (ky * suc dx)) ≈
  qmul (qadd qone qone) (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
en-lemma ky dx = qN-add n2 n2 ∙ (addR e e ∙ w≈ (eq-of-normC (E ((qN ky) ∷ (qN (suc dx)) ∷ [])) (padd (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1)))) (pmul (padd pone pone) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1)))) refl))
  where
  n2 = (ky * suc dx) * (ky * suc dx)
  e : qN n2 ≈ qmul (qmul (qN ky) (qN (suc dx))) (qmul (qN ky) (qN (suc dx)))
  e = qN-mul (ky * suc dx) (ky * suc dx) ∙ mulR (qN-mul ky (suc dx)) (qN-mul ky (suc dx))

num0 : (dy : ℕ) (s : Bool) → intEq (num (toQ (dy , 0 , s))) zeroI
num0 dy true = refl
num0 dy false = refl

-- THE THEOREM: no canonical rational squares to twice a nonzero square — √2 is not in QC
no-sqrt2 : (x y : QC) → cmul x x ≡ cmul (cadd cone cone) (cmul y y) → y ≡ czero
no-sqrt2 ((dx , kx , sx) , px) ((dy , ky , sy') , py) h = eqW (hy0 ky0 ∙ sy (vC qzero))
  where
  X : QExpr
  X = toQ (dx , kx , sx)
  Y : QExpr
  Y = toQ (dy , ky , sy')
  two : val (cadd cone cone) ≈ qadd qone qone
  two = vC (qadd (val cone) (val cone)) ∙ addR (vC qone) (vC qone)
  H : qmul X X ≈ qmul (qadd qone qone) (qmul Y Y)
  H = sy (vC (qmul X X)) ∙ (valW h ∙ (vC (qmul (val (cadd cone cone)) (val (cmul ((dy , ky , sy') , py) ((dy , ky , sy') , py)))) ∙ mulR two (vC (qmul Y Y))))
  L : qmul (qmul (qN kx) (qN kx)) (qmul (qN (suc dy)) (qN (suc dy))) ≈ qmul (qadd qone qone) (qmul (qmul (qN ky) (qN ky)) (qmul (qN (suc dx)) (qN (suc dx))))
  L = cleared X Y (qN kx) (qN (suc dx)) (qN ky) (qN (suc dy)) (sgq sx (qN kx)) (sgq sy' (qN ky))
        (toQ-cross dx kx sx) (toQ-cross dy ky sy') (sgq-sq sx (qN kx)) (sgq-sq sy' (qN ky)) H
  nat-eq : (kx * suc dy) * (kx * suc dy) ≡ (ky * suc dx) * (ky * suc dx) + (ky * suc dx) * (ky * suc dx)
  nat-eq = qN-inj (em-lemma kx dy ∙ (L ∙ sy (en-lemma ky dx)))
  ky0 : ky ≡ 0
  ky0 = mul-succ-zero ky dx (desc (ky * suc dx) (ky * suc dx) (kx * suc dy) ≤-refl nat-eq)
  hy0 : ky ≡ 0 → Y ≈ qzero
  hy0 refl = w≈ {toQ (dy , 0 , sy')} {qzero} (from (qEq-zero-iff (toQ (dy , 0 , sy'))) (num0 dy sy'))
