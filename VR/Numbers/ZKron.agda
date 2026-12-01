-- VR.Numbers.ZKron — a polynomial identity decided by ONE exact integer evaluation (Kronecker). Twin of
-- ../ZTL/lean/ZKron.lean (2026-11-27). THE TEST (kron): all constants integers (e = 0), variables below n; points
-- B₀ … B_{n−1}, Bᵢ one more than the ABSOLUTE evaluation |e| (constants by absolute value, − read as +) at
-- (B₀, …, B_{i−1}, 1, …, 1); the test: e(B₀, …, B_{n−1}) = 0 as an integer. WHY IT IS SOUND (kron-sound): e is a
-- polynomial in its last variable with coefficients q_j in the others (cl — proof only); at the point e = Σ q_j(B_<)·Bʲ
-- with every |q_j(B_<)| ≤ |e|(B_<, 1) < B; an integer combination Σ c_j·Bʲ = 0 with |c_j| < B has every c_j = 0
-- (digits); by induction on n every q_j vanishes everywhere, and so does e — in every ordered ring with a half.
-- Agda-side choices: the bounds live in the ring (through nI), not in ℕ — Prelude has little ℕ arithmetic; the order
-- facts are Bool lemmas on ble / beq. In Lean the point of this module is SPEED (one big-number evaluation instead of
-- a normal form); VR's ℕ is unary, so here it is the SOUNDNESS that carries over, and only small examples compute.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZKron where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _^_; _≤_; z≤n; s≤s; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; zadd; zneg; zmul; zofNat; znorm; beq; ble; beq-sound; ble-sound; and-split)
import VR.Numbers.ZNumBin as NB
open import VR.Numbers.ZPoly using (PX; xvar; xcst; xadd; xsub; xmul; xpow)
import VR.Numbers.ZPoly as ZP
open import VR.Numbers.ZAff using (blt)

-- ── the test (computed) ──
-- constants are integers and variables are below n
gd : ℕ → PX → Bool
gd n (xvar i) = blt i n
gd n (xcst c) = beq (D.e c) 0
gd n (xadd p q) = gd n p && gd n q
gd n (xsub p q) = gd n p && gd n q
gd n (xmul p q) = gd n p && gd n q
gd n (xpow p k) = gd n p

-- the absolute evaluation: constants by their absolute value, − as +
evA : (ℕ → ℕ) → PX → ℕ
evA y (xvar i) = y i
evA y (xcst c) = BZ.p (D.m c) + BZ.n (D.m c)
evA y (xadd p q) = evA y p + evA y q
evA y (xsub p q) = evA y p + evA y q
evA y (xmul p q) = evA y p * evA y q
evA y (xpow p k) = evA y p ^ k

zpw : BZ → ℕ → BZ
zpw z zero = bz 1 0
zpw z (suc k) = znorm (zmul z (zpw z k))

-- the integer evaluation (signed, normalised after each step)
evZ : (ℕ → BZ) → PX → BZ
evZ x (xvar i) = x i
evZ x (xcst c) = D.m c
evZ x (xadd p q) = znorm (zadd (evZ x p) (evZ x q))
evZ x (xsub p q) = znorm (zadd (evZ x p) (zneg (evZ x q)))
evZ x (xmul p q) = znorm (zmul (evZ x p) (evZ x q))
evZ x (xpow p k) = zpw (evZ x p) k

-- the points: after i steps, B₀ … B_{i−1} set, the rest 1
pt : PX → ℕ → ℕ → ℕ
pt e zero j = 1
pt e (suc i) j = if beq j i then suc (evA (pt e i) e) else pt e i j

zIsZero : BZ → Bool
zIsZero z = beq (BZ.p z) (BZ.n z)

kron : ℕ → PX → Bool
kron n e = gd n e && zIsZero (evZ (λ j → zofNat (pt e n j)) e)

-- one more than the largest variable index
nmax : ℕ → ℕ → ℕ
nmax zero b = b
nmax (suc a) zero = suc a
nmax (suc a) (suc b) = suc (nmax a b)

nv : PX → ℕ
nv (xvar i) = suc i
nv (xcst _) = 0
nv (xadd p q) = nmax (nv p) (nv q)
nv (xsub p q) = nmax (nv p) (nv q)
nv (xmul p q) = nmax (nv p) (nv q)
nv (xpow p _) = nv p

-- e₁ = e₂ by one integer evaluation
identK : PX → PX → Bool
identK e₁ e₂ = kron (nv (xsub e₁ e₂)) (xsub e₁ e₂)

-- ── coefficients in one variable (proof only) ──
czero cone : PX
czero = xcst (dy (bz 0 0) 0)
cone = xcst (dy (bz 1 0) 0)

xneg : PX → PX
xneg a = xsub czero a

lzip : List PX → List PX → List PX
lzip [] q = q
lzip (a ∷ p) [] = a ∷ p
lzip (a ∷ p) (b ∷ q) = xadd a b ∷ lzip p q

lneg : List PX → List PX
lneg [] = []
lneg (a ∷ p) = xneg a ∷ lneg p

lsc : PX → List PX → List PX
lsc a [] = []
lsc a (b ∷ q) = xmul a b ∷ lsc a q

conv : List PX → List PX → List PX
conv [] q = []
conv (a ∷ p) q = lzip (lsc a q) (czero ∷ conv p q)

lpow : List PX → ℕ → List PX
lpow l zero = cone ∷ []
lpow l (suc k) = conv l (lpow l k)

-- the coefficients of e as a polynomial in x_v, lowest first
cl : ℕ → PX → List PX
cl v (xvar i) = if beq i v then czero ∷ (cone ∷ []) else xvar i ∷ []
cl v (xcst c) = xcst c ∷ []
cl v (xadd p q) = lzip (cl v p) (cl v q)
cl v (xsub p q) = lzip (cl v p) (lneg (cl v q))
cl v (xmul p q) = conv (cl v p) (cl v q)
cl v (xpow p k) = lpow (cl v p) k

-- Σ_j evZ(q_j)·Bʲ, an integer
hzP : (ℕ → BZ) → ℕ → List PX → BZ
hzP x B [] = bz 0 0
hzP x B (q ∷ l) = zadd (evZ x q) (zmul (zofNat B) (hzP x B l))

AllL : (PX → Set) → List PX → Set
AllL P [] = ⊤
AllL P (a ∷ l) = P a × AllL P l

allL-imp : {P Q : PX → Set} → ((q : PX) → P q → Q q) → (l : List PX) → AllL P l → AllL Q l
allL-imp h [] _ = tt
allL-imp h (a ∷ l) (pa , r) = h a pa , allL-imp h l r

allL-and : {P Q R : PX → Set} → ((q : PX) → P q → Q q → R q) → (l : List PX) → AllL P l → AllL Q l → AllL R l
allL-and h [] _ _ = tt
allL-and h (a ∷ l) (pa , r) (qa , t) = h a pa qa , allL-and h l r t

allL-forall : {P : ℕ → PX → Set} (n : ℕ) (l : List PX) → ((i : ℕ) → blt i n ≡ true → AllL (P i) l) →
  AllL (λ q → (i : ℕ) → blt i n ≡ true → P i q) l
allL-forall n [] h = tt
allL-forall n (a ∷ l) h = (λ i hi → fst (h i hi)) , allL-forall n l (λ i hi → snd (h i hi))

-- ── Bool facts on ble / beq / blt ──
if-true : {X : Set} {b : Bool} {x y : X} → b ≡ true → (if b then x else y) ≡ x
if-true refl = refl
if-false : {X : Set} {b : Bool} {x y : X} → b ≡ false → (if b then x else y) ≡ y
if-false refl = refl

ble-refl : (n : ℕ) → ble n n ≡ true
ble-refl zero = refl
ble-refl (suc n) = ble-refl n

beq-self : (n : ℕ) → beq n n ≡ true
beq-self zero = refl
beq-self (suc n) = beq-self n

ble-complete : {a b : ℕ} → a ≤ b → ble a b ≡ true
ble-complete z≤n = refl
ble-complete (s≤s h) = ble-complete h

ble-pred : (i n : ℕ) → ble (suc i) n ≡ true → ble i n ≡ true
ble-pred zero n h = refl
ble-pred (suc i) zero ()
ble-pred (suc i) (suc n) h = ble-pred i n h

ble-false-suc : (j i : ℕ) → ble j i ≡ false → ble (suc j) i ≡ false
ble-false-suc j zero h = refl
ble-false-suc zero (suc i) ()
ble-false-suc (suc j) (suc i) h = ble-false-suc j i h

ble-of-beq : (j i : ℕ) → beq j i ≡ true → ble j i ≡ true
ble-of-beq j i h = subst (λ k → ble j k ≡ true) (beq-sound j i h) (ble-refl j)

blt-self : (n : ℕ) → blt n n ≡ false
blt-self zero = refl
blt-self (suc n) = blt-self n

blt-weak : (i n : ℕ) → blt i n ≡ true → blt i (suc n) ≡ true
blt-weak i n h = ble-pred i n h

blt-lt-suc : (n : ℕ) → blt n (suc n) ≡ true
blt-lt-suc n = ble-refl n

blt-asym : (i n : ℕ) → blt i n ≡ true → blt n i ≡ false
blt-asym zero n h = refl
blt-asym (suc i) zero ()
blt-asym (suc i) (suc n) h = blt-asym i n h

blt-trans : (j i n : ℕ) → blt j i ≡ true → blt i n ≡ true → blt j n ≡ true
blt-trans j i n h1 h2 = ble-complete (le-tr (ble-sound (suc j) i h1) (ble-sound (suc i) n h2))
  where
  le-suc : {a b : ℕ} → a ≤ b → a ≤ suc b
  le-suc z≤n = z≤n
  le-suc (s≤s h) = s≤s (le-suc h)
  le-tr' : {a b c : ℕ} → a ≤ b → b ≤ c → a ≤ c
  le-tr' z≤n _ = z≤n
  le-tr' (s≤s h) (s≤s k) = s≤s (le-tr' h k)
  le-tr : {a b c : ℕ} → a ≤ b → suc b ≤ c → a ≤ c
  le-tr h k = le-tr' (le-suc h) k

blt-suc-ne : (i n : ℕ) → blt i (suc n) ≡ true → beq i n ≡ false → blt i n ≡ true
blt-suc-ne zero zero h ()
blt-suc-ne zero (suc n) h e = refl
blt-suc-ne (suc i) zero ()
blt-suc-ne (suc i) (suc n) h e = blt-suc-ne i n h e

-- a natural is below, above, or equal
tri : (a b : ℕ) → (suc a ≤ b) ⊎ ((suc b ≤ a) ⊎ (a ≡ b))
tri zero zero = inr (inr refl)
tri zero (suc b) = inl (s≤s z≤n)
tri (suc a) zero = inr (inl (s≤s z≤n))
tri (suc a) (suc b) = up (tri a b)
  where
  up : (suc a ≤ b) ⊎ ((suc b ≤ a) ⊎ (a ≡ b)) → (suc (suc a) ≤ suc b) ⊎ ((suc (suc b) ≤ suc a) ⊎ (suc a ≡ suc b))
  up (inl h) = inl (s≤s h)
  up (inr (inl h)) = inr (inl (s≤s h))
  up (inr (inr e)) = inr (inr (cong suc e))

-- ── the computed points ──
pt-val : (e : PX) (i : ℕ) → pt e (suc i) i ≡ suc (evA (pt e i) e)
pt-val e i = if-true (beq-self i)

pt-one : (e : PX) (i j : ℕ) → blt j i ≡ false → pt e i j ≡ 1
pt-one e zero j h = refl
pt-one e (suc i) j h = go (beq j i) refl
  where
  go : (b : Bool) → b ≡ beq j i → (if b then suc (evA (pt e i) e) else pt e i j) ≡ 1
  go true eb = ⊥-elim (tf (trans (sym (ble-of-beq j i (sym eb))) h))
    where
    tf : true ≡ false → ⊥
    tf ()
  go false eb = pt-one e i j (ble-false-suc j i h)

pt-set : (e : PX) (i j : ℕ) → blt j i ≡ true → pt e i j ≡ pt e (suc j) j
pt-set e zero j ()
pt-set e (suc i) j h = go (beq j i) refl
  where
  go : (b : Bool) → b ≡ beq j i → (if b then suc (evA (pt e i) e) else pt e i j) ≡ pt e (suc j) j
  go true eb = subst (λ k → suc (evA (pt e i) e) ≡ pt e (suc k) k) (sym (beq-sound j i (sym eb))) (sym (pt-val e i))
  go false eb = pt-set e i j (blt-suc-ne j i h (sym eb))

evA-congr : {y y' : ℕ → ℕ} → ((j : ℕ) → y j ≡ y' j) → (e : PX) → evA y e ≡ evA y' e
evA-congr h (xvar i) = h i
evA-congr h (xcst _) = refl
evA-congr h (xadd p q) = cong₂' _+_ (evA-congr h p) (evA-congr h q)
  where
  cong₂' : (f : ℕ → ℕ → ℕ) {a a' b b' : ℕ} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
  cong₂' f refl refl = refl
evA-congr h (xsub p q) = cong₂' _+_ (evA-congr h p) (evA-congr h q)
  where
  cong₂' : (f : ℕ → ℕ → ℕ) {a a' b b' : ℕ} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
  cong₂' f refl refl = refl
evA-congr h (xmul p q) = cong₂' _*_ (evA-congr h p) (evA-congr h q)
  where
  cong₂' : (f : ℕ → ℕ → ℕ) {a a' b b' : ℕ} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
  cong₂' f refl refl = refl
evA-congr h (xpow p k) = cong (λ t → t ^ k) (evA-congr h p)

-- the bound points: B at the first i variables, 1 after
yB : (ℕ → ℕ) → ℕ → ℕ → ℕ
yB B i j = if blt j i then B j else 1

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (numeral; numeral-add; eq-of-normC)
  open OCRN S using (hypsOK; nonneg-numeral; sub-nonneg-of-le) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) where
    open NB.Read S half half-spec mul-nonneg using (dv; nI; nI-mul; nI-le; zv; zv-add; zv-neg; zv-mul; zv-norm; zv-ofNat)
    open ZP.Sound S half half-spec mul-nonneg using (eval; powS; powS-congr)

    E : List A → ℕ → A
    E = envOf zer

    le-of-r : {a b : A} → r a b → le a b
    le-of-r {a} e = le-respects (r-refl _) e (le-refl a)
    ge-of-r : {a b : A} → r a b → le b a
    ge-of-r {a} e = le-respects e (r-refl _) (le-refl a)

    -- Σ_j eval(l_j)·xʲ, by Horner
    hv : (ℕ → A) → A → List PX → A
    hv env x [] = zer
    hv env x (a ∷ l) = add (eval env a) (mul x (hv env x l))

    dv-czero : r (dv (dy (bz 0 0) 0)) zer
    dv-czero = eq-of-normC (E []) (pmul (padd pzero (pneg pzero)) pone) pzero refl
    dv-cone : r (dv (dy (bz 1 0) 0)) one
    dv-cone = eq-of-normC (E []) (pmul (padd (padd pone pzero) (pneg pzero)) pone) pone refl

    module H (env : ℕ → A) (x : A) where
      hv-lzip : (p q : List PX) → r (hv env x (lzip p q)) (add (hv env x p) (hv env x q))
      hv-lzip [] q = eq-of-normC (E (hv env x q ∷ [])) (atom 0) (padd pzero (atom 0)) refl
      hv-lzip (a ∷ p) [] = eq-of-normC (E (hv env x (a ∷ p) ∷ [])) (atom 0) (padd (atom 0) pzero) refl
      hv-lzip (a ∷ p) (b ∷ q) = r-trans (add-congr (r-refl _) (mul-congr (r-refl x) (hv-lzip p q)))
        (eq-of-normC (E (eval env a ∷ eval env b ∷ x ∷ hv env x p ∷ hv env x q ∷ []))
          (padd (padd (atom 0) (atom 1)) (pmul (atom 2) (padd (atom 3) (atom 4))))
          (padd (padd (atom 0) (pmul (atom 2) (atom 3))) (padd (atom 1) (pmul (atom 2) (atom 4)))) refl)

      hv-lneg : (q : List PX) → r (hv env x (lneg q)) (neg (hv env x q))
      hv-lneg [] = r-symm neg-zero
      hv-lneg (a ∷ q) = r-trans (add-congr (add-congr dv-czero (r-refl _)) (mul-congr (r-refl x) (hv-lneg q)))
        (eq-of-normC (E (eval env a ∷ x ∷ hv env x q ∷ []))
          (padd (padd pzero (pneg (atom 0))) (pmul (atom 1) (pneg (atom 2)))) (pneg (padd (atom 0) (pmul (atom 1) (atom 2)))) refl)

      hv-lsc : (a : PX) (q : List PX) → r (hv env x (lsc a q)) (mul (eval env a) (hv env x q))
      hv-lsc a [] = eq-of-normC (E (eval env a ∷ [])) pzero (pmul (atom 0) pzero) refl
      hv-lsc a (b ∷ q) = r-trans (add-congr (r-refl _) (mul-congr (r-refl x) (hv-lsc a q)))
        (eq-of-normC (E (eval env a ∷ eval env b ∷ x ∷ hv env x q ∷ []))
          (padd (pmul (atom 0) (atom 1)) (pmul (atom 2) (pmul (atom 0) (atom 3)))) (pmul (atom 0) (padd (atom 1) (pmul (atom 2) (atom 3)))) refl)

      hv-conv : (p q : List PX) → r (hv env x (conv p q)) (mul (hv env x p) (hv env x q))
      hv-conv [] q = eq-of-normC (E (hv env x q ∷ [])) pzero (pmul pzero (atom 0)) refl
      hv-conv (a ∷ p) q =
        r-trans (hv-lzip (lsc a q) (czero ∷ conv p q))
          (r-trans (add-congr (hv-lsc a q) (add-congr dv-czero (mul-congr (r-refl x) (hv-conv p q))))
            (eq-of-normC (E (eval env a ∷ x ∷ hv env x p ∷ hv env x q ∷ []))
              (padd (pmul (atom 0) (atom 3)) (padd pzero (pmul (atom 1) (pmul (atom 2) (atom 3)))))
              (pmul (padd (atom 0) (pmul (atom 1) (atom 2))) (atom 3)) refl))

      hv-lpow : (l : List PX) (k : ℕ) → r (hv env x (lpow l k)) (powS (hv env x l) k)
      hv-lpow l zero = r-trans (add-congr dv-cone (r-refl _)) (eq-of-normC (E (x ∷ [])) (padd pone (pmul (atom 0) pzero)) pone refl)
      hv-lpow l (suc k) = r-trans (hv-conv l (lpow l k)) (mul-congr (r-refl _) (hv-lpow l k))

    -- THE DECOMPOSITION: e = Σ_j q_j · x_vʲ, at every point
    eval-cl : (env : ℕ → A) (v : ℕ) (e : PX) → r (eval env e) (hv env (env v) (cl v e))
    eval-cl env v (xvar i) = go (beq i v) refl
      where
      go : (b : Bool) → b ≡ beq i v → r (env i) (hv env (env v) (if b then czero ∷ (cone ∷ []) else xvar i ∷ []))
      go true eb = subst (λ k → r (env i) (add (dv (dy (bz 0 0) 0)) (mul (env k) (add (dv (dy (bz 1 0) 0)) (mul (env k) zer)))))
        (beq-sound i v (sym eb))
        (r-trans (eq-of-normC (E (env i ∷ [])) (atom 0) (padd pzero (pmul (atom 0) (padd pone (pmul (atom 0) pzero)))) refl)
          (add-congr (r-symm dv-czero) (mul-congr (r-refl _) (add-congr (r-symm dv-cone) (r-refl _)))))
      go false eb = eq-of-normC (E (env i ∷ env v ∷ [])) (atom 0) (padd (atom 0) (pmul (atom 1) pzero)) refl
    eval-cl env v (xcst c) = eq-of-normC (E (dv c ∷ env v ∷ [])) (atom 0) (padd (atom 0) (pmul (atom 1) pzero)) refl
    eval-cl env v (xadd p q) = r-trans (add-congr (eval-cl env v p) (eval-cl env v q)) (r-symm (H.hv-lzip env (env v) (cl v p) (cl v q)))
    eval-cl env v (xsub p q) = r-trans (add-congr (eval-cl env v p) (neg-congr (eval-cl env v q)))
      (r-symm (r-trans (H.hv-lzip env (env v) (cl v p) (lneg (cl v q))) (add-congr (r-refl _) (H.hv-lneg env (env v) (cl v q)))))
    eval-cl env v (xmul p q) = r-trans (mul-congr (eval-cl env v p) (eval-cl env v q)) (r-symm (H.hv-conv env (env v) (cl v p) (cl v q)))
    eval-cl env v (xpow p k) = r-trans (powS-congr (eval-cl env v p) k) (r-symm (H.hv-lpow env (env v) (cl v p) k))

    -- ── the integer evaluation is the evaluation ──
    zv-zpw : (z : BZ) (k : ℕ) → r (zv (zpw z k)) (powS (zv z) k)
    zv-zpw z zero = eq-of-normC (E []) (padd (padd pone pzero) (pneg pzero)) pone refl
    zv-zpw z (suc k) = r-trans (zv-norm (zmul z (zpw z k))) (r-trans (zv-mul z (zpw z k)) (mul-congr (r-refl _) (zv-zpw z k)))

    cst-ok : (c : D) → D.e c ≡ 0 → r (zv (D.m c)) (dv c)
    cst-ok (dy m zero) refl = eq-of-normC (E (zv m ∷ [])) (atom 0) (pmul (atom 0) pone) refl

    evZ-sound : (n : ℕ) (x : ℕ → BZ) (e : PX) → gd n e ≡ true → r (zv (evZ x e)) (eval (λ i → zv (x i)) e)
    evZ-sound n x (xvar i) h = r-refl _
    evZ-sound n x (xcst c) h = cst-ok c (beq-sound (D.e c) 0 h)
    evZ-sound n x (xadd p q) h = r-trans (zv-norm (zadd (evZ x p) (evZ x q))) (r-trans (zv-add (evZ x p) (evZ x q))
      (add-congr (evZ-sound n x p (fst s)) (evZ-sound n x q (snd s))))
      where s = and-split (gd n p) (gd n q) h
    evZ-sound n x (xsub p q) h = r-trans (zv-norm (zadd (evZ x p) (zneg (evZ x q)))) (r-trans (zv-add (evZ x p) (zneg (evZ x q)))
      (add-congr (evZ-sound n x p (fst s)) (r-trans (zv-neg (evZ x q)) (neg-congr (evZ-sound n x q (snd s))))))
      where s = and-split (gd n p) (gd n q) h
    evZ-sound n x (xmul p q) h = r-trans (zv-norm (zmul (evZ x p) (evZ x q))) (r-trans (zv-mul (evZ x p) (evZ x q))
      (mul-congr (evZ-sound n x p (fst s)) (evZ-sound n x q (snd s))))
      where s = and-split (gd n p) (gd n q) h
    evZ-sound n x (xpow p k) h = r-trans (zv-zpw (evZ x p) k) (powS-congr (evZ-sound n x p h) k)

    -- ── bounds: |e(x)| ≤ |e|(y) when |xᵢ| ≤ yᵢ ──
    Bd : A → A → Set
    Bd a Aa = le (neg Aa) a × le a Aa

    bd-congr : {a a' Aa Aa' : A} → r a a' → r Aa Aa' → Bd a Aa → Bd a' Aa'
    bd-congr h1 h2 (l , u) = le-respects (neg-congr h2) h1 l , le-respects h1 h2 u

    bd-add : {a b Aa Bb : A} → Bd a Aa → Bd b Bb → Bd (add a b) (add Aa Bb)
    bd-add {a} {b} {Aa} {Bb} (a1 , a2) (b1 , b2) = (lin (envOf zer (a ∷ b ∷ Aa ∷ Bb ∷ [])) (((pneg (atom 2)) , (atom 0)) ∷ ((pneg (atom 3)) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 2) (atom 3))) (padd (atom 0) (atom 1)) (a1 , b1 , tt) refl) , (lin (envOf zer (a ∷ b ∷ Aa ∷ Bb ∷ [])) (((atom 0) , (atom 2)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)) (a2 , b2 , tt) refl)

    bd-neg : {a Aa : A} → Bd a Aa → Bd (neg a) Aa
    bd-neg {a} {Aa} (a1 , a2) = (lin (envOf zer (a ∷ Aa ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (a2 , tt) refl) , (lin (envOf zer (a ∷ Aa ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (atom 1) (a1 , tt) refl)

    bd-mul : {a b Aa Bb : A} → Bd a Aa → Bd b Bb → Bd (mul a b) (mul Aa Bb)
    bd-mul {a} {b} {Aa} {Bb} (a1 , a2) (b1 , b2) = (lin (envOf zer (a ∷ b ∷ Aa ∷ Bb ∷ [])) ((pzero , (pmul (padd (atom 2) (pneg (atom 0))) (padd (atom 3) (pneg (atom 1))))) ∷ (pzero , (pmul (padd (atom 0) (pneg (pneg (atom 2)))) (padd (atom 1) (pneg (pneg (atom 3)))))) ∷ []) (1 ∷ 1 ∷ []) 1 0 (pneg (pmul (atom 2) (atom 3))) (pmul (atom 0) (atom 1)) (p1 , p2 , tt) refl) , (lin (envOf zer (a ∷ b ∷ Aa ∷ Bb ∷ [])) ((pzero , (pmul (padd (atom 2) (pneg (atom 0))) (padd (atom 1) (pneg (pneg (atom 3)))))) ∷ (pzero , (pmul (padd (atom 0) (pneg (pneg (atom 2)))) (padd (atom 3) (pneg (atom 1))))) ∷ []) (1 ∷ 1 ∷ []) 1 0 (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3)) (p3 , p4 , tt) refl)
      where
      p1 = mul-nonneg (sub-nonneg-of-le a2) (sub-nonneg-of-le b2)
      p2 = mul-nonneg (sub-nonneg-of-le a1) (sub-nonneg-of-le b1)
      p3 = mul-nonneg (sub-nonneg-of-le a2) (sub-nonneg-of-le b1)
      p4 = mul-nonneg (sub-nonneg-of-le a1) (sub-nonneg-of-le b2)

    bd-pow : {a Aa : A} → Bd a Aa → (k : ℕ) → Bd (powS a k) (powS Aa k)
    bd-pow ha zero = (lin (envOf zer (Bx ∷ [])) ((pzero , pone) ∷ []) (0 ∷ []) 0 2 (pneg pone) pone (zero-le-one , tt) refl) , le-refl one
      where Bx = one
    bd-pow ha (suc k) = bd-mul ha (bd-pow ha k)

    nI-pow : (a k : ℕ) → r (nI (a ^ k)) (powS (nI a) k)
    nI-pow a zero = eq-of-normC (E []) (padd pone pzero) pone refl
    nI-pow a (suc k) = r-trans (nI-mul (a ^ k) a) (r-trans (mul-congr (nI-pow a k) (r-refl _)) (mul-comm _ _))

    bd-cst : (c : D) → D.e c ≡ 0 → Bd (dv c) (nI (BZ.p (D.m c) + BZ.n (D.m c)))
    bd-cst (dy m zero) refl = (lin (envOf zer (P ∷ N ∷ Sm ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((padd (atom 0) (atom 1)) , (atom 2)) ∷ (pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (0 ∷ 1 ∷ 2 ∷ 0 ∷ []) 0 0 (pneg (atom 2)) (pmul (padd (atom 0) (pneg (atom 1))) pone) (e1a , e1b , q1 , q2 , tt) refl) , (lin (envOf zer (P ∷ N ∷ Sm ∷ [])) (((atom 2) , (padd (atom 0) (atom 1))) ∷ ((padd (atom 0) (atom 1)) , (atom 2)) ∷ (pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 2 ∷ []) 0 0 (pmul (padd (atom 0) (pneg (atom 1))) pone) (atom 2) (e1a , e1b , q1 , q2 , tt) refl)
      where
      P = nI (BZ.p m) ; N = nI (BZ.n m) ; Sm = nI (BZ.p m + BZ.n m)
      e1a = le-of-r (numeral-add (BZ.p m) (BZ.n m))
      e1b = ge-of-r (numeral-add (BZ.p m) (BZ.n m))
      q1 = nonneg-numeral (BZ.p m)
      q2 = nonneg-numeral (BZ.n m)

    eval-bd : (n : ℕ) (env : ℕ → A) (y : ℕ → ℕ) → ((i : ℕ) → blt i n ≡ true → Bd (env i) (nI (y i))) →
      (e : PX) → gd n e ≡ true → Bd (eval env e) (nI (evA y e))
    eval-bd n env y hy (xvar i) h = hy i h
    eval-bd n env y hy (xcst c) h = bd-cst c (beq-sound (D.e c) 0 h)
    eval-bd n env y hy (xadd p q) h = bd-congr (r-refl _) (r-symm (numeral-add (evA y p) (evA y q)))
      (bd-add (eval-bd n env y hy p (fst s)) (eval-bd n env y hy q (snd s)))
      where s = and-split (gd n p) (gd n q) h
    eval-bd n env y hy (xsub p q) h = bd-congr (r-refl _) (r-symm (numeral-add (evA y p) (evA y q)))
      (bd-add (eval-bd n env y hy p (fst s)) (bd-neg (eval-bd n env y hy q (snd s))))
      where s = and-split (gd n p) (gd n q) h
    eval-bd n env y hy (xmul p q) h = bd-congr (r-refl _) (r-symm (nI-mul (evA y p) (evA y q)))
      (bd-mul (eval-bd n env y hy p (fst s)) (eval-bd n env y hy q (snd s)))
      where s = and-split (gd n p) (gd n q) h
    eval-bd n env y hy (xpow p k) h = bd-congr (r-refl _) (r-symm (nI-pow (evA y p) k)) (bd-pow (eval-bd n env y hy p h) k)

    -- ── every coefficient is again good, one variable fewer ──
    G : ℕ → PX → Set
    G n q = gd n q ≡ true

    g-bin : (n : ℕ) {a b : PX} → gd n a ≡ true → gd n b ≡ true → (gd n a && gd n b) ≡ true
    g-bin n {a} {b} ha hb = subst (λ t → (t && gd n b) ≡ true) (sym ha) hb

    g-lzip : (n : ℕ) (p q : List PX) → AllL (G n) p → AllL (G n) q → AllL (G n) (lzip p q)
    g-lzip n [] q hp hq = hq
    g-lzip n (a ∷ p) [] hp hq = hp
    g-lzip n (a ∷ p) (b ∷ q) (ga , hp) (gb , hq) = g-bin n {a} {b} ga gb , g-lzip n p q hp hq

    g-lneg : (n : ℕ) (q : List PX) → AllL (G n) q → AllL (G n) (lneg q)
    g-lneg n [] hq = tt
    g-lneg n (a ∷ q) (ga , hq) = ga , g-lneg n q hq

    g-lsc : (n : ℕ) {a : PX} → G n a → (q : List PX) → AllL (G n) q → AllL (G n) (lsc a q)
    g-lsc n ha [] hq = tt
    g-lsc n {a} ha (b ∷ q) (gb , hq) = g-bin n {a} {b} ha gb , g-lsc n ha q hq

    g-conv : (n : ℕ) (p q : List PX) → AllL (G n) p → AllL (G n) q → AllL (G n) (conv p q)
    g-conv n [] q hp hq = tt
    g-conv n (a ∷ p) q (ga , hp) hq = g-lzip n (lsc a q) (czero ∷ conv p q) (g-lsc n ga q hq) (refl , g-conv n p q hp hq)

    g-lpow : (n : ℕ) (l : List PX) → AllL (G n) l → (k : ℕ) → AllL (G n) (lpow l k)
    g-lpow n l hl zero = refl , tt
    g-lpow n l hl (suc k) = g-conv n l (lpow l k) hl (g-lpow n l hl k)

    g-cl : (n : ℕ) (e : PX) → gd (suc n) e ≡ true → AllL (G n) (cl n e)
    g-cl n (xvar i) h = go (beq i n) refl
      where
      go : (b : Bool) → b ≡ beq i n → AllL (G n) (if b then czero ∷ (cone ∷ []) else xvar i ∷ [])
      go true eb = refl , (refl , tt)
      go false eb = blt-suc-ne i n h (sym eb) , tt
    g-cl n (xcst c) h = h , tt
    g-cl n (xadd p q) h = g-lzip n (cl n p) (cl n q) (g-cl n p (fst s)) (g-cl n q (snd s))
      where s = and-split (gd (suc n) p) (gd (suc n) q) h
    g-cl n (xsub p q) h = g-lzip n (cl n p) (lneg (cl n q)) (g-cl n p (fst s)) (g-lneg n (cl n q) (g-cl n q (snd s)))
      where s = and-split (gd (suc n) p) (gd (suc n) q) h
    g-cl n (xmul p q) h = g-conv n (cl n p) (cl n q) (g-cl n p (fst s)) (g-cl n q (snd s))
      where s = and-split (gd (suc n) p) (gd (suc n) q) h
    g-cl n (xpow p k) h = g-lpow n (cl n p) (g-cl n p h) k

    -- ── the absolute values of the coefficients add up to the absolute value (last variable at 1), in the ring ──
    sA : (ℕ → ℕ) → List PX → A
    sA y [] = zer
    sA y (a ∷ l) = add (nI (evA y a)) (sA y l)

    sA-nonneg : (y : ℕ → ℕ) (l : List PX) → le zer (sA y l)
    sA-nonneg y [] = le-refl zer
    sA-nonneg y (a ∷ l) = (lin (envOf zer (Na ∷ Sl ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (padd (atom 0) (atom 1)) ((nonneg-numeral (evA y a)) , (sA-nonneg y l) , tt) refl)
      where Na = nI (evA y a) ; Sl = sA y l

    module SA (y : ℕ → ℕ) where
      sA-lzip : (p q : List PX) → r (sA y (lzip p q)) (add (sA y p) (sA y q))
      sA-lzip [] q = eq-of-normC (E (sA y q ∷ [])) (atom 0) (padd pzero (atom 0)) refl
      sA-lzip (a ∷ p) [] = eq-of-normC (E (sA y (a ∷ p) ∷ [])) (atom 0) (padd (atom 0) pzero) refl
      sA-lzip (a ∷ p) (b ∷ q) = r-trans (add-congr (numeral-add (evA y a) (evA y b)) (sA-lzip p q))
        (eq-of-normC (E (nI (evA y a) ∷ nI (evA y b) ∷ sA y p ∷ sA y q ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3)))
          (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)

      sA-lneg : (q : List PX) → r (sA y (lneg q)) (sA y q)
      sA-lneg [] = r-refl zer
      sA-lneg (a ∷ q) = add-congr (r-refl _) (sA-lneg q)

      sA-lsc : (a : PX) (q : List PX) → r (sA y (lsc a q)) (mul (nI (evA y a)) (sA y q))
      sA-lsc a [] = eq-of-normC (E (nI (evA y a) ∷ [])) pzero (pmul (atom 0) pzero) refl
      sA-lsc a (b ∷ q) = r-trans (add-congr (nI-mul (evA y a) (evA y b)) (sA-lsc a q))
        (eq-of-normC (E (nI (evA y a) ∷ nI (evA y b) ∷ sA y q ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2)))
          (pmul (atom 0) (padd (atom 1) (atom 2))) refl)

      sA-conv : (p q : List PX) → r (sA y (conv p q)) (mul (sA y p) (sA y q))
      sA-conv [] q = eq-of-normC (E (sA y q ∷ [])) pzero (pmul pzero (atom 0)) refl
      sA-conv (a ∷ p) q = r-trans (sA-lzip (lsc a q) (czero ∷ conv p q))
        (r-trans (add-congr (sA-lsc a q) (add-congr (r-refl zer) (sA-conv p q)))
          (eq-of-normC (E (nI (evA y a) ∷ sA y p ∷ sA y q ∷ [])) (padd (pmul (atom 0) (atom 2)) (padd pzero (pmul (atom 1) (atom 2))))
            (pmul (padd (atom 0) (atom 1)) (atom 2)) refl))

      sA-lpow : (l : List PX) (k : ℕ) → r (sA y (lpow l k)) (powS (sA y l) k)
      sA-lpow l zero = eq-of-normC (E []) (padd (padd pone pzero) pzero) pone refl
      sA-lpow l (suc k) = r-trans (sA-conv l (lpow l k)) (mul-congr (r-refl _) (sA-lpow l k))

      sA-cl : (v : ℕ) → y v ≡ 1 → (e : PX) → r (sA y (cl v e)) (nI (evA y e))
      sA-cl v hy (xvar i) = go (beq i v) refl
        where
        go : (b : Bool) → b ≡ beq i v → r (sA y (if b then czero ∷ (cone ∷ []) else xvar i ∷ [])) (nI (y i))
        go true eb = subst (λ k → r (add zer (add (add one zer) zer)) (nI k)) (sym (trans (cong y (beq-sound i v (sym eb))) hy))
          (eq-of-normC (E []) (padd pzero (padd (padd pone pzero) pzero)) (padd pone pzero) refl)
        go false eb = eq-of-normC (E (nI (y i) ∷ [])) (padd (atom 0) pzero) (atom 0) refl
      sA-cl v hy (xcst c) = eq-of-normC (E (nI (BZ.p (D.m c) + BZ.n (D.m c)) ∷ [])) (padd (atom 0) pzero) (atom 0) refl
      sA-cl v hy (xadd p q) = r-trans (sA-lzip (cl v p) (cl v q))
        (r-trans (add-congr (sA-cl v hy p) (sA-cl v hy q)) (r-symm (numeral-add (evA y p) (evA y q))))
      sA-cl v hy (xsub p q) = r-trans (sA-lzip (cl v p) (lneg (cl v q)))
        (r-trans (add-congr (sA-cl v hy p) (r-trans (sA-lneg (cl v q)) (sA-cl v hy q))) (r-symm (numeral-add (evA y p) (evA y q))))
      sA-cl v hy (xmul p q) = r-trans (sA-conv (cl v p) (cl v q))
        (r-trans (mul-congr (sA-cl v hy p) (sA-cl v hy q)) (r-symm (nI-mul (evA y p) (evA y q))))
      sA-cl v hy (xpow p k) = r-trans (sA-lpow (cl v p) k) (r-trans (powS-congr (sA-cl v hy p) k) (r-symm (nI-pow (evA y p) k)))

    le-of-sA : (y : ℕ → ℕ) (l : List PX) (M : A) → le (sA y l) M → AllL (λ q → le (nI (evA y q)) M) l
    le-of-sA y [] M h = tt
    le-of-sA y (a ∷ l) M h = (lin (envOf zer (Na ∷ Sl ∷ M ∷ [])) (((padd (atom 0) (atom 1)) , (atom 2)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) (h , (sA-nonneg y l) , tt) refl) , le-of-sA y l M (lin (envOf zer (Na ∷ Sl ∷ M ∷ [])) (((padd (atom 0) (atom 1)) , (atom 2)) ∷ (pzero , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 2) (h , (nonneg-numeral (evA y a)) , tt) refl)
      where Na = nI (evA y a) ; Sl = sA y l

    -- ── digits: Σ c_j·Bʲ = 0 with every |c_j| < B ──
    hv-hzP : (n : ℕ) (x : ℕ → BZ) (B : ℕ) {X : A} → r X (nI B) →
      (l : List PX) → AllL (G n) l → r (hv (λ i → zv (x i)) X l) (zv (hzP x B l))
    hv-hzP n x B hX [] _ = eq-of-normC (E []) pzero (padd pzero (pneg pzero)) refl
    hv-hzP n x B {X} hX (q ∷ l) (gq , gl) =
      r-symm (r-trans (zv-add (evZ x q) (zmul (zofNat B) (hzP x B l)))
        (add-congr (evZ-sound n x q gq) (r-trans (zv-mul (zofNat B) (hzP x B l))
          (mul-congr (r-trans (zv-ofNat B) (r-symm hX)) (r-symm (hv-hzP n x B hX l gl))))))

    zv-zero-of-eq : (z : BZ) → BZ.p z ≡ BZ.n z → r (zv z) zer
    zv-zero-of-eq z h = subst (λ k → r (add (nI (BZ.p z)) (neg (nI k))) zer) h
      (eq-of-normC (E (nI (BZ.p z) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl)

    digits : (x : ℕ → BZ) (M : A) (B : ℕ) → le (add M one) (nI B) →
      (l : List PX) → AllL (λ q → Bd (zv (evZ x q)) M) l → r (zv (hzP x B l)) zer →
      AllL (λ q → r (zv (evZ x q)) zer) l
    digits x M B hMB [] _ _ = tt
    digits x M B hMB (q ∷ l) ((c1 , c2) , hl) hz = go (tri (BZ.p R) (BZ.n R))
      where
      R = hzP x B l
      c = zv (evZ x q) ; nB = nI B ; P = nI (BZ.p R) ; N = nI (BZ.n R)
      s1 : r (zv (hzP x B (q ∷ l))) (add c (mul nB (zv R)))
      s1 = r-trans (zv-add (evZ x q) (zmul (zofNat B) R)) (add-congr (r-refl c) (r-trans (zv-mul (zofNat B) R) (mul-congr (zv-ofNat B) (r-refl _))))
      s2 = r-trans (r-symm s1) hz
      s2a = le-of-r s2
      s2b = ge-of-r s2
      b0 = nonneg-numeral B
      go : (suc (BZ.p R) ≤ BZ.n R) ⊎ ((suc (BZ.n R) ≤ BZ.p R) ⊎ (BZ.p R ≡ BZ.n R)) → AllL (λ q → r (zv (evZ x q)) zer) (q ∷ l)
      go (inl lt) = ⊥-elim (one-pos (lin (envOf zer (c ∷ nB ∷ P ∷ N ∷ M ∷ [])) ((pzero , (pmul (atom 1) (padd (pneg pone) (pneg (padd (atom 2) (pneg (atom 3))))))) ∷ ((padd (atom 0) (pmul (atom 1) (padd (atom 2) (pneg (atom 3))))) , pzero) ∷ (pzero , (padd (atom 0) (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))))) ∷ ((atom 0) , (atom 4)) ∷ ((padd (atom 4) pone) , (atom 1)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 pone pzero (pm , s2a , s2b , c2 , hMB , tt) refl))
        where
        h1 : le (add one P) N
        h1 = nI-le lt
        pm = mul-nonneg b0 (lin (envOf zer (P ∷ N ∷ [])) (((padd pone (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (pneg pone) (pneg (padd (atom 0) (pneg (atom 1))))) (h1 , tt) refl)
      go (inr (inl lt)) = ⊥-elim (one-pos (lin (envOf zer (c ∷ nB ∷ P ∷ N ∷ M ∷ [])) ((pzero , (pmul (atom 1) (padd (padd (atom 2) (pneg (atom 3))) (pneg pone)))) ∷ ((padd (atom 0) (pmul (atom 1) (padd (atom 2) (pneg (atom 3))))) , pzero) ∷ (pzero , (padd (atom 0) (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))))) ∷ ((pneg (atom 4)) , (atom 0)) ∷ ((padd (atom 4) pone) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 pone pzero (pm , s2a , s2b , c1 , hMB , tt) refl))
        where
        h1 : le (add one N) P
        h1 = nI-le lt
        pm = mul-nonneg b0 (lin (envOf zer (P ∷ N ∷ [])) (((padd pone (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (padd (atom 0) (pneg (atom 1))) (pneg pone)) (h1 , tt) refl)
      go (inr (inr eq)) = cz , digits x M B hMB l hl z
        where
        z = zv-zero-of-eq R eq
        pz : r (mul nB (zv R)) zer
        pz = r-trans (mul-congr (r-refl nB) z) (eq-of-normC (E (nB ∷ [])) (pmul (atom 0) pzero) pzero refl)
        cz : r c zer
        cz = r-trans (eq-of-normC (E (c ∷ [])) (atom 0) (padd (atom 0) pzero) refl) (r-trans (add-congr (r-refl c) (r-symm pz)) s2)

    -- ── the induction on the number of variables ──
    hv-zero : (env : ℕ → A) (X : A) (l : List PX) → AllL (λ q → r (eval env q) zer) l → r (hv env X l) zer
    hv-zero env X [] _ = r-refl zer
    hv-zero env X (q ∷ l) (a , rl) = r-trans (add-congr a (mul-congr (r-refl X) (hv-zero env X l rl)))
      (eq-of-normC (E (X ∷ [])) (padd pzero (pmul (atom 0) pzero)) pzero refl)

    eval-indep0 : (env env' : ℕ → A) (e : PX) → gd 0 e ≡ true → r (eval env e) (eval env' e)
    eval-indep0 env env' (xvar i) ()
    eval-indep0 env env' (xcst _) _ = r-refl _
    eval-indep0 env env' (xadd p q) h = add-congr (eval-indep0 env env' p (fst s)) (eval-indep0 env env' q (snd s))
      where s = and-split (gd 0 p) (gd 0 q) h
    eval-indep0 env env' (xsub p q) h = add-congr (eval-indep0 env env' p (fst s)) (neg-congr (eval-indep0 env env' q (snd s)))
      where s = and-split (gd 0 p) (gd 0 q) h
    eval-indep0 env env' (xmul p q) h = mul-congr (eval-indep0 env env' p (fst s)) (eval-indep0 env env' q (snd s))
      where s = and-split (gd 0 p) (gd 0 q) h
    eval-indep0 env env' (xpow p k) h = powS-congr (eval-indep0 env env' p h) k

    -- the bound at the i-th point, in the ring
    Hyp : ℕ → PX → (ℕ → ℕ) → Set
    Hyp n e B = (i : ℕ) → blt i n ≡ true → le (add (nI (evA (yB B i) e)) one) (nI (B i))

    -- THE MAIN LEMMA: integer constants, variables below n, points Bᵢ above the absolute value at (B_<i, 1, …), the
    -- value at the points zero — then the expression is zero everywhere
    main : (n : ℕ) (e : PX) (B : ℕ → ℕ) → gd n e ≡ true → Hyp n e B →
      r (zv (evZ (λ j → zofNat (B j)) e)) zer → (env : ℕ → A) → r (eval env e) zer
    main zero e B hg hb hz env =
      r-trans (eval-indep0 env (λ i → zv (zofNat (B i))) e hg) (r-trans (r-symm (evZ-sound 0 (λ j → zofNat (B j)) e hg)) hz)
    main (suc n) e B hg hb hz env = r-trans (eval-cl env n e) (hv-zero env (env n) (cl n e) allz)
      where
      xB : ℕ → BZ
      xB j = zofNat (B j)
      y0 = yB B n
      M = nI (evA y0 e)
      hl = g-cl n e hg
      hyn : y0 n ≡ 1
      hyn = if-false (blt-self n)
      le1 : AllL (λ q → le (nI (evA y0 q)) M) (cl n e)
      le1 = le-of-sA y0 (cl n e) M (le-of-r (SA.sA-cl y0 n hyn e))
      bdB : (i : ℕ) → Bd (zv (zofNat (B i))) (nI (B i))
      bdB i = bd-congr (r-symm (zv-ofNat (B i))) (r-refl _) ((lin (envOf zer (Bx ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 0)) (atom 0) (b0 , tt) refl) , le-refl Bx)
        where Bx = nI (B i) ; b0 = nonneg-numeral (B i)
      hy : (i : ℕ) → blt i n ≡ true → Bd (zv (zofNat (B i))) (nI (y0 i))
      hy i h = subst (λ t → Bd (zv (zofNat (B i))) (nI (if t then B i else 1))) (sym h) (bdB i)
      bds : AllL (λ q → Bd (zv (evZ xB q)) M) (cl n e)
      bds = allL-and (λ q gq lq → bw q gq lq) (cl n e) hl le1
        where
        bw : (q : PX) → gd n q ≡ true → le (nI (evA y0 q)) M → Bd (zv (evZ xB q)) M
        bw q gq lq = (lin (envOf zer (c ∷ Q ∷ M ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 2)) (atom 0) ((fst b') , lq , tt) refl) , (lin (envOf zer (c ∷ Q ∷ M ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((snd b') , lq , tt) refl)
          where
          c = zv (evZ xB q) ; Q = nI (evA y0 q)
          b' = bd-congr (r-symm (evZ-sound n xB q gq)) (r-refl _) (eval-bd n (λ i → zv (xB i)) y0 hy q gq)
      hv0 : r (zv (hzP xB (B n) (cl n e))) zer
      hv0 = r-trans (r-symm (hv-hzP n xB (B n) {zv (xB n)} (zv-ofNat (B n)) (cl n e) hl))
              (r-trans (r-symm (eval-cl (λ i → zv (xB i)) n e)) (r-trans (r-symm (evZ-sound (suc n) xB e hg)) hz))
      dz = digits xB M (B n) (hb n (blt-lt-suc n)) (cl n e) bds hv0
      bnd : AllL (λ q → (i : ℕ) → blt i n ≡ true → le (add (nI (evA (yB B i) q)) one) (nI (B i))) (cl n e)
      bnd = allL-forall n (cl n e) λ i hi →
        allL-imp (λ q lq → bn i hi q lq) (cl n e)
          (le-of-sA (yB B i) (cl n e) (nI (evA (yB B i) e)) (le-of-r (SA.sA-cl (yB B i) n (if-false (blt-asym i n hi)) e)))
        where
        bn : (i : ℕ) → blt i n ≡ true → (q : PX) → le (nI (evA (yB B i) q)) (nI (evA (yB B i) e)) → le (add (nI (evA (yB B i) q)) one) (nI (B i))
        bn i hi q lq = (lin (envOf zer (Q ∷ Me ∷ Bi ∷ [])) (((atom 0) , (atom 1)) ∷ ((padd (atom 1) pone) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) pone) (atom 2) (lq , hbi , tt) refl)
          where
          Q = nI (evA (yB B i) q) ; Me = nI (evA (yB B i) e) ; Bi = nI (B i)
          hbi = hb i (blt-weak i n hi)
      gb = allL-and (λ q a b → a , b) (cl n e) hl bnd
      allz : AllL (λ q → r (eval env q) zer) (cl n e)
      allz = allL-and (λ q gbq z → main n q B (fst gbq) (snd gbq) z env) (cl n e) gb dz

    -- SOUNDNESS OF THE KRONECKER TEST
    kron-sound : {n : ℕ} {e : PX} → kron n e ≡ true → (env : ℕ → A) → r (eval env e) zer
    kron-sound {n} {e} h env = main n e (pt e n) (fst s) hb
      (zv-zero-of-eq (evZ (λ j → zofNat (pt e n j)) e) (beq-sound _ _ (snd s))) env
      where
      s = and-split (gd n e) (zIsZero (evZ (λ j → zofNat (pt e n j)) e)) h
      ey : (i : ℕ) → blt i n ≡ true → (j : ℕ) → yB (pt e n) i j ≡ pt e i j
      ey i hi j = go (blt j i) refl
        where
        go : (b : Bool) → b ≡ blt j i → (if b then pt e n j else 1) ≡ pt e i j
        go true eb = trans (pt-set e n j (blt-trans j i n (sym eb) hi)) (sym (pt-set e i j (sym eb)))
        go false eb = sym (pt-one e i j (sym eb))
      hb : Hyp n e (pt e n)
      hb i hi = subst (λ k → le (add (nI k) one) (nI (pt e n i))) (sym (evA-congr (ey i hi) e))
        (subst (λ k → le (add (nI (evA (pt e i) e)) one) (nI k)) (sym (trans (pt-set e n i hi) (pt-val e i)))
          (le-respects (r-refl _) (eq-of-normC (E (nI (evA (pt e i) e) ∷ [])) (padd (atom 0) pone) (padd pone (atom 0)) refl)
            (le-refl (add (nI (evA (pt e i) e)) one))))

    -- e₁ = e₂ by one integer evaluation
    identK-sound : {e₁ e₂ : PX} → identK e₁ e₂ ≡ true → (env : ℕ → A) → r (eval env e₁) (eval env e₂)
    identK-sound {e₁} {e₂} h env =
      r-trans (eq-of-normC (E (a ∷ b ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl)
        (r-trans (add-congr (kron-sound {nv (xsub e₁ e₂)} {xsub e₁ e₂} h env) (r-refl b))
          (eq-of-normC (E (b ∷ [])) (padd pzero (atom 0)) (atom 0) refl))
      where
      a = eval env e₁ ; b = eval env e₂

-- both ways, two variables: (x + y)² = x² + 2xy + y² accepted, (x + y)² = x² + y² refused (small: VR's ℕ is unary)
private
  X Y : PX
  X = xvar 0
  Y = xvar 1
  cN : ℕ → PX
  cN k = xcst (dy (bz k 0) 0)

example-accept : identK (xpow (xadd X Y) 2) (xadd (xadd (xpow X 2) (xmul (cN 2) (xmul X Y))) (xpow Y 2)) ≡ true
example-accept = refl

example-refuse : identK (xpow (xadd X Y) 2) (xadd (xpow X 2) (xpow Y 2)) ≡ false
example-refuse = refl
