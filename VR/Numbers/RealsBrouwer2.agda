-- VR.Numbers.RealsBrouwer2 — Brouwer on the SQUARE, approximately, by Sperner (2026-12-19, stage S2 of ZTL
-- addendum 49, 72b864c). Twin of ../VR/VRCycle/VR/Numbers/RealsBrouwer2.lean.
--   a 2D act mapping the square into itself: for every k the computed rational point afp k is moved by ≤ ε_k
--   shrink towards the centre, labels from the signs of the displacement meet Sperner's boundary  (UF.boundary)
--   in the found triangle the label-0 vertex is nearly fixed                                       (UF.tri-near)
--   back to the map                                                                     (unshrink, UF.brouwer2)
-- Not claimed: an EXACT fixed point as a real; dimension ≥ 3; f with real values. Linear steps are checked Farkas
-- certificates (generated from tools/gen/RealsBrouwer2.agda.in by tools/gen/vrgen.py). --safe --without-K.
module VR.Numbers.RealsBrouwer2 where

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
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.RealsProductUC using (qeps-le-one)
open import VR.Numbers.Sperner using (Lab; l0; l1; l2; full; module Grid)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── labels ───────────────────────────────────────────────────────────────────────────────────────────────────────
-- The vertex labelled 0 among three, by the labels of the first two.
pickv : {A : Set} → Lab → Lab → A → A → A → A
pickv l0 l0 P Q R = P
pickv l0 l1 P Q R = P
pickv l0 l2 P Q R = P
pickv l1 l0 P Q R = Q
pickv l1 l1 P Q R = R
pickv l1 l2 P Q R = R
pickv l2 l0 P Q R = Q
pickv l2 l1 P Q R = R
pickv l2 l2 P Q R = R

pick-map : {A B : Set} (g : A → B) (a b : Lab) (P Q R : A) → g (pickv a b P Q R) ≡ pickv a b (g P) (g Q) (g R)
pick-map g l0 l0 P Q R = refl
pick-map g l0 l1 P Q R = refl
pick-map g l0 l2 P Q R = refl
pick-map g l1 l0 P Q R = refl
pick-map g l1 l1 P Q R = refl
pick-map g l1 l2 P Q R = refl
pick-map g l2 l0 P Q R = refl
pick-map g l2 l1 P Q R = refl
pick-map g l2 l2 P Q R = refl

pick-mem : {A : Set} (a b : Lab) (P Q R : A) → (pickv a b P Q R ≡ P) ⊎ (pickv a b P Q R ≡ Q) ⊎ (pickv a b P Q R ≡ R)
pick-mem l0 l0 P Q R = inl refl
pick-mem l0 l1 P Q R = inl refl
pick-mem l0 l2 P Q R = inl refl
pick-mem l1 l0 P Q R = inr (inl refl)
pick-mem l1 l1 P Q R = inr (inr refl)
pick-mem l1 l2 P Q R = inr (inr refl)
pick-mem l2 l0 P Q R = inr (inl refl)
pick-mem l2 l1 P Q R = inr (inr refl)
pick-mem l2 l2 P Q R = inr (inr refl)

-- In a fully labelled triangle the picked label is 0, and labels 1 and 2 occur.
full-pick : (a b c : Lab) → full a b c ≡ true →
  (pickv a b a b c ≡ l0) × ((a ≡ l1) ⊎ (b ≡ l1) ⊎ (c ≡ l1)) × ((a ≡ l2) ⊎ (b ≡ l2) ⊎ (c ≡ l2))
full-pick l0 l0 l0 ()
full-pick l0 l0 l1 ()
full-pick l0 l0 l2 ()
full-pick l0 l1 l0 ()
full-pick l0 l1 l1 ()
full-pick l0 l1 l2 refl = refl , inr (inl refl) , inr (inr refl)
full-pick l0 l2 l0 ()
full-pick l0 l2 l1 refl = refl , inr (inr refl) , inr (inl refl)
full-pick l0 l2 l2 ()
full-pick l1 l0 l0 ()
full-pick l1 l0 l1 ()
full-pick l1 l0 l2 refl = refl , inl refl , inr (inr refl)
full-pick l1 l1 l0 ()
full-pick l1 l1 l1 ()
full-pick l1 l1 l2 ()
full-pick l1 l2 l0 refl = refl , inl refl , inr (inl refl)
full-pick l1 l2 l1 ()
full-pick l1 l2 l2 ()
full-pick l2 l0 l0 ()
full-pick l2 l0 l1 refl = refl , inr (inr refl) , inl refl
full-pick l2 l0 l2 ()
full-pick l2 l1 l0 refl = refl , inr (inl refl) , inl refl
full-pick l2 l1 l1 ()
full-pick l2 l1 l2 ()
full-pick l2 l2 l0 ()
full-pick l2 l2 l1 ()
full-pick l2 l2 l2 ()

labOf : Bool → Bool → Lab
labOf true true = l0
labOf false true = l1
labOf true false = l2
labOf false false = l2

labOf-l0 : (b1 b2 : Bool) → labOf b1 b2 ≡ l0 → (b1 ≡ true) × (b2 ≡ true)
labOf-l0 true true refl = refl , refl
labOf-l0 false true ()
labOf-l0 true false ()
labOf-l0 false false ()

labOf-l1 : (b1 b2 : Bool) → labOf b1 b2 ≡ l1 → b1 ≡ false
labOf-l1 true true ()
labOf-l1 false true refl = refl
labOf-l1 true false ()
labOf-l1 false false ()

labOf-l2 : (b1 b2 : Bool) → labOf b1 b2 ≡ l2 → b2 ≡ false
labOf-l2 true true ()
labOf-l2 false true ()
labOf-l2 true false refl = refl
labOf-l2 false false refl = refl

labOf-ne-l2 : (b1 b2 : Bool) → b2 ≡ true → ¬ (labOf b1 b2 ≡ l2)
labOf-ne-l2 true true refl ()
labOf-ne-l2 false true refl ()
labOf-ne-l2 true false () _
labOf-ne-l2 false false () _

labOf-ne-l1 : (b1 b2 : Bool) → b1 ≡ true → ¬ (labOf b1 b2 ≡ l1)
labOf-ne-l1 true true refl ()
labOf-ne-l1 true false refl ()
labOf-ne-l1 false true () _
labOf-ne-l1 false false () _

labOf-ne-l0 : (b1 b2 : Bool) → b1 ≡ false → ¬ (labOf b1 b2 ≡ l0)
labOf-ne-l0 false true refl ()
labOf-ne-l0 false false refl ()
labOf-ne-l0 true true () _
labOf-ne-l0 true false () _

labOf-eq-l2 : (b1 b2 : Bool) → b2 ≡ false → labOf b1 b2 ≡ l2
labOf-eq-l2 true false refl = refl
labOf-eq-l2 false false refl = refl
labOf-eq-l2 true true ()
labOf-eq-l2 false true ()

-- ── rational ≤ as a Boolean ──────────────────────────────────────────────────────────────────────────────────────
dbool : {P : Set} → Dec P → Bool
dbool (yes _) = true
dbool (no _) = false

dbool-true : {P : Set} (d : Dec P) → dbool d ≡ true → P
dbool-true (yes p) _ = p
dbool-true (no _) ()

dbool-false : {P : Set} (d : Dec P) → dbool d ≡ false → ¬ P
dbool-false (yes _) ()
dbool-false (no n) _ = n

dbool-of : {P : Set} (d : Dec P) → P → dbool d ≡ true
dbool-of (yes _) _ = refl
dbool-of (no n) p = ⊥-elim (n p)

dbool-of-not : {P : Set} (d : Dec P) → ¬ P → dbool d ≡ false
dbool-of-not (yes p) n = ⊥-elim (n p)
dbool-of-not (no _) _ = refl

qleB : QExpr → QExpr → Bool
qleB a b = dbool (qle-dec a b)

le-of-not : (a b : QExpr) → ¬ qle a b → qle b a
le-of-not a b n with qle-total a b
... | inl h = ⊥-elim (n h)
... | inr h = h

-- ── the grid ─────────────────────────────────────────────────────────────────────────────────────────────────────
gp : ℕ → ℕ → QExpr
gp m zero = qzero
gp m (suc i) = qadd (gp m i) (qeps m)

gp-double : (m i : ℕ) → qEq (gp (suc m) (i * 2)) (gp m i)
gp-double m zero = qEq-refl qzero
gp-double m (suc i) = qEq-trans (gp (suc m) (suc i * 2)) (qadd (gp (suc m) (i * 2)) (qadd (qeps (suc m)) (qeps (suc m)))) (gp m (suc i))
  (qring (envR (gp (suc m) (i * 2) ∷ qeps (suc m) ∷ [])) ((q₀ ⊞ q₁) ⊞ q₁) (q₀ ⊞ (q₁ ⊞ q₁)) refl)
  (qadd-respects (gp (suc m) (i * 2)) (gp m i) (qadd (qeps (suc m)) (qeps (suc m))) (qeps m) (gp-double m i) (qeps-succ-add m))

gp-pow : (m : ℕ) → qEq (gp m (2 ^ m)) qone
gp-pow zero = qEq-trans (gp zero (2 ^ zero)) (qeps 0) qone (qring (envR (qeps 0 ∷ [])) (pzero ⊞ q₀) q₀ refl) qeps-zero
gp-pow (suc m) = qEq-trans (gp (suc m) (2 ^ suc m)) (gp m (2 ^ m)) qone (gp-double m (2 ^ m)) (gp-pow m)

gp-nonneg : (m i : ℕ) → qle qzero (gp m i)
gp-nonneg m zero = qle-refl qzero
gp-nonneg m (suc i) = (lin (envR ((gp m i) ∷ (qeps m) ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (padd (atom 0) (atom 1)) ((a) , (b) , tt) refl)
  where
  a = gp-nonneg m i
  b = qeps-nonneg m

gp-step : (m n : ℕ) → qle (gp m n) (gp m (suc n))
gp-step m n = (lin (envR ((gp m n) ∷ (qeps m) ∷ [])) ((pzero , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (padd (atom 0) (atom 1)) ((b) , tt) refl)
  where
  b = qeps-nonneg m

gp-mono : (m i n : ℕ) → i ≤ n → qle (gp m i) (gp m n)
gp-mono m i zero z≤n = qle-refl qzero
gp-mono m i (suc n) h with ≤-split h
... | inl e = subst (λ t → qle (gp m i) (gp m t)) e (qle-refl (gp m i))
... | inr (s≤s p) = qle-trans (gp m i) (gp m n) (gp m (suc n)) (gp-mono m i n p) (gp-step m n)

gp-unit : (m i : ℕ) → i ≤ 2 ^ m → inUnit (gp m i)
gp-unit m i h = gp-nonneg m i , (lin (envR ((gp m i) ∷ (gp m (2 ^ m)) ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) pone ((a) , (b) , tt) refl)
  where
  a = gp-mono m i (2 ^ m) h
  b = qle-of-qEq (gp m (2 ^ m)) qone (gp-pow m)

-- ── the shrink ───────────────────────────────────────────────────────────────────────────────────────────────────
-- ε_{s+1} − x ≤ f − ε_s·f + ε_{s+1} − x ≤ 1 − ε_{s+1} − x for f ∈ [0,1].
shrink-band : (s : ℕ) (f x : QExpr) → inUnit f →
  qle (qsub (qeps (suc s)) x) (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x) ×
  qle (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x) (qsub (qsub qone (qeps (suc s))) x)
shrink-band s f x (f0 , f1) =
  (lin (envR ((f) ∷ (x) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) (((pmul (atom 2) (atom 0)) , (pmul pone (atom 0))) ∷ []) (1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 1))) (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1))) ((a) , tt) refl) ,
  (lin (envR ((f) ∷ (x) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) (((pmul (atom 0) (padd pone (pneg (atom 2)))) , (pmul pone (padd pone (pneg (atom 2))))) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1))) (padd (padd pone (pneg (atom 3))) (pneg (atom 1))) ((c) , (h) , tt) refl)
  where
  a = qmul-le-mul-of-nonneg (qeps s) qone f (qeps-le-one s) f0
  b = qeps-le-one s
  h1 : qle qzero (qsub qone (qeps s))
  h1 = (lin (envR ((qeps s) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) ((b) , tt) refl)
  c = qmul-le-mul-of-nonneg f qone (qsub qone (qeps s)) f1 h1
  h = qle-of-qEq (qadd (qeps (suc s)) (qeps (suc s))) (qeps s) (qeps-succ-add s)

sign-lo : (s : ℕ) (f x : QExpr) → inUnit f → qEq x qzero →
  qleB qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x) ≡ true
sign-lo s f x hf hx = dbool-of (qle-dec qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x))
  (lin (envR ((f) ∷ (x) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) (((padd (atom 3) (pneg (atom 1))) , (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1)))) ∷ ((atom 1) , pzero) ∷ (pzero , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1))) ((b1) , (hx0) , (z) , tt) refl)
  where
  b1 = fst (shrink-band s f x hf)
  hx0 = qle-of-qEq x qzero hx
  z = qeps-nonneg (suc s)

sign-hi : (s : ℕ) (f x : QExpr) → inUnit f → qEq x qone →
  qleB qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x) ≡ false
sign-hi s f x hf hx = dbool-of-not (qle-dec qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (suc s))) x)) λ h →
  snd (to (qlt-iff-le-not-le qzero (qeps (suc s))) (qeps-pos (suc s)))
    (lin (envR ((f) ∷ (x) ∷ (qeps s) ∷ (qeps (suc s)) ∷ [])) ((pzero , (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1)))) ∷ ((padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1))) , (padd (padd pone (pneg (atom 3))) (pneg (atom 1)))) ∷ (pone , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) pzero ((h) , (b2) , (hx1) , tt) refl)
  where
  b2 = snd (shrink-band s f x hf)
  hx1 = qle-of-qEq qone x (qEq-symm x qone hx)

-- From the shrunk displacement back to the map.
unshrink : (A x e e1 eta t : QExpr) →
  qle qzero (qsub (qadd (qsub A (qmul e A)) e1) x) → qle (qsub (qadd (qsub A (qmul e A)) e1) x) eta →
  qle qzero (qmul e A) → qle (qmul A e) (qmul qone e) → qEq (qadd e1 e1) e →
  qle (qadd eta e1) t → qle e1 t → qclose A x t
unshrink A x e e1 eta t h1 h2 m1 m2 he t1 t2 =
  (lin (envR ((A) ∷ (x) ∷ (e) ∷ (e1) ∷ (eta) ∷ (t) ∷ [])) (((padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1))) , (atom 4)) ∷ ((pmul (atom 0) (atom 2)) , (pmul pone (atom 2))) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 4) (atom 3)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 5) ((h2) , (m2) , (he2) , (t1) , tt) refl) ,
  (lin (envR ((A) ∷ (x) ∷ (e) ∷ (e1) ∷ (eta) ∷ (t) ∷ [])) ((pzero , (padd (padd (padd (atom 0) (pneg (pmul (atom 2) (atom 0)))) (atom 3)) (pneg (atom 1)))) ∷ (pzero , (pmul (atom 2) (atom 0))) ∷ ((atom 3) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 5)) (padd (atom 0) (pneg (atom 1))) ((h1) , (m1) , (t2) , tt) refl)
  where
  he2 = qle-of-qEq e (qadd e1 e1) (qEq-symm (qadd e1 e1) e he)

-- 2ε_{k+3} + ε_m + ε_{k+3} ≤ ε_k when ε_m ≤ ε_{k+3}.
total-eps : (k : ℕ) (em : QExpr) → qle em (qeps (suc (suc (suc k)))) →
  qle (qadd (qadd (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k))))) em) (qeps (suc (suc (suc k))))) (qeps k) ×
  qle (qeps (suc (suc (suc k)))) (qeps k)
total-eps k em h =
  (lin (envR ((qeps k) ∷ (qeps (suc k)) ∷ (qeps (suc (suc k))) ∷ (qeps (suc (suc (suc k)))) ∷ (em) ∷ [])) (((atom 4) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 2 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (padd (padd (atom 3) (atom 3)) (atom 4)) (atom 3)) (atom 0) ((h) , (s2) , (s1) , (s0) , (z1) , (z2) , tt) refl) ,
  (lin (envR ((qeps k) ∷ (qeps (suc k)) ∷ (qeps (suc (suc k))) ∷ (qeps (suc (suc (suc k)))) ∷ [])) (((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ (pzero , (atom 3)) ∷ []) (2 ∷ 1 ∷ 4 ∷ 7 ∷ 0 ∷ 0 ∷ []) 3 0 (atom 3) (atom 0) ((s2) , (s1) , (s0) , (z1) , (z2) , (z3) , tt) refl)
  where
  s2 = qle-of-qEq (qadd (qeps (suc (suc (suc k)))) (qeps (suc (suc (suc k))))) (qeps (suc (suc k))) (qeps-succ-add (suc (suc k)))
  s1 = qle-of-qEq (qadd (qeps (suc (suc k))) (qeps (suc (suc k)))) (qeps (suc k)) (qeps-succ-add (suc k))
  s0 = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)
  z1 = qeps-nonneg (suc k)
  z2 = qeps-nonneg (suc (suc k))
  z3 = qeps-nonneg (suc (suc (suc k)))

close-sub : (a b e : QExpr) → qclose a b e → qclose (qsub a b) qzero e
close-sub a b e (h1 , h2) = (lin (envR ((a) ∷ (b) ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) (atom 2) ((h1) , tt) refl) , (lin (envR ((a) ∷ (b) ∷ (e) ∷ [])) (((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (pneg pzero)) ((h2) , tt) refl)

orUp : (a b : Bool) → (a ≡ true) ⊎ (b ≡ true) → a ≡ false → b ≡ true
orUp a b (inl x) e = ⊥-elim (true≢false (trans (sym x) e))
orUp a b (inr y) e = y

selP : {A : Set} (P : A → Set) (b : Bool) (x y : A) → (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
selP P true x y f g = f refl
selP P false x y f g = g refl

-- ── a 2D act ─────────────────────────────────────────────────────────────────────────────────────────────────────
record UCFun2 : Set where
  field
    f1 : QExpr → QExpr → QExpr
    f2 : QExpr → QExpr → QExpr
    ω : ℕ → ℕ
    hω : (k : ℕ) (x y x' y' : QExpr) → inUnit x → inUnit y → inUnit x' → inUnit y' →
      qclose x x' (qeps (ω k)) → qclose y y' (qeps (ω k)) →
      qclose (f1 x y) (f1 x' y') (qeps k) × qclose (f2 x y) (f2 x' y') (qeps k)

module UF (F : UCFun2) where
  open UCFun2 F

  d1 : ℕ → QExpr × QExpr → QExpr
  d1 s p = qsub (qadd (qsub (f1 (fst p) (snd p)) (qmul (qeps s) (f1 (fst p) (snd p)))) (qeps (suc s))) (fst p)
  d2 : ℕ → QExpr × QExpr → QExpr
  d2 s p = qsub (qadd (qsub (f2 (fst p) (snd p)) (qmul (qeps s) (f2 (fst p) (snd p)))) (qeps (suc s))) (snd p)

  lab : ℕ → QExpr × QExpr → Lab
  lab s p = labOf (qleB qzero (d1 s p)) (qleB qzero (d2 s p))

  lab-l0 : (s : ℕ) (p : QExpr × QExpr) → lab s p ≡ l0 → qle qzero (d1 s p) × qle qzero (d2 s p)
  lab-l0 s p e = dbool-true (qle-dec qzero (d1 s p)) (fst r) , dbool-true (qle-dec qzero (d2 s p)) (snd r)
    where
    r = labOf-l0 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) e

  lab-l1 : (s : ℕ) (p : QExpr × QExpr) → lab s p ≡ l1 → qle (d1 s p) qzero
  lab-l1 s p e = le-of-not qzero (d1 s p) (dbool-false (qle-dec qzero (d1 s p)) (labOf-l1 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) e))

  lab-l2 : (s : ℕ) (p : QExpr × QExpr) → lab s p ≡ l2 → qle (d2 s p) qzero
  lab-l2 s p e = le-of-not qzero (d2 s p) (dbool-false (qle-dec qzero (d2 s p)) (labOf-l2 (qleB qzero (d1 s p)) (qleB qzero (d2 s p)) e))

  Lg : ℕ → ℕ → ℕ → ℕ → Lab
  Lg s m i j = lab s (gp m i , gp m j)

  -- Sperner's boundary conditions hold for the labels of the shrunk displacement.
  boundary : ((x y : QExpr) → inUnit x → inUnit y → inUnit (f1 x y) × inUnit (f2 x y)) → (s m : ℕ) →
    Grid.Boundary (Lg s m) (2 ^ m)
  boundary hmap s m = record
    { bottom = λ i hi → labOf-ne-l2 (B1 i 0) (B2 i 0) (lo2 i 0 hi z≤n)
    ; corner0 = cong₂ labOf (lo1 0 0 z≤n z≤n) (lo2 0 0 z≤n z≤n)
    ; corner1 = cong₂ labOf (hi1 0 z≤n) (lo2 N 0 ≤-refl z≤n)
    ; left = λ j hj → labOf-ne-l1 (B1 0 j) (B2 0 j) (lo1 0 j z≤n hj)
    ; right = λ j hj → labOf-ne-l0 (B1 N j) (B2 N j) (hi1 j hj)
    ; top = λ i hi → labOf-eq-l2 (B1 i N) (B2 i N) (hi2 i hi)
    }
    where
    N : ℕ
    N = 2 ^ m
    u : (i : ℕ) → i ≤ N → inUnit (gp m i)
    u i h = gp-unit m i h
    o : qEq (gp m N) qone
    o = gp-pow m
    B1 B2 : ℕ → ℕ → Bool
    B1 i j = qleB qzero (d1 s (gp m i , gp m j))
    B2 i j = qleB qzero (d2 s (gp m i , gp m j))
    lo1 : (i j : ℕ) → i ≤ N → j ≤ N → B1 0 j ≡ true
    lo1 i j hi hj = sign-lo s (f1 (gp m 0) (gp m j)) (gp m 0) (fst (hmap (gp m 0) (gp m j) (u 0 z≤n) (u j hj))) (qEq-refl qzero)
    lo2 : (i j : ℕ) → i ≤ N → j ≤ N → B2 i 0 ≡ true
    lo2 i j hi hj = sign-lo s (f2 (gp m i) (gp m 0)) (gp m 0) (snd (hmap (gp m i) (gp m 0) (u i hi) (u 0 z≤n))) (qEq-refl qzero)
    hi1 : (j : ℕ) → j ≤ N → B1 N j ≡ false
    hi1 j hj = sign-hi s (f1 (gp m N) (gp m j)) (gp m N) (fst (hmap (gp m N) (gp m j) (u N ≤-refl) (u j hj))) o
    hi2 : (i : ℕ) → i ≤ N → B2 i N ≡ false
    hi2 i hi = sign-hi s (f2 (gp m i) (gp m N)) (gp m N) (snd (hmap (gp m i) (gp m N) (u i hi) (u N ≤-refl))) o

  InBox : ℕ → ℕ → ℕ → QExpr × QExpr → Set
  InBox m i j p = qle (gp m i) (fst p) × qle (fst p) (gp m (suc i)) × qle (gp m j) (snd p) × qle (snd p) (gp m (suc j)) ×
    inUnit (fst p) × inUnit (snd p)

  -- The displacement oscillates by at most η = 2ε_{k'} + ε_m in a box, when ε_m ≤ ε_{ω k'}.
  osc : (s k' m i j : ℕ) → qle (qeps m) (qeps (ω k')) → (U W : QExpr × QExpr) → InBox m i j U → InBox m i j W →
    qclose (d1 s U) (d1 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qclose (d2 s U) (d2 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m))
  osc s k' m i j hm U W (u1 , u2 , u3 , u4 , u5 , u6) (w1 , w2 , w3 , w4 , w5 , w6) =
    ((lin (envR ((f1 (fst U) (snd U)) ∷ (f1 (fst W) (snd W)) ∷ (fst U) ∷ (fst W) ∷ (gp m i) ∷ (qeps m) ∷ (qeps s) ∷ (qeps (suc s)) ∷ (qeps k') ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 8)) ∷ ((pneg (pmul pone (atom 8))) , (padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero))) ∷ ((atom 4) , (atom 2)) ∷ ((atom 3) , (padd (atom 4) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) (padd (padd (atom 8) (atom 8)) (atom 5)) ((g11) , (m12) , (u1) , (w2) , tt) refl) ,
     (lin (envR ((f1 (fst U) (snd U)) ∷ (f1 (fst W) (snd W)) ∷ (fst U) ∷ (fst W) ∷ (gp m i) ∷ (qeps m) ∷ (qeps s) ∷ (qeps (suc s)) ∷ (qeps k') ∷ [])) (((pneg (atom 8)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero)) , (pmul pone (atom 8))) ∷ ((atom 2) , (padd (atom 4) (atom 5))) ∷ ((atom 4) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 8) (atom 8)) (atom 5))) (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) ((g12) , (m11) , (u2) , (w1) , tt) refl)) ,
    ((lin (envR ((f2 (fst U) (snd U)) ∷ (f2 (fst W) (snd W)) ∷ (snd U) ∷ (snd W) ∷ (gp m j) ∷ (qeps m) ∷ (qeps s) ∷ (qeps (suc s)) ∷ (qeps k') ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 8)) ∷ ((pneg (pmul pone (atom 8))) , (padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero))) ∷ ((atom 4) , (atom 2)) ∷ ((atom 3) , (padd (atom 4) (atom 5))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) (padd (padd (atom 8) (atom 8)) (atom 5)) ((g21) , (n12) , (u3) , (w4) , tt) refl) ,
     (lin (envR ((f2 (fst U) (snd U)) ∷ (f2 (fst W) (snd W)) ∷ (snd U) ∷ (snd W) ∷ (gp m j) ∷ (qeps m) ∷ (qeps s) ∷ (qeps (suc s)) ∷ (qeps k') ∷ [])) (((pneg (atom 8)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (pmul (atom 6) (padd (atom 0) (pneg (atom 1)))) (pneg pzero)) , (pmul pone (atom 8))) ∷ ((atom 2) , (padd (atom 4) (atom 5))) ∷ ((atom 4) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (atom 8) (atom 8)) (atom 5))) (padd (padd (padd (padd (atom 0) (pneg (pmul (atom 6) (atom 0)))) (atom 7)) (pneg (atom 2))) (pneg (padd (padd (padd (atom 1) (pneg (pmul (atom 6) (atom 1)))) (atom 7)) (pneg (atom 3))))) ((g22) , (n11) , (u4) , (w3) , tt) refl))
    where
    cx : qclose (fst U) (fst W) (qeps (ω k'))
    cx = (lin (envR ((fst U) ∷ (fst W) ∷ (gp m i) ∷ (qeps m) ∷ (qeps (ω k')) ∷ [])) (((atom 0) , (padd (atom 2) (atom 3))) ∷ ((atom 2) , (atom 1)) ∷ ((atom 3) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) ((u2) , (w1) , (hm) , tt) refl) ,
         (lin (envR ((fst U) ∷ (fst W) ∷ (gp m i) ∷ (qeps m) ∷ (qeps (ω k')) ∷ [])) (((atom 2) , (atom 0)) ∷ ((atom 1) , (padd (atom 2) (atom 3))) ∷ ((atom 3) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 1))) ((u1) , (w2) , (hm) , tt) refl)
    cy : qclose (snd U) (snd W) (qeps (ω k'))
    cy = (lin (envR ((snd U) ∷ (snd W) ∷ (gp m j) ∷ (qeps m) ∷ (qeps (ω k')) ∷ [])) (((atom 0) , (padd (atom 2) (atom 3))) ∷ ((atom 2) , (atom 1)) ∷ ((atom 3) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) ((u4) , (w3) , (hm) , tt) refl) ,
         (lin (envR ((snd U) ∷ (snd W) ∷ (gp m j) ∷ (qeps m) ∷ (qeps (ω k')) ∷ [])) (((atom 2) , (atom 0)) ∷ ((atom 1) , (padd (atom 2) (atom 3))) ∷ ((atom 3) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 1))) ((u3) , (w4) , (hm) , tt) refl)
    g : qclose (f1 (fst U) (snd U)) (f1 (fst W) (snd W)) (qeps k') × qclose (f2 (fst U) (snd U)) (f2 (fst W) (snd W)) (qeps k')
    g = hω k' (fst U) (snd U) (fst W) (snd W) u5 u6 w5 w6 cx cy
    g11 = fst (fst g)
    g12 = snd (fst g)
    g21 = fst (snd g)
    g22 = snd (snd g)
    ea = qeps-nonneg s
    eb = qeps-le-one s
    he : qclose (qeps s) qzero qone
    he = (lin (envR ((qeps s) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg pzero)) pone ((eb) , tt) refl) , (lin (envR ((qeps s) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 1 (pneg pone) (padd (atom 0) (pneg pzero)) ((ea) , tt) refl)
    mm : qclose (qmul (qeps s) (qsub (f1 (fst U) (snd U)) (f1 (fst W) (snd W)))) qzero (qmul qone (qeps k'))
    mm = qmul-abs-bound (qeps s) (qsub (f1 (fst U) (snd U)) (f1 (fst W) (snd W))) qone (qeps k') he
           (close-sub (f1 (fst U) (snd U)) (f1 (fst W) (snd W)) (qeps k') (fst g))
    m11 = fst mm
    m12 = snd mm
    nn : qclose (qmul (qeps s) (qsub (f2 (fst U) (snd U)) (f2 (fst W) (snd W)))) qzero (qmul qone (qeps k'))
    nn = qmul-abs-bound (qeps s) (qsub (f2 (fst U) (snd U)) (f2 (fst W) (snd W))) qone (qeps k') he
           (close-sub (f2 (fst U) (snd U)) (f2 (fst W) (snd W)) (qeps k') (snd g))
    n11 = fst nn
    n12 = snd nn

  -- A vertex of the triangle with a given property of its label.
  vert : (P Q R : QExpr × QExpr) (B : QExpr × QExpr → Set) → B P → B Q → B R → (V : QExpr × QExpr) →
    (V ≡ P) ⊎ (V ≡ Q) ⊎ (V ≡ R) → B V
  vert P Q R B bP bQ bR V (inl e) = subst B (sym e) bP
  vert P Q R B bP bQ bR V (inr (inl e)) = subst B (sym e) bQ
  vert P Q R B bP bQ bR V (inr (inr e)) = subst B (sym e) bR

  some1 : (s m i j : ℕ) (P Q R : QExpr × QExpr) → InBox m i j P → InBox m i j Q → InBox m i j R →
    (lab s P ≡ l1) ⊎ (lab s Q ≡ l1) ⊎ (lab s R ≡ l1) → Σ (QExpr × QExpr) (λ W → InBox m i j W × qle (d1 s W) qzero)
  some1 s m i j P Q R hP hQ hR (inl e) = P , hP , lab-l1 s P e
  some1 s m i j P Q R hP hQ hR (inr (inl e)) = Q , hQ , lab-l1 s Q e
  some1 s m i j P Q R hP hQ hR (inr (inr e)) = R , hR , lab-l1 s R e

  some2 : (s m i j : ℕ) (P Q R : QExpr × QExpr) → InBox m i j P → InBox m i j Q → InBox m i j R →
    (lab s P ≡ l2) ⊎ (lab s Q ≡ l2) ⊎ (lab s R ≡ l2) → Σ (QExpr × QExpr) (λ W → InBox m i j W × qle (d2 s W) qzero)
  some2 s m i j P Q R hP hQ hR (inl e) = P , hP , lab-l2 s P e
  some2 s m i j P Q R hP hQ hR (inr (inl e)) = Q , hQ , lab-l2 s Q e
  some2 s m i j P Q R hP hQ hR (inr (inr e)) = R , hR , lab-l2 s R e

  Near : ℕ → ℕ → ℕ → ℕ → ℕ → QExpr × QExpr → Set
  Near s k' m i j V = InBox m i j V × qle qzero (d1 s V) × qle (d1 s V) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ×
    qle qzero (d2 s V) × qle (d2 s V) (qadd (qadd (qeps k') (qeps k')) (qeps m))

  -- In a fully labelled triangle the label-0 vertex is nearly fixed by the shrunk map.
  tri-near : (s k' m i j : ℕ) → qle (qeps m) (qeps (ω k')) → (P Q R : QExpr × QExpr) →
    InBox m i j P → InBox m i j Q → InBox m i j R → full (lab s P) (lab s Q) (lab s R) ≡ true →
    Near s k' m i j (pickv (lab s P) (lab s Q) P Q R)
  tri-near s k' m i j hm P Q R hP hQ hR hfull =
    hV , fst v ,
    (lin (envR ((d1 s V) ∷ (d1 s W1) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o1) , (e1) , tt) refl) ,
    snd v ,
    (lin (envR ((d2 s V) ∷ (d2 s W2) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o2) , (e2) , tt) refl)
    where
    fp : (pickv (lab s P) (lab s Q) (lab s P) (lab s Q) (lab s R) ≡ l0) ×
      ((lab s P ≡ l1) ⊎ (lab s Q ≡ l1) ⊎ (lab s R ≡ l1)) × ((lab s P ≡ l2) ⊎ (lab s Q ≡ l2) ⊎ (lab s R ≡ l2))
    fp = full-pick (lab s P) (lab s Q) (lab s R) hfull
    V : QExpr × QExpr
    V = pickv (lab s P) (lab s Q) P Q R
    hl : lab s V ≡ l0
    hl = trans (pick-map (lab s) (lab s P) (lab s Q) P Q R) (fst fp)
    v : qle qzero (d1 s V) × qle qzero (d2 s V)
    v = lab-l0 s V hl
    hV : InBox m i j V
    hV = vert P Q R (InBox m i j) hP hQ hR V (pick-mem (lab s P) (lab s Q) P Q R)
    w1 : Σ (QExpr × QExpr) (λ W → InBox m i j W × qle (d1 s W) qzero)
    w1 = some1 s m i j P Q R hP hQ hR (fst (snd fp))
    w2 : Σ (QExpr × QExpr) (λ W → InBox m i j W × qle (d2 s W) qzero)
    w2 = some2 s m i j P Q R hP hQ hR (snd (snd fp))
    W1 : QExpr × QExpr
    W1 = fst w1
    W2 : QExpr × QExpr
    W2 = fst w2
    e1 : qle (d1 s W1) qzero
    e1 = snd (snd w1)
    e2 : qle (d2 s W2) qzero
    e2 = snd (snd w2)
    o1 : qle (qsub (d1 s V) (d1 s W1)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o1 = fst (fst (osc s k' m i j hm V W1 hV (fst (snd w1))))
    o2 : qle (qsub (d2 s V) (d2 s W2)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o2 = fst (snd (osc s k' m i j hm V W2 hV (fst (snd w2))))

  -- The nearly fixed point from the cell (I, J).
  pickCell : ℕ → ℕ → ℕ → ℕ → QExpr × QExpr
  pickCell s m I J = if Grid.fullLo (Lg s m) I J
    then pickv (lab s (gp m I , gp m J)) (lab s (gp m (suc I) , gp m J)) (gp m I , gp m J) (gp m (suc I) , gp m J) (gp m (suc I) , gp m (suc J))
    else pickv (lab s (gp m I , gp m J)) (lab s (gp m I , gp m (suc J))) (gp m I , gp m J) (gp m I , gp m (suc J)) (gp m (suc I) , gp m (suc J))

  k3 : ℕ → ℕ
  k3 k = suc (suc (suc k))

  mK : ℕ → ℕ
  mK k = k3 k + ω (k3 k)

  fI : ℕ → ℕ
  fI k = Grid.findI (Lg (suc (suc k)) (mK k)) (2 ^ mK k)
  fJ : ℕ → ℕ
  fJ k = Grid.findJ (Lg (suc (suc k)) (mK k)) (2 ^ mK k)

  -- The approximate fixed point, computed.
  afp : ℕ → QExpr × QExpr
  afp k = pickCell (suc (suc k)) (mK k) (fI k) (fJ k)

  -- A cell (I, J) of the grid with a fully labelled triangle gives a nearly fixed point.
  cell-near : (s k' m I J : ℕ) → qle (qeps m) (qeps (ω k')) → suc I ≤ 2 ^ m → suc J ≤ 2 ^ m →
    (Grid.fullLo (Lg s m) I J ≡ true) ⊎ (Grid.fullUp (Lg s m) I J ≡ true) → Near s k' m I J (pickCell s m I J)
  cell-near s k' m I J hm hI hJ hf = selP (Near s k' m I J) (Grid.fullLo (Lg s m) I J)
      (pickv (lab s (gp m I , gp m J)) (lab s (gp m (suc I) , gp m J))
        (gp m I , gp m J) (gp m (suc I) , gp m J) (gp m (suc I) , gp m (suc J)))
      (pickv (lab s (gp m I , gp m J)) (lab s (gp m I , gp m (suc J)))
        (gp m I , gp m J) (gp m I , gp m (suc J)) (gp m (suc I) , gp m (suc J)))
      (λ e → tri-near s k' m I J hm (gp m I , gp m J) (gp m (suc I) , gp m J) (gp m (suc I) , gp m (suc J)) hP hQ hR e)
      (λ e → tri-near s k' m I J hm (gp m I , gp m J) (gp m I , gp m (suc J)) (gp m (suc I) , gp m (suc J)) hP hQ' hR (up e))
    where
    up : Grid.fullLo (Lg s m) I J ≡ false → Grid.fullUp (Lg s m) I J ≡ true
    up e = orUp (Grid.fullLo (Lg s m) I J) (Grid.fullUp (Lg s m) I J) hf e
    box : (a b : ℕ) → a ≤ 2 ^ m → b ≤ 2 ^ m → a ≤ suc I → I ≤ a → b ≤ suc J → J ≤ b → InBox m I J (gp m a , gp m b)
    box a b ha hb a1 a2 b1 b2 = gp-mono m I a a2 , gp-mono m a (suc I) a1 , gp-mono m J b b2 , gp-mono m b (suc J) b1 ,
      gp-unit m a ha , gp-unit m b hb
    hP : InBox m I J (gp m I , gp m J)
    hP = box I J (≤-pred hI) (≤-pred hJ) ≤-suc ≤-refl ≤-suc ≤-refl
    hQ : InBox m I J (gp m (suc I) , gp m J)
    hQ = box (suc I) J hI (≤-pred hJ) ≤-refl ≤-suc ≤-suc ≤-refl
    hQ' : InBox m I J (gp m I , gp m (suc J))
    hQ' = box I (suc J) (≤-pred hI) hJ ≤-suc ≤-refl ≤-refl ≤-suc
    hR : InBox m I J (gp m (suc I) , gp m (suc J))
    hR = box (suc I) (suc J) hI hJ ≤-refl ≤-suc ≤-refl ≤-suc

  afp-near : ((x y : QExpr) → inUnit x → inUnit y → inUnit (f1 x y) × inUnit (f2 x y)) → (k : ℕ) →
    Near (suc (suc k)) (k3 k) (mK k) (fI k) (fJ k) (afp k)
  afp-near hmap k = cell-near (suc (suc k)) (k3 k) (mK k) (fI k) (fJ k)
      (rc-qeps-anti {ω (k3 k)} {mK k} (≤-+-l (k3 k) (ω (k3 k))))
      (fst sp) (fst (snd sp)) (snd (snd sp))
    where
    sp = Grid.sperner (Lg (suc (suc k)) (mK k)) (boundary hmap (suc (suc k)) (mK k))

  -- Brouwer on the square, approximately: the computed rational point afp k is moved by ≤ ε_k in each coordinate.
  brouwer2 : ((x y : QExpr) → inUnit x → inUnit y → inUnit (f1 x y) × inUnit (f2 x y)) → (k : ℕ) →
    inUnit (fst (afp k)) × inUnit (snd (afp k)) ×
    qclose (f1 (fst (afp k)) (snd (afp k))) (fst (afp k)) (qeps k) ×
    qclose (f2 (fst (afp k)) (snd (afp k))) (snd (afp k)) (qeps k)
  brouwer2 hmap k = x1 , x2 ,
    unshrink A1 X e e1 eta (qeps k) a1 a2 (qmul-nonneg e A1 (qeps-nonneg (suc (suc k))) (fst p))
      (qmul-le-mul-of-nonneg A1 qone e (snd p) (qeps-nonneg (suc (suc k)))) (qeps-succ-add (suc (suc k))) (fst t) (snd t) ,
    unshrink A2 Y e e1 eta (qeps k) b1 b2 (qmul-nonneg e A2 (qeps-nonneg (suc (suc k))) (fst q))
      (qmul-le-mul-of-nonneg A2 qone e (snd q) (qeps-nonneg (suc (suc k)))) (qeps-succ-add (suc (suc k))) (fst t) (snd t)
    where
    nr : Near (suc (suc k)) (k3 k) (mK k) (fI k) (fJ k) (afp k)
    nr = afp-near hmap k
    X Y A1 A2 e e1 eta : QExpr
    X = fst (afp k)
    Y = snd (afp k)
    A1 = f1 X Y
    A2 = f2 X Y
    e = qeps (suc (suc k))
    e1 = qeps (k3 k)
    eta = qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))
    x1 : inUnit (fst (afp k))
    x1 = fst (snd (snd (snd (snd (fst nr)))))
    x2 : inUnit (snd (afp k))
    x2 = snd (snd (snd (snd (snd (fst nr)))))
    a1 : qle qzero (d1 (suc (suc k)) (afp k))
    a1 = fst (snd nr)
    a2 : qle (d1 (suc (suc k)) (afp k)) eta
    a2 = fst (snd (snd nr))
    b1 : qle qzero (d2 (suc (suc k)) (afp k))
    b1 = fst (snd (snd (snd nr)))
    b2 : qle (d2 (suc (suc k)) (afp k)) eta
    b2 = snd (snd (snd (snd nr)))
    p : inUnit (f1 (fst (afp k)) (snd (afp k)))
    p = fst (hmap X Y x1 x2)
    q : inUnit (f2 (fst (afp k)) (snd (afp k)))
    q = snd (hmap X Y x1 x2)
    t : qle (qadd (qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))) (qeps (k3 k))) (qeps k) × qle (qeps (k3 k)) (qeps k)
    t = total-eps k (qeps (mK k)) (qeps-le-add (k3 k) (ω (k3 k)))
