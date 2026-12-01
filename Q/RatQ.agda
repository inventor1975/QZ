-- Q.RatQ — the kernel's ordered field Q.OF BUILT on canonical rationals, and it COMPUTES. Twin of research/qz/QOF.lean
-- Part C (Logik2, 2026-11-28). qOF : OF QC (QC from Q.Canon: Agda's ≡ on QC is the number's equality). Every law is
-- carried over from VR's laws on pre-rationals: ring steps by VR's normaliser on qcr, linear steps by `lin`
-- certificates on qocr (written by tools/gen/agdagen.py). qEq and qle reduce to intEq / intLe of products, which are
-- not injective, so implicit arguments cannot be read off them: here they are wrapped in records (_≈_, _≼_) whose
-- arguments CAN be inferred (MEASURED: without the wrappers, elaboration ran out of memory at 8 GB).
-- Plus qOF-nontrivial (0 ≠ 1), decEqC, cinv / cmul-inv, cmn / cmx with QZ8's MinMax laws, and examples checked by
-- evaluation. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.RatQ where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qmul-nonneg)
open import VR.Numbers.Ordered using (qocr)
open import Q.OF using (OF)
open import Q.Canon

open CRN qcr using (eq-of-normC)
open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

E : List QExpr → ℕ → QExpr
E = envOf qzero

-- ── qEq and qle in records: their arguments can be inferred ──
record _≈_ (x y : QExpr) : Set where
  constructor w≈
  field u≈ : qEq x y
open _≈_

record _≼_ (x y : QExpr) : Set where
  constructor w≼
  field u≼ : qle x y
open _≼_

infixr 5 _∙_
_∙_ : {x y z : QExpr} → x ≈ y → y ≈ z → x ≈ z
_∙_ {x} {y} {z} (w≈ p) (w≈ q) = w≈ (qEq-trans x y z p q)

sy : {x y : QExpr} → x ≈ y → y ≈ x
sy {x} {y} (w≈ p) = w≈ (qEq-symm x y p)

rf : (x : QExpr) → x ≈ x
rf x = w≈ (qEq-refl x)

resp : {x x' y y' : QExpr} → x ≈ x' → y ≈ y' → x ≼ y → x' ≼ y'
resp {x} {x'} {y} {y'} (w≈ p) (w≈ q) (w≼ h) = w≼ (qle-respects x x' y y' p q h)

addR : {x x' y y' : QExpr} → x ≈ x' → y ≈ y' → qadd x y ≈ qadd x' y'
addR {x} {x'} {y} {y'} (w≈ p) (w≈ q) = w≈ (qadd-respects x x' y y' p q)

mulR : {x x' y y' : QExpr} → x ≈ x' → y ≈ y' → qmul x y ≈ qmul x' y'
mulR {x} {x'} {y} {y'} (w≈ p) (w≈ q) = w≈ (qmul-respects x x' y y' p q)

negR : {x x' : QExpr} → x ≈ x' → qneg x ≈ qneg x'
negR {x} {x'} (w≈ p) = w≈ (qneg-respects x x' p)

lrefl : (x : QExpr) → x ≼ x
lrefl x = w≼ (qle-refl x)

ltrans : {x y z : QExpr} → x ≼ y → y ≼ z → x ≼ z
ltrans {x} {y} {z} (w≼ p) (w≼ q) = w≼ (qle-trans x y z p q)

antis : {x y : QExpr} → x ≼ y → y ≼ x → x ≈ y
antis {x} {y} (w≼ p) (w≼ q) = w≈ (qle-antisymm x y p q)

nonnegM : {a b : QExpr} → qzero ≼ a → qzero ≼ b → qzero ≼ qmul a b
nonnegM {a} {b} (w≼ p) (w≼ q) = w≼ (qmul-nonneg a b p q)

total : (x y : QExpr) → (x ≼ y) ⊎ (y ≼ x)
total x y with qle-total x y
... | inl h = inl (w≼ h)
... | inr h = inr (w≼ h)

vC : (x : QExpr) → val (mk' x) ≈ x
vC x = w≈ (valC x)

nonpos-of-not : (x : QExpr) → ¬ (qzero ≼ x) → x ≼ qzero
nonpos-of-not x n with total qzero x
... | inl h = ⊥-elim (n h)
... | inr h = h

-- ── |x| by the decided sign ──
ab : (x : QExpr) → Dec (qle qzero x) → QExpr
ab x (yes _) = x
ab x (no _) = qneg x

qabs : QExpr → QExpr
qabs x = ab x (qle-dec qzero x)

qabs-pos : (x : QExpr) → qzero ≼ x → qabs x ≈ x
qabs-pos x h = go (qle-dec qzero x)
  where
  go : (d : Dec (qle qzero x)) → ab x d ≈ x
  go (yes _) = rf x
  go (no n) = ⊥-elim (n (u≼ h))

qabs-cases : (x : QExpr) → (qabs x ≈ x) ⊎ (qabs x ≈ qneg x)
qabs-cases x = go (qle-dec qzero x)
  where
  go : (d : Dec (qle qzero x)) → (ab x d ≈ x) ⊎ (ab x d ≈ qneg x)
  go (yes _) = inl (rf x)
  go (no _) = inr (rf (qneg x))

qabs-nonneg : (x : QExpr) → qzero ≼ qabs x
qabs-nonneg x = go (qle-dec qzero x)
  where
  go : (d : Dec (qle qzero x)) → qzero ≼ ab x d
  go (yes h) = w≼ h
  go (no n) = w≼ (lin (E ((x) ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((u≼ (nonpos-of-not x (λ k → n (u≼ k)))) , tt) refl)

le-qabs : (x : QExpr) → x ≼ qabs x
le-qabs x = go (qle-dec qzero x)
  where
  go : (d : Dec (qle qzero x)) → x ≼ ab x d
  go (yes h) = lrefl x
  go (no n) = w≼ (lin (E ((x) ∷ [])) (((atom 0) , pzero) ∷ []) (2 ∷ []) 0 0 (atom 0) (pneg (atom 0)) ((u≼ (nonpos-of-not x (λ k → n (u≼ k)))) , tt) refl)

neg-le-qabs : (x : QExpr) → qneg x ≼ qabs x
neg-le-qabs x = go (qle-dec qzero x)
  where
  go : (d : Dec (qle qzero x)) → qneg x ≼ ab x d
  go (yes h) = w≼ (lin (E ((x) ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 0)) (atom 0) ((h) , tt) refl)
  go (no n) = lrefl (qneg x)

-- |x| is the larger of x, −x
qabs-eq-of : (x u : QExpr) → x ≼ u → qneg x ≼ u → (u ≈ x) ⊎ (u ≈ qneg x) → qabs x ≈ u
qabs-eq-of x u h1 h2 (inl e) with qabs-cases x
... | inl e' = e' ∙ sy e
... | inr e' = antis (resp (sy e') (rf u) h2) (resp (sy e) (rf (qabs x)) (le-qabs x))
qabs-eq-of x u h1 h2 (inr e) with qabs-cases x
... | inl e' = antis (resp (sy e') (rf u) h1) (resp (sy e) (rf (qabs x)) (neg-le-qabs x))
... | inr e' = e' ∙ sy e

qabs-respects : {x y : QExpr} → x ≈ y → qabs x ≈ qabs y
qabs-respects {x} {y} h = qabs-eq-of x (qabs y) (resp (sy h) (rf (qabs y)) (le-qabs y)) (resp (negR (sy h)) (rf (qabs y)) (neg-le-qabs y)) cs
  where
  cs : (qabs y ≈ x) ⊎ (qabs y ≈ qneg x)
  cs with qabs-cases y
  ... | inl e = inl (e ∙ sy h)
  ... | inr e = inr (e ∙ negR (sy h))

qabs-neg-eq : (x : QExpr) → qabs (qneg x) ≈ qabs x
qabs-neg-eq x = qabs-eq-of (qneg x) (qabs x) (neg-le-qabs x) (resp (sy (w≈ (eq-of-normC (E ((x) ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl))) (rf (qabs x)) (le-qabs x)) cs
  where
  cs : (qabs x ≈ qneg x) ⊎ (qabs x ≈ qneg (qneg x))
  cs with qabs-cases x
  ... | inl e = inr (e ∙ w≈ (eq-of-normC (E ((x) ∷ [])) (atom 0) (pneg (pneg (atom 0))) refl))
  ... | inr e = inl e

qabs-mul : (x y : QExpr) → qabs (qmul x y) ≈ qmul (qabs x) (qabs y)
qabs-mul x y = qabs-eq-of (qmul x y) U p1 p2 p3
  where
  U = qmul (qabs x) (qabs y)
  ax = qabs-nonneg x
  ay = qabs-nonneg y
  p : qzero ≼ U
  p = nonnegM ax ay
  p1 : qmul x y ≼ U
  p1 with qabs-cases x | qabs-cases y
  ... | inl ex | inl ey = resp (rf (qmul x y)) (sy (mulR ex ey)) (lrefl (qmul x y))
  ... | inl ex | inr ey = w≼ (lin (E ((qmul x y) ∷ (U) ∷ [])) ((pzero , (pneg (atom 0))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 1) ((u≼ n') , (u≼ p) , tt) refl)
    where
    n' : qzero ≼ qneg (qmul x y)
    n' = resp (rf qzero) (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (atom 0) (pneg (atom 1))) (pneg (pmul (atom 0) (atom 1))) refl)) (nonnegM (resp (rf qzero) ex ax) (resp (rf qzero) ey ay))
  ... | inr ex | inl ey = w≼ (lin (E ((qmul x y) ∷ (U) ∷ [])) ((pzero , (pneg (atom 0))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 1) ((u≼ n') , (u≼ p) , tt) refl)
    where
    n' : qzero ≼ qneg (qmul x y)
    n' = resp (rf qzero) (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl)) (nonnegM (resp (rf qzero) ex ax) (resp (rf qzero) ey ay))
  ... | inr ex | inr ey = resp (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl)) (sy (mulR ex ey)) (lrefl (qmul (qneg x) (qneg y)))
  p2 : qneg (qmul x y) ≼ U
  p2 with qabs-cases x | qabs-cases y
  ... | inl ex | inl ey = w≼ (lin (E ((qmul x y) ∷ (U) ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 0)) (atom 1) ((u≼ n) , (u≼ p) , tt) refl)
    where
    n : qzero ≼ qmul x y
    n = nonnegM (resp (rf qzero) ex ax) (resp (rf qzero) ey ay)
  ... | inl ex | inr ey = resp (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (atom 0) (pneg (atom 1))) (pneg (pmul (atom 0) (atom 1))) refl)) (sy (mulR ex ey)) (lrefl (qmul x (qneg y)))
  ... | inr ex | inl ey = resp (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl)) (sy (mulR ex ey)) (lrefl (qmul (qneg x) y))
  ... | inr ex | inr ey = w≼ (lin (E ((qmul x y) ∷ (U) ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (atom 0)) (atom 1) ((u≼ n) , (u≼ p) , tt) refl)
    where
    n : qzero ≼ qmul x y
    n = resp (rf qzero) (w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl)) (nonnegM (resp (rf qzero) ex ax) (resp (rf qzero) ey ay))
  p3 : (U ≈ qmul x y) ⊎ (U ≈ qneg (qmul x y))
  p3 with qabs-cases x | qabs-cases y
  ... | inl ex | inl ey = inl (mulR ex ey)
  ... | inl ex | inr ey = inr (mulR ex ey ∙ w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (atom 0) (pneg (atom 1))) (pneg (pmul (atom 0) (atom 1))) refl))
  ... | inr ex | inl ey = inr (mulR ex ey ∙ w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl))
  ... | inr ex | inr ey = inl (mulR ex ey ∙ w≈ (eq-of-normC (E ((x) ∷ (y) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl))

-- ═══ the carrier's operations ═══
czero cone : QC
czero = mk' qzero
cone = mk' qone

cadd cmul : QC → QC → QC
cadd a b = mk' (qadd (val a) (val b))
cmul a b = mk' (qmul (val a) (val b))

cneg cabs : QC → QC
cneg a = mk' (qneg (val a))
cabs a = mk' (qabs (val a))

cle : QC → QC → Set
cle a b = val a ≼ val b

ceqW : {x y : QExpr} → x ≈ y → mk' x ≡ mk' y
ceqW (w≈ h) = ceq h

eqW : {a b : QC} → val a ≈ val b → a ≡ b
eqW (w≈ h) = eqC h

valW : {a b : QC} → a ≡ b → val a ≈ val b
valW h = w≈ (valE h)

zle : (a : QC) → cle czero a → qzero ≼ val a
zle a h = resp (vC qzero) (rf (val a)) h

lez : (a : QC) → cle a czero → val a ≼ qzero
lez a h = resp (rf (val a)) (vC qzero) h

-- a nonzero factor cancels: a ≠ 0, a·b ≈ 0 → b ≈ 0
mul-zero-right : (a b : QExpr) → ¬ qEq a qzero → qmul a b ≈ qzero → b ≈ qzero
mul-zero-right a b ha hq = w≈ (eq-of-normC (E ((b) ∷ [])) (atom 0) (pmul pone (atom 0)) refl) ∙ (mulR (sy (w≈ {qmul a (qinv' a)} {qone} (qmul-inv'-cancel a ha))) (rf b) ∙ (w≈ (eq-of-normC (E ((a) ∷ (qinv' a) ∷ (b) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl) ∙
  (mulR (rf (qinv' a)) hq ∙ w≈ (eq-of-normC (E ((qinv' a) ∷ [])) (pmul (atom 0) pzero) pzero refl))))

-- THE KERNEL'S ORDERED FIELD, BUILT: canonical fractions over VR's pre-rationals
c-add-comm : (a b : QC) → cadd a b ≡ cadd b a
c-add-comm a b = ceqW {qadd (val a) (val b)} {qadd (val b) (val a)} (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ [])) (padd (atom 0) (atom 1)) (padd (atom 1) (atom 0)) refl))

c-add-assoc : (a b c : QC) → cadd (cadd a b) c ≡ cadd a (cadd b c)
c-add-assoc a b c = ceqW {qadd (val (cadd a b)) (val c)} {qadd (val a) (val (cadd b c))} (addR (vC (qadd (val a) (val b))) (rf (val c)) ∙ (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ (val c) ∷ [])) (padd (padd (atom 0) (atom 1)) (atom 2)) (padd (atom 0) (padd (atom 1) (atom 2))) refl) ∙ addR (rf (val a)) (sy (vC (qadd (val b) (val c))))))

c-add-zero : (a : QC) → cadd a czero ≡ a
c-add-zero a = trans (ceqW {qadd (val a) (val czero)} {val a} (addR (rf (val a)) (vC qzero) ∙ w≈ (eq-of-normC (E ((val a) ∷ [])) (padd (atom 0) pzero) (atom 0) refl))) (selfC a)

c-add-neg : (a : QC) → cadd a (cneg a) ≡ czero
c-add-neg a = ceqW {qadd (val a) (val (cneg a))} {qzero} (addR (rf (val a)) (vC (qneg (val a))) ∙ w≈ (eq-of-normC (E ((val a) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl))

c-mul-comm : (a b : QC) → cmul a b ≡ cmul b a
c-mul-comm a b = ceqW {qmul (val a) (val b)} {qmul (val b) (val a)} (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ [])) (pmul (atom 0) (atom 1)) (pmul (atom 1) (atom 0)) refl))

c-mul-assoc : (a b c : QC) → cmul (cmul a b) c ≡ cmul a (cmul b c)
c-mul-assoc a b c = ceqW {qmul (val (cmul a b)) (val c)} {qmul (val a) (val (cmul b c))} (mulR (vC (qmul (val a) (val b))) (rf (val c)) ∙ (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ (val c) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 0) (pmul (atom 1) (atom 2))) refl) ∙ mulR (rf (val a)) (sy (vC (qmul (val b) (val c))))))

c-mul-one : (a : QC) → cmul a cone ≡ a
c-mul-one a = trans (ceqW {qmul (val a) (val cone)} {val a} (mulR (rf (val a)) (vC qone) ∙ w≈ (eq-of-normC (E ((val a) ∷ [])) (pmul (atom 0) pone) (atom 0) refl))) (selfC a)

c-mul-zero : (a : QC) → cmul a czero ≡ czero
c-mul-zero a = ceqW {qmul (val a) (val czero)} {qzero} (mulR (rf (val a)) (vC qzero) ∙ w≈ (eq-of-normC (E ((val a) ∷ [])) (pmul (atom 0) pzero) pzero refl))

c-mul-add : (a b c : QC) → cmul a (cadd b c) ≡ cadd (cmul a b) (cmul a c)
c-mul-add a b c = ceqW {qmul (val a) (val (cadd b c))} {qadd (val (cmul a b)) (val (cmul a c))} (mulR (rf (val a)) (vC (qadd (val b) (val c))) ∙ (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ (val c) ∷ [])) (pmul (atom 0) (padd (atom 1) (atom 2))) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) refl) ∙ addR (sy (vC (qmul (val a) (val b)))) (sy (vC (qmul (val a) (val c))))))

c-neg-mul : (a b : QC) → cmul (cneg a) b ≡ cneg (cmul a b)
c-neg-mul a b = ceqW {qmul (val (cneg a)) (val b)} {qneg (val (cmul a b))} (mulR (vC (qneg (val a))) (rf (val b)) ∙ (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl) ∙ negR (sy (vC (qmul (val a) (val b))))))

c-neg-neg : (a : QC) → cneg (cneg a) ≡ a
c-neg-neg a = trans (ceqW {qneg (val (cneg a))} {val a} (negR (vC (qneg (val a))) ∙ w≈ (eq-of-normC (E ((val a) ∷ [])) (pneg (pneg (atom 0))) (atom 0) refl))) (selfC a)

c-add-le-add : {a b c d : QC} → cle a b → cle c d → cle (cadd a c) (cadd b d)
c-add-le-add {a} {b} {c} {d} h1 h2 = resp (sy (vC (qadd (val a) (val c)))) (sy (vC (qadd (val b) (val d))))
      (w≼ (lin (E ((val a) ∷ (val b) ∷ (val c) ∷ (val d) ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 2) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3)) ((u≼ h1) , (u≼ h2) , tt) refl))

c-mul-nonneg : {a b : QC} → cle czero a → cle czero b → cle czero (cmul a b)
c-mul-nonneg {a} {b} ha hb = resp (sy (vC qzero)) (sy (vC (qmul (val a) (val b)))) (nonnegM (zle a ha) (zle b hb))

c-sq-nonneg : (a : QC) → cle czero (cmul a a)
c-sq-nonneg a = resp (sy (vC qzero)) (sy (vC (qmul (val a) (val a)))) (w≼ {qzero} {qmul (val a) (val a)} (qmul-self-nonneg (val a)))

c-abs-mul : (a b : QC) → cabs (cmul a b) ≡ cmul (cabs a) (cabs b)
c-abs-mul a b = ceqW {qabs (val (cmul a b))} {qmul (val (cabs a)) (val (cabs b))} (qabs-respects (vC (qmul (val a) (val b))) ∙ (qabs-mul (val a) (val b) ∙ mulR (sy (vC (qabs (val a)))) (sy (vC (qabs (val b))))))

c-abs-zero : cabs czero ≡ czero
c-abs-zero = ceqW {qabs (val czero)} {qzero} (qabs-respects (vC qzero) ∙ qabs-pos qzero (lrefl qzero))

c-abs-nonneg : (a : QC) → cle czero (cabs a)
c-abs-nonneg a = resp (sy (vC qzero)) (sy (vC (qabs (val a)))) (qabs-nonneg (val a))

c-abs-of-nonneg : {a : QC} → cle czero a → cabs a ≡ a
c-abs-of-nonneg {a} h = trans (ceqW {qabs (val a)} {val a} (qabs-pos (val a) (zle a h))) (selfC a)

c-abs-neg : (a : QC) → cabs (cneg a) ≡ cabs a
c-abs-neg a = ceqW {qabs (val (cneg a))} {qabs (val a)} (qabs-respects (vC (qneg (val a))) ∙ qabs-neg-eq (val a))

mlml : (a b c : QC) → cle czero c → cle a b → cle (cmul c a) (cmul c b)
mlml a b c hc h = resp (sy (vC (qmul (val c) (val a)))) (sy (vC (qmul (val c) (val b))))
    (w≼ (lin (E ((qmul (val c) (val a)) ∷ (qmul (val c) (val b)) ∷ [])) ((pzero , (padd (atom 1) (pneg (atom 0)))) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((u≼ m') , tt) refl))
  where
  hd : qzero ≼ qadd (val b) (qneg (val a))
  hd = w≼ (lin (E ((val a) ∷ (val b) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((u≼ h) , tt) refl)
  m' : qzero ≼ qadd (qmul (val c) (val b)) (qneg (qmul (val c) (val a)))
  m' = resp (rf qzero) (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ (val c) ∷ [])) (pmul (atom 2) (padd (atom 1) (pneg (atom 0)))) (padd (pmul (atom 2) (atom 1)) (pneg (pmul (atom 2) (atom 0)))) refl)) (nonnegM (zle c hc) hd)
npm : (a b : QC) → cle a czero → cle czero b → cle (cmul a b) czero
npm a b ha hb = resp (sy (vC (qmul (val a) (val b)))) (sy (vC qzero)) (w≼ (lin (E ((qmul (val a) (val b)) ∷ [])) ((pzero , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) pzero ((u≼ m') , tt) refl))
  where
  na : qzero ≼ qneg (val a)
  na = w≼ (lin (E ((val a) ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((u≼ (lez a ha)) , tt) refl)
  m' : qzero ≼ qneg (qmul (val a) (val b))
  m' = resp (rf qzero) (w≈ (eq-of-normC (E ((val a) ∷ (val b) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl)) (nonnegM na (zle b hb))
lod : (a b : QC) → cle (cadd a a) (cadd b b) → cle a b
lod a b h = w≼ (lin (E ((val a) ∷ (val b) ∷ [])) (((padd (atom 0) (atom 0)) , (padd (atom 1) (atom 1))) ∷ []) (1 ∷ []) 1 0 (atom 0) (atom 1) ((u≼ (resp (vC (qadd (val a) (val a))) (vC (qadd (val b) (val b))) h)) , tt) refl)
mez : (a b : QC) → cmul a b ≡ czero → (a ≡ czero) ⊎ (b ≡ czero)
mez a b h = go (qEq-dec (val a) qzero) (qEq-dec (val b) qzero)
  where
  go : Dec (qEq (val a) qzero) → Dec (qEq (val b) qzero) → (a ≡ czero) ⊎ (b ≡ czero)
  go (yes ha) _ = inl (eqW (w≈ {val a} {qzero} ha ∙ sy (vC qzero)))
  go (no ha) (yes hb) = inr (eqW (w≈ {val b} {qzero} hb ∙ sy (vC qzero)))
  go (no ha) (no hb) = ⊥-elim (hb (u≈ (mul-zero-right (val a) (val b) ha (sy (vC (qmul (val a) (val b))) ∙ (valW h ∙ vC qzero)))))

aadd : (a b : QC) → cle (cabs (cadd a b)) (cadd (cabs a) (cabs b))
aadd a b = resp (sy e1) (sy e2) core
  where
  e1 : val (cabs (cadd a b)) ≈ qabs (qadd (val a) (val b))
  e1 = vC (qabs (val (cadd a b))) ∙ qabs-respects (vC (qadd (val a) (val b)))
  e2 : val (cadd (cabs a) (cabs b)) ≈ qadd (qabs (val a)) (qabs (val b))
  e2 = vC (qadd (val (cabs a)) (val (cabs b))) ∙ addR (vC (qabs (val a))) (vC (qabs (val b)))
  la = le-qabs (val a)
  lb = le-qabs (val b)
  na = neg-le-qabs (val a)
  nb = neg-le-qabs (val b)
  core : qabs (qadd (val a) (val b)) ≼ qadd (qabs (val a)) (qabs (val b))
  core with qabs-cases (qadd (val a) (val b))
  ... | inl e = w≼ (lin (E ((qabs (qadd (val a) (val b))) ∷ (val a) ∷ (val b) ∷ (qabs (val a)) ∷ (qabs (val b)) ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ ((atom 1) , (atom 3)) ∷ ((atom 2) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 3) (atom 4)) ((u≼ (resp (sy e) (rf (qadd (val a) (val b))) (lrefl (qadd (val a) (val b))))) , (u≼ la) , (u≼ lb) , tt) refl)
  ... | inr e = w≼ (lin (E ((qabs (qadd (val a) (val b))) ∷ (val a) ∷ (val b) ∷ (qabs (val a)) ∷ (qabs (val b)) ∷ [])) (((atom 0) , (pneg (padd (atom 1) (atom 2)))) ∷ ((pneg (atom 1)) , (atom 3)) ∷ ((pneg (atom 2)) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 3) (atom 4)) ((u≼ (resp (sy e) (rf (qneg (qadd (val a) (val b)))) (lrefl (qneg (qadd (val a) (val b)))))) , (u≼ na) , (u≼ nb) , tt) refl)


qOF : OF QC
qOF = record
  { zer = czero ; one = cone ; add = cadd ; mul = cmul ; neg = cneg ; le = cle
  ; add-comm = c-add-comm
  ; add-assoc = c-add-assoc
  ; add-zero = c-add-zero
  ; add-neg = c-add-neg
  ; mul-comm = c-mul-comm
  ; mul-assoc = c-mul-assoc
  ; mul-one = c-mul-one
  ; mul-zero = c-mul-zero
  ; mul-add = c-mul-add
  ; neg-mul = c-neg-mul
  ; neg-neg = c-neg-neg
  ; le-refl = λ a → lrefl (val a)
  ; le-trans = ltrans
  ; add-le-add = λ {a} {b} {c} {d} → c-add-le-add {a} {b} {c} {d}
  ; mul-le-mul-left = λ {a} {b} {c} hc h → mlml a b c hc h
  ; mul-nonneg = λ {a} {b} → c-mul-nonneg {a} {b}
  ; sq-nonneg = c-sq-nonneg
  ; nonpos-mul = λ {a} {b} ha hb → npm a b ha hb
  ; le-of-double = λ {a} {b} h → lod a b h
  ; le-total = λ a b → total (val a) (val b)
  ; le-antisymm = λ h1 h2 → eqW (antis h1 h2)
  ; mul-eq-zero = λ {a} {b} h → mez a b h
  ; abs = cabs
  ; abs-mul = c-abs-mul
  ; abs-add = λ a b → aadd a b
  ; abs-zero = c-abs-zero
  ; abs-nonneg = c-abs-nonneg
  ; abs-of-nonneg = λ {a} → c-abs-of-nonneg {a}
  ; abs-neg = c-abs-neg
  }

-- NONTRIVIAL: 0 ≠ 1 (the laws of OF alone admit a one-element type)
qOF-nontrivial : ¬ (czero ≡ cone)
qOF-nontrivial h = n (u≈ (sy (vC qzero) ∙ (valW h ∙ vC qone)))
  where
  n : ¬ qEq qzero qone
  n ()

-- equality is DECIDABLE, by the number's equality
decEqC : (a b : QC) → Dec (a ≡ b)
decEqC a b = go (qEq-dec (val a) (val b))
  where
  go : Dec (qEq (val a) (val b)) → Dec (a ≡ b)
  go (yes h) = yes (eqC h)
  go (no n) = no (λ e → n (valE e))

-- the inverse (not a field of OF)
cinv : QC → QC
cinv a = mk' (qinv' (val a))

cmul-inv : (a : QC) → ¬ (a ≡ czero) → cmul a (cinv a) ≡ cone
cmul-inv a h = ceqW {qmul (val a) (val (cinv a))} {qone} (mulR (rf (val a)) (vC (qinv' (val a))) ∙ w≈ {qmul (val a) (qinv' (val a))} {qone} (qmul-inv'-cancel (val a) ha))
  where
  ha : ¬ qEq (val a) qzero
  ha e = h (eqC (u≈ (w≈ {val a} {qzero} e ∙ sy (vC qzero))))

-- min / max with QZ8's MinMax laws
pickQ : {P : Set} → Dec P → QC → QC → QC
pickQ (yes _) u v = u
pickQ (no _) u v = v

cmn cmx : QC → QC → QC
cmn x y = pickQ (qle-dec (val x) (val y)) x y
cmx x y = pickQ (qle-dec (val x) (val y)) y x

le-mn : {a x y : QC} → cle a x → cle a y → cle a (cmn x y)
le-mn {a} {x} {y} h1 h2 = go (qle-dec (val x) (val y))
  where
  go : (d : Dec (qle (val x) (val y))) → cle a (pickQ d x y)
  go (yes _) = h1
  go (no _) = h2

mx-le : {a x y : QC} → cle x a → cle y a → cle (cmx x y) a
mx-le {a} {x} {y} h1 h2 = go (qle-dec (val x) (val y))
  where
  go : (d : Dec (qle (val x) (val y))) → cle (pickQ d y x) a
  go (yes _) = h2
  go (no _) = h1

-- a number ±k/(d+1)
frac : ℕ → Bool → ℕ → QC
frac k neg d = mk' (toQ (d , k , not neg))

-- IT COMPUTES: examples checked by evaluation (the representative's search unfolded here only)
opaque
  unfolding normI mk'

  -- 1/2 + (1/3)·(−3/4) = 1/4
  ex-add : cadd (frac 1 false 1) (cmul (frac 1 false 2) (frac 3 true 3)) ≡ frac 1 false 3
  ex-add = refl

  -- (2/3)·(2/3)⁻¹ = 1
  ex-inv : cmul (frac 2 false 2) (cinv (frac 2 false 2)) ≡ cone
  ex-inv = refl

  -- 1/3 + 1/3 ≠ 1/2 (the representatives differ, read by eqItem)
  ex-ne : ¬ (cadd (frac 1 false 2) (frac 1 false 2) ≡ frac 1 false 1)
  ex-ne e = f≢t (trans (sym b) (trans (cong g e) (eqItem-refl (fst (frac 1 false 1)))))
    where
    g : QC → Bool
    g c = eqItem (fst c) (fst (frac 1 false 1))
    b : g (cadd (frac 1 false 2) (frac 1 false 2)) ≡ false
    b = refl
    f≢t : false ≡ true → ⊥
    f≢t ()
