-- Q.QZ25 — the order of Q(√2), decided ON INTEGERS. Twin of ../ZTL/lean/QZ25.lean (Logik1, 2026-11-29). zi-le /
-- zi-le-rev: the order of Q.QZ18's integers is the order of their images in any ordered field (back where 1 ≠ 0);
-- posZB: p + q·√2 ≥ 0 as a computation, the two ways of Q.Ext2.Pos on integers ((p ≥ 0 and p² ≥ 2q²) or (q ≥ 0 and
-- p² ≤ 2q²)); pos-z / npos-z: it says exactly what Pos says of (zi p , zi q); h-pair: the data pair (p, q) of
-- Q.QZ21.ext over F[√2] with the root (0 , 1) IS the element (zi p , zi q); R2.le-z / R2.not-le-z for Q.QZ21R2.zr2.
-- (MEASURED 2026-11-29 in Lean: a CHSH certificate with 6·√2 against 6 was stopped at 240 s through r2le; through
-- this order 6.3 s.) --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ25 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; subst)
open import Agda.Builtin.Nat using (_+_)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Born using (NoDup; le-subst)
open import Q.GS using (Inv)
open import Q.Ext2 using (E2)
import Q.Ext2
import Q.QZ18 as Z18
open Z18 using (Z2; zeq; zsub; zmul)
import Q.QZ20 as Z20
open Z20 using (zle; zleB; zleB-sound; leb)
import Q.QZ21 as Z21

-- ═══ natural numbers and Booleans ═══
le-dest : {m n : ℕ} → m ≤ n → Σ ℕ (λ k → n ≡ m + k)
le-dest {zero} {n} z≤n = n , refl
le-dest (s≤s h) = fst (le-dest h) , cong suc (snd (le-dest h))

nle-total : (m n : ℕ) → (m ≤ n) ⊎ (n ≤ m)
nle-total zero n = inl z≤n
nle-total (suc m) zero = inr z≤n
nle-total (suc m) (suc n) = go (nle-total m n)
  where
  go : (m ≤ n) ⊎ (n ≤ m) → (suc m ≤ suc n) ⊎ (suc n ≤ suc m)
  go (inl h) = inl (s≤s h)
  go (inr h) = inr (s≤s h)

leb-complete : {m n : ℕ} → m ≤ n → leb m n ≡ true
leb-complete z≤n = refl
leb-complete (s≤s h) = leb-complete h

zleB-complete : (x y : Z2) → zle x y → zleB x y ≡ true
zleB-complete x y h = leb-complete h

t≢f : true ≡ false → ⊥
t≢f ()

band2 : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
band2 true true _ = refl , refl
band2 true false ()
band2 false _ ()

bor2 : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
bor2 true _ _ = inl refl
bor2 false true _ = inr refl
bor2 false false ()

or-true : (a : Bool) → (a || true) ≡ true
or-true true = refl
or-true false = refl

-- p² − 2q²
zN : Z2 → Z2 → Z2
zN p q = zsub (zmul p p) (zmul (2 , 0) (zmul q q))

-- p + q·√2 ≥ 0, as a computation on integers
posZB : Z2 → Z2 → Bool
posZB p q = (zleB (0 , 0) p && zleB (0 , 0) (zN p q)) || (zleB (0 , 0) q && zleB (zN p q) (0 , 0))

-- the same list, read over another field (NoDup does not look at the field)
nodup-tr : {α β : Set} (F : OF α) (G : OF β) (l : List ℕ) → NoDup F l → NoDup G l
nodup-tr F G [] h = tt
nodup-tr F G (i ∷ l) (ni , h) = ni , nodup-tr F G l h

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  nat : ℕ → α
  nat = Z18.nat F I l hn
  zi : Z2 → α
  zi = Z18.zi F I l hn

  ia : (a b c : α) → add a (neg b) ≡ add (add (add a c) (neg c)) (neg b)
  ia a b c = eq-of-normC (E (a ∷ b ∷ c ∷ [])) (padd (atom 0) (pneg (atom 1)))
    (padd (padd (padd (atom 0) (atom 2)) (pneg (atom 2))) (pneg (atom 1))) refl
  ib : (x1 y2 k x2 : α) → add (add (add (add x1 y2) k) (neg x2)) (neg y2) ≡ add (add x1 (neg x2)) k
  ib x1 y2 k x2 = eq-of-normC (E (x1 ∷ y2 ∷ k ∷ x2 ∷ []))
    (padd (padd (padd (padd (atom 0) (atom 1)) (atom 2)) (pneg (atom 3))) (pneg (atom 1))) (padd (padd (atom 0) (pneg (atom 3))) (atom 2)) refl

  -- THE ORDER OF THE INTEGERS IS CARRIED INTO THE FIELD
  zi-le : (x y : Z2) → zle x y → le (zi x) (zi y)
  zi-le x y h = le-subst F (add-zero (zi x)) (sym ey) (add-le-add (le-refl (zi x)) (Z18.nat-nonneg F I l hn k))
    where
    k : ℕ
    k = fst (le-dest h)
    hk : fst y + snd x ≡ (fst x + snd y) + k
    hk = snd (le-dest h)
    e : add (nat (fst y)) (nat (snd x)) ≡ add (add (nat (fst x)) (nat (snd y))) (nat k)
    e = trans (sym (Z18.nat-add F I l hn (fst y) (snd x)))
      (trans (cong nat hk) (trans (Z18.nat-add F I l hn (fst x + snd y) k)
        (cong (λ t → add t (nat k)) (Z18.nat-add F I l hn (fst x) (snd y)))))
    ey : zi y ≡ add (zi x) (nat k)
    ey = trans (ia (nat (fst y)) (nat (snd y)) (nat (snd x)))
      (trans (cong (λ t → add (add t (neg (nat (snd x)))) (neg (nat (snd y)))) e)
        (ib (nat (fst x)) (nat (snd y)) (nat k) (nat (snd x))))

  -- … and back, where 1 ≠ 0
  zi-le-rev : ¬ (one ≡ zer) → (x y : Z2) → le (zi x) (zi y) → zle x y
  zi-le-rev h1 x y h = go (nle-total (fst x + snd y) (fst y + snd x))
    where
    go : (zle x y) ⊎ (fst y + snd x ≤ fst x + snd y) → zle x y
    go (inl a) = a
    go (inr a) = subst (λ t → fst x + snd y ≤ t) ez ≤-refl
      where
      ez : fst x + snd y ≡ fst y + snd x
      ez = Z18.zi-inj F I l hn h1 {x} {y} (le-antisymm h (zi-le y x a))

  two-is : zi (2 , 0) ≡ Q.Ext2.two F
  two-is = trans (Z18.zi-d0 F I l hn 2) (cong (λ t → add t one) (zero-add one))

  -- the norm of (p , q) is the integer p² − 2q²
  nrm-z : (p q : Z2) → Q.Ext2.nrm F (zi p , zi q) ≡ zi (zN p q)
  nrm-z p q = sym (trans (Z18.zi-sub F I l hn (zmul p p) (zmul (2 , 0) (zmul q q)))
    (cong₂ (λ u v → add u (neg v)) (Z18.zi-mul F I l hn p p)
      (trans (Z18.zi-mul F I l hn (2 , 0) (zmul q q)) (cong₂ mul two-is (Z18.zi-mul F I l hn q q)))))

  -- the two components of p + √2·q with q read as (q , 0)
  pair-a : (a b : α) → add a (add (mul zer b) (mul (add one one) (mul one zer))) ≡ a
  pair-a a b = eq-of-normC (E (a ∷ b ∷ [])) (padd (atom 0) (padd (pmul pzero (atom 1)) (pmul (padd pone pone) (pmul pone pzero)))) (atom 0) refl
  pair-b : (a b : α) → add zer (add (mul zer zer) (mul one b)) ≡ b
  pair-b a b = eq-of-normC (E (a ∷ b ∷ [])) (padd pzero (padd (pmul pzero pzero) (pmul pone (atom 1)))) (atom 1) refl

  nn-zi : (x : Z2) → zleB (0 , 0) x ≡ true → le zer (zi x)
  nn-zi x h = le-subst F (Z18.zi-zero F I l hn) refl (zi-le (0 , 0) x (zleB-sound (0 , 0) x h))

  np-zi : (x : Z2) → zleB x (0 , 0) ≡ true → le (zi x) zer
  np-zi x h = le-subst F refl (Z18.zi-zero F I l hn) (zi-le x (0 , 0) (zleB-sound x (0 , 0) h))

  -- posZB says no more than Pos …
  pos-z : (p q : Z2) → posZB p q ≡ true → Q.Ext2.Pos F (Z18.zi F I l hn p , Z18.zi F I l hn q)
  pos-z p q h = go (bor2 A B h)
    where
    A = zleB (0 , 0) p && zleB (0 , 0) (zN p q)
    B = zleB (0 , 0) q && zleB (zN p q) (0 , 0)
    go : (A ≡ true) ⊎ (B ≡ true) → Q.Ext2.Pos F (Z18.zi F I l hn p , Z18.zi F I l hn q)
    go (inl a) = inl (nn-zi p (fst ba) , le-subst F refl (sym (nrm-z p q)) (nn-zi (zN p q) (snd ba)))
      where ba = band2 (zleB (0 , 0) p) (zleB (0 , 0) (zN p q)) a
    go (inr b) = inr (nn-zi q (fst bb) , le-subst F (sym (nrm-z p q)) refl (np-zi (zN p q) (snd bb)))
      where bb = band2 (zleB (0 , 0) q) (zleB (zN p q) (0 , 0)) b

  -- … and no less, where 1 ≠ 0
  npos-z : ¬ (one ≡ zer) → (p q : Z2) → posZB p q ≡ false → ¬ (Q.Ext2.Pos F (Z18.zi F I l hn p , Z18.zi F I l hn q))
  npos-z h1 p q h (inl (a1 , a2)) = t≢f (trans (sym (cong₂ (λ u v → (u && v) || (zleB (0 , 0) q && zleB (zN p q) (0 , 0))) e1 e2)) h)
    where
    e1 : zleB (0 , 0) p ≡ true
    e1 = zleB-complete (0 , 0) p (zi-le-rev h1 (0 , 0) p (le-subst F (sym (Z18.zi-zero F I l hn)) refl a1))
    e2 : zleB (0 , 0) (zN p q) ≡ true
    e2 = zleB-complete (0 , 0) (zN p q) (zi-le-rev h1 (0 , 0) (zN p q) (le-subst F (sym (Z18.zi-zero F I l hn)) (nrm-z p q) a2))
  npos-z h1 p q h (inr (b1 , b2)) =
    t≢f (trans (sym (trans (cong₂ (λ u v → (zleB (0 , 0) p && zleB (0 , 0) (zN p q)) || (u && v)) e1 e2)
      (or-true (zleB (0 , 0) p && zleB (0 , 0) (zN p q))))) h)
    where
    e1 : zleB (0 , 0) q ≡ true
    e1 = zleB-complete (0 , 0) q (zi-le-rev h1 (0 , 0) q (le-subst F (sym (Z18.zi-zero F I l hn)) refl b1))
    e2 : zleB (zN p q) (0 , 0) ≡ true
    e2 = zleB-complete (zN p q) (0 , 0) (zi-le-rev h1 (zN p q) (0 , 0) (le-subst F (nrm-z p q) (sym (Z18.zi-zero F I l hn)) b2))

-- ═══ the data pair (p, q) is the element (p , q) of F[√2] ═══
module _ {α : Set} (F : OF α) (I : Inv F) (dle : (x y : α) → Dec (OF.le F x y)) (nr : Q.Ext2.NoRoot2 F)
  (l : List ℕ) (hnG : NoDup (Q.Ext2.WithDec.ext2OF F dle nr) l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  G : OF (E2 α)
  G = Q.Ext2.WithDec.ext2OF F dle nr
  IG : Inv G
  IG = Q.Ext2.WithDec.WithInv.ext2Inv F dle I nr
  hn : NoDup F l
  hn = nodup-tr G F l hnG

  nat-a : (k : ℕ) → fst (Z18.nat G IG l hnG k) ≡ Z18.nat F I l hn k
  nat-a zero = refl
  nat-a (suc k) = cong (λ t → add t one) (nat-a k)

  nat-b : (k : ℕ) → snd (Z18.nat G IG l hnG k) ≡ zer
  nat-b zero = refl
  nat-b (suc k) = trans (cong (λ t → add t zer) (nat-b k)) (add-zero zer)

  zi-ext : (p : Z2) → Z18.zi G IG l hnG p ≡ (Z18.zi F I l hn p , zer)
  zi-ext p = Q.Ext2.ext2 F (cong₂ (λ u v → add u (neg v)) (nat-a (fst p)) (nat-a (snd p)))
    (trans (cong₂ (λ u v → add u (neg v)) (nat-b (fst p)) (nat-b (snd p))) (trans (cong (add zer) (neg-zero)) (add-zero zer)))

  -- THE DATA PAIR IS THE ELEMENT: p + √2·q, computed in F[√2], is (p , q)
  h-pair : (p q : Z2) →
    OF.add G (Z18.zi G IG l hnG p) (OF.mul G (zer , one) (Z18.zi G IG l hnG q)) ≡ (Z18.zi F I l hn p , Z18.zi F I l hn q)
  h-pair p q = trans (cong₂ (λ u v → OF.add G u (OF.mul G (zer , one) v)) (zi-ext p) (zi-ext q))
    (Q.Ext2.ext2 F
      (eq-of-normC (E (Z18.zi F I l hn p ∷ Z18.zi F I l hn q ∷ []))
        (padd (atom 0) (padd (pmul pzero (atom 1)) (pmul (padd pone pone) (pmul pone pzero)))) (atom 0) refl)
      (eq-of-normC (E (Z18.zi F I l hn p ∷ Z18.zi F I l hn q ∷ []))
        (padd pzero (padd (pmul pzero pzero) (pmul pone (atom 1)))) (atom 1) refl))

-- ═══ the reading of an extended data ring, with the root a VARIABLE (so the type checker never unfolds a given root) ═══
module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  ext-h : {ζ : Set} (R : Z21.DRing F I l hn ζ) (d : ζ) (w : α) (hw : OF.mul F w w ≡ Z21.DRing.h R d) (x : ζ × ζ) →
    Z21.DRing.h (Z21.ext F I l hn R d w hw) x ≡ OF.add F (Z21.DRing.h R (fst x)) (OF.mul F w (Z21.DRing.h R (snd x)))
  ext-h R d w hw x = refl

  z2-h : (y : Z2) → Z21.DRing.h (Z21.z2Ring F I l hn) y ≡ Z18.zi F I l hn y
  z2-h y = refl

-- the reading of Q.QZ21.ext over F[√2] with a root w = (0 , 1): the pair itself (w stays a variable until the end)
module _ {α : Set} (F : OF α) (I : Inv F) (dle : (x y : α) → Dec (OF.le F x y)) (nr : Q.Ext2.NoRoot2 F)
  (l : List ℕ) (hnG : NoDup (Q.Ext2.WithDec.ext2OF F dle nr) l) where
  Gx : OF (E2 α)
  Gx = Q.Ext2.WithDec.ext2OF F dle nr
  IGx : Inv Gx
  IGx = Q.Ext2.WithDec.WithInv.ext2Inv F dle I nr

  h-ext : (w : E2 α) (hw : OF.mul Gx w w ≡ Z21.DRing.h (Z21.z2Ring Gx IGx l hnG) (2 , 0)) → w ≡ (OF.zer F , OF.one F) →
    (x : Z2 × Z2) → Z21.DRing.h (Z21.ext Gx IGx l hnG (Z21.z2Ring Gx IGx l hnG) (2 , 0) w hw) x ≡
      (Z18.zi F I l (nodup-tr Gx F l hnG) (fst x) , Z18.zi F I l (nodup-tr Gx F l hnG) (snd x))
  h-ext w hw hr x = trans (ext-h Gx IGx l hnG (Z21.z2Ring Gx IGx l hnG) (2 , 0) w hw x)
    (trans (cong (λ t → OF.add Gx (Z18.zi Gx IGx l hnG (fst x)) (OF.mul Gx t (Z18.zi Gx IGx l hnG (snd x)))) hr)
      (h-pair F I dle nr l hnG (fst x) (snd x)))

  -- THE ORDER OF THE EXTENDED DATA, decided on integers - over any F, the root w = (0 , 1) a variable
  module _ (h1 : ¬ (OF.one F ≡ OF.zer F)) (w : E2 α) (hr : w ≡ (OF.zer F , OF.one F))
    (hw : OF.mul Gx w w ≡ Z21.DRing.h (Z21.z2Ring Gx IGx l hnG) (2 , 0)) where
    zx : Z21.DRing Gx IGx l hnG (Z2 × Z2)
    zx = Z21.ext Gx IGx l hnG (Z21.z2Ring Gx IGx l hnG) (2 , 0) w hw

    gsub : (x y : Z2 × Z2) → OF.add Gx (Z21.DRing.h zx y) (OF.neg Gx (Z21.DRing.h zx x)) ≡
      (Z18.zi F I l (nodup-tr Gx F l hnG) (zsub (fst y) (fst x)) , Z18.zi F I l (nodup-tr Gx F l hnG) (zsub (snd y) (snd x)))
    gsub x y = trans (sym (Z21.DRing.h-sub zx y x)) (h-ext w hw hr (zsub (fst y) (fst x) , zsub (snd y) (snd x)))

    gle-z : (x y : Z2 × Z2) → posZB (zsub (fst y) (fst x)) (zsub (snd y) (snd x)) ≡ true →
      Q.Ext2.Pos F (OF.add Gx (Z21.DRing.h zx y) (OF.neg Gx (Z21.DRing.h zx x)))
    gle-z x y h = subst (Q.Ext2.Pos F) (sym (gsub x y)) (pos-z F I l (nodup-tr Gx F l hnG) (zsub (fst y) (fst x)) (zsub (snd y) (snd x)) h)

    gnot-le-z : (x y : Z2 × Z2) → posZB (zsub (fst y) (fst x)) (zsub (snd y) (snd x)) ≡ false →
      ¬ (Q.Ext2.Pos F (OF.add Gx (Z21.DRing.h zx y) (OF.neg Gx (Z21.DRing.h zx x))))
    gnot-le-z x y h hl = npos-z F I l (nodup-tr Gx F l hnG) h1 (zsub (fst y) (fst x)) (zsub (snd y) (snd x)) h
      (subst (Q.Ext2.Pos F) (gsub x y) hl)

-- ═══ Q(√2) ═══
-- Q.QZ21R2.zr2 is Q.QZ21.ext over Q(√2) with the root root2 = (0 , 1) and the proof root2-sq of its square. The
-- statements below are proved over ANY ordered field F with the root a VARIABLE w, given w = (0 , 1) and a proof hw of
-- its square (gle-z, gnot-le-z above), and instantiated here at the canonical rationals. zr2 is, by its definition,
-- that ring at w := root2, hr := refl, hw := root2-sq - but THAT instance is NOT checked here: MEASURED 2026-11-29,
-- with the concrete root in a type the type checker's conversion computes in the canonical rationals and did not
-- finish in 90-120 s (zr2-h, sub-h, each). With w a variable the whole file is checked in under a second. For the same
-- reason x ≤ y is stated as what the order of Q.Ext2 defines it to be (y − x is Pos), with the field's own add / neg.
module R2 where
  open import Q.Canon using (QC)
  open import Q.QLat using (qInv)
  open import Q.RatQ using (qOF)
  open import Q.R2 using (r2; root2; dleQ; nrQ)
  import Q.QZ21R2 as ZR2

  q-one-ne : ¬ (OF.one qOF ≡ OF.zer qOF)
  q-one-ne e = ZR2.r2-one-ne (cong (λ t → t , OF.zer qOF) e)

  -- the instance: F := the canonical rationals (types inferred - no conversion of a concrete field is asked for)
  zr2-h = λ l hn w hw hr → h-ext qOF qInv dleQ nrQ l hn w hw hr
  sub-h = λ l hn w hr hw → gsub qOF qInv dleQ nrQ l hn q-one-ne w hr hw
  le-z = λ l hn w hr hw → gle-z qOF qInv dleQ nrQ l hn q-one-ne w hr hw
  not-le-z = λ l hn w hr hw → gnot-le-z qOF qInv dleQ nrQ l hn q-one-ne w hr hw

-- ═══ CONTROLS: the decisions themselves (the numbers of the measurement) ═══
module Controls where
  -- 6·√2 against 6: y − x = 6 − 6√2 < 0
  six : posZB (6 , 0) (0 , 6) ≡ false
  six = refl
  -- 7·√2 against 9: 9 − 7√2 < 0 (81 < 98); against 10: 10 − 7√2 ≥ 0 (100 ≥ 98)
  seven-nine : posZB (9 , 0) (0 , 7) ≡ false
  seven-nine = refl
  seven-ten : posZB (10 , 0) (0 , 7) ≡ true
  seven-ten = refl
  -- NEGATIVE CONTROL: √2 − 1 ≥ 0 is true, 1 − √2 ≥ 0 is refused
  root-minus-one : posZB (0 , 1) (1 , 0) ≡ true
  root-minus-one = refl
  one-minus-root : posZB (1 , 0) (0 , 1) ≡ false
  one-minus-root = refl
