-- Q.Canon — the canonical representative of a VR pre-rational, and the carrier on which Agda's ≡ is the number's
-- equality. Twin of research/qz/QOF.lean Part B (Logik2, 2026-11-28). The representative is the first hit of
-- Q.Search's enumeration ±k/(d+1) (normI-eq: it is the same number; normI-canon: equal numbers, the IDENTICAL item).
-- The carrier QC = Σ Item (λ i → T (isCanon i)) with a Bool-valued test lifted by T: its proofs are unique without K
-- (T-irr), so eqC: qEq a b → a ≡ b. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Canon where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.Decide using (isYes)
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import Q.Search

-- ── ℕ and VR's numerals ──
Oi : VRObj → ℕ
Oi = O-inv

O-Oi : (x : VRObj) → O (Oi x) ≡ x
O-Oi = O-right-inv

Oi-vadd : (a b : VRObj) → Oi (vadd a b) ≡ Oi a + Oi b
Oi-vadd a base = sym (+-zero (O-inv a))
Oi-vadd a (succ b) = trans (cong suc (Oi-vadd a b)) (sym (+-suc (O-inv a) (O-inv b)))

pos-succ : (x : VRObj) → intPos (mk (succ x) base)
pos-succ x = x , vadd-succ-left base x

-- the item (d, k, s) read as ±k/(d+1)
toQ : Item → QExpr
toQ (d , k , s) = qe (if s then mk (O k) base else mk base (O k)) (mk (succ (O d)) base) (pos-succ (O d))

yes-true : {P : Set} (d : Dec P) → P → isYes d ≡ true
yes-true (yes _) _ = refl
yes-true (no n) p = ⊥-elim (n p)

true-yes : {P : Set} (d : Dec P) → isYes d ≡ true → P
true-yes (yes p) _ = p
true-yes (no _) ()

hit : QExpr → Item → Bool
hit x i = isYes (qEq-dec x (toQ i))

bnd : QExpr → ℕ
bnd (qe (mk a b) (mk c e) _) = Oi a + (Oi b + (Oi c + Oi e))

qEq-parts : (x : QExpr) (n dd : IntExpr) (hd : intPos dd) → intEq (num x) n → intEq (den x) dd → qEq x (qe n dd hd)
qEq-parts x n dd hd hn hdd = intEq-trans (imul (num x) dd) (imul n dd) (imul n (den x))
  (imul-congr-left (num x) n dd hn) (intEq-symm (imul n (den x)) (imul n dd) (imul-congr-right n (den x) dd hdd))

≤-+r : (a b : ℕ) → a ≤ a + b
≤-+r = ≤-+-r
≤-+l : (a b : ℕ) → b ≤ a + b
≤-+l = ≤-+-l

le-a : (a b c e : ℕ) → a ≤ a + (b + (c + e))
le-a a b c e = ≤-+r a _
le-b : (a b c e : ℕ) → b ≤ a + (b + (c + e))
le-b a b c e = ≤-trans (≤-+r b (c + e)) (≤-+l a _)
le-c : (a b c e : ℕ) → c ≤ a + (b + (c + e))
le-c a b c e = ≤-trans (≤-+r c e) (≤-trans (≤-+l b _) (≤-+l a _))

succ-left1 : (e : VRObj) → vadd (succ base) e ≡ succ e
succ-left1 e = trans (vadd-succ-left base e) (cong succ (vadd-zero-left e))

-- a hit exists below the bound
hit-exists : (x : QExpr) → Σ ℕ (λ d → Σ ℕ (λ k → Σ Bool (λ s → (hit x (d , k , s) ≡ true) × ((d ≤ bnd x) × (k ≤ bnd x)))))
hit-exists (qe (mk a b) (mk c e) (m , hm)) = go (canonical-form (mk a b))
  where
  -- the denominator: c = succ (e + m)
  hc : c ≡ succ (vadd e m)
  hc = trans (sym (vadd-zero-left c)) (trans (sym hm) (trans (cong (λ t → vadd t m) (succ-left1 e)) (vadd-succ-left e m)))
  hden : intEq (mk c e) (mk (succ (O (Oi m))) base)
  hden = trans (sym (vadd-zero-right c)) (trans hc (cong (λ t → succ (vadd e t)) (sym (O-Oi m))))
  dle : Oi m ≤ Oi a + (Oi b + (Oi c + Oi e))
  dle = ≤-trans (≤-trans (≤-+l (Oi e) (Oi m)) (≤-trans ≤-suc (≤-refl' (sym (trans (cong Oi hc) (cong suc (Oi-vadd e m)))))))
          (le-c (Oi a) (Oi b) (Oi c) (Oi e))
    where
    ≤-refl' : {u v : ℕ} → u ≡ v → u ≤ v
    ≤-refl' refl = ≤-refl
  X : QExpr
  X = qe (mk a b) (mk c e) (m , hm)
  go : (Σ VRObj (λ n → intEq (mk a b) (mk n base))) ⊎ (Σ VRObj (λ n → intEq (mk a b) (mk base n))) →
       Σ ℕ (λ d → Σ ℕ (λ k → Σ Bool (λ s → (hit X (d , k , s) ≡ true) × ((d ≤ bnd X) × (k ≤ bnd X)))))
  go (inl (n , hn)) = Oi m , Oi n , true ,
      yes-true (qEq-dec X (toQ (Oi m , Oi n , true)))
        (qEq-parts X (mk (O (Oi n)) base) (mk (succ (O (Oi m))) base) (pos-succ (O (Oi m)))
          (subst (λ t → intEq (mk a b) (mk t base)) (sym (O-Oi n)) hn) hden) ,
      dle , ≤-trans (≤-trans (≤-+l (Oi b) (Oi n)) (≤-refl' (sym (trans (cong Oi ha) (Oi-vadd b n))))) (le-a (Oi a) (Oi b) (Oi c) (Oi e))
    where
    ha : a ≡ vadd b n
    ha = hn
    ≤-refl' : {u v : ℕ} → u ≡ v → u ≤ v
    ≤-refl' refl = ≤-refl
  go (inr (n , hn)) = Oi m , Oi n , false ,
      yes-true (qEq-dec X (toQ (Oi m , Oi n , false)))
        (qEq-parts X (mk base (O (Oi n))) (mk (succ (O (Oi m))) base) (pos-succ (O (Oi m)))
          (subst (λ t → intEq (mk a b) (mk base t)) (sym (O-Oi n)) hn) hden) ,
      dle , ≤-trans (≤-trans (≤-+l (Oi a) (Oi n)) (≤-refl' (sym (trans (cong Oi hb) (Oi-vadd a n))))) (le-b (Oi a) (Oi b) (Oi c) (Oi e))
    where
    hb : b ≡ vadd a n
    hb = sym hn
    ≤-refl' : {u v : ℕ} → u ≡ v → u ≤ v
    ≤-refl' refl = ≤-refl

search-hits : (x : QExpr) → IsJust (search (hit x) (bnd x))
search-hits x with hit-exists x
... | d , k , s , h , hd , hk = search-some (hit x) d k s h (bnd x) hd hk

-- the representative
pickI : Maybe Item → Item
pickI (just i) = i
pickI nothing = 0 , 0 , true

-- opaque: elaboration must never try to evaluate the search on a symbolic argument (an `unfolding` block computes it)
opaque
  normI : QExpr → Item
  normI x = pickI (search (hit x) (bnd x))

opaque
  unfolding normI
  normI-def : (x : QExpr) → normI x ≡ pickI (search (hit x) (bnd x))
  normI-def x = refl

normI-is : (x : QExpr) → Σ Item (λ r → (search (hit x) (bnd x) ≡ just r) × (normI x ≡ r))
normI-is x with search-hits x
... | r , h = r , h , trans (normI-def x) (cong pickI h)

-- N1: the representative is the same number
normI-eq : (x : QExpr) → qEq (toQ (normI x)) x
normI-eq x with normI-is x
... | r , h , e = subst (λ t → qEq (toQ t) x) (sym e) (qEq-symm x (toQ r) (true-yes (qEq-dec x (toQ r)) (search-sound (hit x) (bnd x) r h)))

hit-congr : (x y : QExpr) → qEq x y → (i : Item) → hit x i ≡ hit y i
hit-congr x y h i with qEq-dec x (toQ i) | qEq-dec y (toQ i)
... | yes _ | yes _ = refl
... | no _ | no _ = refl
... | yes p | no n = ⊥-elim (n (qEq-trans y x (toQ i) (qEq-symm x y h) p))
... | no n | yes p = ⊥-elim (n (qEq-trans x y (toQ i) h p))

-- N2: equal numbers, the IDENTICAL item
normI-canon : (x y : QExpr) → qEq x y → normI x ≡ normI y
normI-canon x y h with normI-is x | normI-is y
... | r , hr , er | r' , hr' , er' = trans er (trans (first-hit-unique (hit x) (hit y) (hit-congr x y h) (bnd x) (bnd y) hr hr') (sym er'))

-- ── items: a decided equality ──
eqN : ℕ → ℕ → Bool
eqN zero zero = true
eqN zero (suc _) = false
eqN (suc _) zero = false
eqN (suc m) (suc n) = eqN m n

eqN-sound : (m n : ℕ) → eqN m n ≡ true → m ≡ n
eqN-sound zero zero _ = refl
eqN-sound zero (suc n) ()
eqN-sound (suc m) zero ()
eqN-sound (suc m) (suc n) h = cong suc (eqN-sound m n h)

eqN-refl : (m : ℕ) → eqN m m ≡ true
eqN-refl zero = refl
eqN-refl (suc m) = eqN-refl m

eqBo : Bool → Bool → Bool
eqBo true true = true
eqBo false false = true
eqBo true false = false
eqBo false true = false

eqBo-sound : (a b : Bool) → eqBo a b ≡ true → a ≡ b
eqBo-sound true true _ = refl
eqBo-sound false false _ = refl
eqBo-sound true false ()
eqBo-sound false true ()

eqBo-refl : (a : Bool) → eqBo a a ≡ true
eqBo-refl true = refl
eqBo-refl false = refl

andL : {x y : Bool} → (x && y) ≡ true → x ≡ true
andL {true} _ = refl
andL {false} ()

andR : {x y : Bool} → (x && y) ≡ true → y ≡ true
andR {true} h = h
andR {false} ()

andI : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
andI refl refl = refl

eqItem : Item → Item → Bool
eqItem (d , k , s) (d' , k' , s') = eqN d d' && (eqN k k' && eqBo s s')

eqItem-sound : (i j : Item) → eqItem i j ≡ true → i ≡ j
eqItem-sound (d , k , s) (d' , k' , s') h
  rewrite eqN-sound d d' (andL h) | eqN-sound k k' (andL (andR {eqN d d'} h)) | eqBo-sound s s' (andR {eqN k k'} (andR {eqN d d'} h)) = refl

eqItem-refl : (i : Item) → eqItem i i ≡ true
eqItem-refl (d , k , s) = andI (eqN-refl d) (andI (eqN-refl k) (eqBo-refl s))

-- ── a Bool test lifted to a type: unique proofs without K ──
T : Bool → Set
T true = ⊤
T false = ⊥

T-irr : (b : Bool) (p q : T b) → p ≡ q
T-irr true p q = refl
T-irr false () q

T-of : {b : Bool} → b ≡ true → T b
T-of refl = tt

of-T : {b : Bool} → T b → b ≡ true
of-T {true} _ = refl
of-T {false} ()

-- ── the carrier ──
isCanon : Item → Bool
isCanon i = eqItem (normI (toQ i)) i

QC : Set
QC = Σ Item (λ i → T (isCanon i))

val : QC → QExpr
val a = toQ (fst a)

-- opaque too: a conversion between two different-looking mk' terms compares their ARGUMENTS, never the canonicity
-- proofs inside the pair (MEASURED: without it a conversion in Q.Qubit did not finish in 200 s)
opaque
  mk' : QExpr → QC
  mk' x = normI x , T-of (subst (λ t → eqItem t (normI x) ≡ true) (sym (normI-canon (toQ (normI x)) x (normI-eq x))) (eqItem-refl (normI x)))

opaque
  unfolding mk'
  valC : (x : QExpr) → qEq (val (mk' x)) x
  valC x = normI-eq x

canon-sound : (a : QC) → normI (val a) ≡ fst a
canon-sound a = eqItem-sound _ _ (of-T (snd a))

Σ-ext : {i j : Item} (p : T (isCanon i)) (q : T (isCanon j)) → i ≡ j → (i , p) ≡ (j , q)
Σ-ext {i} p q refl = cong (λ t → (i , t)) (T-irr (isCanon i) p q)

-- THE CARRIER'S ≡ IS THE NUMBER'S EQUALITY
eqC : {a b : QC} → qEq (val a) (val b) → a ≡ b
eqC {a} {b} h = Σ-ext (snd a) (snd b) (trans (sym (canon-sound a)) (trans (normI-canon (val a) (val b) h) (canon-sound b)))

ceq : {x y : QExpr} → qEq x y → mk' x ≡ mk' y
ceq {x} {y} h = eqC (qEq-trans (val (mk' x)) x (val (mk' y)) (valC x) (qEq-trans x y (val (mk' y)) h (qEq-symm (val (mk' y)) y (valC y))))

selfC : (a : QC) → mk' (val a) ≡ a
selfC a = eqC (valC (val a))

valE : {a b : QC} → a ≡ b → qEq (val a) (val b)
valE {a} refl = qEq-refl (val a)
