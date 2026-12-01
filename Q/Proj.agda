-- Q.Proj — a weight that is additive on orthogonal projections meets everything layer 3 asks of a probability. Twin of
-- research/qz/QZ7.lean (Logik1, 2026-11-28). The questions are the PROJECTIONS of an algebra of operators (p·p = p),
-- ordered by p ≤ q :⇔ p·q = p = q·p, with ¬p = 1 − p; the weight is ADDITIVE ON ORTHOGONAL PROJECTIONS. From these
-- alone: state-count (a Q.Count count) and state-prob (a Q.Range probability), on EVERY lattice carried by the
-- projections (Rep). The algebra is given by the laws used (Alg) with its own equality _≈_. Instance: the 2×2 matrices
-- over the two-element field (non-commutative), the qubit's lattice mo2 in it (qubitRep), QZ6's count (cnt-is-twice)
-- and QZ5's Born probability (wgt-is-born) returned by the general theorems. Not a derivation of Born from a state.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Proj where

open import Prelude.Base
open import Prelude.Nat renaming (_≤_ to _≤ℕ_)
open import ZTL.ZRead using (allB; allB-sound; and-intro)
import ZTL.QuantumWitness as QW
open import Q.Bridge using (NLat)
open import Q.Range using (Scale)
import Q.Range
import Q.Count
import Q.MO2 as M

-- ── the algebra: the operations and exactly the laws used ──

record Alg (A : Set) : Set₁ where
  field
    _≈_ : A → A → Set
    add sub mul : A → A → A
    zer one : A
    ≈-refl : (x : A) → x ≈ x
    ≈-sym : {x y : A} → x ≈ y → y ≈ x
    ≈-trans : {x y z : A} → x ≈ y → y ≈ z → x ≈ z
    add-congr : {x x' y y' : A} → x ≈ x' → y ≈ y' → add x y ≈ add x' y'
    sub-congr : {x x' y y' : A} → x ≈ x' → y ≈ y' → sub x y ≈ sub x' y'
    mul-congr : {x x' y y' : A} → x ≈ x' → y ≈ y' → mul x y ≈ mul x' y'
    mul-add : (x y z : A) → mul x (add y z) ≈ add (mul x y) (mul x z)
    add-mul : (x y z : A) → mul (add x y) z ≈ add (mul x z) (mul y z)
    mul-sub : (x y z : A) → mul x (sub y z) ≈ sub (mul x y) (mul x z)
    sub-mul : (x y z : A) → mul (sub x y) z ≈ sub (mul x z) (mul y z)
    mul-one : (x : A) → mul x one ≈ x
    one-mul : (x : A) → mul one x ≈ x
    add-zero : (x : A) → add x zer ≈ x
    zero-add : (x : A) → add zer x ≈ x
    sub-self : (x : A) → sub x x ≈ zer
    sub-zero : (x : A) → sub x zer ≈ x
    add-sub : (x y : A) → add x (sub y x) ≈ y
    sub-eq-self : (x y : A) → sub x y ≈ x → y ≈ zer

module Theory {A : Set} (R : Alg A) where
  open Alg R

  IsP : A → Set
  IsP p = mul p p ≈ p

  Le : A → A → Set
  Le p q = (mul p q ≈ p) × (mul q p ≈ p)

  Orth : A → A → Set
  Orth p q = (mul p q ≈ zer) × (mul q p ≈ zer)

  ng : A → A
  ng p = sub one p

  ng-mul : {p : A} → IsP p → mul (sub one p) p ≈ zer
  ng-mul {p} hp = ≈-trans (sub-mul one p p) (≈-trans (sub-congr (one-mul p) hp) (sub-self p))

  isP-ng : {p : A} → IsP p → IsP (ng p)
  isP-ng {p} hp = ≈-trans (mul-sub (sub one p) one p) (≈-trans (sub-congr (mul-one (sub one p)) (ng-mul hp)) (sub-zero (sub one p)))

  orth-ng : {p : A} → IsP p → Orth p (ng p)
  orth-ng {p} hp = ≈-trans (mul-sub p one p) (≈-trans (sub-congr (mul-one p) hp) (sub-self p)) , ng-mul hp

  add-ng : (p : A) → add p (ng p) ≈ one
  add-ng p = add-sub p one

  isP-add : {p q : A} → IsP p → IsP q → Orth p q → IsP (add p q)
  isP-add {p} {q} hp hq h = ≈-trans (mul-add (add p q) p q)
    (add-congr (≈-trans (add-mul p q p) (≈-trans (add-congr hp (snd h)) (add-zero p)))
               (≈-trans (add-mul p q q) (≈-trans (add-congr (fst h) hq) (zero-add q))))

  -- (q − p)·p = 0 where p is a part of q
  sub-mul-part : {p q : A} → IsP p → Le p q → mul (sub q p) p ≈ zer
  sub-mul-part {p} {q} hp h = ≈-trans (sub-mul q p p) (≈-trans (sub-congr (snd h) hp) (sub-self p))

  isP-sub : {p q : A} → IsP p → IsP q → Le p q → IsP (sub q p)
  isP-sub {p} {q} hp hq h = ≈-trans (mul-sub (sub q p) q p)
    (≈-trans (sub-congr (≈-trans (sub-mul q p q) (sub-congr hq (fst h))) (sub-mul-part hp h)) (sub-zero (sub q p)))

  orth-sub : {p q : A} → IsP p → Le p q → Orth p (sub q p)
  orth-sub {p} {q} hp h = ≈-trans (mul-sub p q p) (≈-trans (sub-congr (fst h) hp) (sub-self p)) , sub-mul-part hp h

  -- p ≤ ¬q says p and q are orthogonal
  orth-of-le-ng : {p q : A} → Le p (ng q) → Orth p q
  orth-of-le-ng {p} {q} h =
    sub-eq-self p (mul p q) (≈-trans (sub-congr (≈-sym (mul-one p)) (≈-refl (mul p q))) (≈-trans (≈-sym (mul-sub p one q)) (fst h))) ,
    sub-eq-self p (mul q p) (≈-trans (sub-congr (≈-sym (one-mul p)) (≈-refl (mul q p))) (≈-trans (≈-sym (sub-mul one q p)) (snd h)))

  -- the sum of two parts of r is a part of r
  add-le : {p q r : A} → Le p r → Le q r → Le (add p q) r
  add-le {p} {q} {r} hp hq = ≈-trans (add-mul p q r) (add-congr (fst hp) (fst hq)) , ≈-trans (mul-add r p q) (add-congr (snd hp) (snd hq))

  le-add-l : {p q : A} → IsP p → Orth p q → Le p (add p q)
  le-add-l {p} {q} hp h = ≈-trans (mul-add p p q) (≈-trans (add-congr hp (fst h)) (add-zero p)) ,
                          ≈-trans (add-mul p q p) (≈-trans (add-congr hp (snd h)) (add-zero p))

  le-add-r : {p q : A} → IsP q → Orth p q → Le q (add p q)
  le-add-r {p} {q} hq h = ≈-trans (mul-add q p q) (≈-trans (add-congr (snd h) hq) (zero-add q)) ,
                          ≈-trans (add-mul p q q) (≈-trans (add-congr (fst h) hq) (zero-add q))

  le-antisym : {p q : A} → Le p q → Le q p → p ≈ q
  le-antisym h1 h2 = ≈-trans (≈-sym (snd h1)) (fst h2)

  -- the order does not see which of two equal operators is written
  le-congr : {p p' q q' : A} → p ≈ p' → q ≈ q' → Le p q → Le p' q'
  le-congr hp hq h = ≈-trans (mul-congr (≈-sym hp) (≈-sym hq)) (≈-trans (fst h) hp) ,
                     ≈-trans (mul-congr (≈-sym hq) (≈-sym hp)) (≈-trans (snd h) hp)

  -- a count: additive on orthogonal projections, in whole numbers
  record NWt : Set where
    field
      c : A → ℕ
      congr : {p q : A} → p ≈ q → c p ≡ c q
      additive : {p q : A} → IsP p → IsP q → Orth p q → c (add p q) ≡ c p + c q

  nwt-mono : (W : NWt) {p q : A} → IsP p → IsP q → Le p q → NWt.c W p ≤ℕ NWt.c W q
  nwt-mono W {p} {q} hp hq h = subst (λ t → NWt.c W p ≤ℕ t) (sym e) (≤-+-r (NWt.c W p) (NWt.c W (sub q p)))
    where
    e : NWt.c W q ≡ NWt.c W p + NWt.c W (sub q p)
    e = trans (NWt.congr W (≈-sym (add-sub p q))) (NWt.additive W hp (isP-sub hp hq h) (orth-sub hp h))

  -- what the scale of QZ5 needs beside its order: an addition, and the complement as "what is missing to one"
  module _ {D : Set} (S : Scale D) where
    open Scale S

    record SAdd : Set where
      field
        sadd : D → D → D
        ⊑-refl : (x : D) → x ⊑ x
        co-le : {x y : D} → sadd x y ≡ on → y ⊑ co x
        le-co : {x y : D} → sadd x y ≡ on → co x ⊑ y

    -- a weight: additive on orthogonal projections, one at 1, zero at 0, not negative on projections of kind `ok`
    record Wt (G : SAdd) : Set₁ where
      field
        w : A → D
        ok : A → Set
        ok-sub : {p q : A} → ok p → ok q → ok (sub q p)
        congr : {p q : A} → p ≈ q → w p ≡ w q
        additive : {p q : A} → IsP p → IsP q → Orth p q → w (add p q) ≡ SAdd.sadd G (w p) (w q)
        w-one : w one ≡ on
        w-zero : w zer ≡ zr
        le-add : {p q : A} → IsP q → ok q → w p ⊑ SAdd.sadd G (w p) (w q)
        zero-le : {p : A} → IsP p → ok p → zr ⊑ w p

    wt-mono : {G : SAdd} (W : Wt G) {p q : A} → IsP p → IsP q → Le p q → Wt.ok W p → Wt.ok W q → Wt.w W p ⊑ Wt.w W q
    wt-mono {G} W {p} {q} hp hq h op oq =
      subst (λ t → Wt.w W p ⊑ t) (sym e) (Wt.le-add W (isP-sub hp hq h) (Wt.ok-sub W op oq))
      where
      e : Wt.w W q ≡ SAdd.sadd G (Wt.w W p) (Wt.w W (sub q p))
      e = trans (Wt.congr W (≈-sym (add-sub p q))) (Wt.additive W hp (isP-sub hp hq h) (orth-sub hp h))

    wt-ng : {G : SAdd} (W : Wt G) {p : A} → IsP p → SAdd.sadd G (Wt.w W p) (Wt.w W (ng p)) ≡ on
    wt-ng W {p} hp = trans (sym (Wt.additive W hp (isP-ng hp) (orth-ng hp))) (trans (Wt.congr W (add-ng p)) (Wt.w-one W))

  -- ── a lattice carried by the projections ──
  module OnLat {B : Set} (L : NLat B) where
    open NLat L renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng)

    record Rep : Set where
      field
        e : B → A
        isP : (x : B) → IsP (e x)
        le-to : {x y : B} → x ≤L y → Le (e x) (e y)
        le-of : {x y : B} → Le (e x) (e y) → x ≤L y
        neg : (x : B) → e (lng x) ≈ ng (e x)
        e-top : e tp ≈ one
        e-bot : e bt ≈ zer
        sum : (x y : B) → Orth (e x) (e y) → Σ B (λ t → e t ≈ add (e x) (e y))
    open Rep

    -- the two cells of a cut are orthogonal: s ∧ a ≤ a ≤ ¬¬a ≤ ¬(s ∧ ¬a)
    cells-orth : (E : Rep) (s a : B) → Orth (e E (lmeet s a)) (e E (lmeet s (lng a)))
    cells-orth E s a = orth-of-le-ng (le-congr (≈-refl _) (neg E (lmeet s (lng a))) (le-to E h))
      where
      h : lmeet s a ≤L lng (lmeet s (lng a))
      h = le-trans (le-trans (meet-le-r s a) (le-nn a)) (anti (meet-le-r s (lng a)))

    -- where s splits along a, its projection is the sum of the projections of the two cells
    split-sum : (E : Rep) (s a : B) → s ≤L ljoin (lmeet s a) (lmeet s (lng a)) →
      e E s ≈ add (e E (lmeet s a)) (e E (lmeet s (lng a)))
    split-sum E s a h = go (sum E (lmeet s a) (lmeet s (lng a)) ho)
      where
      ho = cells-orth E s a
      go : Σ B (λ t → e E t ≈ add (e E (lmeet s a)) (e E (lmeet s (lng a)))) → e E s ≈ add (e E (lmeet s a)) (e E (lmeet s (lng a)))
      go (t , ht) = ≈-trans (le-antisym hst hts) ht
        where
        hu : lmeet s a ≤L t
        hu = le-of E (le-congr (≈-refl _) (≈-sym ht) (le-add-l (isP E _) ho))
        hu' : lmeet s (lng a) ≤L t
        hu' = le-of E (le-congr (≈-refl _) (≈-sym ht) (le-add-r (isP E _) ho))
        hst : Le (e E s) (e E t)
        hst = le-to E (le-trans h (join-le hu hu'))
        hts : Le (e E t) (e E s)
        hts = le-congr (≈-sym ht) (≈-refl _) (add-le (le-to E (meet-le-l s a)) (le-to E (meet-le-l s (lng a))))

    open Q.Count.Counting L using (Count)

    -- THE COUNT OF LAYER 3 (Q.Count), from additivity on orthogonal projections alone
    state-count : Rep → NWt → Count
    state-count E W = record
      { c = λ x → NWt.c W (e E x)
      ; mono = λ h → nwt-mono W (isP E _) (isP E _) (le-to E h)
      ; super = sup
      ; split = λ s a h → trans (NWt.congr W (split-sum E s a h)) (NWt.additive W (isP E _) (isP E _) (cells-orth E s a))
      }
      where
      sup : {u u' y : B} → u ≤L y → u' ≤L y → u ≤L lng u' → NWt.c W (e E u) + NWt.c W (e E u') ≤ℕ NWt.c W (e E y)
      sup {u} {u'} {y} hu hu' ho =
        subst (λ t → t ≤ℕ NWt.c W (e E y)) (NWt.additive W (isP E u) (isP E u') orth)
          (nwt-mono W (isP-add (isP E u) (isP E u') orth) (isP E y) (add-le (le-to E hu) (le-to E hu')))
        where
        orth = orth-of-le-ng (le-congr (≈-refl _) (neg E u') (le-to E ho))

    -- THE PROBABILITY OF LAYER 3 (Q.Range), from additivity on orthogonal projections alone
    module _ {D : Set} (S : Scale D) where
      open Scale S
      open Q.Range.Range L S using (Prob)

      -- along a splitting the weight is the sum of the weights of the two cells
      wt-split : {G : SAdd S} (E : Rep) (W : Wt S G) (s a : B) → s ≤L ljoin (lmeet s a) (lmeet s (lng a)) →
        Wt.w W (e E s) ≡ SAdd.sadd G (Wt.w W (e E (lmeet s a))) (Wt.w W (e E (lmeet s (lng a))))
      wt-split E W s a h = trans (Wt.congr W (split-sum E s a h)) (Wt.additive W (isP E _) (isP E _) (cells-orth E s a))

      state-prob : {G : SAdd S} (E : Rep) (W : Wt S G) → ((x : B) → Wt.ok W (e E x)) → Prob
      state-prob {G} E W hok = record
        { μ = λ x → Wt.w W (e E x)
        ; mono = λ {x} {y} h → wt-mono S W (isP E x) (isP E y) (le-to E h) (hok x) (hok y)
        ; neg-le = λ x → subst (λ t → t ⊑ co (Wt.w W (e E x))) (sym (Wt.congr W (neg E x))) (SAdd.co-le G (wt-ng S W (isP E x)))
        ; neg-ge = λ x → subst (λ t → co (Wt.w W (e E x)) ⊑ t) (sym (Wt.congr W (neg E x))) (SAdd.le-co G (wt-ng S W (isP E x)))
        ; zero-le = λ x → Wt.zero-le W (isP E x) (hok x)
        ; le-one = λ x → subst (λ t → Wt.w W (e E x) ⊑ t) topw
            (wt-mono S W (isP E x) (isP E tp) (le-to E (le-top x)) (hok x) (hok tp))
        ; top-ge = subst (λ t → on ⊑ t) (sym topw) (SAdd.⊑-refl G on)
        ; bot-le = subst (λ t → t ⊑ zr) (sym (trans (Wt.congr W (e-bot E)) (Wt.w-zero W))) (SAdd.⊑-refl G zr)
        }
        where
        topw : Wt.w W (e E tp) ≡ on
        topw = trans (Wt.congr W (e-top E)) (Wt.w-one W)

-- ═══ an instance that does not commute: the 2×2 matrices over the two-element field, and the qubit's lattice ═══

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()

and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

imp1 : (x z : Bool) → (not x || z) ≡ true → x ≡ true → z ≡ true
imp1 true z h _ = h
imp1 false z _ ()

eqB-sound : (x y : Bool) → (x ==B y) ≡ true → x ≡ y
eqB-sound true true _ = refl
eqB-sound true false ()
eqB-sound false true ()
eqB-sound false false _ = refl

eqB-refl : (x : Bool) → (x ==B x) ≡ true
eqB-refl true = refl
eqB-refl false = refl

record M2 : Set where
  constructor mk
  field
    ma mb mc md : Bool
open M2

madd : M2 → M2 → M2
madd x y = mk (ma x !=B ma y) (mb x !=B mb y) (mc x !=B mc y) (md x !=B md y)

mmul : M2 → M2 → M2
mmul x y = mk ((ma x && ma y) !=B (mb x && mc y)) ((ma x && mb y) !=B (mb x && md y))
              ((mc x && ma y) !=B (md x && mc y)) ((mc x && mb y) !=B (md x && md y))

m0 m1 : M2
m0 = mk false false false false
m1 = mk true false false true

eqM : M2 → M2 → Bool
eqM x y = (ma x ==B ma y) && ((mb x ==B mb y) && ((mc x ==B mc y) && (md x ==B md y)))

cong4 : {a b c d a' b' c' d' : Bool} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → mk a b c d ≡ mk a' b' c' d'
cong4 refl refl refl refl = refl

eqM-sound : (x y : M2) → eqM x y ≡ true → x ≡ y
eqM-sound (mk a b c d) (mk a' b' c' d') h =
  cong4 (eqB-sound a a' (and-l h)) (eqB-sound b b' (and-l (and-r {a ==B a'} h)))
        (eqB-sound c c' (and-l (and-r {b ==B b'} (and-r {a ==B a'} h))))
        (eqB-sound d d' (and-r {c ==B c'} (and-r {b ==B b'} (and-r {a ==B a'} h))))

eqM-refl : (x : M2) → eqM x x ≡ true
eqM-refl (mk a b c d) = and-intro (eqB-refl a) (and-intro (eqB-refl b) (and-intro (eqB-refl c) (eqB-refl d)))

toB : {x y : M2} → x ≡ y → eqM x y ≡ true
toB {x} e = subst (λ t → eqM x t ≡ true) e (eqM-refl x)

allM : (M2 → Bool) → Bool
allM p = allB (λ a → allB (λ b → allB (λ c → allB (λ d → p (mk a b c d)))))

allM-sound : (p : M2 → Bool) → allM p ≡ true → (x : M2) → p x ≡ true
allM-sound p h (mk a b c d) =
  allB-sound (λ d → p (mk a b c d))
    (allB-sound (λ c → allB (λ d → p (mk a b c d)))
      (allB-sound (λ b → allB (λ c → allB (λ d → p (mk a b c d))))
        (allB-sound (λ a → allB (λ b → allB (λ c → allB (λ d → p (mk a b c d))))) h a) b) c) d

all2M : (p : M2 → M2 → Bool) → allM (λ x → allM (λ y → p x y)) ≡ true → (x y : M2) → p x y ≡ true
all2M p h x y = allM-sound (λ y → p x y) (allM-sound (λ x → allM (λ y → p x y)) h x) y

all3M : (p : M2 → M2 → M2 → Bool) → allM (λ x → allM (λ y → allM (λ z → p x y z))) ≡ true → (x y z : M2) → p x y z ≡ true
all3M p h x y z = allM-sound (λ z → p x y z) (all2M (λ x y → allM (λ z → p x y z)) h x y) z

-- the algebra: its laws are checked over every matrix
f2 : Alg M2
f2 = record
  { _≈_ = _≡_ ; add = madd ; sub = madd ; mul = mmul ; zer = m0 ; one = m1
  ; ≈-refl = λ x → refl ; ≈-sym = sym ; ≈-trans = trans
  ; add-congr = cong₂ madd ; sub-congr = cong₂ madd ; mul-congr = cong₂ mmul
  ; mul-add = madd-law
  ; add-mul = λ x y z → eqM-sound _ _ (all3M (λ x y z → eqM (mmul (madd x y) z) (madd (mmul x z) (mmul y z))) refl x y z)
  ; mul-sub = madd-law
  ; sub-mul = λ x y z → eqM-sound _ _ (all3M (λ x y z → eqM (mmul (madd x y) z) (madd (mmul x z) (mmul y z))) refl x y z)
  ; mul-one = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (mmul x m1) x) refl x)
  ; one-mul = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (mmul m1 x) x) refl x)
  ; add-zero = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (madd x m0) x) refl x)
  ; zero-add = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (madd m0 x) x) refl x)
  ; sub-self = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (madd x x) m0) refl x)
  ; sub-zero = λ x → eqM-sound _ _ (allM-sound (λ x → eqM (madd x m0) x) refl x)
  ; add-sub = λ x y → eqM-sound _ _ (all2M (λ x y → eqM (madd x (madd y x)) y) refl x y)
  ; sub-eq-self = λ x y h → eqM-sound _ _ (imp1 (eqM (madd x y) x) (eqM y m0)
      (all2M (λ x y → not (eqM (madd x y) x) || eqM y m0) refl x y) (toB h))
  }
  where
  madd-law : (x y z : M2) → mmul x (madd y z) ≡ madd (mmul x y) (mmul x z)
  madd-law x y z = eqM-sound _ _ (all3M (λ x y z → eqM (mmul x (madd y z)) (madd (mmul x y) (mmul x z))) refl x y z)

-- the qubit's six questions as matrices: a and its negation on the diagonal, b and its negation askew
emb : QW.Q → M2
emb QW.bot = m0
emb QW.top = m1
emb QW.a = mk true false false false
emb QW.a' = mk false false false true
emb QW.b = mk true true false false
emb QW.b' = mk false true false true

-- a and b do not commute: this is not a Boolean algebra of projections
emb-not-commuting : ¬ (mmul (emb QW.a) (emb QW.b) ≡ mmul (emb QW.b) (emb QW.a))
emb-not-commuting ()

open Theory f2
open OnLat M.mo2

and3 : {x y z : Bool} → x ≡ true → y ≡ true → z ≡ true → (x && (y && z)) ≡ true
and3 h1 h2 h3 = and-intro h1 (and-intro h2 h3)

-- the qubit's lattice (mo2) is a lattice of projections of this algebra
qubitRep : Rep
qubitRep = record
  { e = emb
  ; isP = λ x → eqM-sound _ _ (QW.allQ-sound (λ x → eqM (mmul (emb x) (emb x)) (emb x)) refl x)
  ; le-to = λ {x} {y} h → let k = imp1 (QW.leq x y) (eqM (mmul (emb x) (emb y)) (emb x) && eqM (mmul (emb y) (emb x)) (emb x))
                                  (M.all2-sound (λ x y → not (QW.leq x y) || (eqM (mmul (emb x) (emb y)) (emb x) && eqM (mmul (emb y) (emb x)) (emb x))) refl x y) h
                         in eqM-sound _ _ (and-l k) , eqM-sound _ _ (and-r {eqM (mmul (emb x) (emb y)) (emb x)} k)
  ; le-of = λ {x} {y} h → imp1 (eqM (mmul (emb x) (emb y)) (emb x) && eqM (mmul (emb y) (emb x)) (emb x)) (QW.leq x y)
      (M.all2-sound (λ x y → not (eqM (mmul (emb x) (emb y)) (emb x) && eqM (mmul (emb y) (emb x)) (emb x)) || QW.leq x y) refl x y)
      (and-intro (toB (fst h)) (toB (snd h)))
  ; neg = λ x → eqM-sound _ _ (QW.allQ-sound (λ x → eqM (emb (QW.neg x)) (madd m1 (emb x))) refl x)
  ; e-top = refl
  ; e-bot = refl
  ; sum = λ x y h → QW.join x y , eqM-sound _ _ (imp1 (eqM (mmul (emb x) (emb y)) m0 && eqM (mmul (emb y) (emb x)) m0)
      (eqM (emb (QW.join x y)) (madd (emb x) (emb y)))
      (M.all2-sound (λ x y → not (eqM (mmul (emb x) (emb y)) m0 && eqM (mmul (emb y) (emb x)) m0) || eqM (emb (QW.join x y)) (madd (emb x) (emb y))) refl x y)
      (and-intro (toB (fst h)) (toB (snd h))))
  }

-- a count on the matrices: QZ6's own on the six embedded questions (a certain: 2 of 2; b: 1 of 2), the same on the
-- two projections the lattice does not use
cnt : M2 → ℕ
cnt x = if eqM x m1 then 2 else if eqM x (emb QW.a) then 2 else if eqM x (emb QW.a') then 0 else if eqM x m0 then 0
        else if eqM (mmul x x) x then 1 else 0

eqN-sound : (m n : ℕ) → QW.eqN m n ≡ true → m ≡ n
eqN-sound zero zero _ = refl
eqN-sound zero (suc n) ()
eqN-sound (suc m) zero ()
eqN-sound (suc m) (suc n) h = cong suc (eqN-sound m n h)

cnt-additive : (p q : M2) → IsP p → IsP q → Orth p q → cnt (madd p q) ≡ cnt p + cnt q
cnt-additive p q hp hq h = eqN-sound _ _ (imp1 _ _ (all2M (λ p q → not (eqM (mmul p p) p && (eqM (mmul q q) q &&
    (eqM (mmul p q) m0 && eqM (mmul q p) m0))) || QW.eqN (cnt (madd p q)) (cnt p + cnt q)) refl p q)
  (and-intro (toB hp) (and-intro (toB hq) (and-intro (toB (fst h)) (toB (snd h))))))

qubitWt : NWt
qubitWt = record { c = cnt ; congr = cong cnt ; additive = λ {p} {q} → cnt-additive p q }

-- QZ6's count on the qubit, obtained from the general theorem: additivity on orthogonal projections is all it is
qubitRank : Q.Count.Counting.Count M.mo2
qubitRank = state-count qubitRep qubitWt

-- and it IS QZ6's count (twice), question by question
cnt-is-twice : (x : QW.Q) → cnt (emb x) ≡ M.twice x
cnt-is-twice x = eqN-sound _ _ (QW.allQ-sound (λ x → QW.eqN (cnt (emb x)) (M.twice x)) refl x)

-- ── the same for the probability: a scale that can add (0, 1/2, 1 and "more than one") ──

data H4 : Set where
  ho hh hi hx : H4

rk4 : H4 → ℕ
rk4 ho = 0
rk4 hh = 1
rk4 hi = 2
rk4 hx = 3

leB : ℕ → ℕ → Bool
leB zero _ = true
leB (suc m) zero = false
leB (suc m) (suc n) = leB m n

le4 : H4 → H4 → Bool
le4 x y = leB (rk4 x) (rk4 y)

co4 : H4 → H4
co4 ho = hi
co4 hh = hh
co4 hi = ho
co4 hx = ho

mn4 mx4 : H4 → H4 → H4
mn4 x y = if le4 x y then x else y
mx4 x y = if le4 x y then y else x

add4 : H4 → H4 → H4
add4 ho y = y
add4 hh ho = hh
add4 hh hh = hi
add4 hh hi = hx
add4 hh hx = hx
add4 hi ho = hi
add4 hi hh = hx
add4 hi hi = hx
add4 hi hx = hx
add4 hx _ = hx

all4 : (H4 → Bool) → Bool
all4 p = p ho && (p hh && (p hi && p hx))

all4-sound : (p : H4 → Bool) → all4 p ≡ true → (x : H4) → p x ≡ true
all4-sound p h ho = and-l h
all4-sound p h hh = and-l (and-r {p ho} h)
all4-sound p h hi = and-l (and-r {p hh} (and-r {p ho} h))
all4-sound p h hx = and-r {p hi} (and-r {p hh} (and-r {p ho} h))

all42 : (p : H4 → H4 → Bool) → all4 (λ x → all4 (λ y → p x y)) ≡ true → (x y : H4) → p x y ≡ true
all42 p h x y = all4-sound (λ y → p x y) (all4-sound (λ x → all4 (λ y → p x y)) h x) y

all43 : (p : H4 → H4 → H4 → Bool) → all4 (λ x → all4 (λ y → all4 (λ z → p x y z))) ≡ true → (x y z : H4) → p x y z ≡ true
all43 p h x y z = all4-sound (λ z → p x y z) (all42 (λ x y → all4 (λ z → p x y z)) h x y) z

imp2 : (x y z : Bool) → (not x || (not y || z)) ≡ true → x ≡ true → y ≡ true → z ≡ true
imp2 true true z h _ _ = h
imp2 true false z _ _ ()
imp2 false y z _ ()

half4 : Scale H4
half4 = record
  { _⊑_ = λ x y → le4 x y ≡ true ; zr = ho ; on = hi ; co = co4 ; mn = mn4 ; mx = mx4
  ; ⊑-trans = λ {x} {y} {z} → imp2 (le4 x y) (le4 y z) (le4 x z) (all43 (λ x y z → not (le4 x y) || (not (le4 y z) || le4 x z)) refl x y z)
  ; co-anti = λ {x} {y} → imp1 (le4 x y) (le4 (co4 y) (co4 x)) (all42 (λ x y → not (le4 x y) || le4 (co4 y) (co4 x)) refl x y)
  ; ⊑-mn = λ {p} {x} {y} → imp2 (le4 p x) (le4 p y) (le4 p (mn4 x y)) (all43 (λ p x y → not (le4 p x) || (not (le4 p y) || le4 p (mn4 x y))) refl p x y)
  ; mx-⊑ = λ {p} {x} {y} → imp2 (le4 x p) (le4 y p) (le4 (mx4 x y) p) (all43 (λ p x y → not (le4 x p) || (not (le4 y p) || le4 (mx4 x y) p)) refl p x y)
  ; ⊑-zero-of = λ p → imp1 (le4 hi (co4 p)) (le4 p ho) (all4-sound (λ p → not (le4 hi (co4 p)) || le4 p ho) refl p)
  }

eq4 : H4 → H4 → Bool
eq4 x y = QW.eqN (rk4 x) (rk4 y)

eq4-sound : (x y : H4) → eq4 x y ≡ true → x ≡ y
eq4-sound ho ho _ = refl
eq4-sound hh hh _ = refl
eq4-sound hi hi _ = refl
eq4-sound hx hx _ = refl
eq4-sound ho hh ()
eq4-sound ho hi ()
eq4-sound ho hx ()
eq4-sound hh ho ()
eq4-sound hh hi ()
eq4-sound hh hx ()
eq4-sound hi ho ()
eq4-sound hi hh ()
eq4-sound hi hx ()
eq4-sound hx ho ()
eq4-sound hx hh ()
eq4-sound hx hi ()

eq4-refl : (x : H4) → eq4 x x ≡ true
eq4-refl ho = refl
eq4-refl hh = refl
eq4-refl hi = refl
eq4-refl hx = refl

half4Add : SAdd half4
half4Add = record
  { sadd = add4
  ; ⊑-refl = λ x → all4-sound (λ x → le4 x x) refl x
  ; co-le = λ {x} {y} h → imp1 (eq4 (add4 x y) hi) (le4 y (co4 x)) (all42 (λ x y → not (eq4 (add4 x y) hi) || le4 y (co4 x)) refl x y)
      (subst (λ t → eq4 t hi ≡ true) (sym h) refl)
  ; le-co = λ {x} {y} h → imp1 (eq4 (add4 x y) hi) (le4 (co4 x) y) (all42 (λ x y → not (eq4 (add4 x y) hi) || le4 (co4 x) y) refl x y)
      (subst (λ t → eq4 t hi ≡ true) (sym h) refl)
  }

-- the Born weight of the qubit in the state where a is sure, on the matrices: QZ5's born on the six embedded
-- questions, one half on the two projections the lattice does not use
wgt : M2 → H4
wgt m = if eqM m m1 then hi else if eqM m (emb QW.a) then hi else if eqM m (emb QW.a') then ho else if eqM m m0 then ho
        else if eqM (mmul m m) m then hh else ho

wgt-additive : (p q : M2) → IsP p → IsP q → Orth p q → wgt (madd p q) ≡ add4 (wgt p) (wgt q)
wgt-additive p q hp hq h = eq4-sound _ _ (imp1 _ _ (all2M (λ p q → not (eqM (mmul p p) p && (eqM (mmul q q) q &&
    (eqM (mmul p q) m0 && eqM (mmul q p) m0))) || eq4 (wgt (madd p q)) (add4 (wgt p) (wgt q))) refl p q)
  (and-intro (toB hp) (and-intro (toB hq) (and-intro (toB (fst h)) (toB (snd h))))))

qubitBorn : Wt half4 half4Add
qubitBorn = record
  { w = wgt ; ok = λ _ → ⊤ ; ok-sub = λ _ _ → tt ; congr = cong wgt
  ; additive = λ {p} {q} → wgt-additive p q
  ; w-one = refl ; w-zero = refl
  ; le-add = λ {p} {q} _ _ → all42 (λ x y → le4 x (add4 x y)) refl (wgt p) (wgt q)
  ; zero-le = λ {p} _ _ → all4-sound (λ x → le4 ho x) refl (wgt p)
  }

-- QZ5's probability on the qubit, obtained from the general theorem
qubitProb : Q.Range.Range.Prob M.mo2 half4
qubitProb = state-prob half4 qubitRep qubitBorn (λ _ → tt)

-- and it IS QZ5's born, question by question (0, 1/2, 1 read in the larger scale)
up : M.H → H4
up M.o = ho
up M.h = hh
up M.i = hi

wgt-is-born : (q : QW.Q) → wgt (emb q) ≡ up (M.born q)
wgt-is-born q = eq4-sound _ _ (QW.allQ-sound (λ q → eq4 (wgt (emb q)) (up (M.born q))) refl q)
