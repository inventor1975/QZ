-- Q.Ctx — Kochen–Specker contextuality is a refutation that needs the stable reading; and the same formula is TRUE
-- in the lattice. Twin of research/qz/QZCtx.lean + QZCtxL.lean (Logik2, 2026-11-28). ctx B: "in every basis exactly
-- one atom is true" (a disjunction and every pair excluded). exOne-eval, ctx-eval; stableF-ctx-iff (all atoms dirty:
-- REFUTED IF STABLE ⟺ no assignment with exactly one true atom per basis, i.e. KS-uncolourable); ctx-not-refuted (the
-- strict REFUTED never holds, bases non-empty); ctx-true-in-lattice (any lattice of Q.Bridge with non-contradiction
-- x ∧ ¬x ≤ ⊥ — a named hypothesis —, complete orthogonal bases: the formula is ⊤); splits-pair (Q.Stable's Splits
-- contains the compatibility x ≤ (x ∧ y) ∨ (x ∧ ¬y)). Not here: the 18-vector instance (Lean: QZCtx.ks18_*).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Ctx where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (Pair; comb; rd; atomR; containsB; clEval; cleans; stableF; refutedR)
open import Q.Bridge using (NLat; module Bridge)
open import Q.Stable using (module Stable)

bigOr : List ℕ → Fm
bigOr [] = bot
bigOr (a ∷ as) = disj (atom a) (bigOr as)

allNot : ℕ → List ℕ → Fm
allNot a [] = top
allNot a (b ∷ bs) = conj (neg (conj (atom a) (atom b))) (allNot a bs)

excl : List ℕ → Fm
excl [] = top
excl (a ∷ as) = conj (allNot a as) (excl as)

exOne : List ℕ → Fm
exOne b = conj (bigOr b) (excl b)

ctx : List (List ℕ) → Fm
ctx [] = top
ctx (b ∷ bs) = conj (exOne b) (ctx bs)

isZero isOne : ℕ → Bool
isZero zero = true
isZero (suc _) = false
isOne zero = false
isOne (suc n) = isZero n

cnt : (ℕ → Bool) → List ℕ → ℕ
cnt c [] = zero
cnt c (a ∷ as) = if c a then suc (cnt c as) else cnt c as

absorb : (x y : Bool) → (x && (x || y)) ≡ x
absorb true _ = refl
absorb false _ = refl

one-of : (n : ℕ) → (not (isZero n) && (isZero n || isOne n)) ≡ isOne n
one-of zero = refl
one-of (suc _) = refl

bigOr-eval : (c : ℕ → Bool) (b : List ℕ) → clEval c (bigOr b) ≡ not (isZero (cnt c b))
bigOr-eval c [] = refl
bigOr-eval c (a ∷ as) = st (c a) (cnt c as) (bigOr-eval c as)
  where
  st : (x : Bool) (n : ℕ) {y : Bool} → y ≡ not (isZero n) → (x || y) ≡ not (isZero (if x then suc n else n))
  st true n h = refl
  st false n h = h

orT : (x : Bool) → true ≡ (x || true)
orT true = refl
orT false = refl

allNot-eval : (c : ℕ → Bool) (a : ℕ) (bs : List ℕ) → clEval c (allNot a bs) ≡ (not (c a) || isZero (cnt c bs))
allNot-eval c a [] = orT (not (c a))
allNot-eval c a (b ∷ bs) = st (c a) (c b) (cnt c bs) (allNot-eval c a bs)
  where
  st : (x y : Bool) (n : ℕ) {z : Bool} → z ≡ (not x || isZero n) →
    (not (x && y) && z) ≡ (not x || isZero (if y then suc n else n))
  st false y n h = h
  st true true n h = refl
  st true false n h = h

-- at most one
excl-eval : (c : ℕ → Bool) (b : List ℕ) → clEval c (excl b) ≡ (isZero (cnt c b) || isOne (cnt c b))
excl-eval c [] = refl
excl-eval c (a ∷ as) = st (c a) (cnt c as) (allNot-eval c a as) (excl-eval c as)
  where
  st : (x : Bool) (n : ℕ) {u w : Bool} → u ≡ (not x || isZero n) → w ≡ (isZero n || isOne n) →
    (u && w) ≡ (isZero (if x then suc n else n) || isOne (if x then suc n else n))
  st true n h1 h2 = trans (cong₂ _&&_ h1 h2) (absorb (isZero n) (isOne n))
  st false n h1 h2 = cong₂ _&&_ h1 h2

-- CLASSICALLY, "exactly one" is exactly one
exOne-eval : (c : ℕ → Bool) (b : List ℕ) → clEval c (exOne b) ≡ isOne (cnt c b)
exOne-eval c b = trans (cong₂ _&&_ (bigOr-eval c b) (excl-eval c b)) (one-of (cnt c b))

allOne : (ℕ → Bool) → List (List ℕ) → Bool
allOne c [] = true
allOne c (b ∷ bs) = isOne (cnt c b) && allOne c bs

ctx-eval : (c : ℕ → Bool) (B : List (List ℕ)) → clEval c (ctx B) ≡ allOne c B
ctx-eval c [] = refl
ctx-eval c (b ∷ bs) = cong₂ _&&_ (exOne-eval c b) (ctx-eval c bs)

module Dirty {v : ℕ → V} (hv : (n : ℕ) → v n ≡ Z) where

  cleans-all : (c : ℕ → Bool) → cleans v c
  cleans-all c n = subst (λ x → containsB (c n) (subs x) ≡ true) (sym (hv n)) (cz (c n))
    where
    cz : (b : Bool) → containsB b (subs Z) ≡ true
    cz true = refl
    cz false = refl

  -- REFUTED IF STABLE ⟺ KOCHEN–SPECKER UNCOLOURABLE
  stableF-ctx-iff : (B : List (List ℕ)) → stableF v (ctx B) ↔ ((c : ℕ → Bool) → allOne c B ≡ false)
  stableF-ctx-iff B = mk↔ (λ h c → trans (sym (ctx-eval c B)) (h c (cleans-all c))) (λ h c _ → trans (ctx-eval c B) (h c))

  rd-atom : (n : ℕ) → rd v (atom n) ≡ (true , true)
  rd-atom n = cong atomR (hv n)

  comb-and-fst : (p q : Pair) → fst p ≡ true → fst q ≡ true → fst (comb _&&_ p q) ≡ true
  comb-and-fst (true , _) (true , _) refl refl = refl
  comb-and-fst (false , _) _ () _
  comb-and-fst (true , _) (false , _) _ ()

  rd-negpair : (a b : ℕ) → rd v (neg (conj (atom a) (atom b))) ≡ (true , true)
  rd-negpair a b = cong₂ (λ p q → snd (comb _&&_ p q) , fst (comb _&&_ p q)) (rd-atom a) (rd-atom b)

  allNot-fst : (a : ℕ) (bs : List ℕ) → fst (rd v (allNot a bs)) ≡ true
  allNot-fst a [] = refl
  allNot-fst a (b ∷ bs) = comb-and-fst (rd v (neg (conj (atom a) (atom b)))) (rd v (allNot a bs))
    (cong fst (rd-negpair a b)) (allNot-fst a bs)

  excl-fst : (b : List ℕ) → fst (rd v (excl b)) ≡ true
  excl-fst [] = refl
  excl-fst (a ∷ as) = comb-and-fst (rd v (allNot a as)) (rd v (excl as)) (allNot-fst a as) (excl-fst as)

  comb-or-tt : (q : Pair) → (fst q || snd q) ≡ true → fst (comb _||_ (true , true) q) ≡ true
  comb-or-tt (true , _) _ = refl
  comb-or-tt (false , true) _ = refl
  comb-or-tt (false , false) ()

  or-l : {x : Bool} (y : Bool) → x ≡ true → (x || y) ≡ true
  or-l y refl = refl

  mutual
    bigOr-fst : (a : ℕ) (as : List ℕ) → fst (rd v (bigOr (a ∷ as))) ≡ true
    bigOr-fst a as = subst (λ p → fst (comb _||_ p (rd v (bigOr as))) ≡ true) (sym (rd-atom a))
      (comb-or-tt (rd v (bigOr as)) (bigOr-some as))

    bigOr-some : (b : List ℕ) → (fst (rd v (bigOr b)) || snd (rd v (bigOr b))) ≡ true
    bigOr-some [] = refl
    bigOr-some (a ∷ as) = or-l (snd (rd v (bigOr (a ∷ as)))) (bigOr-fst a as)

  NonEmpty : List (List ℕ) → Set
  NonEmpty [] = ⊤
  NonEmpty (b ∷ bs) = ¬ (b ≡ []) × NonEmpty bs

  ctx-fst : (B : List (List ℕ)) → NonEmpty B → fst (rd v (ctx B)) ≡ true
  ctx-fst [] _ = refl
  ctx-fst ([] ∷ bs) (h , _) = ⊥-elim (h refl)
  ctx-fst ((a ∷ as) ∷ bs) (_ , hs) = comb-and-fst (rd v (exOne (a ∷ as))) (rd v (ctx bs))
    (comb-and-fst (rd v (bigOr (a ∷ as))) (rd v (excl (a ∷ as))) (bigOr-fst a as) (excl-fst (a ∷ as))) (ctx-fst bs hs)

  -- BUT NEVER STRICTLY REFUTED
  ctx-not-refuted : (B : List (List ℕ)) → NonEmpty B → ¬ refutedR v (ctx B)
  ctx-not-refuted B hB h = t≢f (trans (sym (ctx-fst B hB)) h)
    where
    t≢f : true ≡ false → ⊥
    t≢f ()

-- ── the lattice side ──
module Lat {A : Set} (L : NLat A) where
  open NLat L
  open Bridge L using (qe)
  open Stable L using (Splits)

  OrthTo : (ℕ → A) → ℕ → List ℕ → Set
  OrthTo val a [] = ⊤
  OrthTo val a (b ∷ bs) = (val a ≤ ng (val b)) × OrthTo val a bs

  Orth : (ℕ → A) → List ℕ → Set
  Orth val [] = ⊤
  Orth val (a ∷ as) = OrthTo val a as × Orth val as

  Good : (ℕ → A) → List (List ℕ) → Set
  Good val [] = ⊤
  Good val (b ∷ bs) = ((tp ≤ qe val (bigOr b)) × Orth val b) × Good val bs

  module _ (nc : (x : A) → meet (ng x) x ≤ bt) (val : ℕ → A) where
    excl-pair-top : (a b : ℕ) → val a ≤ ng (val b) → tp ≤ ng (meet (val a) (val b))
    excl-pair-top a b h = le-trans (le-neg-bot tp)
      (anti (le-trans (le-meet (le-trans (meet-le-l (val a) (val b)) h) (meet-le-r (val a) (val b))) (nc (val b))))

    allNot-top : (a : ℕ) (bs : List ℕ) → OrthTo val a bs → tp ≤ qe val (allNot a bs)
    allNot-top a [] _ = le-top tp
    allNot-top a (b ∷ bs) (h , hs) = le-meet (excl-pair-top a b h) (allNot-top a bs hs)

    excl-top : (b : List ℕ) → Orth val b → tp ≤ qe val (excl b)
    excl-top [] _ = le-top tp
    excl-top (a ∷ as) (h , hs) = le-meet (allNot-top a as h) (excl-top as hs)

    -- THE KOCHEN–SPECKER FORMULA IS TRUE IN THE LATTICE
    ctx-true-in-lattice : (B : List (List ℕ)) → Good val B → tp ≤ qe val (ctx B)
    ctx-true-in-lattice [] _ = le-top tp
    ctx-true-in-lattice (b ∷ bs) ((hc , ho) , hs) = le-meet (le-meet hc (excl-top b ho)) (ctx-true-in-lattice bs hs)

  splits-pair : (s x y : A) (rest : List A) → Splits s (x ∷ y ∷ rest) →
    meet s x ≤ join (meet (meet s x) y) (meet (meet s x) (ng y))
  splits-pair s x y rest h = fst (fst (snd h))
