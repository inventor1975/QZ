-- Q.Comm — layer 2's splitting condition read in the algebra of projections: questions that COMMUTE split, and a
-- splitting forces commuting. Twin of research/qz/QZ9.lean (Logik1, 2026-11-28). With an associative algebra:
-- meet-of-comm (for commuting members of a lattice holding their product, the meet IS the product), comm-split
-- (commuting → splitting), split-comm (splitting → commuting, no associativity), comm-Splits (a list commuting with
-- what is known and with one another gives Q.Stable's Splits), stable-sound-commuting / stableF-sound-commuting
-- (the kernel's IF STABLE verdicts hold in the lattice there). mat-assoc (matrices over Q.OF), f2-assoc, qubit-closed,
-- qubit-splits, qubit-no-split (b does not split along a because they do not commute). --safe --without-K. Written
-- with AI (Logik2).
module Q.Comm where

open import Prelude.Base
open import Prelude.List
open import ZTL.Values using (V)
open import ZTL.Formula using (Fm)
open import ZTL.ZRead using (stableT; stableF)
open import Q.Bridge using (NLat; module Bridge)
open import Q.Stable using (DirtyIn; mapL; module Stable)
open import Q.OF
open import Q.Proj using (Alg; module Theory; f2; eqM-sound; all3M; eqM; mmul; emb; qubitRep; imp1; toB)
import Q.Born
import ZTL.QuantumWitness as QW
import Q.MO2 as M

module Algebra {A : Set} (R : Alg A) where
  open Alg R
  open Theory R

  -- multiplication is associative
  Assoc : Set
  Assoc = (a b c : A) → mul (mul a b) c ≈ mul a (mul b c)

  -- the two commute
  Cm : A → A → Set
  Cm p q = mul p q ≈ mul q p

  cm-symm : {p q : A} → Cm p q → Cm q p
  cm-symm h = ≈-sym h

  cm-congr : {p p' q q' : A} → p ≈ p' → q ≈ q' → Cm p q → Cm p' q'
  cm-congr hp hq h = ≈-trans (mul-congr (≈-sym hp) (≈-sym hq)) (≈-trans h (mul-congr hq hp))

  -- p commutes with q → p commutes with 1 − q
  cm-ng : {p q : A} → Cm p q → Cm p (ng q)
  cm-ng {p} {q} h = ≈-trans (≈-trans (mul-sub p one q) (sub-congr (mul-one p) (≈-refl _)))
    (≈-sym (≈-trans (sub-mul one q p) (sub-congr (one-mul p) (≈-sym h))))

  module _ (hA : Assoc) where
    cm-mul : {p q r : A} → Cm p r → Cm q r → Cm (mul p q) r
    cm-mul {p} {q} {r} h1 h2 = ≈-trans (hA p q r) (≈-trans (mul-congr (≈-refl p) h2) (≈-trans (≈-sym (hA p r q))
      (≈-trans (mul-congr h1 (≈-refl q)) (hA r p q))))

    mul-absorb-r : (p : A) {q : A} → IsP q → mul (mul p q) q ≈ mul p q
    mul-absorb-r p {q} hq = ≈-trans (hA p q q) (mul-congr (≈-refl p) hq)

    mul-absorb-l : {p : A} → IsP p → (q : A) → mul p (mul p q) ≈ mul p q
    mul-absorb-l {p} hp q = ≈-trans (≈-sym (hA p p q)) (mul-congr hp (≈-refl q))

    -- the product of two commuting projections is a part of the first, of the second, and the greatest such
    mul-le-l : {p q : A} → IsP p → Cm p q → Le (mul p q) p
    mul-le-l {p} {q} hp hc = ≈-trans (hA p q p) (≈-trans (mul-congr (≈-refl p) (≈-sym hc)) (mul-absorb-l hp q)) , mul-absorb-l hp q

    mul-le-r : {p q : A} → IsP q → Cm p q → Le (mul p q) q
    mul-le-r {p} {q} hq hc = mul-absorb-r p hq ,
      ≈-trans (≈-sym (hA q p q)) (≈-trans (mul-congr (≈-sym hc) (≈-refl q)) (mul-absorb-r p hq))

    le-mul : {r p q : A} → Le r p → Le r q → Le r (mul p q)
    le-mul {r} {p} {q} h1 h2 = ≈-trans (≈-sym (hA r p q)) (≈-trans (mul-congr (fst h1) (≈-refl q)) (fst h2)) ,
      ≈-trans (hA p q r) (≈-trans (mul-congr (≈-refl p) (snd h2)) (snd h1))

  -- p = p·q + p·(1 − q)
  split-id : (p q : A) → add (mul p q) (mul p (ng q)) ≈ p
  split-id p q = ≈-trans (add-congr (≈-refl _) (≈-trans (mul-sub p one q) (sub-congr (mul-one p) (≈-refl _)))) (add-sub (mul p q) p)

  -- ── in a lattice of projections ──
  module InLat {B : Set} (L : NLat B) where
    open NLat L renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng)
    open OnLat L
    open Rep

    -- the lattice holds the product of two commuting members
    Closed : Rep → Set
    Closed E = (x y : B) → Cm (e E x) (e E y) → Σ B (λ t → e E t ≈ mul (e E x) (e E y))

    module _ (hA : Assoc) (E : Rep) (hcl : Closed E) where

      -- FOR COMMUTING PROJECTIONS THE MEET IS THE PRODUCT
      meet-of-comm : (x y : B) → Cm (e E x) (e E y) → e E (lmeet x y) ≈ mul (e E x) (e E y)
      meet-of-comm x y hc = go (hcl x y hc)
        where
        go : Σ B (λ t → e E t ≈ mul (e E x) (e E y)) → e E (lmeet x y) ≈ mul (e E x) (e E y)
        go (t , ht) = ≈-trans (le-antisym h2 h1) ht
          where
          htx : t ≤L x
          htx = le-of E (le-congr (≈-sym ht) (≈-refl _) (mul-le-l hA (isP E x) hc))
          hty : t ≤L y
          hty = le-of E (le-congr (≈-sym ht) (≈-refl _) (mul-le-r hA (isP E y) hc))
          h1 : Le (e E t) (e E (lmeet x y))
          h1 = le-to E (le-meet htx hty)
          h2 : Le (e E (lmeet x y)) (e E t)
          h2 = le-congr (≈-refl _) (≈-sym ht) (le-mul hA (le-to E (meet-le-l x y)) (le-to E (meet-le-r x y)))

      -- COMMUTING → SPLITTING
      comm-split : (s a : B) → Cm (e E s) (e E a) → s ≤L ljoin (lmeet s a) (lmeet s (lng a))
      comm-split s a hc = go (sum E (lmeet s a) (lmeet s (lng a)) (cells-orth E s a))
        where
        mm1 = meet-of-comm s a hc
        hc' : Cm (e E s) (e E (lng a))
        hc' = cm-congr (≈-refl _) (≈-sym (neg E a)) (cm-ng hc)
        mm2 : e E (lmeet s (lng a)) ≈ mul (e E s) (ng (e E a))
        mm2 = ≈-trans (meet-of-comm s (lng a) hc') (mul-congr (≈-refl _) (neg E a))
        go : Σ B (λ t → e E t ≈ add (e E (lmeet s a)) (e E (lmeet s (lng a)))) → s ≤L ljoin (lmeet s a) (lmeet s (lng a))
        go (t , ht) = le-trans hst htj
          where
          hts : e E t ≈ e E s
          hts = ≈-trans ht (≈-trans (add-congr mm1 mm2) (split-id (e E s) (e E a)))
          hst : s ≤L t
          hst = le-of E (le-congr (≈-refl _) (≈-sym hts) (isP E s , isP E s))
          htj : t ≤L ljoin (lmeet s a) (lmeet s (lng a))
          htj = le-of E (le-congr (≈-sym ht) (≈-refl _) (add-le (le-to E (le-join-l _ _)) (le-to E (le-join-r _ _))))

    -- SPLITTING → COMMUTING (no associativity needed)
    split-comm : (E : Rep) (s a : B) → s ≤L ljoin (lmeet s a) (lmeet s (lng a)) → Cm (e E s) (e E a)
    split-comm E s a h = ≈-trans l1 (≈-sym l2)
      where
      hs = split-sum E s a h
      hu : Le (e E (lmeet s a)) (e E a)
      hu = le-to E (meet-le-r s a)
      hu' : Orth (e E (lmeet s (lng a))) (e E a)
      hu' = orth-of-le-ng (le-congr (≈-refl _) (neg E a) (le-to E (meet-le-r s (lng a))))
      l1 : mul (e E s) (e E a) ≈ e E (lmeet s a)
      l1 = ≈-trans (mul-congr hs (≈-refl _)) (≈-trans (add-mul _ _ _) (≈-trans (add-congr (fst hu) (fst hu')) (add-zero _)))
      l2 : mul (e E a) (e E s) ≈ e E (lmeet s a)
      l2 = ≈-trans (mul-congr (≈-refl _) hs) (≈-trans (mul-add _ _ _) (≈-trans (add-congr (snd hu) (snd hu')) (add-zero _)))

    -- ── a whole list: one context ──
    CommAll : Rep → A → List B → Set
    CommAll E p [] = ⊤
    CommAll E p (x ∷ xs) = Cm p (e E x) × CommAll E p xs

    Pairwise : Rep → List B → Set
    Pairwise E [] = ⊤
    Pairwise E (x ∷ xs) = CommAll E (e E x) xs × Pairwise E xs

    commAll-congr : (E : Rep) {p p' : A} → p ≈ p' → (xs : List B) → CommAll E p xs → CommAll E p' xs
    commAll-congr E hp [] _ = tt
    commAll-congr E hp (_ ∷ xs) h = cm-congr hp (≈-refl _) (fst h) , commAll-congr E hp xs (snd h)

    commAll-mul : (hA : Assoc) (E : Rep) {p q : A} (xs : List B) → CommAll E p xs → CommAll E q xs → CommAll E (mul p q) xs
    commAll-mul hA E [] _ _ = tt
    commAll-mul hA E (_ ∷ xs) h1 h2 = cm-mul hA (fst h1) (fst h2) , commAll-mul hA E xs (snd h1) (snd h2)

    commAll-ng : (E : Rep) {q : A} (xs : List B) → CommAll E q xs → CommAll E (ng q) xs
    commAll-ng E [] _ = tt
    commAll-ng E (_ ∷ xs) h = cm-symm (cm-ng (cm-symm (fst h))) , commAll-ng E xs (snd h)

    open Stable L using (Splits; stable-sound-on; stableF-sound-on)
    open Bridge L using (qe; AgreesOn)

    -- ONE CONTEXT SPLITS: questions commuting with what is known and with one another split the state
    comm-Splits : (hA : Assoc) (E : Rep) (hcl : Closed E) (xs : List B) (s : B) → CommAll E (e E s) xs → Pairwise E xs → Splits s xs
    comm-Splits hA E hcl [] s _ _ = tt
    comm-Splits hA E hcl (x ∷ xs) s h1 h2 =
      comm-split hA E hcl s x hx , comm-Splits hA E hcl xs (lmeet s x) c1 (snd h2) , comm-Splits hA E hcl xs (lmeet s (lng x)) c2 (snd h2)
      where
      hx : Cm (e E s) (e E x)
      hx = fst h1
      hnx : Cm (e E s) (e E (lng x))
      hnx = cm-congr (≈-refl _) (≈-sym (neg E x)) (cm-ng hx)
      c1 : CommAll E (e E (lmeet s x)) xs
      c1 = commAll-congr E (≈-sym (meet-of-comm hA E hcl s x hx)) xs (commAll-mul hA E xs (snd h1) (fst h2))
      cn : CommAll E (e E (lng x)) xs
      cn = commAll-congr E (≈-sym (neg E x)) xs (commAll-ng E xs (fst h2))
      c2 : CommAll E (e E (lmeet s (lng x))) xs
      c2 = commAll-congr E (≈-sym (meet-of-comm hA E hcl s (lng x) hnx)) xs (commAll-mul hA E xs (snd h1) cn)

    -- LAYER 2 FROM COMMUTATION: a verdict EARNED IF STABLE holds in the lattice where the dirty questions commute
    stable-sound-commuting : (hA : Assoc) (E : Rep) (hcl : Closed E) (s : B) (v : ℕ → V) (val : ℕ → B) (zs : List ℕ) (φ : Fm) →
      AgreesOn s v val φ → DirtyIn v zs φ → CommAll E (e E s) (mapL val zs) → Pairwise E (mapL val zs) → stableT v φ → s ≤L qe val φ
    stable-sound-commuting hA E hcl s v val zs φ ag hz hc hp st =
      stable-sound-on s v val zs φ ag hz (comm-Splits hA E hcl (mapL val zs) s hc hp) st

    -- …and REFUTED IF STABLE is false there
    stableF-sound-commuting : (hA : Assoc) (E : Rep) (hcl : Closed E) (s : B) (v : ℕ → V) (val : ℕ → B) (zs : List ℕ) (φ : Fm) →
      AgreesOn s v val φ → DirtyIn v zs φ → CommAll E (e E s) (mapL val zs) → Pairwise E (mapL val zs) → stableF v φ → s ≤L lng (qe val φ)
    stableF-sound-commuting hA E hcl s v val zs φ ag hz hc hp st =
      stableF-sound-on s v val zs φ ag hz (comm-Splits hA E hcl (mapL val zs) s hc hp) st

-- ═══ the matrices are associative ═══

mat-assoc : {β : Set} (F : OF β) (l : List ℕ) (hn : Q.Born.NoDup F l) → Algebra.Assoc (Q.Born.matAlg F l hn)
mat-assoc F l hn a b c i j _ _ =
  trans (S-congr _ (λ k → S l (λ m → mul (mul (a i m) (b m k)) (c k j))) l
          (λ k _ → sym (S-mul-right (c k j) (λ m → mul (a i m) (b m k)) l)))
    (trans (S-swap (λ k m → mul (mul (a i m) (b m k)) (c k j)) l l)
      (S-congr _ _ l (λ m _ → trans (S-congr _ (λ k → mul (a i m) (mul (b m k) (c k j))) l (λ k _ → mul-assoc _ _ _))
        (S-mul (a i m) (λ k → mul (b m k) (c k j)) l))))
  where
  open OF F
  open OFL F

-- ═══ the 2×2 example: a and b do not commute, and b does not split along a ═══

f2-assoc : Algebra.Assoc f2
f2-assoc x y z = eqM-sound _ _ (all3M (λ x y z → eqM (mmul (mmul x y) z) (mmul x (mmul y z))) refl x y z)

open Algebra f2
open InLat M.mo2

qubit-closed : Closed qubitRep
qubit-closed x y h = QW.meet x y , eqM-sound _ _ (imp1 (eqM (mmul (emb x) (emb y)) (mmul (emb y) (emb x)))
  (eqM (emb (QW.meet x y)) (mmul (emb x) (emb y)))
  (M.all2-sound (λ x y → not (eqM (mmul (emb x) (emb y)) (mmul (emb y) (emb x))) || eqM (emb (QW.meet x y)) (mmul (emb x) (emb y))) refl x y)
  (toB h))

-- a commutes with its own negation: the top splits along a (one context)
qubit-splits : NLat._≤_ M.mo2 QW.top (QW.join (QW.meet QW.top QW.a) (QW.meet QW.top (QW.neg QW.a)))
qubit-splits = comm-split f2-assoc qubitRep qubit-closed QW.top QW.a refl

-- b does not split along a — because they do not commute (QZ4's mo2-no-split, now with its reason)
qubit-no-split : ¬ (NLat._≤_ M.mo2 QW.b (QW.join (QW.meet QW.b QW.a) (QW.meet QW.b (QW.neg QW.a))))
qubit-no-split h = nope (split-comm qubitRep QW.b QW.a h)
  where
  nope : ¬ (mmul (emb QW.b) (emb QW.a) ≡ mmul (emb QW.a) (emb QW.b))
  nope ()
