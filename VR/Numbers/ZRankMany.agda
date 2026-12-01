-- VR.Numbers.ZRankMany — why znumsolve._solve_rank_many may read the rank-one parameters at their corners. Twin of
-- ../ZTL/lean/ZRankMany.lean (2026-11-27). Over any ordered commutative ring with the field laws used as module
-- parameters (antisymmetry, totality of ≤, a decision of = 0, an inverse of a nonzero element, the monotone product);
-- instantiated at VR's pre-rationals in OnQ, where every law is a theorem of RationalsOp.
--
--   rank-one-monotone — [A | b](q) = [A | b](ql) + (q − ql)·w·[y | β] (rank one in q), a solution xs q at every
--   q ∈ [ql, qh], unique there ⇒ every coordinate of xs is MONOTONE on [ql, qh].
--   corners — monotone in each coordinate ⇒ every value lies between its values at two corners.
--   rank-one-corners — the solver's claim: every rank-one parameter of rank one along its line and the solution
--   unique on the box ⇒ every unknown's value lies between its values at two corners of the box.
--
-- NOT covered (a named premise, as in Lean): the rank-MANY parameter's own direction (Sturm).
-- Each ring step is one eq-of-normC term, each linear step one `lin` certificate, written by tools/gen/agdagen.py
-- from tools/gen/ZRankMany.agda.in and re-checked here. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZRankMany where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RealsOp using (qmul-nonneg)

module _ {A : Set} (O : OCR A) where
  open OCR O
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN O using (hypsOK) renaming (le-of-cert to lin)

  E : List A → ℕ → A
  E = envOf zer

  sub : A → A → A
  sub a b = add a (neg b)

  -- Σ_{c ∈ l} f c
  lsum : (ℕ → A) → List ℕ → A
  lsum f [] = zer
  lsum f (c ∷ l) = add (f c) (lsum f l)

  lsum-congr : (f g : ℕ → A) (l : List ℕ) → ((c : ℕ) → c ∈ l → r (f c) (g c)) → r (lsum f l) (lsum g l)
  lsum-congr f g [] h = r-refl zer
  lsum-congr f g (c ∷ l) h = add-congr (h c here) (lsum-congr f g l (λ d hd → h d (there hd)))

  lsum-add : (f g : ℕ → A) (l : List ℕ) → r (lsum (λ c → add (f c) (g c)) l) (add (lsum f l) (lsum g l))
  lsum-add f g [] = (eq-of-normC (E []) pzero (padd pzero pzero) refl)
  lsum-add f g (c ∷ l) = r-trans (add-congr (r-refl (add (f c) (g c))) (lsum-add f g l))
    (eq-of-normC (E ((f c) ∷ (g c) ∷ (lsum f l) ∷ (lsum g l) ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)

  lsum-smul : (k : A) (f : ℕ → A) (l : List ℕ) → r (lsum (λ c → mul k (f c)) l) (mul k (lsum f l))
  lsum-smul k f [] = (eq-of-normC (E ((k) ∷ [])) pzero (pmul (atom 0) pzero) refl)
  lsum-smul k f (c ∷ l) = r-trans (add-congr (r-refl (mul k (f c))) (lsum-smul k f l))
    (eq-of-normC (E ((k) ∷ (f c) ∷ (lsum f l) ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (pmul (atom 0) (padd (atom 1) (atom 2))) refl)

  lsum-neg : (f : ℕ → A) (l : List ℕ) → r (lsum (λ c → neg (f c)) l) (neg (lsum f l))
  lsum-neg f [] = (eq-of-normC (E []) pzero (pneg pzero) refl)
  lsum-neg f (c ∷ l) = r-trans (add-congr (r-refl (neg (f c))) (lsum-neg f l)) (eq-of-normC (E ((f c) ∷ (lsum f l) ∷ [])) (padd (pneg (atom 0)) (pneg (atom 1))) (pneg (padd (atom 0) (atom 1))) refl)

  -- Σ g·(a·(x − x')) = a·(Σ g·x − Σ g·x')
  lsum-comb : (g x x' : ℕ → A) (a : A) (l : List ℕ) →
    r (lsum (λ c → mul (g c) (mul a (sub (x c) (x' c)))) l) (mul a (sub (lsum (λ c → mul (g c) (x c)) l) (lsum (λ c → mul (g c) (x' c)) l)))
  lsum-comb g x x' a [] = (eq-of-normC (E ((a) ∷ [])) pzero (pmul (atom 0) (padd pzero (pneg pzero))) refl)
  lsum-comb g x x' a (c ∷ l) = r-trans (add-congr (r-refl (mul (g c) (mul a (sub (x c) (x' c))))) (lsum-comb g x x' a l))
    (eq-of-normC (E ((g c) ∷ (a) ∷ (x c) ∷ (x' c) ∷ (lsum (λ d → mul (g d) (x d)) l) ∷ (lsum (λ d → mul (g d) (x' d)) l) ∷ [])) (padd (pmul (atom 0) (pmul (atom 1) (padd (atom 2) (pneg (atom 3))))) (pmul (atom 1) (padd (atom 4) (pneg (atom 5))))) (pmul (atom 1) (padd (padd (pmul (atom 0) (atom 2)) (atom 4)) (pneg (padd (pmul (atom 0) (atom 3)) (atom 5))))) refl)

  -- a linear system over the columns cols and the rows rows, its coefficients depending on q
  record Sys : Set where
    field
      rows cols : List ℕ
      mA : A → ℕ → ℕ → A
      vb : A → ℕ → A

  -- RANK ONE in q, based at ql: [A | b](q) = [A | b](ql) + (q − ql)·w·[y | β]
  record RankOne (S : Sys) (ql : A) : Set where
    field
      w y : ℕ → A
      β : A
      hA : (q : A) (rr c : ℕ) → r (Sys.mA S q rr c) (add (Sys.mA S ql rr c) (mul (mul (sub q ql) (w rr)) (y c)))
      hb : (q : A) (rr : ℕ) → r (Sys.vb S q rr) (add (Sys.vb S ql rr) (mul (mul (sub q ql) (w rr)) β))

  -- the p-th coordinate set to t
  sel : {P : Set} → Dec P → A → A → A
  sel (yes _) a b = a
  sel (no _) a b = b

  setc : (ℕ → A) → ℕ → A → ℕ → A
  setc p v t j = sel (j ≟ℕ v) t (p j)

  eq-r : (p : ℕ → A) {j v : ℕ} → j ≡ v → r (p v) (p j)
  eq-r p {j} refl = r-refl (p j)

  setc-eq : (p : ℕ → A) {v u : ℕ} (t : A) → u ≡ v → r (setc p v t u) t
  setc-eq p {v} {u} t e = go (u ≟ℕ v)
    where
    go : (d : Dec (u ≡ v)) → r (sel d t (p u)) t
    go (yes _) = r-refl t
    go (no ne) = ⊥-elim (ne e)

  setc-other : (p : ℕ → A) {v j : ℕ} (t : A) → ¬ (j ≡ v) → r (setc p v t j) (p j)
  setc-other p {v} {j} t ne = go (j ≟ℕ v)
    where
    go : (d : Dec (j ≡ v)) → r (sel d t (p j)) (p j)
    go (yes e) = ⊥-elim (ne e)
    go (no _) = r-refl (p j)

  setc-same : (p : ℕ → A) (v j : ℕ) → r (setc p v (p v) j) (p j)
  setc-same p v j = go (j ≟ℕ v)
    where
    go : (d : Dec (j ≡ v)) → r (sel d (p v) (p j)) (p j)
    go (yes e) = eq-r p e
    go (no _) = r-refl (p j)

  mem-tail : {u v : ℕ} {L : List ℕ} → u ∈ (v ∷ L) → ¬ (u ≡ v) → u ∈ L
  mem-tail here ne = ⊥-elim (ne refl)
  mem-tail (there h) ne = h

  mem-head : {j v : ℕ} {L : List ℕ} → j ≡ v → j ∈ (v ∷ L)
  mem-head refl = here

  m⊎ : {P Q P' Q' : Set} → (P → P') → (Q → Q') → P ⊎ Q → P' ⊎ Q'
  m⊎ f g (inl a) = inl (f a)
  m⊎ f g (inr b) = inr (g b)

  -- the box of the coordinates full
  InB : (ℕ → A) → (ℕ → A) → List ℕ → (ℕ → A) → Set
  InB lo hi full p = (v : ℕ) → v ∈ full → le (lo v) (p v) × le (p v) (hi v)

  inB-setc : (lo hi : ℕ → A) (full : List ℕ) {p : ℕ → A} → InB lo hi full p → {v : ℕ} → v ∈ full → {t : A} →
    le (lo v) t → le t (hi v) → InB lo hi full (setc p v t)
  inB-setc lo hi full {p} hp {v} hv {t} h1 h2 u hu = go (u ≟ℕ v)
    where
    go : Dec (u ≡ v) → le (lo u) (setc p v t u) × le (setc p v t u) (hi u)
    go (yes e) = le-respects (eq-r lo e) (r-symm (setc-eq p t e)) h1 , le-respects (r-symm (setc-eq p t e)) (eq-r hi e) h2
    go (no ne) = le-respects (r-refl (lo u)) (r-symm (setc-other p t ne)) (fst (hp u hu)) ,
                 le-respects (r-symm (setc-other p t ne)) (r-refl (hi u)) (snd (hp u hu))

  -- a corner on the coordinates L, agreeing with p off them
  CornerOf : (lo hi : ℕ → A) → List ℕ → (ℕ → A) → (ℕ → A) → Set
  CornerOf lo hi L p c = ((u : ℕ) → u ∈ L → r (c u) (lo u) ⊎ r (c u) (hi u)) × ((j : ℕ) → ¬ (j ∈ L) → r (c j) (p j))

  corner-at : (lo hi : ℕ → A) (L : List ℕ) (p c : ℕ → A) → ((u : ℕ) → u ∈ L → r (c u) (lo u) ⊎ r (c u) (hi u)) →
    ((j : ℕ) → ¬ (j ∈ L) → r (c j) (p j)) → (v : ℕ) (t : A) → r t (lo v) ⊎ r t (hi v) → CornerOf lo hi (v ∷ L) p (setc c v t)
  corner-at lo hi L p c kc oc v t ht = cf , cs
    where
    cf : (u : ℕ) → u ∈ (v ∷ L) → r (setc c v t u) (lo u) ⊎ r (setc c v t u) (hi u)
    cf u hu = go (u ≟ℕ v)
      where
      go : Dec (u ≡ v) → r (setc c v t u) (lo u) ⊎ r (setc c v t u) (hi u)
      go (yes e) = m⊎ (λ h → r-trans (setc-eq c t e) (r-trans h (eq-r lo e))) (λ h → r-trans (setc-eq c t e) (r-trans h (eq-r hi e))) ht
      go (no ne) = m⊎ (r-trans (setc-other c t ne)) (r-trans (setc-other c t ne)) (kc u (mem-tail hu ne))
    cs : (j : ℕ) → ¬ (j ∈ (v ∷ L)) → r (setc c v t j) (p j)
    cs j hj = go (j ≟ℕ v)
      where
      go : Dec (j ≡ v) → r (setc c v t j) (p j)
      go (yes e) = ⊥-elim (hj (mem-head e))
      go (no ne) = r-trans (setc-other c t ne) (oc j (λ h' → hj (there h')))

  BelowOf AboveOf : (lo hi : ℕ → A) (full : List ℕ) (F : (ℕ → A) → A) → List ℕ → (ℕ → A) → A → Set
  BelowOf lo hi full F L p x = Σ (ℕ → A) (λ c → InB lo hi full c × (CornerOf lo hi L p c × le (F c) x))
  AboveOf lo hi full F L p x = Σ (ℕ → A) (λ c → InB lo hi full c × (CornerOf lo hi L p c × le x (F c)))

  -- ═══ the field laws used ═══
  module Laws (le-antisymm : {a b : A} → le a b → le b a → r a b)
              (le-total : (a b : A) → le a b ⊎ le b a)
              (dec0 : (a : A) → Dec (r a zer))
              (inv : A → A)
              (mul-inv : {a : A} → ¬ r a zer → r (mul a (inv a)) one)
              (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) where

    Pos : A → Set
    Pos x = le zer x × ¬ r x zer

    mul-ne-zero : {a b : A} → ¬ r a zer → ¬ r b zer → ¬ r (mul a b) zer
    mul-ne-zero {a} {b} ha hb h = hb (r-trans (r-trans (r-symm (one-mul b)) (mul-congr (r-symm (mul-inv ha)) (r-refl b)))
      (r-trans (eq-of-normC (E ((a) ∷ (inv a) ∷ (b) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl) (r-trans (mul-congr (r-refl (inv a)) h) (eq-of-normC (E ((inv a) ∷ [])) (pmul (atom 0) pzero) pzero refl))))

    cancel-left : {C a b : A} → ¬ r C zer → r (mul C a) (mul C b) → r a b
    cancel-left {C} {a} {b} hC h = r-trans (r-symm (one-mul a)) (r-trans (mul-congr (r-symm i) (r-refl a))
      (r-trans (eq-of-normC (E ((C) ∷ (inv C) ∷ (a) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl) (r-trans (mul-congr (r-refl (inv C)) h)
      (r-trans (eq-of-normC (E ((C) ∷ (inv C) ∷ (b) ∷ [])) (pmul (atom 1) (pmul (atom 0) (atom 2))) (pmul (pmul (atom 0) (atom 1)) (atom 2)) refl) (r-trans (mul-congr i (r-refl b)) (one-mul b))))))
      where
      i : r (mul C (inv C)) one
      i = mul-inv hC

    sq-nonneg : (x : A) → le zer (mul x x)
    sq-nonneg x = go (le-total zer x)
      where
      go : le zer x ⊎ le x zer → le zer (mul x x)
      go (inl h) = mul-nonneg h h
      go (inr h) = le-respects (r-refl zer) (eq-of-normC (E ((x) ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl) (mul-nonneg n n)
        where
        n : le zer (neg x)
        n = (lin (E ((x) ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((h) , tt) refl)

    inv-nonneg : {P : A} → Pos P → le zer (inv P)
    inv-nonneg {P} hP = le-respects (r-refl zer)
      (r-trans (eq-of-normC (E ((P) ∷ (inv P) ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 1))) (pmul (pmul (atom 0) (atom 1)) (atom 1)) refl) (r-trans (mul-congr (mul-inv (snd hP)) (r-refl (inv P))) (one-mul (inv P))))
      (mul-nonneg (fst hP) (sq-nonneg (inv P)))

    nonneg-of-pos-mul : {P d : A} → Pos P → le zer (mul P d) → le zer d
    nonneg-of-pos-mul {P} {d} hP h = le-respects (r-refl zer)
      (r-trans (eq-of-normC (E ((P) ∷ (inv P) ∷ (d) ∷ [])) (pmul (atom 1) (pmul (atom 0) (atom 2))) (pmul (pmul (atom 0) (atom 1)) (atom 2)) refl) (r-trans (mul-congr (mul-inv (snd hP)) (r-refl d)) (one-mul d)))
      (mul-nonneg (inv-nonneg hP) h)

    eq-of-sub-zero : {a b : A} → r (sub a b) zer → r a b
    eq-of-sub-zero {a} {b} h = r-trans (eq-of-normC (E ((a) ∷ (b) ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl) (r-trans (add-congr h (r-refl b)) (zero-add b))

    -- opposite signs put a root between: e1·e2 ≤ 0, ≠ 0 gives λ ∈ [0, 1] with λ·(e1 − e2) = e1
    root-between : {e1 e2 : A} → le (mul e1 e2) zer → ¬ r (mul e1 e2) zer →
      Σ A (λ lam → le zer lam × (le zer (sub one lam) × r (mul lam (sub e1 e2)) e1))
    root-between {e1} {e2} hle hne = mul e1 iD , p1 , p2 , p3
      where
      hd : ¬ r (sub e1 e2) zer
      hd h = hne (le-antisymm hle (le-respects (r-refl zer) (mul-congr (r-refl e1) (eq-of-sub-zero h)) (sq-nonneg e1)))
      iD : A
      iD = inv (sub e1 e2)
      i : r (mul (sub e1 e2) iD) one
      i = mul-inv hd
      pd : le zer (mul iD iD)
      pd = sq-nonneg iD
      a1 : le zer (mul e1 (sub e1 e2))
      a1 = (lin (E ((e1) ∷ (e2) ∷ [])) ((pzero , (pmul (atom 0) (atom 0))) ∷ ((pmul (atom 0) (atom 1)) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (pmul (atom 0) (padd (atom 0) (pneg (atom 1)))) ((sq-nonneg e1) , (hle) , tt) refl)
      a2 : le zer (mul (neg e2) (sub e1 e2))
      a2 = (lin (E ((e1) ∷ (e2) ∷ [])) ((pzero , (pmul (atom 1) (atom 1))) ∷ ((pmul (atom 0) (atom 1)) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (pmul (pneg (atom 1)) (padd (atom 0) (pneg (atom 1)))) ((sq-nonneg e2) , (hle) , tt) refl)
      p1 : le zer (mul e1 iD)
      p1 = le-respects (r-refl zer)
        (r-trans (eq-of-normC (E ((e1) ∷ (e2) ∷ (iD) ∷ [])) (pmul (pmul (atom 0) (padd (atom 0) (pneg (atom 1)))) (pmul (atom 2) (atom 2))) (pmul (pmul (atom 0) (atom 2)) (pmul (padd (atom 0) (pneg (atom 1))) (atom 2))) refl)
          (r-trans (mul-congr (r-refl (mul e1 iD)) i) (eq-of-normC (E ((e1) ∷ (iD) ∷ [])) (pmul (pmul (atom 0) (atom 1)) pone) (pmul (atom 0) (atom 1)) refl)))
        (mul-nonneg a1 pd)
      p2 : le zer (sub one (mul e1 iD))
      p2 = le-respects (r-refl zer)
        (r-trans (eq-of-normC (E ((e1) ∷ (e2) ∷ (iD) ∷ [])) (pmul (pmul (pneg (atom 1)) (padd (atom 0) (pneg (atom 1)))) (pmul (atom 2) (atom 2))) (padd (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (pmul (padd (atom 0) (pneg (atom 1))) (atom 2))) (pneg (pmul (pmul (atom 0) (atom 2)) (pmul (padd (atom 0) (pneg (atom 1))) (atom 2))))) refl)
          (add-congr (r-trans (mul-congr i i) (eq-of-normC (E []) (pmul pone pone) pone refl)) (neg-congr (r-trans (mul-congr (r-refl (mul e1 iD)) i) (eq-of-normC (E ((e1) ∷ (iD) ∷ [])) (pmul (pmul (atom 0) (atom 1)) pone) (pmul (atom 0) (atom 1)) refl)))))
        (mul-nonneg a2 pd)
      p3 : r (mul (mul e1 iD) (sub e1 e2)) e1
      p3 = r-trans (eq-of-normC (E ((e1) ∷ (e2) ∷ (iD) ∷ [])) (pmul (pmul (atom 0) (atom 2)) (padd (atom 0) (pneg (atom 1)))) (pmul (atom 0) (pmul (padd (atom 0) (pneg (atom 1))) (atom 2))) refl) (r-trans (mul-congr (r-refl e1) i) (eq-of-normC (E ((e1) ∷ [])) (pmul (atom 0) pone) (atom 0) refl))

    -- ═══ Part 1: one system ═══
    module OnSys (S : Sys) where
      open Sys S

      -- (A(q)·u)_r
      apply : A → (ℕ → A) → ℕ → A
      apply q u rr = lsum (λ c → mul (mA q rr c) (u c)) cols

      -- the residual (A(q)·x − b(q))_r
      res : A → (ℕ → A) → ℕ → A
      res q x rr = sub (apply q x rr) (vb q rr)

      Solves : A → (ℕ → A) → Set
      Solves q x = (rr : ℕ) → rr ∈ rows → r (res q x rr) zer

      Unique : A → Set
      Unique q = (x x' : ℕ → A) → Solves q x → Solves q x' → (c : ℕ) → c ∈ cols → r (x c) (x' c)

      -- uniqueness makes the kernel trivial
      kernel-zero : (ql : A) → Unique ql → (x0 : ℕ → A) → Solves ql x0 → (k : ℕ → A) →
        ((rr : ℕ) → rr ∈ rows → r (apply ql k rr) zer) → (c : ℕ) → c ∈ cols → r (k c) zer
      kernel-zero ql hU x0 h0 k hk c hc = r-trans (eq-of-normC (E ((x0 c) ∷ (k c) ∷ [])) (atom 1) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) refl)
        (r-trans (add-congr (hU (λ d → add (x0 d) (k d)) x0 hs h0 c hc) (r-refl (neg (x0 c)))) (eq-of-normC (E ((x0 c) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl))
        where
        hs : Solves ql (λ d → add (x0 d) (k d))
        hs rr hr = r-trans (add-congr e (r-refl (neg (vb ql rr))))
          (r-trans (eq-of-normC (E ((apply ql x0 rr) ∷ (apply ql k rr) ∷ (vb ql rr) ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 2))) (padd (padd (atom 0) (pneg (atom 2))) (atom 1)) refl)
            (r-trans (add-congr (h0 rr hr) (hk rr hr)) (eq-of-normC (E []) (padd pzero pzero) pzero refl)))
          where
          e : r (apply ql (λ d → add (x0 d) (k d)) rr) (add (apply ql x0 rr) (apply ql k rr))
          e = r-trans (lsum-congr (λ d → mul (mA ql rr d) (add (x0 d) (k d))) (λ d → add (mul (mA ql rr d) (x0 d)) (mul (mA ql rr d) (k d))) cols
                (λ d _ → (eq-of-normC (E ((mA ql rr d) ∷ (x0 d) ∷ (k d) ∷ [])) (pmul (atom 0) (padd (atom 1) (atom 2))) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) refl)))
              (lsum-add (λ d → mul (mA ql rr d) (x0 d)) (λ d → mul (mA ql rr d) (k d)) cols)

      -- apply(q, a·(u − x0) − b·(v − x0)) = a·(res(q,u) − res(q,x0)) − b·(res(q,v) − res(q,x0))
      apply-two : (q a b : A) (u v x0 : ℕ → A) (rr : ℕ) →
        r (apply q (λ c → sub (mul a (sub (u c) (x0 c))) (mul b (sub (v c) (x0 c)))) rr)
          (sub (mul a (sub (res q u rr) (res q x0 rr))) (mul b (sub (res q v rr) (res q x0 rr))))
      apply-two q a b u v x0 rr = r-trans e0 (r-trans (lsum-add f1 (λ c → neg (f2 c)) cols)
        (r-trans (add-congr (lsum-comb (λ c → mA q rr c) u x0 a cols) (r-trans (lsum-neg f2 cols) (neg-congr (lsum-comb (λ c → mA q rr c) v x0 b cols))))
          (eq-of-normC (E ((a) ∷ (b) ∷ (apply q u rr) ∷ (apply q v rr) ∷ (apply q x0 rr) ∷ (vb q rr) ∷ [])) (padd (pmul (atom 0) (padd (atom 2) (pneg (atom 4)))) (pneg (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))))) (padd (pmul (atom 0) (padd (padd (atom 2) (pneg (atom 5))) (pneg (padd (atom 4) (pneg (atom 5)))))) (pneg (pmul (atom 1) (padd (padd (atom 3) (pneg (atom 5))) (pneg (padd (atom 4) (pneg (atom 5)))))))) refl)))
        where
        f1 : ℕ → A
        f1 c = mul (mA q rr c) (mul a (sub (u c) (x0 c)))
        f2 : ℕ → A
        f2 c = mul (mA q rr c) (mul b (sub (v c) (x0 c)))
        e0 : r (apply q (λ c → sub (mul a (sub (u c) (x0 c))) (mul b (sub (v c) (x0 c)))) rr) (lsum (λ c → add (f1 c) (neg (f2 c))) cols)
        e0 = lsum-congr (λ c → mul (mA q rr c) (sub (mul a (sub (u c) (x0 c))) (mul b (sub (v c) (x0 c))))) (λ c → add (f1 c) (neg (f2 c))) cols
          (λ c _ → (eq-of-normC (E ((mA q rr c) ∷ (a) ∷ (b) ∷ (u c) ∷ (v c) ∷ (x0 c) ∷ [])) (pmul (atom 0) (padd (pmul (atom 1) (padd (atom 3) (pneg (atom 5)))) (pneg (pmul (atom 2) (padd (atom 4) (pneg (atom 5))))))) (padd (pmul (atom 0) (pmul (atom 1) (padd (atom 3) (pneg (atom 5))))) (pneg (pmul (atom 0) (pmul (atom 2) (padd (atom 4) (pneg (atom 5))))))) refl))

      module Rank (ql : A) (R : RankOne S ql) where
        open RankOne R

        dotY : (ℕ → A) → A
        dotY x = lsum (λ c → mul (y c) (x c)) cols

        sv : (ℕ → A) → A
        sv x = sub (dotY x) β

        -- the residual's SHIFT: res(q, x) = res(ql, x) + (q − ql)·w·s(x)
        res-shift : (q : A) (x : ℕ → A) (rr : ℕ) → r (res q x rr) (add (res ql x rr) (mul (mul (sub q ql) (w rr)) (sv x)))
        res-shift q x rr = r-trans (add-congr e4 (neg-congr (hb q rr)))
          (eq-of-normC (E ((apply ql x rr) ∷ (dotY x) ∷ (vb ql rr) ∷ (sub q ql) ∷ (w rr) ∷ (β) ∷ [])) (padd (padd (atom 0) (pmul (pmul (atom 3) (atom 4)) (atom 1))) (pneg (padd (atom 2) (pmul (pmul (atom 3) (atom 4)) (atom 5))))) (padd (padd (atom 0) (pneg (atom 2))) (pmul (pmul (atom 3) (atom 4)) (padd (atom 1) (pneg (atom 5))))) refl)
          where
          f1 : ℕ → A
          f1 c = mul (mA ql rr c) (x c)
          f2 : ℕ → A
          f2 c = mul (mul (sub q ql) (w rr)) (mul (y c) (x c))
          e1 : r (apply q x rr) (lsum (λ c → add (f1 c) (f2 c)) cols)
          e1 = lsum-congr (λ c → mul (mA q rr c) (x c)) (λ c → add (f1 c) (f2 c)) cols
            (λ c _ → r-trans (mul-congr (hA q rr c) (r-refl (x c)))
              (eq-of-normC (E ((mA ql rr c) ∷ (sub q ql) ∷ (w rr) ∷ (y c) ∷ (x c) ∷ [])) (pmul (padd (atom 0) (pmul (pmul (atom 1) (atom 2)) (atom 3))) (atom 4)) (padd (pmul (atom 0) (atom 4)) (pmul (pmul (atom 1) (atom 2)) (pmul (atom 3) (atom 4)))) refl))
          e4 : r (apply q x rr) (add (apply ql x rr) (mul (mul (sub q ql) (w rr)) (dotY x)))
          e4 = r-trans e1 (r-trans (lsum-add f1 f2 cols) (add-congr (r-refl (apply ql x rr)) (lsum-smul (mul (sub q ql) (w rr)) (λ c → mul (y c) (x c)) cols)))

        -- ═══ Parts 2–3: the solution on the box [ql, qh] ═══
        module Box (qh : A) (xs : A → ℕ → A)
                   (hsol : (q : A) → le ql q → le q qh → Solves q (xs q))
                   (hU : (q : A) → le ql q → le q qh → Unique q) where

          -- s(q) = y·xs(q) − β ;  τ(q) = (ql − q)·s(q)
          sq : A → A
          sq q = sv (xs q)

          tau : A → A
          tau q = mul (sub ql q) (sq q)

          -- at ql, the residual of xs(q) is τ(q)·w
          res-ql : {q : A} → le ql q → le q qh → (rr : ℕ) → rr ∈ rows → r (res ql (xs q) rr) (mul (tau q) (w rr))
          res-ql {q} h1 h2 rr hr = r-trans (eq-of-normC (E ((res ql (xs q) rr) ∷ (mul (mul (sub q ql) (w rr)) (sv (xs q))) ∷ [])) (atom 0) (padd (padd (atom 0) (atom 1)) (pneg (atom 1))) refl)
            (r-trans (add-congr (r-trans (r-symm (res-shift q (xs q) rr)) (hsol q h1 h2 rr hr)) (r-refl (neg (mul (mul (sub q ql) (w rr)) (sv (xs q))))))
              (eq-of-normC (E ((q) ∷ (ql) ∷ (w rr) ∷ (sv (xs q)) ∷ [])) (padd pzero (pneg (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (atom 3)))) (pmul (pmul (padd (atom 1) (pneg (atom 0))) (atom 3)) (atom 2)) refl))

          -- THE TWO-POINT FORMULA: τ(qh)·(xs(q) − xs(ql)) = τ(q)·(xs(qh) − xs(ql)) on the columns
          two-point : le ql qh → {q : A} → le ql q → le q qh → (c : ℕ) → c ∈ cols →
            r (mul (tau qh) (sub (xs q c) (xs ql c))) (mul (tau q) (sub (xs qh c) (xs ql c)))
          two-point hle {q} h1 h2 c hc = eq-of-sub-zero (kernel-zero ql (hU ql (le-refl ql) hle) (xs ql) hq0 K pk c hc)
            where
            hq0 : Solves ql (xs ql)
            hq0 = hsol ql (le-refl ql) hle
            K : ℕ → A
            K d = sub (mul (tau qh) (sub (xs q d) (xs ql d))) (mul (tau q) (sub (xs qh d) (xs ql d)))
            pk : (rr : ℕ) → rr ∈ rows → r (apply ql K rr) zer
            pk rr hr = r-trans (apply-two ql (tau qh) (tau q) (xs q) (xs qh) (xs ql) rr)
              (r-trans (add-congr (mul-congr (r-refl (tau qh)) (add-congr (res-ql h1 h2 rr hr) (neg-congr (hq0 rr hr))))
                                  (neg-congr (mul-congr (r-refl (tau q)) (add-congr (res-ql hle (le-refl qh) rr hr) (neg-congr (hq0 rr hr))))))
                (eq-of-normC (E ((tau qh) ∷ (tau q) ∷ (w rr) ∷ [])) (padd (pmul (atom 0) (padd (pmul (atom 1) (atom 2)) (pneg pzero))) (pneg (pmul (atom 1) (padd (pmul (atom 0) (atom 2)) (pneg pzero))))) pzero refl))

          -- dotted with y: τ(qh)·(s(q) − s(ql)) = τ(q)·(s(qh) − s(ql))
          two-point-s : le ql qh → {q : A} → le ql q → le q qh →
            r (mul (tau qh) (sub (sq q) (sq ql))) (mul (tau q) (sub (sq qh) (sq ql)))
          two-point-s hle {q} h1 h2 = r-trans (eq-of-normC (E ((tau qh) ∷ (dotY (xs q)) ∷ (dotY (xs ql)) ∷ (β) ∷ [])) (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 3))) (pneg (padd (atom 2) (pneg (atom 3)))))) (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) refl)
            (r-trans m (r-symm (eq-of-normC (E ((tau q) ∷ (dotY (xs qh)) ∷ (dotY (xs ql)) ∷ (β) ∷ [])) (pmul (atom 0) (padd (padd (atom 1) (pneg (atom 3))) (pneg (padd (atom 2) (pneg (atom 3)))))) (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) refl)))
            where
            m : r (mul (tau qh) (sub (dotY (xs q)) (dotY (xs ql)))) (mul (tau q) (sub (dotY (xs qh)) (dotY (xs ql))))
            m = r-trans (r-symm (lsum-comb y (xs q) (xs ql) (tau qh) cols))
              (r-trans (lsum-congr (λ c → mul (y c) (mul (tau qh) (sub (xs q c) (xs ql c)))) (λ c → mul (y c) (mul (tau q) (sub (xs qh c) (xs ql c)))) cols
                         (λ c hc → mul-congr (r-refl (y c)) (two-point hle h1 h2 c hc)))
                (lsum-comb y (xs qh) (xs ql) (tau q) cols))

          -- e(q) = τ(qh) + (q − ql)·(s(qh) − s(ql)), affine in q
          ee : A → A
          ee q = add (tau qh) (mul (sub q ql) (sub (sq qh) (sq ql)))

          s-e : le ql qh → {q : A} → le ql q → le q qh → r (mul (sq q) (ee q)) (mul (tau qh) (sq ql))
          s-e hle {q} h1 h2 = r-trans
            (eq-of-normC (E ((ql) ∷ (qh) ∷ (q) ∷ (sq q) ∷ (sq qh) ∷ (sq ql) ∷ [])) (pmul (atom 3) (padd (pmul (padd (atom 0) (pneg (atom 1))) (atom 4)) (pmul (padd (atom 2) (pneg (atom 0))) (padd (atom 4) (pneg (atom 5)))))) (padd (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 4)) (atom 5)) (padd (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 4)) (padd (atom 3) (pneg (atom 5)))) (pneg (pmul (pmul (padd (atom 0) (pneg (atom 2))) (atom 3)) (padd (atom 4) (pneg (atom 5))))))) refl)
            (r-trans (add-congr (r-refl (mul (tau qh) (sq ql))) z) (eq-of-normC (E ((mul (tau qh) (sq ql)) ∷ [])) (padd (atom 0) pzero) (atom 0) refl))
            where
            z : r (sub (mul (tau qh) (sub (sq q) (sq ql))) (mul (tau q) (sub (sq qh) (sq ql)))) zer
            z = r-trans (add-congr (two-point-s hle h1 h2) (r-refl (neg (mul (tau q) (sub (sq qh) (sq ql))))))
              (eq-of-normC (E ((mul (tau q) (sub (sq qh) (sq ql))) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl)

          -- with s(ql) ≠ 0, s(q) ≠ 0 on the box (else xs(q) would solve at ql, so equal xs(ql))
          s-ne : le ql qh → ¬ r (sq ql) zer → {q : A} → le ql q → le q qh → ¬ r (sq q) zer
          s-ne hle h0 {q} h1 h2 hs = h0 (r-trans (r-symm e) hs)
            where
            sol : Solves ql (xs q)
            sol rr hr = r-trans (res-ql h1 h2 rr hr)
              (r-trans (mul-congr (mul-congr (r-refl (sub ql q)) hs) (r-refl (w rr))) (eq-of-normC (E ((ql) ∷ (q) ∷ (w rr) ∷ [])) (pmul (pmul (padd (atom 0) (pneg (atom 1))) pzero) (atom 2)) pzero refl))
            same : (c : ℕ) → c ∈ cols → r (xs q c) (xs ql c)
            same = hU ql (le-refl ql) hle (xs q) (xs ql) sol (hsol ql (le-refl ql) hle)
            e : r (sq q) (sq ql)
            e = add-congr (lsum-congr (λ c → mul (y c) (xs q c)) (λ c → mul (y c) (xs ql c)) cols (λ c hc → mul-congr (r-refl (y c)) (same c hc))) (r-refl (neg β))

          e-ne : le ql qh → ¬ r (tau qh) zer → ¬ r (sq ql) zer → {q : A} → le ql q → le q qh → ¬ r (ee q) zer
          e-ne hle hC h0 {q} h1 h2 he = mul-ne-zero hC h0
            (r-trans (r-symm (s-e hle h1 h2)) (r-trans (mul-congr (r-refl (sq q)) he) (eq-of-normC (E ((sq q) ∷ [])) (pmul (atom 0) pzero) pzero refl)))

          -- e keeps ONE SIGN on the box: a sign change would put a root of the affine e inside it
          e-prod-pos : le ql qh → ¬ r (tau qh) zer → ¬ r (sq ql) zer → {q1 q2 : A} → le ql q1 → le q1 q2 → le q2 qh →
            Pos (mul (ee q1) (ee q2))
          e-prod-pos hle hC h0 {q1} {q2} h1 h12 h2 = go (le-total zer (mul (ee q1) (ee q2)))
            where
            nz : ¬ r (mul (ee q1) (ee q2)) zer
            nz = mul-ne-zero (e-ne hle hC h0 h1 (le-trans h12 h2)) (e-ne hle hC h0 (le-trans h1 h12) h2)
            hq : le zer (sub q2 q1)
            hq = (lin (E ((q1) ∷ (q2) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((h12) , tt) refl)
            absurd : Σ A (λ lam → le zer lam × (le zer (sub one lam) × r (mul lam (sub (ee q1) (ee q2))) (ee q1))) → ⊥
            absurd (lam , l0 , l1 , hl) = e-ne hle hC h0 qs1 qs2 k
              where
              s1 : le zer (mul lam (sub q2 q1))
              s1 = mul-nonneg l0 hq
              s2 : le zer (mul (sub one lam) (sub q2 q1))
              s2 = mul-nonneg l1 hq
              qs1 : le ql (add q1 (mul lam (sub q2 q1)))
              qs1 = (lin (E ((ql) ∷ (q1) ∷ (mul lam (sub q2 q1)) ∷ [])) (((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 1) (atom 2)) ((h1) , (s1) , tt) refl)
              qs2 : le (add q1 (mul lam (sub q2 q1))) qh
              qs2 = (lin (E ((q1) ∷ (q2) ∷ (qh) ∷ (lam) ∷ [])) ((pzero , (pmul (padd pone (pneg (atom 3))) (padd (atom 1) (pneg (atom 0))))) ∷ ((atom 1) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pmul (atom 3) (padd (atom 1) (pneg (atom 0))))) (atom 2) ((s2) , (h2) , tt) refl)
              k : r (ee (add q1 (mul lam (sub q2 q1)))) zer
              k = r-trans
                (eq-of-normC (E ((tau qh) ∷ (ql) ∷ (q1) ∷ (q2) ∷ (lam) ∷ (sq qh) ∷ (sq ql) ∷ [])) (padd (atom 0) (pmul (padd (padd (atom 2) (pmul (atom 4) (padd (atom 3) (pneg (atom 2))))) (pneg (atom 1))) (padd (atom 5) (pneg (atom 6))))) (padd (padd (atom 0) (pmul (padd (atom 2) (pneg (atom 1))) (padd (atom 5) (pneg (atom 6))))) (pneg (pmul (atom 4) (padd (padd (atom 0) (pmul (padd (atom 2) (pneg (atom 1))) (padd (atom 5) (pneg (atom 6))))) (pneg (padd (atom 0) (pmul (padd (atom 3) (pneg (atom 1))) (padd (atom 5) (pneg (atom 6)))))))))) refl)
                (r-trans (add-congr (r-refl (ee q1)) (neg-congr hl)) (eq-of-normC (E ((ee q1) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl))
            go : le zer (mul (ee q1) (ee q2)) ⊎ le (mul (ee q1) (ee q2)) zer → Pos (mul (ee q1) (ee q2))
            go (inl h) = h , nz
            go (inr h) = ⊥-elim (absurd (root-between h nz))

          -- THE IDENTITY: e(q1)e(q2)·(xs(q2) − xs(q1))ᵢ = K·(q2 − q1), K = −τ(qh)·s(ql)·(xs(qh) − xs(ql))ᵢ
          main-identity : le ql qh → ¬ r (tau qh) zer → {i : ℕ} → i ∈ cols → {q1 q2 : A} → le ql q1 → le q1 qh → le ql q2 → le q2 qh →
            r (mul (mul (ee q1) (ee q2)) (sub (xs q2 i) (xs q1 i))) (mul (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))) (sub q2 q1))
          main-identity hle hC {i} hi {q1} {q2} h1 h1h h2l h2 = cancel-left hC (r-trans k1 (r-trans k2 (r-trans k3 (r-trans k4 k5))))
            where
            G1 : r (mul (tau q1) (ee q1)) (mul (sub ql q1) (mul (tau qh) (sq ql)))
            G1 = r-trans (eq-of-normC (E ((ql) ∷ (q1) ∷ (sq q1) ∷ (ee q1) ∷ [])) (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (atom 3)) (pmul (padd (atom 0) (pneg (atom 1))) (pmul (atom 2) (atom 3))) refl) (mul-congr (r-refl (sub ql q1)) (s-e hle h1 h1h))
            G2 : r (mul (tau q2) (ee q2)) (mul (sub ql q2) (mul (tau qh) (sq ql)))
            G2 = r-trans (eq-of-normC (E ((ql) ∷ (q2) ∷ (sq q2) ∷ (ee q2) ∷ [])) (pmul (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) (atom 3)) (pmul (padd (atom 0) (pneg (atom 1))) (pmul (atom 2) (atom 3))) refl) (mul-congr (r-refl (sub ql q2)) (s-e hle h2l h2))
            k1 = (eq-of-normC (E ((tau qh) ∷ (ee q1) ∷ (ee q2) ∷ (xs q2 i) ∷ (xs q1 i) ∷ (xs ql i) ∷ [])) (pmul (atom 0) (pmul (pmul (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4))))) (pmul (pmul (atom 1) (atom 2)) (padd (pmul (atom 0) (padd (atom 3) (pneg (atom 5)))) (pneg (pmul (atom 0) (padd (atom 4) (pneg (atom 5))))))) refl)
            k2 = mul-congr (r-refl (mul (ee q1) (ee q2))) (add-congr (two-point hle h2l h2 i hi) (neg-congr (two-point hle h1 h1h i hi)))
            k3 = (eq-of-normC (E ((ee q1) ∷ (ee q2) ∷ (tau q1) ∷ (tau q2) ∷ (xs qh i) ∷ (xs ql i) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (padd (pmul (atom 3) (padd (atom 4) (pneg (atom 5)))) (pneg (pmul (atom 2) (padd (atom 4) (pneg (atom 5))))))) (padd (pmul (pmul (atom 0) (padd (atom 4) (pneg (atom 5)))) (pmul (atom 3) (atom 1))) (pneg (pmul (pmul (atom 1) (padd (atom 4) (pneg (atom 5)))) (pmul (atom 2) (atom 0))))) refl)
            k4 = add-congr (mul-congr (r-refl (mul (ee q1) (sub (xs qh i) (xs ql i)))) G2) (neg-congr (mul-congr (r-refl (mul (ee q2) (sub (xs qh i) (xs ql i)))) G1))
            k5 = (eq-of-normC (E ((tau qh) ∷ (ql) ∷ (q1) ∷ (q2) ∷ (sq qh) ∷ (sq ql) ∷ (xs qh i) ∷ (xs ql i) ∷ [])) (padd (pmul (pmul (padd (atom 0) (pmul (padd (atom 2) (pneg (atom 1))) (padd (atom 4) (pneg (atom 5))))) (padd (atom 6) (pneg (atom 7)))) (pmul (padd (atom 1) (pneg (atom 3))) (pmul (atom 0) (atom 5)))) (pneg (pmul (pmul (padd (atom 0) (pmul (padd (atom 3) (pneg (atom 1))) (padd (atom 4) (pneg (atom 5))))) (padd (atom 6) (pneg (atom 7)))) (pmul (padd (atom 1) (pneg (atom 2))) (pmul (atom 0) (atom 5)))))) (pmul (atom 0) (pmul (pneg (pmul (pmul (atom 0) (atom 5)) (padd (atom 6) (pneg (atom 7))))) (padd (atom 3) (pneg (atom 2))))) refl)

          Up Dn : ℕ → Set
          Up i = (q1 q2 : A) → le ql q1 → le q1 q2 → le q2 qh → le (xs q1 i) (xs q2 i)
          Dn i = (q1 q2 : A) → le ql q1 → le q1 q2 → le q2 qh → le (xs q2 i) (xs q1 i)

          -- RANK ONE ⇒ MONOTONE. Every coordinate of the solution is monotone in q on [ql, qh].
          rank-one-monotone : le ql qh → (i : ℕ) → i ∈ cols → Up i ⊎ Dn i
          rank-one-monotone hle i hi = case-s (dec0 (sq ql))
            where
            const-left : ((q : A) → le ql q → le q qh → r (xs q i) (xs ql i)) → Up i ⊎ Dn i
            const-left hc = inl (λ q1 q2 h1 h12 h2 → le-respects (r-symm (hc q1 h1 (le-trans h12 h2))) (r-symm (hc q2 (le-trans h1 h12) h2)) (le-refl (xs ql i)))
            hq0 : Solves ql (xs ql)
            hq0 = hsol ql (le-refl ql) hle
            -- s(ql) = 0: xs(ql) solves at every q
            sol-at : r (sq ql) zer → (q : A) → Solves q (xs ql)
            sol-at h0 q rr hr = r-trans (res-shift q (xs ql) rr)
              (r-trans (add-congr (hq0 rr hr) (r-trans (mul-congr (r-refl (mul (sub q ql) (w rr))) h0) (eq-of-normC (E ((mul (sub q ql) (w rr)) ∷ [])) (pmul (atom 0) pzero) pzero refl))) (eq-of-normC (E []) (padd pzero pzero) pzero refl))
            -- the box is a point: xs(q) solves at ql
            point : r (sub ql qh) zer → (q : A) → le ql q → le q qh → r (xs q i) (xs ql i)
            point hq q h1 h2 = hU ql (le-refl ql) hle (xs q) (xs ql) sol (hsol ql (le-refl ql) hle) i hi
              where
              e : r ql q
              e = le-antisymm h1 (le-respects (r-refl q) (r-symm (eq-of-sub-zero hq)) h2)
              hq' : r (sub ql q) zer
              hq' = r-trans (add-congr (r-refl ql) (neg-congr (r-symm e))) (eq-of-normC (E ((ql) ∷ [])) (padd (atom 0) (pneg (atom 0))) pzero refl)
              sol : Solves ql (xs q)
              sol rr hr = r-trans (res-ql h1 h2 rr hr) (r-trans (mul-congr (mul-congr hq' (r-refl (sq q))) (r-refl (w rr))) (eq-of-normC (E ((sq q) ∷ (w rr) ∷ [])) (pmul (pmul pzero (atom 0)) (atom 1)) pzero refl))
            hK-up : ¬ r (sq ql) zer → ¬ r (tau qh) zer → le zer (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))) → Up i
            hK-up h0 hC hK q1 q2 h1 h12 h2 = (lin (E ((xs q1 i) ∷ (xs q2 i) ∷ [])) ((pzero , (padd (atom 1) (pneg (atom 0)))) ∷ []) (1 ∷ []) 0 0 (atom 0) (atom 1) ((n) , tt) refl)
              where
              hq0' : le zer (sub q2 q1)
              hq0' = (lin (E ((q1) ∷ (q2) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((h12) , tt) refl)
              n : le zer (sub (xs q2 i) (xs q1 i))
              n = nonneg-of-pos-mul (e-prod-pos hle hC h0 h1 h12 h2)
                (le-respects (r-refl zer) (r-symm (main-identity hle hC hi h1 (le-trans h12 h2) (le-trans h1 h12) h2)) (mul-nonneg hK hq0'))
            hK-dn : ¬ r (sq ql) zer → ¬ r (tau qh) zer → le (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))) zer → Dn i
            hK-dn h0 hC hK q1 q2 h1 h12 h2 = (lin (E ((xs q1 i) ∷ (xs q2 i) ∷ [])) ((pzero , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ []) 0 0 (atom 1) (atom 0) ((n) , tt) refl)
              where
              K : A
              K = neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))
              hq0' : le zer (sub q2 q1)
              hq0' = (lin (E ((q1) ∷ (q2) ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((h12) , tt) refl)
              nK : le zer (neg K)
              nK = (lin (E ((K) ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) ((hK) , tt) refl)
              I' : r (mul (mul (ee q1) (ee q2)) (sub (xs q1 i) (xs q2 i))) (mul (neg K) (sub q2 q1))
              I' = r-trans (eq-of-normC (E ((ee q1) ∷ (ee q2) ∷ (xs q1 i) ∷ (xs q2 i) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (padd (atom 2) (pneg (atom 3)))) (pneg (pmul (pmul (atom 0) (atom 1)) (padd (atom 3) (pneg (atom 2))))) refl)
                (r-trans (neg-congr (main-identity hle hC hi h1 (le-trans h12 h2) (le-trans h1 h12) h2)) (eq-of-normC (E ((K) ∷ (q1) ∷ (q2) ∷ [])) (pneg (pmul (atom 0) (padd (atom 2) (pneg (atom 1))))) (pmul (pneg (atom 0)) (padd (atom 2) (pneg (atom 1)))) refl))
              n : le zer (sub (xs q1 i) (xs q2 i))
              n = nonneg-of-pos-mul (e-prod-pos hle hC h0 h1 h12 h2) (le-respects (r-refl zer) (r-symm I') (mul-nonneg nK hq0'))
            case-K : ¬ r (sq ql) zer → ¬ r (tau qh) zer → Up i ⊎ Dn i
            case-K h0 hC = go (le-total zer (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))))
              where
              go : le zer (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))) ⊎ le (neg (mul (mul (tau qh) (sq ql)) (sub (xs qh i) (xs ql i)))) zer → Up i ⊎ Dn i
              go (inl hK) = inl (hK-up h0 hC hK)
              go (inr hK) = inr (hK-dn h0 hC hK)
            case-q : ¬ r (sq ql) zer → Dec (r (sub ql qh) zer) → Up i ⊎ Dn i
            case-q h0 (yes hq) = const-left (point hq)
            case-q h0 (no hq) = case-K h0 (mul-ne-zero hq (s-ne hle h0 hle (le-refl qh)))
            case-s : Dec (r (sq ql) zer) → Up i ⊎ Dn i
            case-s (yes h0) = const-left (λ q h1 h2 → hU q h1 h2 (xs q) (xs ql) (hsol q h1 h2) (sol-at h0 q) i hi)
            case-s (no h0) = case-q h0 (dec0 (sub ql qh))

    -- ═══ Part 4: monotone in each coordinate ⇒ bounded by the corners ═══
    module Corners (lo hi : ℕ → A) (full : List ℕ) (F : (ℕ → A) → A)
                   (Fc : (p p' : ℕ → A) → InB lo hi full p → ((j : ℕ) → r (p j) (p' j)) → r (F p) (F p')) where

      UpV DnV : ℕ → (ℕ → A) → Set
      UpV v p = (t1 t2 : A) → le (lo v) t1 → le t1 t2 → le t2 (hi v) → le (F (setc p v t1)) (F (setc p v t2))
      DnV v p = (t1 t2 : A) → le (lo v) t1 → le t1 t2 → le t2 (hi v) → le (F (setc p v t2)) (F (setc p v t1))

      -- F is monotone in each coordinate of full, the others fixed (the direction may depend on them)
      MonoEach : Set
      MonoEach = (v : ℕ) → v ∈ full → (p : ℕ → A) → InB lo hi full p → UpV v p ⊎ DnV v p

      -- move coordinate v of c to the end that does not raise (resp. lower) F
      adjust : MonoEach → (L : List ℕ) (v : ℕ) → v ∈ full → (p c : ℕ → A) → InB lo hi full c →
        ((u : ℕ) → u ∈ L → r (c u) (lo u) ⊎ r (c u) (hi u)) → ((j : ℕ) → ¬ (j ∈ L) → r (c j) (p j)) →
        BelowOf lo hi full F (v ∷ L) p (F c) × AboveOf lo hi full F (v ∷ L) p (F c)
      adjust hM L v hv p c hc kc oc = go (hM v hv c hc)
        where
        lc : le (lo v) (c v) × le (c v) (hi v)
        lc = hc v hv
        lohi : le (lo v) (hi v)
        lohi = le-trans (fst lc) (snd lc)
        same : r (F (setc c v (c v))) (F c)
        same = Fc (setc c v (c v)) c (inB-setc lo hi full hc hv (fst lc) (snd lc)) (setc-same c v)
        inLo : InB lo hi full (setc c v (lo v))
        inLo = inB-setc lo hi full hc hv (le-refl (lo v)) lohi
        inHi : InB lo hi full (setc c v (hi v))
        inHi = inB-setc lo hi full hc hv lohi (le-refl (hi v))
        cLo : CornerOf lo hi (v ∷ L) p (setc c v (lo v))
        cLo = corner-at lo hi L p c kc oc v (lo v) (inl (r-refl (lo v)))
        cHi : CornerOf lo hi (v ∷ L) p (setc c v (hi v))
        cHi = corner-at lo hi L p c kc oc v (hi v) (inr (r-refl (hi v)))
        go : UpV v c ⊎ DnV v c → BelowOf lo hi full F (v ∷ L) p (F c) × AboveOf lo hi full F (v ∷ L) p (F c)
        go (inl up) = (setc c v (lo v) , inLo , cLo , le-respects (r-refl (F (setc c v (lo v)))) same (up (lo v) (c v) (le-refl (lo v)) (fst lc) (snd lc))) ,
                      (setc c v (hi v) , inHi , cHi , le-respects same (r-refl (F (setc c v (hi v)))) (up (c v) (hi v) (fst lc) (snd lc) (le-refl (hi v))))
        go (inr dn) = (setc c v (hi v) , inHi , cHi , le-respects (r-refl (F (setc c v (hi v)))) same (dn (c v) (hi v) (fst lc) (snd lc) (le-refl (hi v)))) ,
                      (setc c v (lo v) , inLo , cLo , le-respects same (r-refl (F (setc c v (lo v)))) (dn (lo v) (c v) (le-refl (lo v)) (fst lc) (snd lc)))

      -- THE CORNERS BOUND EVERY VALUE: for every point of the box there are corners below and above it
      corners : MonoEach → (L : List ℕ) → ((v : ℕ) → v ∈ L → v ∈ full) → (p : ℕ → A) → InB lo hi full p →
        BelowOf lo hi full F L p (F p) × AboveOf lo hi full F L p (F p)
      corners hM [] hL p hp = (p , hp , ((λ u ()) , (λ j _ → r-refl (p j))) , le-refl (F p)) ,
                              (p , hp , ((λ u ()) , (λ j _ → r-refl (p j))) , le-refl (F p))
      corners hM (v ∷ L) hL p hp = fin (corners hM L (λ u hu → hL u (there hu)) p hp)
        where
        hv : v ∈ full
        hv = hL v here
        fin : BelowOf lo hi full F L p (F p) × AboveOf lo hi full F L p (F p) → BelowOf lo hi full F (v ∷ L) p (F p) × AboveOf lo hi full F (v ∷ L) p (F p)
        fin ((c1 , hc1 , (k1 , o1) , f1) , (c2 , hc2 , (k2 , o2) , f2)) = lower (fst (adjust hM L v hv p c1 hc1 k1 o1)) , upper (snd (adjust hM L v hv p c2 hc2 k2 o2))
          where
          lower : BelowOf lo hi full F (v ∷ L) p (F c1) → BelowOf lo hi full F (v ∷ L) p (F p)
          lower (d , hd , cd , g) = d , hd , cd , le-trans g f1
          upper : AboveOf lo hi full F (v ∷ L) p (F c2) → AboveOf lo hi full F (v ∷ L) p (F p)
          upper (d , hd , cd , g) = d , hd , cd , le-trans f2 g

    -- ═══ Part 5: the solver's claim — the rank-one parameters read at their corners ═══
    module Glue (rows cols : List ℕ) (mA' : (ℕ → A) → ℕ → ℕ → A) (b' : (ℕ → A) → ℕ → A) where

      -- the system at a point p of the parameters
      pointSys : (ℕ → A) → Sys
      pointSys p = record { rows = rows ; cols = cols ; mA = λ _ rr c → mA' p rr c ; vb = λ _ rr → b' p rr }

      -- the system along coordinate v through p: the parameter q is coordinate v
      lineSys : (ℕ → A) → ℕ → Sys
      lineSys p v = record { rows = rows ; cols = cols ; mA = λ q rr c → mA' (setc p v q) rr c ; vb = λ q rr → b' (setc p v q) rr }

      solves-congr : {p p' : ℕ → A} → ((rr c : ℕ) → r (mA' p rr c) (mA' p' rr c)) → ((rr : ℕ) → r (b' p rr) (b' p' rr)) → {x : ℕ → A} →
        OnSys.Solves (pointSys p) zer x → OnSys.Solves (pointSys p') zer x
      solves-congr {p} {p'} hA hb {x} h rr hr = r-trans
        (add-congr (lsum-congr (λ c → mul (mA' p' rr c) (x c)) (λ c → mul (mA' p rr c) (x c)) cols (λ c _ → mul-congr (r-symm (hA rr c)) (r-refl (x c))))
                   (neg-congr (r-symm (hb rr))))
        (h rr hr)

      -- THE CORNER READING IS SOUND. Every rank-one parameter v ∈ full enters [A | b] with rank one along its line
      -- (through every point of the box), and the system has a solution xs p, unique, at every point p of the box.
      -- Then the value of every unknown at every point of the box lies between its values at two CORNERS.
      rank-one-corners : (lo hi : ℕ → A) (full : List ℕ) (xs : (ℕ → A) → ℕ → A) →
        ((v : ℕ) → v ∈ full → (p : ℕ → A) → InB lo hi full p → RankOne (lineSys p v) (lo v)) →
        ((p : ℕ → A) → InB lo hi full p → OnSys.Solves (pointSys p) zer (xs p)) →
        ((p : ℕ → A) → InB lo hi full p → OnSys.Unique (pointSys p) zer) →
        ((p p' : ℕ → A) → ((j : ℕ) → r (p j) (p' j)) → (rr c : ℕ) → r (mA' p rr c) (mA' p' rr c)) →
        ((p p' : ℕ → A) → ((j : ℕ) → r (p j) (p' j)) → (rr : ℕ) → r (b' p rr) (b' p' rr)) →
        (i : ℕ) → i ∈ cols → (p : ℕ → A) → InB lo hi full p →
        Σ (ℕ → A) (λ c → InB lo hi full c × (CornerOf lo hi full p c × le (xs c i) (xs p i))) ×
        Σ (ℕ → A) (λ c → InB lo hi full c × (CornerOf lo hi full p c × le (xs p i) (xs c i)))
      rank-one-corners lo hi full xs hR hsol hU hA hb i hic p hp = Corners.corners lo hi full (λ q → xs q i) Fc hM full (λ v hv → hv) p hp
        where
        -- F respects equal points of the box (uniqueness there)
        Fc : (p p' : ℕ → A) → InB lo hi full p → ((j : ℕ) → r (p j) (p' j)) → r (xs p i) (xs p' i)
        Fc p p' hp he = hU p hp (xs p) (xs p') (hsol p hp) s' i hic
          where
          hp' : InB lo hi full p'
          hp' v hv = le-respects (r-refl (lo v)) (he v) (fst (hp v hv)) , le-respects (he v) (r-refl (hi v)) (snd (hp v hv))
          s' : OnSys.Solves (pointSys p) zer (xs p')
          s' = solves-congr (hA p' p (λ j → r-symm (he j))) (hb p' p (λ j → r-symm (he j))) (hsol p' hp')
        hM : Corners.MonoEach lo hi full (λ q → xs q i) Fc
        hM v hv p hp = OnSys.Rank.Box.rank-one-monotone (lineSys p v) (lo v) (hR v hv p hp) (hi v) (λ q → xs (setc p v q))
          (λ q h1 h2 → hsol (setc p v q) (inB-setc lo hi full hp hv h1 h2))
          (λ q h1 h2 → hU (setc p v q) (inB-setc lo hi full hp hv h1 h2))
          (le-trans (fst (hp v hv)) (snd (hp v hv))) i hic

    -- NONVACUITY: (1 + q)·x = 1 (one row, one column) is rank one in q at 0: w = 1, y = 1, β = 0
    exSys : Sys
    exSys = record { rows = 0 ∷ [] ; cols = 0 ∷ [] ; mA = λ q _ _ → add one q ; vb = λ _ _ → one }

    exRank : RankOne exSys zer
    exRank = record { w = λ _ → one ; y = λ _ → one ; β = zer
                    ; hA = λ q _ _ → (eq-of-normC (E ((q) ∷ [])) (padd pone (atom 0)) (padd (padd pone pzero) (pmul (pmul (padd (atom 0) (pneg pzero)) pone) pone)) refl)
                    ; hb = λ q _ → (eq-of-normC (E ((q) ∷ [])) pone (padd pone (pmul (pmul (padd (atom 0) (pneg pzero)) pone) pzero)) refl) }

-- On VR's pre-rationals: every law is a theorem of RationalsOp, so the theorems hold for QExpr as in Lean.
module OnQ = Laws qocr (λ {a} {b} → qle-antisymm a b) qle-total (λ a → qEq-dec a qzero) qinv'
                      (λ {a} → qmul-inv'-cancel a) (λ {a} {b} → qmul-nonneg a b)
