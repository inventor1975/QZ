-- Q.Stable — QZ, layer 2: the ZTL kernel's IF STABLE holds wherever the state SPLITS along the formula's dirty atoms.
-- stableT / stableF (ZTL.ZRead): classically true / false under every cleaning — one value per atom. A quantum lattice
-- can refute such a verdict; this module says exactly when it cannot.
--   Splits s (x₁ ∷ … ∷ xₙ ∷ []):  s ≤ (s ∧ x₁) ∨ (s ∧ ¬x₁), and each of the two parts splits along the rest.
-- In the vocabulary of quantum logic, s = (s ∧ x) ∨ (s ∧ ¬x) is the definition of "s is compatible with x".
-- stable-sound / stableF-sound: let the marking agree with the state, let zs list every dirty atom that occurs in the
-- formula, and let the state split along their elements; then a stably true formula lies above the state and a stably
-- false one has its negation above it. Same lattices as Q.Bridge; the distributive law is nowhere assumed.
-- The proof is Q.Bridge used on every cell: splitting along a dirty atom gives two smaller states with the atom settled;
-- with no dirty atom left the kernel's reading is the classical one (definite), so stable truth is EARNED there.
-- splits-of-distrib: in a distributive lattice with excluded middle every state splits along every list.
-- split-is-exact: the stably true formula (c ∧ x) ∨ (c ∧ ¬x), with c naming the state, lies above the state if and
-- only if the state splits along x — so no weaker condition on the state would do.
-- PRIOR WORK (2026-11-27: what the sources say, and how far each was read).
--   In orthomodular lattices "a commutes with b" is defined by an identity of this shape, and the Foulis–Holland
--   theorem says that a triple one member of which commutes with the other two is distributive (search results only:
--   arXiv 2403.16762, Proc. AMS 67 (1977); the original papers not read). Bolotin, arXiv 1904.01364 (read in full):
--   each block of mutually commuting projections is a Boolean algebra — in prose, no theorem. Abramsky and Barbosa,
--   "The logic of contextuality", arXiv 2011.03064 (read in full): a pairwise commeasurable set extends to a Boolean
--   subalgebra — a step of a construction, not a soundness theorem; no lattice identity for compatibility there.
--   This file states the layer for the kernel's own IF STABLE, in lattices without the orthomodular law, with the
--   condition placed on the state. Whether that statement is new is NOT claimed.
-- Twin of research/qz/QZ4.lean (2026-11-27); mo2_no_split and mo2_split are in Q.MO2.
-- Arrows: Q imports ZTL; ZTL never imports Q. Written with AI.
module Q.Stable where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import Q.Bridge

-- membership, written out
In : ℕ → List ℕ → Set
In n [] = ⊥
In n (k ∷ zs) = (n ≡ k) ⊎ In n zs

mapL : {A B : Set} → (A → B) → List A → List B
mapL f [] = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

pickD : {A P : Set} → Dec P → A → A → A
pickD (yes _) x y = x
pickD (no _) x y = y

set : (ℕ → V) → ℕ → V → ℕ → V
set v k x n = pickD (n ≟ℕ k) x (v n)

set-same : (v : ℕ → V) (k : ℕ) (x : V) → set v k x k ≡ x
set-same v k x with k ≟ℕ k
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

set-other : (v : ℕ → V) (k : ℕ) (x : V) (n : ℕ) → ¬ (n ≡ k) → set v k x n ≡ v n
set-other v k x n ne with n ≟ℕ k
... | yes e = ⊥-elim (ne e)
... | no _ = refl

T≢Z : ¬ (T ≡ Z)
T≢Z ()

F≢Z : ¬ (F ≡ Z)
F≢Z ()

T≢F : ¬ (T ≡ F)
T≢F ()

F≢T : ¬ (F ≡ T)
F≢T ()

-- With no dirty atom the kernel's reading is the classical one.

c-and : (a b : Bool) → comb _&&_ (a , not a) (b , not b) ≡ ((a && b) , not (a && b))
c-and true true = refl
c-and true false = refl
c-and false true = refl
c-and false false = refl

c-or : (a b : Bool) → comb _||_ (a , not a) (b , not b) ≡ ((a || b) , not (a || b))
c-or true true = refl
c-or true false = refl
c-or false true = refl
c-or false false = refl

c-imp : (a b : Bool) → comb (λ x y → not x || y) (a , not a) (b , not b) ≡ ((not a || b) , not (not a || b))
c-imp true true = refl
c-imp true false = refl
c-imp false true = refl
c-imp false false = refl

c-xor : (a b : Bool) → comb _!=B_ (a , not a) (b , not b) ≡ ((a !=B b) , not (a !=B b))
c-xor true true = refl
c-xor true false = refl
c-xor false true = refl
c-xor false false = refl

c-xnor : (a b : Bool) → comb _==B_ (a , not a) (b , not b) ≡ ((a ==B b) , not (a ==B b))
c-xnor true true = refl
c-xnor true false = refl
c-xnor false true = refl
c-xnor false false = refl

c-neg : (a : Bool) → (not a , a) ≡ (not a , not (not a))
c-neg true = refl
c-neg false = refl

swap : Pair → Pair
swap p = snd p , fst p

-- the one cleaning of a marking without dirty atoms
cl : (ℕ → V) → ℕ → Bool
cl v n = fst (atomR (v n))

cl-cleans : (x : V) → containsB (fst (atomR x)) (subs x) ≡ true
cl-cleans T = refl
cl-cleans F = refl
cl-cleans Z = refl

atom-def : (x : V) → ¬ (x ≡ Z) → atomR x ≡ (fst (atomR x) , not (fst (atomR x)))
atom-def T _ = refl
atom-def F _ = refl
atom-def Z h = ⊥-elim (h refl)

-- no atom of the formula is dirty
Clean : (ℕ → V) → Fm → Set
Clean v (atom n) = ¬ (v n ≡ Z)
Clean v top = ⊤
Clean v bot = ⊤
Clean v (neg φ) = Clean v φ
Clean v (conj φ ψ) = Clean v φ × Clean v ψ
Clean v (disj φ ψ) = Clean v φ × Clean v ψ
Clean v (imp φ ψ) = Clean v φ × Clean v ψ
Clean v (xor φ ψ) = Clean v φ × Clean v ψ
Clean v (xnor φ ψ) = Clean v φ × Clean v ψ

-- every dirty atom of the formula is in the list
DirtyIn : (ℕ → V) → List ℕ → Fm → Set
DirtyIn v zs (atom n) = v n ≡ Z → In n zs
DirtyIn v zs top = ⊤
DirtyIn v zs bot = ⊤
DirtyIn v zs (neg φ) = DirtyIn v zs φ
DirtyIn v zs (conj φ ψ) = DirtyIn v zs φ × DirtyIn v zs ψ
DirtyIn v zs (disj φ ψ) = DirtyIn v zs φ × DirtyIn v zs ψ
DirtyIn v zs (imp φ ψ) = DirtyIn v zs φ × DirtyIn v zs ψ
DirtyIn v zs (xor φ ψ) = DirtyIn v zs φ × DirtyIn v zs ψ
DirtyIn v zs (xnor φ ψ) = DirtyIn v zs φ × DirtyIn v zs ψ

clean-of-nil : (v : ℕ → V) (φ : Fm) → DirtyIn v [] φ → Clean v φ
clean-of-nil v (atom n) h = λ e → h e
clean-of-nil v top h = tt
clean-of-nil v bot h = tt
clean-of-nil v (neg φ) h = clean-of-nil v φ h
clean-of-nil v (conj φ ψ) h = clean-of-nil v φ (fst h) , clean-of-nil v ψ (snd h)
clean-of-nil v (disj φ ψ) h = clean-of-nil v φ (fst h) , clean-of-nil v ψ (snd h)
clean-of-nil v (imp φ ψ) h = clean-of-nil v φ (fst h) , clean-of-nil v ψ (snd h)
clean-of-nil v (xor φ ψ) h = clean-of-nil v φ (fst h) , clean-of-nil v ψ (snd h)
clean-of-nil v (xnor φ ψ) h = clean-of-nil v φ (fst h) , clean-of-nil v ψ (snd h)

-- settling the head atom (to a value that is not Z) leaves the dirty atoms of the formula in the tail
dirty-set-atom : (v : ℕ → V) (k : ℕ) (zs : List ℕ) (x : V) → ¬ (x ≡ Z) → (n : ℕ) →
  (v n ≡ Z → (n ≡ k) ⊎ In n zs) → Dec (n ≡ k) → set v k x n ≡ Z → In n zs
dirty-set-atom v k zs x hx n h (yes refl) e = ⊥-elim (hx (trans (sym (set-same v n x)) e))
dirty-set-atom v k zs x hx n h (no ne) e =
  case⊎ (h (trans (sym (set-other v k x n ne)) e)) (λ e2 → ⊥-elim (ne e2)) (λ i → i)

dirty-set : (v : ℕ → V) (k : ℕ) (zs : List ℕ) (x : V) → ¬ (x ≡ Z) → (φ : Fm) →
  DirtyIn v (k ∷ zs) φ → DirtyIn (set v k x) zs φ
dirty-set v k zs x hx (atom n) h = dirty-set-atom v k zs x hx n h (n ≟ℕ k)
dirty-set v k zs x hx top h = tt
dirty-set v k zs x hx bot h = tt
dirty-set v k zs x hx (neg φ) h = dirty-set v k zs x hx φ h
dirty-set v k zs x hx (conj φ ψ) h = dirty-set v k zs x hx φ (fst h) , dirty-set v k zs x hx ψ (snd h)
dirty-set v k zs x hx (disj φ ψ) h = dirty-set v k zs x hx φ (fst h) , dirty-set v k zs x hx ψ (snd h)
dirty-set v k zs x hx (imp φ ψ) h = dirty-set v k zs x hx φ (fst h) , dirty-set v k zs x hx ψ (snd h)
dirty-set v k zs x hx (xor φ ψ) h = dirty-set v k zs x hx φ (fst h) , dirty-set v k zs x hx ψ (snd h)
dirty-set v k zs x hx (xnor φ ψ) h = dirty-set v k zs x hx φ (fst h) , dirty-set v k zs x hx ψ (snd h)

-- a head atom that is not dirty can be dropped from the list
dirty-skip : (v : ℕ → V) (k : ℕ) (zs : List ℕ) → ¬ (v k ≡ Z) → (φ : Fm) → DirtyIn v (k ∷ zs) φ → DirtyIn v zs φ
dirty-skip v k zs hk (atom n) h = λ e → case⊎ (h e) (λ e2 → ⊥-elim (hk (trans (sym (cong v e2)) e))) (λ i → i)
dirty-skip v k zs hk top h = tt
dirty-skip v k zs hk bot h = tt
dirty-skip v k zs hk (neg φ) h = dirty-skip v k zs hk φ h
dirty-skip v k zs hk (conj φ ψ) h = dirty-skip v k zs hk φ (fst h) , dirty-skip v k zs hk ψ (snd h)
dirty-skip v k zs hk (disj φ ψ) h = dirty-skip v k zs hk φ (fst h) , dirty-skip v k zs hk ψ (snd h)
dirty-skip v k zs hk (imp φ ψ) h = dirty-skip v k zs hk φ (fst h) , dirty-skip v k zs hk ψ (snd h)
dirty-skip v k zs hk (xor φ ψ) h = dirty-skip v k zs hk φ (fst h) , dirty-skip v k zs hk ψ (snd h)
dirty-skip v k zs hk (xnor φ ψ) h = dirty-skip v k zs hk φ (fst h) , dirty-skip v k zs hk ψ (snd h)

definite : (v : ℕ → V) (φ : Fm) → Clean v φ → rd v φ ≡ (clEval (cl v) φ , not (clEval (cl v) φ))
definite v (atom n) h = atom-def (v n) h
definite v top h = refl
definite v bot h = refl
definite v (neg φ) h = trans (cong swap (definite v φ h)) (c-neg (clEval (cl v) φ))
definite v (conj φ ψ) h =
  trans (cong₂ (comb _&&_) (definite v φ (fst h)) (definite v ψ (snd h))) (c-and (clEval (cl v) φ) (clEval (cl v) ψ))
definite v (disj φ ψ) h =
  trans (cong₂ (comb _||_) (definite v φ (fst h)) (definite v ψ (snd h))) (c-or (clEval (cl v) φ) (clEval (cl v) ψ))
definite v (imp φ ψ) h =
  trans (cong₂ (comb (λ a b → not a || b)) (definite v φ (fst h)) (definite v ψ (snd h)))
        (c-imp (clEval (cl v) φ) (clEval (cl v) ψ))
definite v (xor φ ψ) h =
  trans (cong₂ (comb _!=B_) (definite v φ (fst h)) (definite v ψ (snd h))) (c-xor (clEval (cl v) φ) (clEval (cl v) ψ))
definite v (xnor φ ψ) h =
  trans (cong₂ (comb _==B_) (definite v φ (fst h)) (definite v ψ (snd h))) (c-xnor (clEval (cl v) φ) (clEval (cl v) ψ))

-- no dirty atom: stably true is EARNED, stably false is REFUTED
earned-of-stable : (v : ℕ → V) (φ : Fm) → Clean v φ → stableT v φ → earnedR v φ
earned-of-stable v φ h st = trans (cong snd (definite v φ h)) (cong not (st (cl v) (λ n → cl-cleans (v n))))

refuted-of-stable : (v : ℕ → V) (φ : Fm) → Clean v φ → stableF v φ → refutedR v φ
refuted-of-stable v φ h st = trans (cong fst (definite v φ h)) (st (cl v) (λ n → cl-cleans (v n)))

-- settling a dirty atom keeps a stable verdict: a cleaning of the settled marking is a cleaning of the original
subs-Z-all : (b : Bool) → containsB b (subs Z) ≡ true
subs-Z-all true = refl
subs-Z-all false = refl

cleans-set-at : (v : ℕ → V) (k : ℕ) (x : V) (c : ℕ → Bool) → v k ≡ Z → cleans (set v k x) c →
  (n : ℕ) → Dec (n ≡ k) → containsB (c n) (subs (v n)) ≡ true
cleans-set-at v k x c hk hc n (yes refl) = trans (cong (λ z → containsB (c n) (subs z)) hk) (subs-Z-all (c n))
cleans-set-at v k x c hk hc n (no ne) =
  trans (cong (λ z → containsB (c n) (subs z)) (sym (set-other v k x n ne))) (hc n)

cleans-set : (v : ℕ → V) (k : ℕ) (x : V) (c : ℕ → Bool) → v k ≡ Z → cleans (set v k x) c → cleans v c
cleans-set v k x c hk hc n = cleans-set-at v k x c hk hc n (n ≟ℕ k)

-- "c, and x or not x, said the distributed way": (c ∧ x) ∨ (c ∧ ¬x), c the atom 0 and x the atom 1
distributed : Fm
distributed = disj (conj (atom 0) (atom 1)) (conj (atom 0) (neg (atom 1)))

-- c is established, x is dirty
vCX : ℕ → V
vCX n = pickD (n ≟ℕ 0) T Z

only-true : (b : Bool) → containsB b (true ∷ []) ≡ true → b ≡ true
only-true true _ = refl
only-true false ()

taut2 : (x y : Bool) → x ≡ true → ((x && y) || (x && not y)) ≡ true
taut2 true true _ = refl
taut2 true false _ = refl
taut2 false y ()

-- that formula is stably true: with c established, whatever one value x has
distributed-stable : stableT vCX distributed
distributed-stable c hc = taut2 (c 0) (c 1) (only-true (c 0) (hc 0))

module Stable {A : Set} (L : NLat A) where
  open NLat L
  open Bridge L

  -- the state lies under its two parts along each element in turn
  Splits : A → List A → Set
  Splits s [] = ⊤
  Splits s (x ∷ xs) = (s ≤ join (meet s x) (meet s (ng x))) × (Splits (meet s x) xs × Splits (meet s (ng x)) xs)

  -- agreement on the atoms of the formula survives a smaller state and the settling of an atom
  on-down : {s t : A} (v : ℕ → V) (val : ℕ → A) → t ≤ s → (φ : Fm) → AgreesOn s v val φ → AgreesOn t v val φ
  on-down v val ht (atom n) h = (λ e → le-trans ht (fst h e)) , (λ e → le-trans ht (snd h e))
  on-down v val ht top h = tt
  on-down v val ht bot h = tt
  on-down v val ht (neg φ) h = on-down v val ht φ h
  on-down v val ht (conj φ ψ) h = on-down v val ht φ (fst h) , on-down v val ht ψ (snd h)
  on-down v val ht (disj φ ψ) h = on-down v val ht φ (fst h) , on-down v val ht ψ (snd h)
  on-down v val ht (imp φ ψ) h = on-down v val ht φ (fst h) , on-down v val ht ψ (snd h)
  on-down v val ht (xor φ ψ) h = on-down v val ht φ (fst h) , on-down v val ht ψ (snd h)
  on-down v val ht (xnor φ ψ) h = on-down v val ht φ (fst h) , on-down v val ht ψ (snd h)

  on-T-at : (s : A) (v : ℕ → V) (val : ℕ → A) (k n : ℕ) →
    ((v n ≡ T → s ≤ val n) × (v n ≡ F → s ≤ ng (val n))) → Dec (n ≡ k) →
    (set v k T n ≡ T → meet s (val k) ≤ val n) × (set v k T n ≡ F → meet s (val k) ≤ ng (val n))
  on-T-at s v val k n h (yes refl) =
    (λ _ → meet-le-r _ _) , (λ e → ⊥-elim (T≢F (trans (sym (set-same v n T)) e)))
  on-T-at s v val k n h (no ne) =
    (λ e → le-trans (meet-le-l _ _) (fst h (trans (sym (set-other v k T n ne)) e))) ,
    (λ e → le-trans (meet-le-l _ _) (snd h (trans (sym (set-other v k T n ne)) e)))

  on-F-at : (s : A) (v : ℕ → V) (val : ℕ → A) (k n : ℕ) →
    ((v n ≡ T → s ≤ val n) × (v n ≡ F → s ≤ ng (val n))) → Dec (n ≡ k) →
    (set v k F n ≡ T → meet s (ng (val k)) ≤ val n) × (set v k F n ≡ F → meet s (ng (val k)) ≤ ng (val n))
  on-F-at s v val k n h (yes refl) =
    (λ e → ⊥-elim (F≢T (trans (sym (set-same v n F)) e))) , (λ _ → meet-le-r _ _)
  on-F-at s v val k n h (no ne) =
    (λ e → le-trans (meet-le-l _ _) (fst h (trans (sym (set-other v k F n ne)) e))) ,
    (λ e → le-trans (meet-le-l _ _) (snd h (trans (sym (set-other v k F n ne)) e)))

  on-setT : (s : A) (v : ℕ → V) (val : ℕ → A) (k : ℕ) (φ : Fm) →
    AgreesOn s v val φ → AgreesOn (meet s (val k)) (set v k T) val φ
  on-setT s v val k (atom n) h = on-T-at s v val k n h (n ≟ℕ k)
  on-setT s v val k top h = tt
  on-setT s v val k bot h = tt
  on-setT s v val k (neg φ) h = on-setT s v val k φ h
  on-setT s v val k (conj φ ψ) h = on-setT s v val k φ (fst h) , on-setT s v val k ψ (snd h)
  on-setT s v val k (disj φ ψ) h = on-setT s v val k φ (fst h) , on-setT s v val k ψ (snd h)
  on-setT s v val k (imp φ ψ) h = on-setT s v val k φ (fst h) , on-setT s v val k ψ (snd h)
  on-setT s v val k (xor φ ψ) h = on-setT s v val k φ (fst h) , on-setT s v val k ψ (snd h)
  on-setT s v val k (xnor φ ψ) h = on-setT s v val k φ (fst h) , on-setT s v val k ψ (snd h)

  on-setF : (s : A) (v : ℕ → V) (val : ℕ → A) (k : ℕ) (φ : Fm) →
    AgreesOn s v val φ → AgreesOn (meet s (ng (val k))) (set v k F) val φ
  on-setF s v val k (atom n) h = on-F-at s v val k n h (n ≟ℕ k)
  on-setF s v val k top h = tt
  on-setF s v val k bot h = tt
  on-setF s v val k (neg φ) h = on-setF s v val k φ h
  on-setF s v val k (conj φ ψ) h = on-setF s v val k φ (fst h) , on-setF s v val k ψ (snd h)
  on-setF s v val k (disj φ ψ) h = on-setF s v val k φ (fst h) , on-setF s v val k ψ (snd h)
  on-setF s v val k (imp φ ψ) h = on-setF s v val k φ (fst h) , on-setF s v val k ψ (snd h)
  on-setF s v val k (xor φ ψ) h = on-setF s v val k φ (fst h) , on-setF s v val k ψ (snd h)
  on-setF s v val k (xnor φ ψ) h = on-setF s v val k φ (fst h) , on-setF s v val k ψ (snd h)

  -- the induction over the dirty atoms, for any target element and any notion of agreement
  module Cells (val : ℕ → A) (y : A) (Good C : (ℕ → V) → Set) (D : (ℕ → V) → List ℕ → Set) (Ag : A → (ℕ → V) → Set)
    (base : (s : A) (v : ℕ → V) → Ag s v → C v → Good v → s ≤ y)
    (keep : (v : ℕ → V) (k : ℕ) (x : V) → v k ≡ Z → Good v → Good (set v k x))
    (d-nil : (v : ℕ → V) → D v [] → C v)
    (d-set : (v : ℕ → V) (k : ℕ) (zs : List ℕ) (x : V) → ¬ (x ≡ Z) → D v (k ∷ zs) → D (set v k x) zs)
    (d-skip : (v : ℕ → V) (k : ℕ) (zs : List ℕ) → ¬ (v k ≡ Z) → D v (k ∷ zs) → D v zs)
    (a-down : (s t : A) (v : ℕ → V) → t ≤ s → Ag s v → Ag t v)
    (a-T : (s : A) (v : ℕ → V) (k : ℕ) → Ag s v → Ag (meet s (val k)) (set v k T))
    (a-F : (s : A) (v : ℕ → V) (k : ℕ) → Ag s v → Ag (meet s (ng (val k))) (set v k F)) where

    by-cells : (zs : List ℕ) (s : A) (v : ℕ → V) → Ag s v → D v zs → Splits s (mapL val zs) → Good v → s ≤ y

    -- one side of the split, by what the head atom is
    cellT : (k : ℕ) (zs : List ℕ) (s : A) (v : ℕ → V) → Ag s v → D v (k ∷ zs) →
      Splits (meet s (val k)) (mapL val zs) → Good v → (x : V) → v k ≡ x → meet s (val k) ≤ y
    cellT k zs s v ag hz sp g Z hk =
      by-cells zs _ (set v k T) (a-T s v k ag) (d-set v k zs T T≢Z hz) sp (keep v k T hk g)
    cellT k zs s v ag hz sp g T hk =
      by-cells zs _ v (a-down s _ v (meet-le-l _ _) ag) (d-skip v k zs (λ e → T≢Z (trans (sym hk) e)) hz) sp g
    cellT k zs s v ag hz sp g F hk =
      by-cells zs _ v (a-down s _ v (meet-le-l _ _) ag) (d-skip v k zs (λ e → F≢Z (trans (sym hk) e)) hz) sp g

    cellF : (k : ℕ) (zs : List ℕ) (s : A) (v : ℕ → V) → Ag s v → D v (k ∷ zs) →
      Splits (meet s (ng (val k))) (mapL val zs) → Good v → (x : V) → v k ≡ x → meet s (ng (val k)) ≤ y
    cellF k zs s v ag hz sp g Z hk =
      by-cells zs _ (set v k F) (a-F s v k ag) (d-set v k zs F F≢Z hz) sp (keep v k F hk g)
    cellF k zs s v ag hz sp g T hk =
      by-cells zs _ v (a-down s _ v (meet-le-l _ _) ag) (d-skip v k zs (λ e → T≢Z (trans (sym hk) e)) hz) sp g
    cellF k zs s v ag hz sp g F hk =
      by-cells zs _ v (a-down s _ v (meet-le-l _ _) ag) (d-skip v k zs (λ e → F≢Z (trans (sym hk) e)) hz) sp g

    by-cells [] s v ag hz sp g = base s v ag (d-nil v hz) g
    by-cells (k ∷ zs) s v ag hz sp g =
      le-trans (fst sp)
        (join-le (cellT k zs s v ag hz (fst (snd sp)) g (v k) refl) (cellF k zs s v ag hz (snd (snd sp)) g (v k) refl))

  -- QZ 4a. Where the state splits along the dirty atoms of the formula, a stably true formula lies above it.
  -- Only the atoms of the formula are looked at.
  stable-sound-on : (s : A) (v : ℕ → V) (val : ℕ → A) (zs : List ℕ) (φ : Fm) → AgreesOn s v val φ →
    DirtyIn v zs φ → Splits s (mapL val zs) → stableT v φ → s ≤ qe val φ
  stable-sound-on s v val zs φ ag hz sp st =
    Cells.by-cells val (qe val φ) (λ w → stableT w φ) (λ w → Clean w φ) (λ w l → DirtyIn w l φ)
      (λ t w → AgreesOn t w val φ)
      (λ s w a h g → earned-sound-on s w val φ a (earned-of-stable w φ h g))
      (λ w k x hk g c hc → g c (cleans-set w k x c hk hc))
      (λ w h → clean-of-nil w φ h) (λ w k l x hx h → dirty-set w k l x hx φ h)
      (λ w k l hk h → dirty-skip w k l hk φ h)
      (λ s t w ht a → on-down w val ht φ a) (λ s w k a → on-setT s w val k φ a) (λ s w k a → on-setF s w val k φ a)
      zs s v ag hz sp st

  -- QZ 4b. …and a stably false one has its negation above the state.
  stableF-sound-on : (s : A) (v : ℕ → V) (val : ℕ → A) (zs : List ℕ) (φ : Fm) → AgreesOn s v val φ →
    DirtyIn v zs φ → Splits s (mapL val zs) → stableF v φ → s ≤ ng (qe val φ)
  stableF-sound-on s v val zs φ ag hz sp st =
    Cells.by-cells val (ng (qe val φ)) (λ w → stableF w φ) (λ w → Clean w φ) (λ w l → DirtyIn w l φ)
      (λ t w → AgreesOn t w val φ)
      (λ s w a h g → refuted-sound-on s w val φ a (refuted-of-stable w φ h g))
      (λ w k x hk g c hc → g c (cleans-set w k x c hk hc))
      (λ w h → clean-of-nil w φ h) (λ w k l x hx h → dirty-set w k l x hx φ h)
      (λ w k l hk h → dirty-skip w k l hk φ h)
      (λ s t w ht a → on-down w val ht φ a) (λ s w k a → on-setT s w val k φ a) (λ s w k a → on-setF s w val k φ a)
      zs s v ag hz sp st

  -- QZ 4a, 4b for a marking that agrees with the state on every atom (the earlier form).
  stable-sound : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (zs : List ℕ) (φ : Fm) →
    DirtyIn v zs φ → Splits s (mapL val zs) → stableT v φ → s ≤ qe val φ
  stable-sound s v val ag zs φ hz sp st = stable-sound-on s v val zs φ (agrees-on-of ag φ) hz sp st

  stableF-sound : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (zs : List ℕ) (φ : Fm) →
    DirtyIn v zs φ → Splits s (mapL val zs) → stableF v φ → s ≤ ng (qe val φ)
  stableF-sound s v val ag zs φ hz sp st = stableF-sound-on s v val zs φ (agrees-on-of ag φ) hz sp st

  -- QZ 4d. One context is enough. Let t be what the formula's own settled atoms say (the state lies under it, it
  -- agrees with the marking on the atoms of the formula) and let t split along the formula's dirty atoms. Then a
  -- stably true formula lies above the state, whatever else is known — even things that cannot be asked together
  -- with the formula's questions.
  stable-sound-under : (s t : A) → s ≤ t → (v : ℕ → V) (val : ℕ → A) (zs : List ℕ) (φ : Fm) → AgreesOn t v val φ →
    DirtyIn v zs φ → Splits t (mapL val zs) → stableT v φ → s ≤ qe val φ
  stable-sound-under s t hst v val zs φ ag hz sp st = le-trans hst (stable-sound-on t v val zs φ ag hz sp st)

  stableF-sound-under : (s t : A) → s ≤ t → (v : ℕ → V) (val : ℕ → A) (zs : List ℕ) (φ : Fm) → AgreesOn t v val φ →
    DirtyIn v zs φ → Splits t (mapL val zs) → stableF v φ → s ≤ ng (qe val φ)
  stableF-sound-under s t hst v val zs φ ag hz sp st = le-trans hst (stableF-sound-on t v val zs φ ag hz sp st)

  -- In a distributive lattice with excluded middle every state splits along every list: one context.
  splits-of-distrib : ((a : A) → a ≤ a) → ((s x : A) → s ≤ join x (ng x)) →
    ((s x y : A) → meet s (join x y) ≤ join (meet s x) (meet s y)) → (xs : List A) (s : A) → Splits s xs
  splits-of-distrib rfl lem dist [] s = tt
  splits-of-distrib rfl lem dist (x ∷ xs) s =
    le-trans (le-meet (rfl s) (lem s x)) (dist s x (ng x)) ,
    splits-of-distrib rfl lem dist xs _ , splits-of-distrib rfl lem dist xs _

  -- QZ 4c. Exactness. The stably true formula (c ∧ x) ∨ (c ∧ ¬x), with c naming the state itself, lies above the
  -- state exactly when the state splits along x.
  split-is-exact : (s x : A) →
    (s ≤ qe (λ n → pickD (n ≟ℕ 0) s x) distributed → Splits s (x ∷ [])) ×
    (Splits s (x ∷ []) → s ≤ qe (λ n → pickD (n ≟ℕ 0) s x) distributed)
  split-is-exact s x = (λ h → h , tt , tt) , (λ h → fst h)
