-- ZTL.Surprise — the surprise examination on ZTL's own time (ZTime). Atom i = "the exam is on day i"; the morning of
-- day d = the marking in which the days before d have been verified (F, or the exam day T); to KNOW is to hold an
-- earned verdict on the shelf: T AND hereditary. Proved for every week length, every day, every formula:
-- (1) on the morning of ANY day, the last one included, the class does not know "the exam is today", and whatever it
-- knows is true both with the exam today and with no exam at all; (2) before the exam, the announcement is never
-- known; (3) after the exam on day e, it is known exactly when the whole week has been verified; (4) on the last
-- morning the conditional "if the announcement holds, the exam is today" evaluates to T (heredity not stated) — what
-- it lacks is the antecedent; (5) on Monday "no exam" is T on credit, not hereditary; (6) for perfect knowers the
-- announcement about a day reads A = (E ∧ ¬A): the liar when the exam is that day, grounded when it is not;
-- (7) the classical backward induction is valid, and the teacher keeps the promise. Honest size: the resolution is
-- Quine's (1953), the liar reading Shaw's/Fitch's; what is added is that both are theorems of ZTL's existing temporal
-- layer. Twin of ../ZTL/lean/Surprise.lean.
module ZTL.Surprise where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-pred; ≤-split; suc≰; +-zero; +-suc; ≤-+-l; subst)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb)
open import ZTL.ZAbsInt using (bleN; le-of-ble; ble-of-le; ble-false-of-lt; lt-of-ble-false; if-true; if-false)
open import ZTL.ZTime using (Marking; Refines; Hereditary; Completion; System; Admissible; Completable)

------------------------------------------------------------------------
-- Small facts: equality on ℕ, values

eqb-refl : (n : ℕ) → eqb n n ≡ true
eqb-refl zero = refl
eqb-refl (suc n) = eqb-refl n

eqb-sound : (m n : ℕ) → eqb m n ≡ true → m ≡ n
eqb-sound zero zero _ = refl
eqb-sound zero (suc n) ()
eqb-sound (suc m) zero ()
eqb-sound (suc m) (suc n) h = cong suc (eqb-sound m n h)

eqb-false : (m n : ℕ) → ¬ (m ≡ n) → eqb m n ≡ false
eqb-false zero zero ne = ⊥-elim (ne refl)
eqb-false zero (suc n) _ = refl
eqb-false (suc m) zero _ = refl
eqb-false (suc m) (suc n) ne = eqb-false m n (λ e → ne (cong suc e))

lt-ne : {a b : ℕ} → suc a ≤ b → ¬ (a ≡ b)
lt-ne {a} h e = suc≰ (subst (λ t → suc a ≤ t) (sym e) h)

gt-ne : {a b : ℕ} → suc a ≤ b → ¬ (b ≡ a)
gt-ne h e = lt-ne h (sym e)

F≢T : ¬ (F ≡ T)
F≢T ()
T≢Z : ¬ (T ≡ Z)
T≢Z ()

or-T-l : {a : V} (b : V) → a ≡ T → zor a b ≡ T
or-T-l T refl = refl
or-T-l F refl = refl
or-T-l Z refl = refl

or-T-r : (a : V) {b : V} → b ≡ T → zor a b ≡ T
or-T-r T refl = refl
or-T-r F refl = refl
or-T-r Z refl = refl

and-F-l : {a : V} (b : V) → a ≡ F → zand a b ≡ F
and-F-l T refl = refl
and-F-l F refl = refl
and-F-l Z refl = refl

and-F-r : (a : V) {b : V} → b ≡ F → zand a b ≡ F
and-F-r T refl = refl
and-F-r F refl = refl
and-F-r Z refl = refl

imp-F-l : {a : V} (b : V) → a ≡ F → zimp a b ≡ T
imp-F-l T refl = refl
imp-F-l F refl = refl
imp-F-l Z refl = refl

imp-T-T : {a b : V} → a ≡ T → b ≡ T → zimp a b ≡ T
imp-T-T refl refl = refl

imp-T-F : {a b : V} → a ≡ T → b ≡ F → zimp a b ≡ F
imp-T-F refl refl = refl

-- The kernel's own table: F ∨ Z is F (as in the Lean twin).
or-F-Z : {a b : V} → a ≡ F → b ≡ Z → zor a b ≡ F
or-F-Z refl refl = refl

or-F-FZ : (b : V) → (b ≡ F) ⊎ (b ≡ Z) → zor F b ≡ F
or-F-FZ T (inl ())
or-F-FZ T (inr ())
or-F-FZ F _ = refl
or-F-FZ Z _ = refl

ifTF-nz : (c : Bool) → ¬ ((if c then T else F) ≡ Z)
ifTF-nz true ()
ifTF-nz false ()

------------------------------------------------------------------------
-- The week

-- "The exam is on one of the days before k".
some' : ℕ → Fm
some' zero = bot
some' (suc k) = disj (some' k) (atom k)

-- "Among the days before k, an exam on a day means none before it" — at most one exam.
atMost : ℕ → Fm
atMost zero = top
atMost (suc k) = conj (atMost k) (imp (atom k) (neg (some' k)))

-- The announcement, its checkable part: exactly one exam among the n days.
ann : ℕ → Fm
ann n = conj (some' n) (atMost n)

-- To know: an earned verdict on the shelf — T, and no verification can change it.
Knows : Marking → Fm → Set
Knows m φ = (evalF m φ ≡ T) × Hereditary φ m

-- The morning of day d before any exam: earlier days verified "no exam", the rest dirty.
morning : ℕ → Marking
morning d i = if bleN (suc i) d then F else Z

-- The morning of day d after the exam on day e < d.
hist : ℕ → ℕ → Marking
hist e d i = if bleN (suc i) d then (if eqb i e then T else F) else Z

-- A finished week with the exam on day e; with no exam; with two exams, on days e and k.
exam : ℕ → Marking
exam e i = if eqb i e then T else F

noExam : Marking
noExam _ = F

two : ℕ → ℕ → Marking
two e k i = if eqb i e then T else (if eqb i k then T else F)

------------------------------------------------------------------------
-- The values, as the kernel computes them

morning-FZ : (d i : ℕ) → (morning d i ≡ F) ⊎ (morning d i ≡ Z)
morning-FZ d i with bleN (suc i) d
... | true = inl refl
... | false = inr refl

-- Before any exam, "there is an exam" never evaluates to T on a morning.
some-morning : (d k : ℕ) → evalF (morning d) (some' k) ≡ F
some-morning d zero = refl
some-morning d (suc k) = trans (cong (λ t → zor t (morning d k)) (some-morning d k)) (or-F-FZ (morning d k) (morning-FZ d k))

some-noExam : (k : ℕ) → evalF noExam (some' k) ≡ F
some-noExam zero = refl
some-noExam (suc k) = cong (λ t → zor t F) (some-noExam k)

-- Once day e holds T, "there is an exam before k" is T for every k > e.
some-of-T : {m : Marking} {e : ℕ} → m e ≡ T → (k : ℕ) → suc e ≤ k → evalF m (some' k) ≡ T
some-of-T he zero ()
some-of-T {m} {e} he (suc k) (s≤s h) with ≤-split h
... | inl refl = or-T-r (evalF m (some' e)) he
... | inr lt = or-T-l (m k) (some-of-T he k lt)

some-exam-le : {e : ℕ} (k : ℕ) → k ≤ e → evalF (exam e) (some' k) ≡ F
some-exam-le zero _ = refl
some-exam-le {e} (suc k) h =
  trans (cong₂ zor (some-exam-le k (≤-pred h)) (if-false (eqb k e) (eqb-false k e (lt-ne h)))) refl

atMost-noExam : (k : ℕ) → evalF noExam (atMost k) ≡ T
atMost-noExam zero = refl
atMost-noExam (suc k) = trans (cong₂ zand (atMost-noExam k) (imp-F-l (znot (evalF noExam (some' k))) refl)) refl

atMost-exam : (e k : ℕ) → evalF (exam e) (atMost k) ≡ T
atMost-exam e zero = refl
atMost-exam e (suc k) = trans (cong₂ zand (atMost-exam e k) (inner (eqb k e) refl)) refl
  where
  inner : (c : Bool) → eqb k e ≡ c → zimp (exam e k) (znot (evalF (exam e) (some' k))) ≡ T
  inner true h = imp-T-T (if-true (eqb k e) h)
    (cong znot (some-exam-le k (subst (λ t → k ≤ t) (eqb-sound k e h) ≤-refl)))
  inner false h = imp-F-l (znot (evalF (exam e) (some' k))) (if-false (eqb k e) h)

-- Two exams, on e < k < n: "at most one" is F.
atMost-two : {e k : ℕ} → suc e ≤ k → (n : ℕ) → suc k ≤ n → evalF (two e k) (atMost n) ≡ F
atMost-two hek zero ()
atMost-two {e} {k} hek (suc n) (s≤s h) with ≤-split h
... | inr lt = and-F-l (zimp (two e k n) (znot (evalF (two e k) (some' n)))) (atMost-two hek n lt)
... | inl refl = and-F-r (evalF (two e k) (atMost k)) (imp-T-F tTk (cong znot (some-of-T tTe k hek)))
  where
  tTe : two e k e ≡ T
  tTe = if-true (eqb e e) (eqb-refl e)
  tTk : two e k k ≡ T
  tTk = trans (if-false (eqb k e) (eqb-false k e (gt-ne hek))) (if-true (eqb k k) (eqb-refl k))

-- The week's formulas read only the week's days.
some-congr : {m m' : Marking} (k : ℕ) → ((i : ℕ) → suc i ≤ k → m' i ≡ m i) → evalF m' (some' k) ≡ evalF m (some' k)
some-congr zero _ = refl
some-congr (suc k) h = cong₂ zor (some-congr k (λ i hi → h i (≤-trans hi ≤-suc))) (h k ≤-refl)

atMost-congr : {m m' : Marking} (k : ℕ) → ((i : ℕ) → suc i ≤ k → m' i ≡ m i) → evalF m' (atMost k) ≡ evalF m (atMost k)
atMost-congr zero _ = refl
atMost-congr (suc k) h = cong₂ zand (atMost-congr k h') (cong₂ zimp (h k ≤-refl) (cong znot (some-congr k h')))
  where
  h' = λ i hi → h i (≤-trans hi ≤-suc)

ann-congr : {m m' : Marking} (n : ℕ) → ((i : ℕ) → suc i ≤ n → m' i ≡ m i) → evalF m' (ann n) ≡ evalF m (ann n)
ann-congr n h = cong₂ zand (some-congr n h) (atMost-congr n h)

------------------------------------------------------------------------
-- The refinements: what the coming days may bring

noExam-refines-morning : (d : ℕ) → Refines noExam (morning d)
noExam-refines-morning d i hi with bleN (suc i) d
... | true = refl
... | false = ⊥-elim (hi refl)

exam-refines-morning : {d e : ℕ} → d ≤ e → Refines (exam e) (morning d)
exam-refines-morning {d} {e} h i hi with bleN (suc i) d in eq
... | true = if-false (eqb i e) (eqb-false i e (lt-ne (≤-trans (le-of-ble (suc i) d eq) h)))
... | false = ⊥-elim (hi refl)

two-refines-hist : {e d : ℕ} → Refines (two e d) (hist e d)
two-refines-hist {e} {d} i hi with bleN (suc i) d in eq
... | false = ⊥-elim (hi refl)
... | true with eqb i e
...   | true = refl
...   | false = if-false (eqb i d) (eqb-false i d (lt-ne (le-of-ble (suc i) d eq)))

------------------------------------------------------------------------
-- 1. Every day is a surprise, the last one included

morning-today : (d : ℕ) → morning d d ≡ Z
morning-today d = if-false (bleN (suc d) d) (ble-false-of-lt (suc d) d ≤-refl)

today-unknown : (d : ℕ) → ¬ Knows (morning d) (atom d)
today-unknown d (hT , _) = T≢Z (trans (sym hT) (morning-today d))

-- No known formula singles out today.
surprise-guaranteed : {d : ℕ} {φ : Fm} → Knows (morning d) φ → (evalF (exam d) φ ≡ T) × (evalF noExam φ ≡ T)
surprise-guaranteed {d} (hT , hH) = trans (hH (exam d) (exam-refines-morning ≤-refl)) hT , trans (hH noExam (noExam-refines-morning d)) hT

------------------------------------------------------------------------
-- 2–3. The announcement is earned only when the week is over

ann-never-known-before-exam : (n d : ℕ) → ¬ Knows (morning d) (ann n)
ann-never-known-before-exam n d (hT , hH) = F≢T (trans (sym e2) (trans e1 hT))
  where
  e1 : evalF noExam (ann n) ≡ evalF (morning d) (ann n)
  e1 = hH noExam (noExam-refines-morning d)
  e2 : evalF noExam (ann n) ≡ F
  e2 = and-F-l (evalF noExam (atMost n)) (some-noExam n)

hist-exam-day : {e d : ℕ} → suc e ≤ d → hist e d e ≡ T
hist-exam-day {e} {d} hed = trans (if-true (bleN (suc e) d) (ble-of-le (suc e) d hed)) (if-true (eqb e e) (eqb-refl e))

-- "There is an exam" is earned on the exam day and stays earned.
exam-known-after-it : {e d n : ℕ} → suc e ≤ d → suc e ≤ n → Knows (hist e d) (some' n)
exam-known-after-it {e} {d} {n} hed hen = some-of-T hT n hen , λ m' hr →
  trans (some-of-T (trans (hr e (λ z → T≢Z (trans (sym hT) z))) hT) n hen) (sym (some-of-T hT n hen))
  where
  hT = hist-exam-day hed

-- "Exactly one exam" is known exactly when the whole week has been verified.
ann-known-iff-week-over : {e d n : ℕ} → suc e ≤ d → suc e ≤ n → Knows (hist e d) (ann n) ↔ (n ≤ d)
ann-known-iff-week-over {e} {d} {n} hed hen = mk↔ to' from'
  where
  hagree : (i : ℕ) → suc i ≤ d → hist e d i ≡ exam e i
  hagree i hi = if-true (bleN (suc i) d) (ble-of-le (suc i) d hi)
  hexam : evalF (exam e) (ann n) ≡ T
  hexam = trans (cong₂ zand (some-of-T (if-true (eqb e e) (eqb-refl e)) n hen) (atMost-exam e n)) refl
  to' : Knows (hist e d) (ann n) → n ≤ d
  to' (hT , hH) = go (bleN n d) refl
    where
    go : (c : Bool) → bleN n d ≡ c → n ≤ d
    go true h = le-of-ble n d h
    go false h = ⊥-elim (F≢T (trans (sym e2) (trans e1 hT)))
      where
      e1 : evalF (two e d) (ann n) ≡ evalF (hist e d) (ann n)
      e1 = hH (two e d) two-refines-hist
      e2 : evalF (two e d) (ann n) ≡ F
      e2 = and-F-r (evalF (two e d) (some' n)) (atMost-two hed n (lt-of-ble-false n d h))
  from' : n ≤ d → Knows (hist e d) (ann n)
  from' hnd = trans (ann-congr {exam e} {hist e d} n (λ i hi → hagree i (≤-trans hi hnd))) hexam , λ m' hr →
    ann-congr {hist e d} {m'} n (λ i hi → hr i (λ z → ifTF-nz (eqb i e) (trans (sym (hagree i (≤-trans hi hnd))) z)))

------------------------------------------------------------------------
-- 4. The backward step: a valid conditional on an unearned antecedent

last-step-conditional : (k : ℕ) → evalF (morning k) (imp (ann (suc k)) (atom k)) ≡ T
last-step-conditional k =
  imp-F-l (morning k k) (and-F-l (evalF (morning k) (atMost (suc k))) (or-F-Z (some-morning k k) (morning-today k)))

------------------------------------------------------------------------
-- 5. The class's conclusion is a value on credit

no-exam-on-credit : (k : ℕ) → (evalF (morning 0) (neg (some' (suc k))) ≡ T) × ¬ Hereditary (neg (some' (suc k))) (morning 0)
no-exam-on-credit k = hv , λ hH → F≢T (trans (sym e2) (trans (hH (exam 0) (exam-refines-morning z≤n)) hv))
  where
  hv : evalF (morning 0) (neg (some' (suc k))) ≡ T
  hv = cong znot (some-morning 0 (suc k))
  e2 : evalF (exam 0) (neg (some' (suc k))) ≡ F
  e2 = cong znot (some-of-T {exam 0} {0} refl (suc k) (s≤s z≤n))

------------------------------------------------------------------------
-- 7. The class's logic is right; the teacher keeps the promise

-- A classical candidate set of exam days consistent with KNOWING the whole announcement.
KnownFixed : ℕ → (ℕ → Bool) → Set
KnownFixed n W = (e : ℕ) → suc e ≤ n → (W e ≡ true) ↔ Σ ℕ (λ j → (suc e ≤ j) × (suc j ≤ n) × (W j ≡ true))

+-mono-r : {a b : ℕ} (t : ℕ) → a ≤ b → a + t ≤ b + t
+-mono-r {b = b} t z≤n = ≤-+-l b t
+-mono-r t (s≤s p) = s≤s (+-mono-r t p)

-- The class's backward induction is valid: with the announcement known, no day is possible.
classical-elimination : {n : ℕ} {W : ℕ → Bool} → KnownFixed n W → (e : ℕ) → suc e ≤ n → W e ≡ false
classical-elimination {n} {W} h e he = step n e (≤-+-l e n) he
  where
  step : (t e : ℕ) → n ≤ e + t → suc e ≤ n → W e ≡ false
  step zero e hle hlt = ⊥-elim (suc≰ (subst (λ x → suc e ≤ x) (+-zero e) (≤-trans hlt hle)))
  step (suc t) e hle hlt with W e in hW
  ... | false = refl
  ... | true with _↔_.to (h e hlt) hW
  ...   | j , hej , hjn , hWj = ⊥-elim (F≢T' (trans (sym (step t j hj hjn)) hWj))
    where
    F≢T' : ¬ (false ≡ true)
    F≢T' ()
    hj : n ≤ j + t
    hj = ≤-trans hle (subst (λ x → x ≤ j + t) (sym (+-suc e t)) (+-mono-r t hej))

-- The teacher keeps the promise.
teacher-keeps-promise : {n e : ℕ} → suc e ≤ n → Knows (hist e n) (ann n) × ¬ Knows (morning e) (atom e)
teacher-keeps-promise {n} {e} hen = _↔_.from (ann-known-iff-week-over hen hen) ≤-refl , today-unknown e

------------------------------------------------------------------------
-- 6. Perfect knowers: the liar in the calendar

-- Row 0 is the announcement about one day for perfect knowers: A = (E ∧ ¬A); row 1 is E, a free atom.
surpriseSys : System
surpriseSys zero = just (conj (atom 1) (neg (atom 0)))
surpriseSys (suc _) = nothing

liarV : (x : V) → ¬ (x ≡ Z) → ¬ (x ≡ zand T (znot x))
liarV T _ ()
liarV F _ ()
liarV Z nz _ = nz refl

-- With the exam that day, no ending is admissible — the liar.
liar-when-exam-today : {m : Marking} → m 1 ≡ T → ¬ Completable surpriseSys m
liar-when-exam-today {m} h1 (c , (cref , cnz) , ha) = liarV (c 0) (cnz 0) (trans h0 (cong (λ y → zand y (znot (c 0))) hc1))
  where
  hc1 : c 1 ≡ T
  hc1 = trans (cref 1 (λ z → T≢Z (trans (sym h1) z))) h1
  h0 : c 0 ≡ zand (c 1) (znot (c 0))
  h0 = ha 0 (conj (atom 1) (neg (atom 0))) refl

-- With no exam that day, an ending is admissible — the equation is grounded.
grounded-when-no-exam : {m : Marking} → m 1 ≡ F → ((i : ℕ) → ¬ (i ≡ 1) → m i ≡ Z) → Completable surpriseSys m
grounded-when-no-exam {m} h1 hz = noExam , (ref , (λ _ ())) , adm
  where
  ref : Refines noExam m
  ref zero hi = ⊥-elim (hi (hz 0 (λ ())))
  ref (suc zero) hi = sym h1
  ref (suc (suc i)) hi = ⊥-elim (hi (hz (suc (suc i)) (λ ())))
  adm : Admissible surpriseSys noExam
  adm zero φ refl = refl
  adm (suc n) φ ()
