-- ZTL.ZNumNames — reading a NAME once: one assignment for both sides of a comparison (joint forcing). It follows from
-- the coherent per-side forcing, it is hereditary, and it earns e = e, a + b = b + a, a + 0 = a and q − q = 0, which
-- the per-side readings do not.
-- Twin of ../ZTL/lean/ZNumNames.lean (Logik2, 2026-11-28).
module ZTL.ZNumNames where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl)
open import Prelude.Int
open import ZTL.ZNum using (iv; Expr; const; qty; add; sub; Marking; Narrows)
import ZTL.ZNumCoherent as C
open C using (Assign; InBox; eval)
open import ZTL.ZNumPrice using (int-add-comm; int-add-zero)

JForcedLE JForcedNotLE JForcedLT JForcedNotLT JForcedEQ JForcedNE : Marking → Expr → Expr → Set
JForcedLE m a b = (s : Assign) → InBox m s → eval s a ≤ℤ eval s b
JForcedNotLE m a b = (s : Assign) → InBox m s → eval s b <ℤ eval s a
JForcedLT m a b = (s : Assign) → InBox m s → eval s a <ℤ eval s b
JForcedNotLT m a b = (s : Assign) → InBox m s → eval s b ≤ℤ eval s a
JForcedEQ m a b = (s : Assign) → InBox m s → eval s a ≡ eval s b
JForcedNE m a b = (s : Assign) → InBox m s → ¬ (eval s a ≡ eval s b)

forcedLE-joint : {m : Marking} {a b : Expr} → C.ForcedLE m a b → JForcedLE m a b
forcedLE-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)
forcedNotLE-joint : {m : Marking} {a b : Expr} → C.ForcedNotLE m a b → JForcedNotLE m a b
forcedNotLE-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)
forcedLT-joint : {m : Marking} {a b : Expr} → C.ForcedLT m a b → JForcedLT m a b
forcedLT-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)
forcedNotLT-joint : {m : Marking} {a b : Expr} → C.ForcedNotLT m a b → JForcedNotLT m a b
forcedNotLT-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)
forcedEQ-joint : {m : Marking} {a b : Expr} → C.ForcedEQ m a b → JForcedEQ m a b
forcedEQ-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)
forcedNE-joint : {m : Marking} {a b : Expr} → C.ForcedNE m a b → JForcedNE m a b
forcedNE-joint {a = a} {b = b} f s h = f (eval s a) (eval s b) (s , h , refl) (s , h , refl)

jforcedLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedLE m a b → JForcedLE m' a b
jforcedLE-hereditary h f s hin = f s (λ i → h i (s i) (hin i))
jforcedNotLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedNotLE m a b → JForcedNotLE m' a b
jforcedNotLE-hereditary h f s hin = f s (λ i → h i (s i) (hin i))
jforcedLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedLT m a b → JForcedLT m' a b
jforcedLT-hereditary h f s hin = f s (λ i → h i (s i) (hin i))
jforcedNotLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedNotLT m a b → JForcedNotLT m' a b
jforcedNotLT-hereditary h f s hin = f s (λ i → h i (s i) (hin i))
jforcedEQ-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedEQ m a b → JForcedEQ m' a b
jforcedEQ-hereditary h f s hin = f s (λ i → h i (s i) (hin i))
jforcedNE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → JForcedNE m a b → JForcedNE m' a b
jforcedNE-hereditary h f s hin = f s (λ i → h i (s i) (hin i))

self-eq-joint : (m : Marking) (e : Expr) → JForcedEQ m e e
self-eq-joint m e _ _ = refl

self-eq-not-separate : ¬ C.ForcedEQ (λ _ → iv (pos 0) (pos 3)) (qty 0) (qty 0)
self-eq-not-separate f with f (pos 0) (pos 3) ((λ _ → pos 0) , (λ _ → +≤+ z≤n , +≤+ z≤n) , refl)
                                               ((λ _ → pos 3) , (λ _ → +≤+ z≤n , +≤+ ≤-refl) , refl)
... | ()

comm-forced-numbers : (m : Marking) (i j : ℕ) → JForcedEQ m (add (qty i) (qty j)) (add (qty j) (qty i))
comm-forced-numbers m i j s _ = int-add-comm (s i) (s j)

unit-forced-numbers : (m : Marking) (i : ℕ) → JForcedEQ m (add (qty i) (const (pos 0))) (qty i)
unit-forced-numbers m i s _ = int-add-zero (s i)

sub-self-forced-numbers : (m : Marking) (i : ℕ) → JForcedEQ m (sub (qty i) (qty i)) (const (pos 0))
sub-self-forced-numbers m i s _ = C.int-sub-self (s i)
