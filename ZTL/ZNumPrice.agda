-- ZTL.ZNumPrice — the price of reading each occurrence independently: the readings of a + b and b + a are the same set,
-- and so are a + 0 and a, yet "a + b = b + a" and "a + 0 = a" are not earned as comparisons when a quantity is open.
-- Twin of ../ZTL/lean/ZNumPrice.lean (Logik2, 2026-11-28).
module ZTL.ZNumPrice where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; +-comm; +-zero; subst)
open import Prelude.Int
open import ZTL.ZNum

int-add-comm : (a b : ℤ) → a +ℤ b ≡ b +ℤ a
int-add-comm (pos m) (pos n) = cong pos (+-comm m n)
int-add-comm (pos m) (negsuc n) = refl
int-add-comm (negsuc m) (pos n) = refl
int-add-comm (negsuc m) (negsuc n) = cong (λ k → negsuc (suc k)) (+-comm m n)

int-add-zero : (a : ℤ) → a +ℤ pos 0 ≡ a
int-add-zero (pos m) = cong pos (+-zero m)
int-add-zero (negsuc m) = refl

left-cancel : (c : ℕ) {a b : ℕ} → c + a ≡ c + b → a ≡ b
left-cancel zero h = h
left-cancel (suc c) h = left-cancel c (suc-inj h)

nat-add-right-cancel : (c : ℕ) {a b : ℕ} → a + c ≡ b + c → a ≡ b
nat-add-right-cancel c {a} {b} h = left-cancel c (trans (+-comm c a) (trans h (+-comm b c)))

add-comm-readings : (m : Marking) (a b : Expr) (v : ℤ) → Reads m (add a b) v ↔ Reads m (add b a) v
add-comm-readings m a b v = mk↔ fwd bwd
  where
  fwd : {w : ℤ} → Reads m (add a b) w → Reads m (add b a) w
  fwd (radd {x = x} {y = y} ra rb) = subst (Reads m (add b a)) (int-add-comm y x) (radd rb ra)
  bwd : {w : ℤ} → Reads m (add b a) w → Reads m (add a b) w
  bwd (radd {x = y} {y = x} rb ra) = subst (Reads m (add a b)) (int-add-comm x y) (radd ra rb)

add-zero-readings : (m : Marking) (a : Expr) (v : ℤ) → Reads m (add a (const (pos 0))) v ↔ Reads m a v
add-zero-readings m a v = mk↔ fwd bwd
  where
  fwd : {w : ℤ} → Reads m (add a (const (pos 0))) w → Reads m a w
  fwd (radd {x = x} ra rconst) = subst (Reads m a) (sym (int-add-zero x)) ra
  bwd : {w : ℤ} → Reads m a w → Reads m (add a (const (pos 0))) w
  bwd {w} h = subst (Reads m (add a (const (pos 0)))) (int-add-zero w) (radd h rconst)

comm-not-earned : (m : Marking) (i j u w z : ℕ) → mem (m i) (pos u) → mem (m i) (pos w) → ¬ (u ≡ w) → mem (m j) (pos z) →
  ¬ ForcedEQ m (add (qty i) (qty j)) (add (qty j) (qty i)) × ¬ ForcedNE m (add (qty i) (qty j)) (add (qty j) (qty i))
comm-not-earned m i j u w z hu hw huw hz = eq , ne
  where
  eq : ¬ ForcedEQ m (add (qty i) (qty j)) (add (qty j) (qty i))
  eq h = huw (nat-add-right-cancel z (trans (pos-inj (h (pos u +ℤ pos z) (pos z +ℤ pos w) (radd (rqty hu) (rqty hz)) (radd (rqty hz) (rqty hw)))) (+-comm z w)))
  ne : ¬ ForcedNE m (add (qty i) (qty j)) (add (qty j) (qty i))
  ne h = h (pos u +ℤ pos z) (pos z +ℤ pos u) (radd (rqty hu) (rqty hz)) (radd (rqty hz) (rqty hu)) (int-add-comm (pos u) (pos z))

unit-not-earned : (m : Marking) (i : ℕ) (u w : ℤ) → mem (m i) u → mem (m i) w → ¬ (u ≡ w) →
  ¬ ForcedEQ m (add (qty i) (const (pos 0))) (qty i) × ¬ ForcedNE m (add (qty i) (const (pos 0))) (qty i)
unit-not-earned m i u w hu hw huw =
  (λ h → huw (trans (sym (int-add-zero u)) (h (u +ℤ pos 0) w (radd (rqty hu) rconst) (rqty hw)))) ,
  (λ h → h (u +ℤ pos 0) u (radd (rqty hu) rconst) (rqty hu) (int-add-zero u))

zarithMarking : Marking
zarithMarking zero = iv (pos 1) (pos 3)
zarithMarking (suc _) = iv (pos 2) (pos 4)

zarith-instance :
  (¬ ForcedEQ zarithMarking (add (qty 0) (qty 1)) (add (qty 1) (qty 0)) × ¬ ForcedNE zarithMarking (add (qty 0) (qty 1)) (add (qty 1) (qty 0)))
  × (¬ ForcedEQ zarithMarking (add (qty 0) (const (pos 0))) (qty 0) × ¬ ForcedNE zarithMarking (add (qty 0) (const (pos 0))) (qty 0))
zarith-instance =
  comm-not-earned zarithMarking 0 1 1 3 2 m1 m3 (λ ()) m2 , unit-not-earned zarithMarking 0 (pos 1) (pos 3) m1 m3 (λ ())
  where
  m1 : mem (iv (pos 1) (pos 3)) (pos 1)
  m1 = +≤+ ≤-refl , +≤+ (s≤s z≤n)
  m3 : mem (iv (pos 1) (pos 3)) (pos 3)
  m3 = +≤+ (s≤s z≤n) , +≤+ ≤-refl
  m2 : mem (iv (pos 2) (pos 4)) (pos 2)
  m2 = +≤+ ≤-refl , +≤+ (s≤s (s≤s z≤n))
