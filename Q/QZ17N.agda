-- Q.QZ17N — "times i" for every dimension: C^n carried as R^2n has a complex structure for every n.
-- Twin of ../ZTL/lean/QZ17N.lean (Logik2, 2026-12-13). pr: the partner index 0 ↔ 1, 2 ↔ 3, …; uN: "times i",
-- (re, im) ↦ (−im, re) on every pair, row i has one entry, at column pr i, sign sg i; cstrN: on every index list
-- without repeats that holds the partner of each member, uN · uNᵀ = 1 = uNᵀ · uN (uv-one, vu-one); cl n: the index
-- list of C^n (cl-nodup, cl-closed), so cstr n : CStr F (cl n) for every n, over every ordered field; CN: Q.Cx's
-- lattice, Born weight and cx-splits-iff-comm on C^n for every n. --safe --without-K, no postulates.
-- Written with AI (Logik2).
module Q.QZ17N where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst; _≤_; z≤n; s≤s)
open import Q.OF using (OF; module OFL)
open import Q.Born
open import Q.GS using (Inv)
open import Q.Cx using (tr; CStr; module WithC)

-- the partner index: 0 ↔ 1, 2 ↔ 3, …
pr : ℕ → ℕ
pr zero = suc zero
pr (suc zero) = zero
pr (suc (suc n)) = suc (suc (pr n))

pr-pr : (n : ℕ) → pr (pr n) ≡ n
pr-pr zero = refl
pr-pr (suc zero) = refl
pr-pr (suc (suc n)) = cong (λ x → suc (suc x)) (pr-pr n)

pr-inj : {a b : ℕ} → pr a ≡ pr b → a ≡ b
pr-inj {a} {b} e = trans (sym (pr-pr a)) (trans (cong pr e) (pr-pr b))

-- an index list that holds the partner of each of its members
Closed : List ℕ → Set
Closed l = (i : ℕ) → i ∈ l → pr i ∈ l

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F

  -- the sign of row i: −1 on a real row, +1 on an imaginary row
  sg : ℕ → α
  sg zero = neg one
  sg (suc zero) = one
  sg (suc (suc n)) = sg n

  sg-sq : (i : ℕ) → mul (sg i) (sg i) ≡ one
  sg-sq zero = trans (neg-mul one (neg one)) (trans (cong neg (mul-neg one one)) (trans (neg-neg (mul one one)) (mul-one one)))
  sg-sq (suc zero) = mul-one one
  sg-sq (suc (suc n)) = sg-sq n

  -- "times i" on R^2n
  uN : Mat F
  uN i j = pickA F (j ≟ℕ pr i) (sg i) zer

  mul-pick : {P : Set} (a c : α) (d : Dec P) → mul a (pickA F d c zer) ≡ mul (mul a c) (pickA F d one zer)
  mul-pick a c (yes _) = sym (mul-one (mul a c))
  mul-pick a c (no _) = trans (mul-zero a) (sym (mul-zero (mul a c)))

  fin1 : (i j : ℕ) (d1 : Dec (pr j ≡ pr i)) (d2 : Dec (i ≡ j)) → mul (pickA F d1 (sg i) zer) (sg j) ≡ pickA F d2 one zer
  fin1 i .i (yes _) (yes refl) = sg-sq i
  fin1 i j (yes e) (no ne) = ⊥-elim (ne (sym (pr-inj e)))
  fin1 i .i (no ne) (yes refl) = ⊥-elim (ne refl)
  fin1 i j (no _) (no _) = zero-mul (sg j)

  uv-one : (l : List ℕ) → NoDup F l → Closed l → meq F l (matMul F l uN (tr uN)) (matOne F)
  uv-one l hn hc i j _ hj =
    trans (S-congr _ (λ k → mul (mul (uN i k) (sg j)) (δ F k (pr j))) l (λ k _ → mul-pick (uN i k) (sg j) (k ≟ℕ pr j)))
      (trans (S-delta F (λ k → mul (uN i k) (sg j)) (pr j) l hn (hc j hj)) (fin1 i j (pr j ≟ℕ pr i) (i ≟ℕ j)))

  pt : (i k : ℕ) (x : α) (d : Dec (i ≡ pr k)) (e : Dec (k ≡ pr i)) →
    mul (pickA F d (sg k) zer) x ≡ mul (mul x (sg (pr i))) (pickA F e one zer)
  pt i k x (yes _) (yes q) = trans (mul-comm (sg k) x) (trans (cong (mul x) (cong sg q)) (sym (mul-one _)))
  pt i k x (yes p) (no nq) = ⊥-elim (nq (trans (sym (pr-pr k)) (cong pr (sym p))))
  pt i k x (no np) (yes q) = ⊥-elim (np (trans (sym (pr-pr i)) (cong pr (sym q))))
  pt i k x (no _) (no _) = trans (zero-mul x) (sym (mul-zero _))

  fin2 : (i j : ℕ) (d1 : Dec (j ≡ pr (pr i))) (d2 : Dec (i ≡ j)) →
    mul (pickA F d1 (sg (pr i)) zer) (sg (pr i)) ≡ pickA F d2 one zer
  fin2 i .i (yes _) (yes refl) = sg-sq (pr i)
  fin2 i j (yes e) (no ne) = ⊥-elim (ne (sym (trans e (pr-pr i))))
  fin2 i .i (no ne) (yes refl) = ⊥-elim (ne (sym (pr-pr i)))
  fin2 i j (no _) (no _) = zero-mul (sg (pr i))

  vu-one : (l : List ℕ) → NoDup F l → Closed l → meq F l (matMul F l (tr uN) uN) (matOne F)
  vu-one l hn hc i j hi _ =
    trans (S-congr _ (λ k → mul (mul (uN k j) (sg (pr i))) (δ F k (pr i))) l
             (λ k _ → pt i k (uN k j) (i ≟ℕ pr k) (k ≟ℕ pr i)))
      (trans (S-delta F (λ k → mul (uN k j) (sg (pr i))) (pr i) l hn (hc i hi)) (fin2 i j (j ≟ℕ pr (pr i)) (i ≟ℕ j)))

  -- "times i" is a complex structure on every paired index list
  cstrN : (l : List ℕ) → NoDup F l → Closed l → CStr F l
  cstrN l hn hc = record { u = uN ; v = tr uN ; uv = uv-one l hn hc ; vu = vu-one l hn hc
    ; tu = λ _ _ _ _ → refl ; tv = λ _ _ _ _ → refl }

-- ── the index list of C^n ──
ev : ℕ → ℕ
ev zero = zero
ev (suc k) = suc (suc (ev k))

pr-ev : (k : ℕ) → pr (ev k) ≡ suc (ev k)
pr-ev zero = refl
pr-ev (suc k) = cong (λ x → suc (suc x)) (pr-ev k)

pr-ev1 : (k : ℕ) → pr (suc (ev k)) ≡ ev k
pr-ev1 zero = refl
pr-ev1 (suc k) = cong (λ x → suc (suc x)) (pr-ev1 k)

cl : ℕ → List ℕ
cl zero = []
cl (suc k) = ev k ∷ suc (ev k) ∷ cl k

≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-suc : {m n : ℕ} → m ≤ n → m ≤ suc n
≤-suc z≤n = z≤n
≤-suc (s≤s h) = s≤s (≤-suc h)

≤-down : {m n : ℕ} → suc m ≤ n → m ≤ n
≤-down (s≤s h) = ≤-suc h

not-lt-self : (n : ℕ) → ¬ (suc n ≤ n)
not-lt-self zero = λ ()
not-lt-self (suc n) (s≤s h) = not-lt-self n h

n-ne-suc : (n : ℕ) → ¬ (n ≡ suc n)
n-ne-suc zero = λ ()
n-ne-suc (suc n) e = n-ne-suc n (suc-inj e)

mem-cons : {x y : ℕ} {xs : List ℕ} → x ∈ (y ∷ xs) → (x ≡ y) ⊎ (x ∈ xs)
mem-cons here = inl refl
mem-cons (there h) = inr h

cl-lt : (k i : ℕ) → i ∈ cl k → suc i ≤ ev k
cl-lt zero i ()
cl-lt (suc k) .(ev k) here = ≤-suc (≤-refl (suc (ev k)))
cl-lt (suc k) .(suc (ev k)) (there here) = ≤-refl (suc (suc (ev k)))
cl-lt (suc k) i (there (there h)) = ≤-suc (≤-suc (cl-lt k i h))

cl-nodup : {α : Set} (F : OF α) (k : ℕ) → NoDup F (cl k)
cl-nodup F zero = tt
cl-nodup F (suc k) = first , (λ h → not-lt-self (suc (ev k)) (≤-suc' (cl-lt k _ h))) , cl-nodup F k
  where
  ≤-suc' : {m : ℕ} → suc (suc m) ≤ m → suc (suc m) ≤ suc m
  ≤-suc' h = ≤-suc h
  first : ¬ (ev k ∈ (suc (ev k) ∷ cl k))
  first h with mem-cons h
  ... | inl e = n-ne-suc (ev k) e
  ... | inr h' = not-lt-self (ev k) (cl-lt k (ev k) h')

cl-closed : (k : ℕ) → Closed (cl k)
cl-closed zero i ()
cl-closed (suc k) .(ev k) here = subst (λ x → x ∈ cl (suc k)) (sym (pr-ev k)) (there here)
cl-closed (suc k) .(suc (ev k)) (there here) = subst (λ x → x ∈ cl (suc k)) (sym (pr-ev1 k)) here
cl-closed (suc k) i (there (there h)) = there (there (cl-closed k i h))

-- C^n has a complex structure for every n, over every ordered field of the kernel
cstr : {α : Set} (F : OF α) (n : ℕ) → CStr F (cl n)
cstr F n = cstrN F (cl n) (cl-nodup F n) (cl-closed n)

-- …so Q.Cx's lattice of complex subspaces, its Born weight and cx-splits-iff-comm hold in C^n for every n
module CN {α : Set} (F : OF α) (I : Inv F) (n : ℕ) = WithC F I (cl n) (cl-nodup F n) (cstr F n)
