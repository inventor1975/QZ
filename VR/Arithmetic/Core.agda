-- VR.Arithmetic.Core — the VR formal system (Part I): ∅ as a nullary operation, t as the successor operation,
-- membership by construction, Leibniz identity, the arithmetic and its isomorphism with PA (Theorem 11).
-- Twin of ../VR/VRCycle/VR/Arithmetic.lean (VR. A Formal System, DOI 10.5281/zenodo.20212091).
-- Leibniz identity quantifies over predicates VRObj → Set, so it lives one universe up (Set₁): Agda makes the
-- level visible where Lean's impredicative Prop hides it.
module VR.Arithmetic.Core where

open import Prelude.Base
open import Prelude.Nat

data VRObj : Set where
  base : VRObj             -- ∅  (Def. 4: O₀ := ∅)
  succ : VRObj → VRObj     -- t  (Def. 5: O_{n+1} := t(O_n))

-- Leibniz identity.
vrEq : VRObj → VRObj → Set₁
vrEq x y = (p : VRObj → Set) → p x ↔ p y

vrNe : VRObj → VRObj → Set₁
vrNe x y = vrEq x y → ⊥

Eq-to-vrEq : (x y : VRObj) → x ≡ y → vrEq x y
Eq-to-vrEq x .x refl p = mk↔ (λ h → h) (λ h → h)

-- Membership by construction.
mem : VRObj → VRObj → Set
mem x base = ⊥
mem x (succ y) = (x ≡ y) ⊎ mem x y

subset : VRObj → VRObj → Set
subset x y = (z : VRObj) → mem z x → mem z y

A3-mem-self : (x : VRObj) → mem x (succ x)
A3-mem-self x = inl refl

A3-subset-succ : (x : VRObj) → subset x (succ x)
A3-subset-succ x z hz = inr hz

A4-induction : (P : VRObj → Set) → P base → ((x : VRObj) → P x → P (succ x)) → (n : VRObj) → P n
A4-induction P h0 hs base = h0
A4-induction P h0 hs (succ x) = hs x (A4-induction P h0 hs x)

A4-exhaustion : (x : VRObj) → (x ≡ base) ⊎ Σ VRObj (λ y → x ≡ succ y)
A4-exhaustion base = inl refl
A4-exhaustion (succ y) = inr (y , refl)

mem-succ-left : (b a : VRObj) → mem (succ a) b → mem a b
mem-succ-left base a ()
mem-succ-left (succ c) a (inl refl) = inr (inl refl)
mem-succ-left (succ c) a (inr h) = inr (mem-succ-left c a h)

mem-asymm : (y x : VRObj) → mem x y → ¬ mem y x
mem-asymm base x ()
mem-asymm (succ z) x (inl refl) hyx = mem-asymm z z (mem-succ-left x z hyx) (mem-succ-left x z hyx)
mem-asymm (succ z) x (inr hxz) hyx = mem-asymm z x hxz (mem-succ-left x z hyx)

not-mem-self : (x : VRObj) → ¬ mem x x
not-mem-self x h = mem-asymm x x h h

succ-ne-self : (x : VRObj) → vrNe (succ x) x
succ-ne-self x heq = not-mem-self x (to (heq (λ y → mem x y)) (A3-mem-self x))

-- The numerals.
O : ℕ → VRObj
O zero = base
O (suc n) = succ (O n)

O-one : O 1 ≡ succ base
O-one = refl

O-two : O 2 ≡ succ (succ base)
O-two = refl

O-three : O 3 ≡ succ (succ (succ base))
O-three = refl

O-mem-lt : (k n : ℕ) → suc k ≤ n → mem (O k) (O n)
O-mem-lt k (suc n) (s≤s p) with ≤-split p
... | inl refl = inl refl
... | inr q = inr (O-mem-lt k n q)

-- The arithmetic, by recursion on the second argument.
vadd : VRObj → VRObj → VRObj
vadd a base = a
vadd a (succ b) = succ (vadd a b)

vmul : VRObj → VRObj → VRObj
vmul a base = base
vmul a (succ b) = vadd (vmul a b) a

vpow : VRObj → VRObj → VRObj
vpow a base = succ base
vpow a (succ b) = vmul (vpow a b) a

vadd-zero-left : (b : VRObj) → vadd base b ≡ b
vadd-zero-left base = refl
vadd-zero-left (succ c) = cong succ (vadd-zero-left c)

vadd-succ-left : (a b : VRObj) → vadd (succ a) b ≡ succ (vadd a b)
vadd-succ-left a base = refl
vadd-succ-left a (succ c) = cong succ (vadd-succ-left a c)

T1-vadd-comm : (a b : VRObj) → vadd a b ≡ vadd b a
T1-vadd-comm a base = sym (vadd-zero-left a)
T1-vadd-comm a (succ c) = trans (cong succ (T1-vadd-comm a c)) (sym (vadd-succ-left c a))

T2-vadd-assoc : (a b c : VRObj) → vadd (vadd a b) c ≡ vadd a (vadd b c)
T2-vadd-assoc a b base = refl
T2-vadd-assoc a b (succ d) = cong succ (T2-vadd-assoc a b d)

T3-vmul-distrib : (a b c : VRObj) → vmul a (vadd b c) ≡ vadd (vmul a b) (vmul a c)
T3-vmul-distrib a b base = refl
T3-vmul-distrib a b (succ d) =
  trans (cong (λ x → vadd x a) (T3-vmul-distrib a b d)) (T2-vadd-assoc (vmul a b) (vmul a d) a)

T4-one-plus-one : vadd (O 1) (O 1) ≡ O 2
T4-one-plus-one = refl

O-zero : O 0 ≡ base
O-zero = refl

O-succ : (n : ℕ) → O (suc n) ≡ succ (O n)
O-succ n = refl

-- Peano, as theorems.
P3-succ-ne-zero : (x : VRObj) → ¬ (succ x ≡ base)
P3-succ-ne-zero x ()

P4-succ-inj-leibniz : (x y : VRObj) → vrEq (succ x) (succ y) → vrEq x y
P4-succ-inj-leibniz x y h p = mk↔ (to (h (lift p))) (from (h (lift p)))
  where
  lift : (VRObj → Set) → VRObj → Set
  lift p base = ⊤
  lift p (succ w) = p w

P4-succ-inj : (x y : VRObj) → succ x ≡ succ y → x ≡ y
P4-succ-inj x y h = cong pr h
  where
  pr : VRObj → VRObj
  pr base = base
  pr (succ w) = w

P5-induction : (P : VRObj → Set) → P base → ((x : VRObj) → P x → P (succ x)) → (n : VRObj) → P n
P5-induction = A4-induction

-- The isomorphism with ℕ.
O-inv : VRObj → ℕ
O-inv base = zero
O-inv (succ x) = suc (O-inv x)

O-left-inv : (n : ℕ) → O-inv (O n) ≡ n
O-left-inv zero = refl
O-left-inv (suc k) = cong suc (O-left-inv k)

O-right-inv : (x : VRObj) → O (O-inv x) ≡ x
O-right-inv base = refl
O-right-inv (succ y) = cong succ (O-right-inv y)

O-add : (m n : ℕ) → O (m + n) ≡ vadd (O m) (O n)
O-add m zero = cong O (+-zero m)
O-add m (suc k) = trans (cong O (+-suc m k)) (cong succ (O-add m k))

O-mul : (m n : ℕ) → O (m * n) ≡ vmul (O m) (O n)
O-mul m zero = cong O (*-zero m)
O-mul m (suc k) =
  trans (cong O (trans (*-suc m k) (+-comm m (m * k))))
    (trans (O-add (m * k) m) (cong (λ x → vadd x (O m)) (O-mul m k)))

O-pow : (m n : ℕ) → O (m ^ n) ≡ vpow (O m) (O n)
O-pow m zero = refl
O-pow m (suc k) = trans (O-mul (m ^ k) m) (cong (λ x → vmul x (O m)) (O-pow m k))

record VR-PA-iso : Set where
  field
    forward : ℕ → VRObj
    backward : VRObj → ℕ
    left-inv : (n : ℕ) → backward (forward n) ≡ n
    right-inv : (x : VRObj) → forward (backward x) ≡ x
    preserve-zero : forward 0 ≡ base
    preserve-succ : (n : ℕ) → forward (suc n) ≡ succ (forward n)
    preserve-add : (m n : ℕ) → forward (m + n) ≡ vadd (forward m) (forward n)
    preserve-mul : (m n : ℕ) → forward (m * n) ≡ vmul (forward m) (forward n)
    preserve-pow : (m n : ℕ) → forward (m ^ n) ≡ vpow (forward m) (forward n)

-- Theorem 11: VR's arithmetic is isomorphic to PA's.
Theorem-11-VR-PA : VR-PA-iso
Theorem-11-VR-PA = record
  { forward = O ; backward = O-inv ; left-inv = O-left-inv ; right-inv = O-right-inv
  ; preserve-zero = O-zero ; preserve-succ = O-succ ; preserve-add = O-add
  ; preserve-mul = O-mul ; preserve-pow = O-pow }
