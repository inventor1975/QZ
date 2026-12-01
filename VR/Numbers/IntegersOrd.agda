-- VR.Numbers.IntegersOrd — the order on VR numbers and on ℤ_VR: ≤ as a witnessed difference, monotonicity,
-- cancellation, positivity, squares, powers of two. Twin of ../VR/VRCycle/VR/Numbers/IntegersOrd.lean.
-- Pending (need the CR / OCR part of CSRNorm): intPos-numeral-succ, IntExpr.ocr, int_linarith.
module VR.Numbers.IntegersOrd where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Meta.CSRNorm
open import VR.Numbers.IntegersOp

open Norm vrcsr using (eval; eq-of-norm)

-- PE shorthands (atoms 0..5)
infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : PE → PE → PE
_⊕_ = padd
_⊗_ = pmul
x₀ x₁ x₂ x₃ x₄ x₅ : PE
x₀ = atom 0
x₁ = atom 1
x₂ = atom 2
x₃ = atom 3
x₄ = atom 4
x₅ = atom 5

vring : (env : ℕ → VRObj) (e₁ e₂ : PE) → norm e₁ ≡ norm e₂ → eval env e₁ ≡ eval env e₂
vring = eq-of-norm

------------------------------------------------------------------------
-- The order on VR numbers

vle : VRObj → VRObj → Set
vle a b = Σ VRObj (λ n → vadd a n ≡ b)

vlt : VRObj → VRObj → Set
vlt a b = vle (succ a) b

vle-refl : (a : VRObj) → vle a a
vle-refl a = base , refl

vle-trans : {a b c : VRObj} → vle a b → vle b c → vle a c
vle-trans {a} (n , hn) (m , hm) = vadd n m , trans (sym (T2-vadd-assoc a n m)) (trans (cong (λ x → vadd x m) hn) hm)

vadd-left-cancel : {a x y : VRObj} → vadd a x ≡ vadd a y → x ≡ y
vadd-left-cancel {a} {x} {y} h = vadd-cancel x y a (trans (T1-vadd-comm x a) (trans h (T1-vadd-comm a y)))

vadd-eq-base-left : {a b : VRObj} → vadd a b ≡ base → a ≡ base
vadd-eq-base-left {a} {b} h = vadd-eq-base {b} {a} (trans (T1-vadd-comm b a) h)

vle-antisymm : {a b : VRObj} → vle a b → vle b a → a ≡ b
vle-antisymm {a} (n , hn) (m , hm) = trans (cong (vadd a) (sym hn0)) hn
  where
  h1 : vadd a (vadd n m) ≡ vadd a base
  h1 = trans (sym (T2-vadd-assoc a n m)) (trans (cong (λ x → vadd x m) hn) hm)
  hn0 : n ≡ base
  hn0 = vadd-eq-base-left {n} {m} (vadd-left-cancel {a} h1)

vle-total : (a b : VRObj) → vle a b ⊎ vle b a
vle-total base b = inl (b , vadd-zero-left b)
vle-total (succ a) b with vle-total a b
... | inl (base , hn) = inr (succ base , cong succ (sym hn))
... | inl (succ k , hn) = inl (k , trans (vadd-succ-left a k) hn)
... | inr (n , hn) = inr (succ n , cong succ hn)

vleB : VRObj → VRObj → Bool
vleB base b = true
vleB (succ a) base = false
vleB (succ a) (succ b) = vleB a b

vle-succ-succ-iff : {a b : VRObj} → vle (succ a) (succ b) ↔ vle a b
vle-succ-succ-iff {a} {b} = mk↔ (λ { (n , hn) → n , P4-succ-inj _ _ (trans (sym (vadd-succ-left a n)) hn) })
                                (λ { (n , hn) → n , trans (vadd-succ-left a n) (cong succ hn) })

vleB-iff : (a b : VRObj) → (vleB a b ≡ true) ↔ vle a b
vleB-iff base b = mk↔ (λ _ → b , vadd-zero-left b) (λ _ → refl)
vleB-iff (succ a) base = mk↔ (λ ()) (λ { (n , hn) → absurd-succ (trans (sym (vadd-succ-left a n)) hn) })
  where
  absurd-succ : {x : VRObj} → succ x ≡ base → {B : Set} → B
  absurd-succ ()
vleB-iff (succ a) (succ b) = mk↔ (λ h → from vle-succ-succ-iff (to (vleB-iff a b) h)) (λ h → from (vleB-iff a b) (to vle-succ-succ-iff h))

vle-dec : (a b : VRObj) → Dec (vle a b)
vle-dec a b with vleB a b in eq
... | true = yes (to (vleB-iff a b) eq)
... | false = no (λ h → true≢false (trans (sym (from (vleB-iff a b) h)) eq))

vle-add-right : {a b : VRObj} (c : VRObj) → vle a b → vle (vadd a c) (vadd b c)
vle-add-right {a} {b} c (n , hn) =
  n , trans (vring (env6 a c n base base base) (x₀ ⊕ x₁ ⊕ x₂) (x₀ ⊕ x₂ ⊕ x₁) refl) (cong (λ x → vadd x c) hn)

vle-of-add-le-add-right : {a b c : VRObj} → vle (vadd a c) (vadd b c) → vle a b
vle-of-add-le-add-right {a} {b} {c} (n , hn) =
  n , vadd-cancel (vadd a n) b c (trans (vring (env6 a c n base base base) (x₀ ⊕ x₂ ⊕ x₁) (x₀ ⊕ x₁ ⊕ x₂) refl) hn)

vle-mul-right : {a b : VRObj} (c : VRObj) → vle a b → vle (vmul a c) (vmul b c)
vle-mul-right {a} {b} c (n , hn) =
  vmul n c , trans (vring (env6 a c n base base base) (x₀ ⊗ x₁ ⊕ x₂ ⊗ x₁) ((x₀ ⊕ x₂) ⊗ x₁) refl) (cong (λ x → vmul x c) hn)

vle-zero-left : (a : VRObj) → vle base a
vle-zero-left a = a , vadd-zero-left a

succ-vadd-ne : (a n : VRObj) → ¬ (succ (vadd a n) ≡ a)
succ-vadd-ne base n ()
succ-vadd-ne (succ a) n h = succ-vadd-ne a n (trans (sym (vadd-succ-left a n)) (P4-succ-inj _ _ h))

vlt-irrefl : (a : VRObj) → ¬ vlt a a
vlt-irrefl a (n , hn) = succ-vadd-ne a n (trans (sym (vadd-succ-left a n)) hn)

vle-of-vlt : {a b : VRObj} → vlt a b → vle a b
vle-of-vlt {a} (n , hn) = succ n , trans (sym (vadd-succ-left a n)) hn

vlt-of-vle-of-ne : {a b : VRObj} → vle a b → ¬ (a ≡ b) → vlt a b
vlt-of-vle-of-ne (base , hn) hne = ⊥-elim (hne hn)
vlt-of-vle-of-ne {a} (succ k , hn) hne = k , trans (vadd-succ-left a k) hn

-- Strict monotonicity of vmul by a positive factor.
vlt-mul-right : {a b c : VRObj} → vlt base c → vlt a b → vlt (vmul a c) (vmul b c)
vlt-mul-right {a} {b} {c} (k , hk) (n , hn) = subst (λ c → vlt (vmul a c) (vmul b c)) (sym cform) core
  where
  cform : c ≡ succ k
  cform = trans (sym hk) (trans (vadd-succ-left base k) (cong succ (vadd-zero-left k)))
  core : vlt (vmul a (succ k)) (vmul b (succ k))
  core = vadd (vmul n (succ k)) k ,
    trans (vring (env6 a k n base base base)
             (x₀ ⊗ (x₁ ⊕ pone) ⊕ pone ⊕ (x₂ ⊗ (x₁ ⊕ pone) ⊕ x₁)) ((x₀ ⊕ pone ⊕ x₂) ⊗ (x₁ ⊕ pone)) refl)
      (cong (λ x → vmul x (succ k)) (trans (cong (λ x → vadd x n) (sym (vadd-succ-left a base))) hn))

vle-mul-cancel-right : {a b c : VRObj} → vlt base c → vle (vmul a c) (vmul b c) → vle a b
vle-mul-cancel-right {a} {b} {c} hc h with vle-total a b
... | inl hab = hab
... | inr hba with b ≟V a
...   | yes refl = vle-refl b
...   | no ne = ⊥-elim (vlt-irrefl (vmul b c) (subst (λ t → vlt (vmul b c) t) e hlt))
  where
  hlt : vlt (vmul b c) (vmul a c)
  hlt = vlt-mul-right hc (vlt-of-vle-of-ne hba ne)
  e : vmul a c ≡ vmul b c
  e = vle-antisymm h (vle-of-vlt hlt)

------------------------------------------------------------------------
-- The order on integer pairs: a − b ≤ c − d ⟺ a + d ≤ b + c

intLe : IntExpr → IntExpr → Set
intLe (mk a b) (mk c d) = vle (vadd a d) (vadd b c)

intLt : IntExpr → IntExpr → Set
intLt e f = intLe (iadd e oneI) f

intPos : IntExpr → Set
intPos e = intLt zeroI e

intLe-dec : (e f : IntExpr) → Dec (intLe e f)
intLe-dec (mk a b) (mk c d) = vle-dec (vadd a d) (vadd b c)

intLt-dec : (e f : IntExpr) → Dec (intLt e f)
intLt-dec e f = intLe-dec (iadd e oneI) f

intPos-dec : (e : IntExpr) → Dec (intPos e)
intPos-dec e = intLt-dec zeroI e

vle-congr : {x x' y y' : VRObj} → x ≡ x' → y ≡ y' → vle x y → vle x' y'
vle-congr refl refl h = h

intLe-refl : (e : IntExpr) → intLe e e
intLe-refl (mk a b) = vle-congr refl (T1-vadd-comm a b) (vle-refl (vadd a b))

intLe-trans : (e f g : IntExpr) → intLe e f → intLe f g → intLe e g
intLe-trans (mk a b) (mk c d) (mk e f) h1 h2 = vle-of-add-le-add-right {c = vadd c d} (vle-trans h3 h4)
  where
  env : ℕ → VRObj
  env = env6 a b c d e f
  h3 : vle (vadd (vadd a f) (vadd c d)) (vadd (vadd b c) (vadd c f))
  h3 = vle-congr (vring env ((x₀ ⊕ x₃) ⊕ (x₂ ⊕ x₅)) ((x₀ ⊕ x₅) ⊕ (x₂ ⊕ x₃)) refl) refl (vle-add-right (vadd c f) h1)
  h4 : vle (vadd (vadd b c) (vadd c f)) (vadd (vadd b e) (vadd c d))
  h4 = vle-congr (vring env ((x₂ ⊕ x₅) ⊕ (x₁ ⊕ x₂)) ((x₁ ⊕ x₂) ⊕ (x₂ ⊕ x₅)) refl)
                 (vring env ((x₃ ⊕ x₄) ⊕ (x₁ ⊕ x₂)) ((x₁ ⊕ x₄) ⊕ (x₂ ⊕ x₃)) refl) (vle-add-right (vadd b c) h2)

intLe-antisymm : (e f : IntExpr) → intLe e f → intLe f e → intEq e f
intLe-antisymm (mk a b) (mk c d) h1 h2 = vle-antisymm h1 (vle-congr (T1-vadd-comm c b) (T1-vadd-comm d a) h2)

intLe-total : (e f : IntExpr) → intLe e f ⊎ intLe f e
intLe-total (mk a b) (mk c d) with vle-total (vadd a d) (vadd b c)
... | inl h = inl h
... | inr h = inr (vle-congr (T1-vadd-comm b c) (T1-vadd-comm a d) h)

intLe-of-intEq : (e f : IntExpr) → intEq e f → intLe e f
intLe-of-intEq (mk a b) (mk c d) h = subst (λ t → vle (vadd a d) t) h (vle-refl _)

intLe-respects : (e e' f f' : IntExpr) → intEq e e' → intEq f f' → intLe e f → intLe e' f'
intLe-respects e e' f f' he hf h =
  intLe-trans e' e f' (intLe-of-intEq e' e (intEq-symm e e' he)) (intLe-trans e f f' h (intLe-of-intEq f f' hf))

intLe-add-right : (e f g : IntExpr) → intLe e f → intLe (iadd e g) (iadd f g)
intLe-add-right (mk a b) (mk c d) (mk x y) h =
  vle-congr (vring env ((x₀ ⊕ x₃) ⊕ (x₄ ⊕ x₅)) ((x₀ ⊕ x₄) ⊕ (x₃ ⊕ x₅)) refl)
            (vring env ((x₁ ⊕ x₂) ⊕ (x₄ ⊕ x₅)) ((x₁ ⊕ x₅) ⊕ (x₂ ⊕ x₄)) refl) (vle-add-right (vadd x y) h)
  where
  env : ℕ → VRObj
  env = env6 a b c d x y

intLe-of-add-le-add-right : (e f g : IntExpr) → intLe (iadd e g) (iadd f g) → intLe e f
intLe-of-add-le-add-right (mk a b) (mk c d) (mk x y) h =
  vle-of-add-le-add-right {c = vadd x y}
    (vle-congr (vring env ((x₀ ⊕ x₄) ⊕ (x₃ ⊕ x₅)) ((x₀ ⊕ x₃) ⊕ (x₄ ⊕ x₅)) refl)
               (vring env ((x₁ ⊕ x₅) ⊕ (x₂ ⊕ x₄)) ((x₁ ⊕ x₂) ⊕ (x₄ ⊕ x₅)) refl) h)
  where
  env : ℕ → VRObj
  env = env6 a b c d x y

-- Positive pairs are exactly those ≈ (succ n, 0).
intPos-iff : (e : IntExpr) → intPos e ↔ Σ VRObj (λ n → intEq e (mk (succ n) base))
intPos-iff (mk a b) = mk↔ fwd bwd
  where
  fwd : intPos (mk a b) → Σ VRObj (λ n → intEq (mk a b) (mk (succ n) base))
  fwd (n , hn) = n , trans (sym (vadd-zero-left a)) (trans (sym hn)
                       (vring (env6 b n base base base base) (pone ⊕ x₀ ⊕ x₁) (x₀ ⊕ x₁ ⊕ pone) refl))
  bwd : Σ VRObj (λ n → intEq (mk a b) (mk (succ n) base)) → intPos (mk a b)
  bwd (n , hn) = n , trans (vring (env6 b n base base base base) (pone ⊕ x₀ ⊕ x₁) (pzero ⊕ (x₀ ⊕ x₁ ⊕ pone)) refl)
                       (cong (vadd base) (sym hn))

intPos-respects : (e e' : IntExpr) → intEq e e' → intPos e → intPos e'
intPos-respects e e' h hp = intLe-respects (iadd zeroI oneI) (iadd zeroI oneI) e e' (intEq-refl (iadd zeroI oneI)) h hp

intPos-one : intPos oneI
intPos-one = from (intPos-iff oneI) (base , intEq-refl oneI)

intPos-mul : (e f : IntExpr) → intPos e → intPos f → intPos (imul e f)
intPos-mul e f he hf with to (intPos-iff e) he | to (intPos-iff f) hf
... | n , hn | m , hm = from (intPos-iff (imul e f))
  (vadd (vmul (succ n) m) n ,
   intEq-trans (imul e f) (imul (mk (succ n) base) (mk (succ m) base)) (mk (vmul (succ n) (succ m)) base)
     (imul-respects e _ f _ hn hm) (imul-pos-pos (succ n) (succ m)))

intPos-add : (e f : IntExpr) → intPos e → intPos f → intPos (iadd e f)
intPos-add e f he hf with to (intPos-iff e) he | to (intPos-iff f) hf
... | n , hn | m , hm = from (intPos-iff (iadd e f))
  (vadd n (succ m) ,
   intEq-trans (iadd e f) (iadd (mk (succ n) base) (mk (succ m) base)) (mk (succ (vadd n (succ m))) base)
     (iadd-respects e _ f _ hn hm)
     (ring-int (env6 n m base base base base) (iaddE (x₀ ⊕ pone , pzero) (x₁ ⊕ pone , pzero)) (x₀ ⊕ (x₁ ⊕ pone) ⊕ pone , pzero) refl))

ne-zero-of-intPos : (e : IntExpr) → intPos e → ¬ intEq e zeroI
ne-zero-of-intPos e h h0 with to (intPos-iff e) h
... | n , hn = absurd-succ (intEq-trans (mk (succ n) base) e zeroI (intEq-symm e _ hn) h0)
  where
  absurd-succ : {x : VRObj} → succ x ≡ base → ⊥
  absurd-succ ()

-- Monotonicity of imul by a positive pair.
intLe-mul-right : (e f g : IntExpr) → intPos g → intLe e f → intLe (imul e g) (imul f g)
intLe-mul-right e f g hg h with to (intPos-iff g) hg
... | k , hk = intLe-respects (imul e K) (imul e g) (imul f K) (imul f g)
                 (imul-respects e e K g (intEq-refl e) (intEq-symm g K hk))
                 (imul-respects f f K g (intEq-refl f) (intEq-symm g K hk)) (core e f h)
  where
  K : IntExpr
  K = mk (succ k) base
  core : (e f : IntExpr) → intLe e f → intLe (imul e K) (imul f K)
  core (mk a b) (mk c d) h =
    vle-congr (vring env ((x₀ ⊕ x₃) ⊗ x₄) ((x₀ ⊗ x₄ ⊕ x₁ ⊗ pzero) ⊕ (x₂ ⊗ pzero ⊕ x₃ ⊗ x₄)) refl)
              (vring env ((x₁ ⊕ x₂) ⊗ x₄) ((x₀ ⊗ pzero ⊕ x₁ ⊗ x₄) ⊕ (x₂ ⊗ x₄ ⊕ x₃ ⊗ pzero)) refl)
              (vle-mul-right (succ k) h)
    where
    env : ℕ → VRObj
    env = env6 a b c d (succ k) base

-- Cancellation of a positive factor.
intLe-of-mul-le-mul-right : (e f g : IntExpr) → intPos g → intLe (imul e g) (imul f g) → intLe e f
intLe-of-mul-le-mul-right e f g hg h with to (intPos-iff g) hg
... | k , hk = core e f (intLe-respects (imul e g) (imul e K) (imul f g) (imul f K)
                 (imul-respects e e g K (intEq-refl e) hk) (imul-respects f f g K (intEq-refl f) hk) h)
  where
  K : IntExpr
  K = mk (succ k) base
  pos : vlt base (succ k)
  pos = k , trans (vadd-succ-left base k) (cong succ (vadd-zero-left k))
  core : (e f : IntExpr) → intLe (imul e K) (imul f K) → intLe e f
  core (mk a b) (mk c d) h' = vle-mul-cancel-right {c = succ k} pos
    (vle-congr (vring env ((x₀ ⊗ x₄ ⊕ x₁ ⊗ pzero) ⊕ (x₂ ⊗ pzero ⊕ x₃ ⊗ x₄)) ((x₀ ⊕ x₃) ⊗ x₄) refl)
               (vring env ((x₀ ⊗ pzero ⊕ x₁ ⊗ x₄) ⊕ (x₂ ⊗ x₄ ⊕ x₃ ⊗ pzero)) ((x₁ ⊕ x₂) ⊗ x₄) refl) h')
    where
    env : ℕ → VRObj
    env = env6 a b c d (succ k) base

intLt-iff-le-not-le : (e f : IntExpr) → intLt e f ↔ (intLe e f × ¬ intLe f e)
intLt-iff-le-not-le (mk a b) (mk c d) = mk↔ fwd bwd
  where
  fwd : vle (vadd (succ a) d) (vadd b c) → vle (vadd a d) (vadd b c) × ¬ vle (vadd c b) (vadd d a)
  fwd h = vle-of-vlt h1 , λ h2 → vlt-irrefl (vadd b c)
            (subst (λ t → vlt t (vadd b c)) (vle-antisymm (vle-of-vlt h1) (vle-congr (T1-vadd-comm c b) (T1-vadd-comm d a) h2)) h1)
    where
    h1 : vlt (vadd a d) (vadd b c)
    h1 = vle-congr (vadd-succ-left a d) refl h
  bwd : vle (vadd a d) (vadd b c) × ¬ vle (vadd c b) (vadd d a) → vle (vadd (succ a) d) (vadd b c)
  bwd (h1 , h2) = vle-congr (sym (vadd-succ-left a d)) refl (vlt-of-vle-of-ne h1 hne)
    where
    hne : ¬ (vadd a d ≡ vadd b c)
    hne e = h2 (vle-congr (T1-vadd-comm b c) (T1-vadd-comm a d) (subst (λ t → vle (vadd b c) t) (sym e) (vle-refl _)))

intLt-trichotomy : (e f : IntExpr) → intLt e f ⊎ intEq e f ⊎ intLt f e
intLt-trichotomy e f with intLe-dec e f | intLe-dec f e
... | yes h1 | yes h2 = inr (inl (intLe-antisymm e f h1 h2))
... | yes h1 | no h2 = inl (from (intLt-iff-le-not-le e f) (h1 , h2))
... | no h1 | _ with intLe-total e f
...   | inl h = ⊥-elim (h1 h)
...   | inr h = inr (inr (from (intLt-iff-le-not-le f e) (h , h1)))

-- Non-negative pairs are exactly those ≈ (n, 0).
intNonneg-iff : (e : IntExpr) → intLe zeroI e ↔ Σ VRObj (λ n → intEq e (mk n base))
intNonneg-iff (mk a b) = mk↔ fwd bwd
  where
  fwd : vle (vadd base b) (vadd base a) → Σ VRObj (λ n → a ≡ vadd b n)
  fwd (n , hn) = n , trans (sym (vadd-zero-left a)) (trans (sym hn) (cong (λ x → vadd x n) (vadd-zero-left b)))
  bwd : Σ VRObj (λ n → a ≡ vadd b n) → vle (vadd base b) (vadd base a)
  bwd (n , hn) = n , trans (cong (λ x → vadd x n) (vadd-zero-left b)) (trans (sym hn) (sym (vadd-zero-left a)))

intNonneg-of-pos : (e : IntExpr) → intPos e → intLe zeroI e
intNonneg-of-pos e h with to (intPos-iff e) h
... | n , hn = from (intNonneg-iff e) (succ n , hn)

intNonneg-mul : (e f : IntExpr) → intLe zeroI e → intLe zeroI f → intLe zeroI (imul e f)
intNonneg-mul e f he hf with to (intNonneg-iff e) he | to (intNonneg-iff f) hf
... | n , hn | m , hm = from (intNonneg-iff (imul e f))
  (vmul n m , intEq-trans (imul e f) (imul (mk n base) (mk m base)) (mk (vmul n m) base) (imul-respects e _ f _ hn hm) (imul-pos-pos n m))

intNonneg-add : (e f : IntExpr) → intLe zeroI e → intLe zeroI f → intLe zeroI (iadd e f)
intNonneg-add e f he hf with to (intNonneg-iff e) he | to (intNonneg-iff f) hf
... | n , hn | m , hm = from (intNonneg-iff (iadd e f))
  (vadd n m , intEq-trans (iadd e f) (iadd (mk n base) (mk m base)) (mk (vadd n m) base) (iadd-respects e _ f _ hn hm)
    (ring-int (env6 n m base base base base) (iaddE (x₀ , pzero) (x₁ , pzero)) (x₀ ⊕ x₁ , pzero) refl))

intPos-add-nonneg : (e f : IntExpr) → intPos e → intLe zeroI f → intPos (iadd e f)
intPos-add-nonneg e f he hf with to (intPos-iff e) he | to (intNonneg-iff f) hf
... | n , hn | m , hm = from (intPos-iff (iadd e f))
  (vadd n m , intEq-trans (iadd e f) (iadd (mk (succ n) base) (mk m base)) (mk (succ (vadd n m)) base) (iadd-respects e _ f _ hn hm)
    (ring-int (env6 n m base base base base) (iaddE (x₀ ⊕ pone , pzero) (x₁ , pzero)) (x₀ ⊕ x₁ ⊕ pone , pzero) refl))

intNonneg-neg-of-le-zero : (e : IntExpr) → intLe e zeroI → intLe zeroI (ineg e)
intNonneg-neg-of-le-zero e h =
  intLe-respects (iadd e (ineg e)) zeroI (iadd zeroI (ineg e)) (ineg e) (iadd-ineg e) (zero-iadd (ineg e))
    (intLe-add-right e zeroI (ineg e) h)

negsq : (e : IntExpr) → intEq (imul (ineg e) (ineg e)) (imul e e)
negsq (mk a b) = ring-int (env6 a b base base base base) (imulE (inegE a₀) (inegE a₀)) (imulE a₀ a₀) refl

-- A square is non-negative.
intNonneg-mul-self : (e : IntExpr) → intLe zeroI (imul e e)
intNonneg-mul-self e with intLe-total zeroI e
... | inl h = intNonneg-mul e e h h
... | inr h = intLe-respects zeroI zeroI (imul (ineg e) (ineg e)) (imul e e) (intEq-refl zeroI) (negsq e)
                (intNonneg-mul (ineg e) (ineg e) (intNonneg-neg-of-le-zero e h) (intNonneg-neg-of-le-zero e h))

intPos-neg-of-lt-zero' : (e : IntExpr) → intLt e zeroI → intPos (ineg e)
intPos-neg-of-lt-zero' (mk a b) (n , hn) =
  n , trans (vring (env6 a n base base base base) (pone ⊕ x₀ ⊕ x₁) (pzero ⊕ (x₀ ⊕ pone ⊕ x₁)) refl) (cong (vadd base) hn')
  where
  hn' : vadd (succ a) n ≡ vadd (vadd b base) base
  hn' = trans (cong (λ x → vadd x n) (sym (vadd-succ-left a base))) hn

-- A non-zero square is positive.
intPos-mul-self : (e : IntExpr) → ¬ intEq e zeroI → intPos (imul e e)
intPos-mul-self e h with intLt-trichotomy e zeroI
... | inl hlt = intPos-respects (imul (ineg e) (ineg e)) (imul e e) (negsq e)
                  (intPos-mul (ineg e) (ineg e) (intPos-neg-of-lt-zero' e hlt) (intPos-neg-of-lt-zero' e hlt))
... | inr (inl heq) = ⊥-elim (h heq)
... | inr (inr hgt) = intPos-mul e e hgt hgt

intLe-of-lt : (e f : IntExpr) → intLt e f → intLe e f
intLe-of-lt e f h = fst (to (intLt-iff-le-not-le e f) h)

------------------------------------------------------------------------
-- Powers of two

vpow2 : ℕ → VRObj
vpow2 zero = succ base
vpow2 (suc n) = vadd (vpow2 n) (vpow2 n)

pow2 : ℕ → IntExpr
pow2 n = mk (vpow2 n) base

pow2-zero : pow2 0 ≡ oneI
pow2-zero = refl

pow2-succ : (n : ℕ) → intEq (pow2 (suc n)) (iadd (pow2 n) (pow2 n))
pow2-succ n = ring-int (env6 (vpow2 n) base base base base base) (x₀ ⊕ x₀ , pzero) (iaddE (x₀ , pzero) (x₀ , pzero)) refl

pow2-add : (m n : ℕ) → intEq (pow2 (m + n)) (imul (pow2 m) (pow2 n))
pow2-add m zero = subst (λ t → intEq (pow2 t) (imul (pow2 m) (pow2 zero))) (sym (+-zero m))
  (ring-int (env6 (vpow2 m) base base base base base) (x₀ , pzero) (imulE (x₀ , pzero) (pone , pzero)) refl)
pow2-add m (suc n) = subst (λ t → intEq (pow2 t) (imul (pow2 m) (pow2 (suc n)))) (sym (+-suc m n))
  (intEq-trans (pow2 (suc (m + n))) (iadd (imul (pow2 m) (pow2 n)) (imul (pow2 m) (pow2 n))) (imul (pow2 m) (pow2 (suc n)))
    (intEq-trans (pow2 (suc (m + n))) (iadd (pow2 (m + n)) (pow2 (m + n))) (iadd (imul (pow2 m) (pow2 n)) (imul (pow2 m) (pow2 n)))
      (pow2-succ (m + n)) (iadd-respects (pow2 (m + n)) (imul (pow2 m) (pow2 n)) (pow2 (m + n)) (imul (pow2 m) (pow2 n)) (pow2-add m n) (pow2-add m n)))
    (intEq-trans (iadd (imul (pow2 m) (pow2 n)) (imul (pow2 m) (pow2 n))) (imul (pow2 m) (iadd (pow2 n) (pow2 n))) (imul (pow2 m) (pow2 (suc n)))
      (ring-int (env6 (vpow2 m) (vpow2 n) base base base base)
        (iaddE (imulE (x₀ , pzero) (x₁ , pzero)) (imulE (x₀ , pzero) (x₁ , pzero))) (imulE (x₀ , pzero) (iaddE (x₁ , pzero) (x₁ , pzero))) refl)
      (imul-respects (pow2 m) (pow2 m) (iadd (pow2 n) (pow2 n)) (pow2 (suc n)) (intEq-refl (pow2 m))
        (intEq-symm (pow2 (suc n)) (iadd (pow2 n) (pow2 n)) (pow2-succ n)))))

pow2-pos : (n : ℕ) → intPos (pow2 n)
pow2-pos zero = intPos-one
pow2-pos (suc n) = intPos-respects (iadd (pow2 n) (pow2 n)) (pow2 (suc n)) (intEq-symm (pow2 (suc n)) (iadd (pow2 n) (pow2 n)) (pow2-succ n))
                     (intPos-add (pow2 n) (pow2 n) (pow2-pos n) (pow2-pos n))

pow2-nonneg : (n : ℕ) → intLe zeroI (pow2 n)
pow2-nonneg n = intNonneg-of-pos (pow2 n) (pow2-pos n)

double-ge : (n : ℕ) → intLe (pow2 n) (iadd (pow2 n) (pow2 n))
double-ge n = intLe-respects (iadd zeroI (pow2 n)) (pow2 n) (iadd (pow2 n) (pow2 n)) (iadd (pow2 n) (pow2 n))
  (zero-iadd (pow2 n)) (iadd-comm (pow2 n) (pow2 n)) (intLe-add-right zeroI (pow2 n) (pow2 n) (pow2-nonneg n))

one-le-pow2 : (n : ℕ) → intLe oneI (pow2 n)
one-le-pow2 zero = intLe-refl oneI
one-le-pow2 (suc n) = intLe-respects oneI oneI (iadd (pow2 n) (pow2 n)) (pow2 (suc n)) (intEq-refl oneI)
  (intEq-symm (pow2 (suc n)) (iadd (pow2 n) (pow2 n)) (pow2-succ n)) (intLe-trans oneI (pow2 n) (iadd (pow2 n) (pow2 n)) (one-le-pow2 n) (double-ge n))

pow2-le-add : (a e : ℕ) → intLe (pow2 a) (pow2 (a + e))
pow2-le-add a zero = subst (λ t → intLe (pow2 a) (pow2 t)) (sym (+-zero a)) (intLe-refl (pow2 a))
pow2-le-add a (suc e) = subst (λ t → intLe (pow2 a) (pow2 t)) (sym (+-suc a e))
  (intLe-respects (pow2 a) (pow2 a) (iadd (pow2 (a + e)) (pow2 (a + e))) (pow2 (suc (a + e))) (intEq-refl (pow2 a))
    (intEq-symm (pow2 (suc (a + e))) (iadd (pow2 (a + e)) (pow2 (a + e))) (pow2-succ (a + e)))
    (intLe-trans (pow2 a) (pow2 (a + e)) (iadd (pow2 (a + e)) (pow2 (a + e))) (pow2-le-add a e) (double-ge (a + e))))
