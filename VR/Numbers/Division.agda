-- VR.Numbers.Division — Euclidean division by d+1 (structural recursion, no convention value), its uniqueness,
-- divisibility (decided; 0 ∣ b exactly when b = 0, what the definition says), factorial, binomial coefficients by
-- Pascal's rule. Twin of ../VR/VRCycle/VR/Numbers/Division.lean.
module VR.Numbers.Division where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd

-- One step of the remainder: r grows by one, and wraps to 0 (with the quotient growing) when it reaches d.
stepB : Bool → VRObj × VRObj → VRObj × VRObj
stepB true (q , r) = succ q , base
stepB false (q , r) = q , succ r

divStep : VRObj → VRObj × VRObj → VRObj × VRObj
divStep d qr = stepB (vleB d (snd qr)) qr

-- (a / (d+1), a % (d+1)) by structural recursion on a.
vdivmodS : VRObj → VRObj → VRObj × VRObj
vdivmodS base d = base , base
vdivmodS (succ a) d = divStep d (vdivmodS a d)

vdivS vmodS : VRObj → VRObj → VRObj
vdivS a d = fst (vdivmodS a d)
vmodS a d = snd (vdivmodS a d)

vmul-succ-right : (a b : VRObj) → vmul a (succ b) ≡ vadd (vmul a b) a
vmul-succ-right a b = refl

spec-step : (d a : VRObj) (p : VRObj × VRObj) → vadd (vmul (succ d) (fst p)) (snd p) ≡ a → vle (snd p) d →
            (vadd (vmul (succ d) (fst (divStep d p))) (snd (divStep d p)) ≡ succ a) × vle (snd (divStep d p)) d
spec-step d a (q , r) heq hle with vleB d r in h
... | true = cong succ (subst (λ t → vadd (vmul (succ d) q) t ≡ a) (vle-antisymm hle (to (vleB-iff d r) h)) heq) , vle-zero-left d
... | false = cong succ heq , vlt-of-vle-of-ne hle hne
  where
  hne : ¬ (r ≡ d)
  hne he = true≢false (trans (sym (from (vleB-iff d r) (subst (λ t → vle d t) (sym he) (vle-refl d)))) h)

-- The specification: a = (d+1)·q + r and r ≤ d.
vdivmodS-spec : (a d : VRObj) → (vadd (vmul (succ d) (fst (vdivmodS a d))) (snd (vdivmodS a d)) ≡ a) × vle (snd (vdivmodS a d)) d
vdivmodS-spec base d = refl , vle-zero-left d
vdivmodS-spec (succ a) d = spec-step d a (vdivmodS a d) (fst (vdivmodS-spec a d)) (snd (vdivmodS-spec a d))

-- No vadd (succ d) x fits under d.
not-vle-succ-add : (d x : VRObj) → ¬ vle (vadd (succ d) x) d
not-vle-succ-add d x (n , hn) = vlt-irrefl d (vadd x n , trans (sym (T2-vadd-assoc (succ d) x n)) hn)

absurd-succ : {x : VRObj} {B : Set} → succ x ≡ base → B
absurd-succ ()

key-unique : {d q r q' r' : VRObj} → vle r d → vle q q' → vadd (vmul (succ d) q) r ≡ vadd (vmul (succ d) q') r' →
             (q ≡ q') × (r ≡ r')
key-unique {d} {q} {r} {q'} {r'} hr (t , ht) h = finish t hc ht
  where
  D : VRObj
  D = succ d
  h0 : vadd (vmul D q) r ≡ vadd (vmul D (vadd q t)) r'
  h0 = subst (λ z → vadd (vmul D q) r ≡ vadd (vmul D z) r') (sym ht) h
  hc : r ≡ vadd (vmul D t) r'
  hc = vadd-left-cancel {vmul D q} (trans h0 (trans (cong (λ z → vadd z r') (T3-vmul-distrib D q t)) (T2-vadd-assoc (vmul D q) (vmul D t) r')))
  finish : (t : VRObj) → r ≡ vadd (vmul D t) r' → vadd q t ≡ q' → (q ≡ q') × (r ≡ r')
  finish base hc ht = ht , trans hc (vadd-zero-left r')
  finish (succ t') hc ht = ⊥-elim (not-vle-succ-add d (vadd (vmul D t') r') (subst (λ z → vle z d) (trans hc e) hr))
    where
    e : vadd (vmul D (succ t')) r' ≡ vadd D (vadd (vmul D t') r')
    e = trans (cong (λ z → vadd z r') (T1-vadd-comm (vmul D t') D)) (T2-vadd-assoc D (vmul D t') r')

-- Uniqueness of the pair.
divmod-unique : {d q r q' r' : VRObj} → vle r d → vle r' d →
                vadd (vmul (succ d) q) r ≡ vadd (vmul (succ d) q') r' → (q ≡ q') × (r ≡ r')
divmod-unique {d} {q} {r} {q'} {r'} hr hr' h with vle-total q q'
... | inl hq = key-unique hr hq h
... | inr hq with key-unique hr' hq (sym h)
...   | a , b = sym a , sym b

-- vdivmodS is the ONLY pair with its specification.
vdivmodS-unique : {a d q r : VRObj} → vle r d → vadd (vmul (succ d) q) r ≡ a → vdivmodS a d ≡ (q , r)
vdivmodS-unique {a} {d} hr h with divmod-unique (snd (vdivmodS-spec a d)) hr (trans (fst (vdivmodS-spec a d)) (sym h))
... | e1 , e2 = cong₂ _,_ e1 e2

-- a ∣ b := some k with a·k = b.
vdvd : VRObj → VRObj → Set
vdvd a b = Σ VRObj (λ k → vmul a k ≡ b)

vdvd-succ-iff : (d b : VRObj) → vdvd (succ d) b ↔ (vmodS b d ≡ base)
vdvd-succ-iff d b = mk↔ (λ { (k , hk) → cong snd (vdivmodS-unique {b} {d} {k} {base} (vle-zero-left d) hk) })
  (λ h → vdivS b d , trans (cong (vadd (vmul (succ d) (vdivS b d))) (sym h)) (fst (vdivmodS-spec b d)))

vmul-base-left : (k : VRObj) → vmul base k ≡ base
vmul-base-left = vmul-zero-left

-- 0 ∣ b exactly when b = 0 — what the definition says, not a value chosen.
vdvd-base-iff : (b : VRObj) → vdvd base b ↔ (b ≡ base)
vdvd-base-iff b = mk↔ (λ { (k , hk) → trans (sym hk) (vmul-zero-left k) }) (λ h → base , sym h)

isBase : VRObj → Bool
isBase base = true
isBase (succ _) = false

isBase-iff : (m : VRObj) → (isBase m ≡ true) ↔ (m ≡ base)
isBase-iff base = mk↔ (λ _ → refl) (λ _ → refl)
isBase-iff (succ m) = mk↔ (λ ()) (λ ())

vdvdB : VRObj → VRObj → Bool
vdvdB base base = true
vdvdB base (succ _) = false
vdvdB (succ d) b = isBase (vmodS b d)

vdvdB-iff : (a b : VRObj) → (vdvdB a b ≡ true) ↔ vdvd a b
vdvdB-iff base base = mk↔ (λ _ → from (vdvd-base-iff base) refl) (λ _ → refl)
vdvdB-iff base (succ b) = mk↔ (λ ()) (λ h → absurd-succ (to (vdvd-base-iff (succ b)) h))
vdvdB-iff (succ d) b = mk↔ (λ h → from (vdvd-succ-iff d b) (to (isBase-iff (vmodS b d)) h))
                            (λ h → from (isBase-iff (vmodS b d)) (to (vdvd-succ-iff d b) h))

vdvd-dec : (a b : VRObj) → Dec (vdvd a b)
vdvd-dec a b with vdvdB a b in eq
... | true = yes (to (vdvdB-iff a b) eq)
... | false = no (λ hd → true≢false (trans (sym (from (vdvdB-iff a b) hd)) eq))

-- n!
vfact : VRObj → VRObj
vfact base = succ base
vfact (succ n) = vmul (succ n) (vfact n)

-- C(n, k) by Pascal's rule.
vchoose : VRObj → VRObj → VRObj
vchoose n base = succ base
vchoose base (succ k) = base
vchoose (succ n) (succ k) = vadd (vchoose n k) (vchoose n (succ k))

-- C(n, k) = 0 for k > n: there is no k-subset of an n-set — proved from Pascal's rule, not stipulated.
vchoose-eq-base-of-lt : (n k : VRObj) → vlt n k → vchoose n k ≡ base
vchoose-eq-base-of-lt base base hk = ⊥-elim (vlt-irrefl base hk)
vchoose-eq-base-of-lt base (succ k) hk = refl
vchoose-eq-base-of-lt (succ n) base hk with vle-of-vlt hk
... | m , hm = absurd-succ (trans (sym (vadd-succ-left n m)) hm)
vchoose-eq-base-of-lt (succ n) (succ k) hk =
  cong₂ vadd (vchoose-eq-base-of-lt n k hnk) (vchoose-eq-base-of-lt n (succ k) (vle-trans hnk (succ base , refl)))
  where
  hnk : vlt n k
  hnk = to vle-succ-succ-iff hk

vchoose-self : (n : VRObj) → vchoose n n ≡ succ base
vchoose-self base = refl
vchoose-self (succ n) = cong₂ vadd (vchoose-self n) (vchoose-eq-base-of-lt n (succ n) (vle-refl (succ n)))

vfact-ne-base : (n : VRObj) → ¬ (vfact n ≡ base)
vfact-ne-base base ()
vfact-ne-base (succ n) h with vmul-eq-base {succ n} {vfact n} h
... | inl e = absurd-succ e
... | inr e = vfact-ne-base n e
