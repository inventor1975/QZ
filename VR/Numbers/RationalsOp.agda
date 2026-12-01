-- VR.Numbers.RationalsOp — ℚ below the choice floor: a pre-rational is a numerator and a positive denominator
-- (integer pairs); identity qEq (a/b ≈ c/d ⟺ a·d ≈ c·b); field operations, the inverse, the order.
-- Twin of ../VR/VRCycle/VR/Numbers/RationalsOp.lean. Every q_ring of the Lean file is one line here: the fraction
-- operations are mirrored on pairs of polynomial expressions (QP) and decided by the normaliser with cancellation.
-- Pending (need the OCR / linarith part of CSRNorm): QExpr.ocr, rat_linarith.
module VR.Numbers.RationalsOp where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm

open Norm intcsr renaming (eval to evalI)

-- A pre-rational: numerator and denominator as integer pairs, denominator positive.
record QExpr : Set where
  constructor qe
  field
    num den : IntExpr
    den-pos : intPos den
open QExpr public

den-nz : (x : QExpr) → ¬ intEq (den x) zeroI
den-nz x = ne-zero-of-intPos (den x) (den-pos x)

-- Witnessed identity: a/b ≈ c/d ⟺ a·d ≈ c·b.
qEq : QExpr → QExpr → Set
qEq x y = intEq (imul (num x) (den y)) (imul (num y) (den x))

-- Fractions mirrored on polynomial expressions over integer-pair atoms.
QP : Set
QP = PE × PE

qaddP qmulP : QP → QP → QP
qaddP (a , b) (c , d) = padd (pmul a d) (pmul c b) , pmul b d
qmulP (a , b) (c , d) = pmul a c , pmul b d

qnegP : QP → QP
qnegP (a , b) = pneg a , b

qzeroP qoneP : QP
qzeroP = pzero , pone
qoneP = pone , pone

-- q_ring: a qEq identity between mirrored fractions, decided by normal forms with cancellation.
q-ring : (env : ℕ → IntExpr) (X Y : QP) →
         cancelP (normC (pmul (fst X) (snd Y))) ≡ cancelP (normC (pmul (fst Y) (snd X))) →
         intEq (evalI env (pmul (fst X) (snd Y))) (evalI env (pmul (fst Y) (snd X)))
q-ring env (a , b) (c , d) h = int-ring env (pmul a d) (pmul c b) h

qx qy qz qx' qy' : QP
qx = atom 0 , atom 1
qy = atom 2 , atom 3
qz = atom 4 , atom 5
qx' = atom 6 , atom 7
qy' = atom 8 , atom 9

envQ : QExpr → QExpr → QExpr → ℕ → IntExpr
envQ x y z = envI (num x ∷ den x ∷ num y ∷ den y ∷ num z ∷ den z ∷ [])

envQ' : QExpr → QExpr → QExpr → QExpr → ℕ → IntExpr
envQ' x y x' y' = envI (num x ∷ den x ∷ num y ∷ den y ∷ zeroI ∷ zeroI ∷ num x' ∷ den x' ∷ num y' ∷ den y' ∷ [])

qEq-refl : (x : QExpr) → qEq x x
qEq-refl x = intEq-refl (imul (num x) (den x))

qEq-symm : (x y : QExpr) → qEq x y → qEq y x
qEq-symm x y h = intEq-symm (imul (num x) (den y)) (imul (num y) (den x)) h

qEq-trans : (x y z : QExpr) → qEq x y → qEq y z → qEq x z
qEq-trans x y z hxy hyz =
  imul-cancel-right {imul X dz} {imul W dx} {dy} (den-nz y) (beginᵢ
    imul (imul X dz) dy  ≈⟨ int-ring env (pmul (pmul (atom 0) (atom 5)) (atom 3)) (pmul (pmul (atom 0) (atom 3)) (atom 5)) refl ⟩
    imul (imul X dy) dz  ≈⟨ imul-congr-left (imul X dy) (imul Y dx) dz hxy ⟩
    imul (imul Y dx) dz  ≈⟨ int-ring env (pmul (pmul (atom 2) (atom 1)) (atom 5)) (pmul (pmul (atom 2) (atom 5)) (atom 1)) refl ⟩
    imul (imul Y dz) dx  ≈⟨ imul-congr-left (imul Y dz) (imul W dy) dx hyz ⟩
    imul (imul W dy) dx  ≈⟨ int-ring env (pmul (pmul (atom 4) (atom 3)) (atom 1)) (pmul (pmul (atom 4) (atom 1)) (atom 3)) refl ⟩
    imul (imul W dx) dy  ∎ᵢ)
  where
  X Y W dx dy dz : IntExpr
  X = num x
  Y = num y
  W = num z
  dx = den x
  dy = den y
  dz = den z
  env : ℕ → IntExpr
  env = envQ x y z

qEq-congr-left : (x x' y : QExpr) → qEq x x' → qEq x y ↔ qEq x' y
qEq-congr-left x x' y h = mk↔ (qEq-trans x' x y (qEq-symm x x' h)) (qEq-trans x x' y h)

qEq-congr-right : (x y y' : QExpr) → qEq y y' → qEq x y ↔ qEq x y'
qEq-congr-right x y y' h = mk↔ (λ h' → qEq-trans x y y' h' h) (λ h' → qEq-trans x y' y h' (qEq-symm y y' h))

qzero qone : QExpr
qzero = qe zeroI oneI intPos-one
qone = qe oneI oneI intPos-one

qadd qmul : QExpr → QExpr → QExpr
qadd x y = qe (iadd (imul (num x) (den y)) (imul (num y) (den x))) (imul (den x) (den y)) (intPos-mul (den x) (den y) (den-pos x) (den-pos y))
qmul x y = qe (imul (num x) (num y)) (imul (den x) (den y)) (intPos-mul (den x) (den y) (den-pos x) (den-pos y))

qneg : QExpr → QExpr
qneg x = qe (ineg (num x)) (den x) (den-pos x)

qofInt : IntExpr → QExpr
qofInt e = qe e oneI intPos-one

intPos-neg-of-lt-zero : (e : IntExpr) → intLt e zeroI → intPos (ineg e)
intPos-neg-of-lt-zero = intPos-neg-of-lt-zero'

intPos-neg-of-not-pos : (e : IntExpr) → ¬ intPos e → ¬ intEq e zeroI → intPos (ineg e)
intPos-neg-of-not-pos e hp h0 with intLt-trichotomy e zeroI
... | inl h = intPos-neg-of-lt-zero' e h
... | inr (inl h) = ⊥-elim (h0 h)
... | inr (inr h) = ⊥-elim (hp h)

not-intPos-zero : ¬ intPos zeroI
not-intPos-zero h with to (intPos-iff zeroI) h
... | n , ()

neg-case : (e g : IntExpr) → intPos g → intPos (imul e g) → intLt e zeroI → ⊥
neg-case e g hg h hlt = not-intPos-zero (intPos-respects (iadd (imul e g) (ineg (imul e g))) zeroI (iadd-ineg (imul e g)) hsum)
  where
  hp' : intPos (ineg (imul e g))
  hp' = intPos-respects (imul (ineg e) g) (ineg (imul e g)) (ineg-imul e g) (intPos-mul (ineg e) g (intPos-neg-of-lt-zero' e hlt) hg)
  hsum : intPos (iadd (imul e g) (ineg (imul e g)))
  hsum = intPos-add (imul e g) (ineg (imul e g)) h hp'

intPos-of-mul-pos-right : (e g : IntExpr) → intPos g → intPos (imul e g) → intPos e
intPos-of-mul-pos-right e g hg h with intLt-trichotomy e zeroI
... | inl hlt = ⊥-elim (neg-case e g hg h hlt)
... | inr (inl heq) = ⊥-elim (not-intPos-zero (intPos-respects (imul e g) zeroI
        (intEq-trans (imul e g) (imul zeroI g) zeroI (imul-congr-left e zeroI g heq) (zero-imul g)) h))
... | inr (inr hgt) = hgt

-- (a/b)⁻¹: b/a if a > 0, (−b)/(−a) if a < 0 — the denominator stays positive.
qinv : (x : QExpr) → ¬ intEq (num x) zeroI → QExpr
qinv x h with intPos-dec (num x)
... | yes hp = qe (den x) (num x) hp
... | no hp = qe (ineg (den x)) (ineg (num x)) (intPos-neg-of-not-pos (num x) hp h)

qadd-respects : (x x' y y' : QExpr) → qEq x x' → qEq y y' → qEq (qadd x y) (qadd x' y')
qadd-respects x x' y y' hx hy = beginᵢ
  imul (iadd (imul X dy) (imul Y dx)) (imul dx' dy')
    ≈⟨ int-ring env (pmul (padd (pmul (atom 0) (atom 3)) (pmul (atom 2) (atom 1))) (pmul (atom 7) (atom 9)))
                    (padd (pmul (pmul (atom 0) (atom 7)) (pmul (atom 3) (atom 9))) (pmul (pmul (atom 2) (atom 9)) (pmul (atom 1) (atom 7)))) refl ⟩
  iadd (imul (imul X dx') (imul dy dy')) (imul (imul Y dy') (imul dx dx'))
    ≈⟨ iadd-congr (imul (imul X dx') (imul dy dy')) (imul (imul X' dx) (imul dy dy'))
                  (imul (imul Y dy') (imul dx dx')) (imul (imul Y' dy) (imul dx dx'))
         (imul-congr-left (imul X dx') (imul X' dx) (imul dy dy') hx) (imul-congr-left (imul Y dy') (imul Y' dy) (imul dx dx') hy) ⟩
  iadd (imul (imul X' dx) (imul dy dy')) (imul (imul Y' dy) (imul dx dx'))
    ≈⟨ int-ring env (padd (pmul (pmul (atom 6) (atom 1)) (pmul (atom 3) (atom 9))) (pmul (pmul (atom 8) (atom 3)) (pmul (atom 1) (atom 7))))
                    (pmul (padd (pmul (atom 6) (atom 9)) (pmul (atom 8) (atom 7))) (pmul (atom 1) (atom 3))) refl ⟩
  imul (iadd (imul X' dy') (imul Y' dx')) (imul dx dy) ∎ᵢ
  where
  X Y X' Y' dx dy dx' dy' : IntExpr
  X = num x
  Y = num y
  X' = num x'
  Y' = num y'
  dx = den x
  dy = den y
  dx' = den x'
  dy' = den y'
  env : ℕ → IntExpr
  env = envQ' x y x' y'

qneg-respects : (x x' : QExpr) → qEq x x' → qEq (qneg x) (qneg x')
qneg-respects x x' hx = beginᵢ
  imul (ineg (num x)) (den x')  ≈⟨ int-ring env (pmul (pneg (atom 0)) (atom 7)) (pneg (pmul (atom 0) (atom 7))) refl ⟩
  ineg (imul (num x) (den x'))  ≈⟨ ineg-respects (imul (num x) (den x')) (imul (num x') (den x)) hx ⟩
  ineg (imul (num x') (den x))  ≈⟨ int-ring env (pneg (pmul (atom 6) (atom 1))) (pmul (pneg (atom 6)) (atom 1)) refl ⟩
  imul (ineg (num x')) (den x)  ∎ᵢ
  where
  env : ℕ → IntExpr
  env = envQ' x x x' x'

qmul-respects : (x x' y y' : QExpr) → qEq x x' → qEq y y' → qEq (qmul x y) (qmul x' y')
qmul-respects x x' y y' hx hy = beginᵢ
  imul (imul (num x) (num y)) (imul (den x') (den y'))
    ≈⟨ int-ring env (pmul (pmul (atom 0) (atom 2)) (pmul (atom 7) (atom 9))) (pmul (pmul (atom 0) (atom 7)) (pmul (atom 2) (atom 9))) refl ⟩
  imul (imul (num x) (den x')) (imul (num y) (den y'))
    ≈⟨ imul-respects (imul (num x) (den x')) (imul (num x') (den x)) (imul (num y) (den y')) (imul (num y') (den y)) hx hy ⟩
  imul (imul (num x') (den x)) (imul (num y') (den y))
    ≈⟨ int-ring env (pmul (pmul (atom 6) (atom 1)) (pmul (atom 8) (atom 3))) (pmul (pmul (atom 6) (atom 8)) (pmul (atom 1) (atom 3))) refl ⟩
  imul (imul (num x') (num y')) (imul (den x) (den y)) ∎ᵢ
  where
  env : ℕ → IntExpr
  env = envQ' x y x' y'

-- A non-zero numerator is a property of the class.
num-nz-respects : (x x' : QExpr) → qEq x x' → ¬ intEq (num x) zeroI → ¬ intEq (num x') zeroI
num-nz-respects x x' hx h h0 with imul-eq-zero {num x} {den x'} h1
  where
  h1 : intEq (imul (num x) (den x')) zeroI
  h1 = intEq-trans (imul (num x) (den x')) (imul (num x') (den x)) zeroI hx
         (intEq-trans (imul (num x') (den x)) (imul zeroI (den x)) zeroI (imul-congr-left (num x') zeroI (den x) h0) (zero-imul (den x)))
... | inl ha = h ha
... | inr hd = den-nz x' hd

-- The sign of the numerator is a property of the class (denominators are positive).
num-pos-respects : (x x' : QExpr) → qEq x x' → intPos (num x) → intPos (num x')
num-pos-respects x x' hx h =
  intPos-of-mul-pos-right (num x') (den x) (den-pos x)
    (intPos-respects (imul (num x) (den x')) (imul (num x') (den x)) hx (intPos-mul (num x) (den x') h (den-pos x')))

qinv-respects : (x x' : QExpr) (hx : qEq x x') (h : ¬ intEq (num x) zeroI) → qEq (qinv x h) (qinv x' (num-nz-respects x x' hx h))
qinv-respects x x' hx h with intPos-dec (num x) | intPos-dec (num x')
... | yes hp | yes hp' = beginᵢ
      imul (den x) (num x')  ≈⟨ int-ring env (pmul (atom 1) (atom 6)) (pmul (atom 6) (atom 1)) refl ⟩
      imul (num x') (den x)  ≈⟨ intEq-symm (imul (num x) (den x')) (imul (num x') (den x)) hx ⟩
      imul (num x) (den x')  ≈⟨ int-ring env (pmul (atom 0) (atom 7)) (pmul (atom 7) (atom 0)) refl ⟩
      imul (den x') (num x)  ∎ᵢ
  where
  env : ℕ → IntExpr
  env = envQ' x x x' x'
... | yes hp | no hp' = ⊥-elim (hp' (num-pos-respects x x' hx hp))
... | no hp | yes hp' = ⊥-elim (hp (num-pos-respects x' x (qEq-symm x x' hx) hp'))
... | no hp | no hp' = beginᵢ
      imul (ineg (den x)) (ineg (num x'))  ≈⟨ int-ring env (pmul (pneg (atom 1)) (pneg (atom 6))) (pmul (atom 6) (atom 1)) refl ⟩
      imul (num x') (den x)                ≈⟨ intEq-symm (imul (num x) (den x')) (imul (num x') (den x)) hx ⟩
      imul (num x) (den x')                ≈⟨ int-ring env (pmul (atom 0) (atom 7)) (pmul (pneg (atom 7)) (pneg (atom 0))) refl ⟩
      imul (ineg (den x')) (ineg (num x))  ∎ᵢ
  where
  env : ℕ → IntExpr
  env = envQ' x x x' x'

------------------------------------------------------------------------
-- The field laws, one line each

qadd-comm : (x y : QExpr) → qEq (qadd x y) (qadd y x)
qadd-comm x y = q-ring (envQ x y y) (qaddP qx qy) (qaddP qy qx) refl

qadd-assoc : (x y z : QExpr) → qEq (qadd (qadd x y) z) (qadd x (qadd y z))
qadd-assoc x y z = q-ring (envQ x y z) (qaddP (qaddP qx qy) qz) (qaddP qx (qaddP qy qz)) refl

qadd-zero : (x : QExpr) → qEq (qadd x qzero) x
qadd-zero x = q-ring (envQ x x x) (qaddP qx qzeroP) qx refl

qzero-add : (x : QExpr) → qEq (qadd qzero x) x
qzero-add x = q-ring (envQ x x x) (qaddP qzeroP qx) qx refl

qmul-comm : (x y : QExpr) → qEq (qmul x y) (qmul y x)
qmul-comm x y = q-ring (envQ x y y) (qmulP qx qy) (qmulP qy qx) refl

qmul-assoc : (x y z : QExpr) → qEq (qmul (qmul x y) z) (qmul x (qmul y z))
qmul-assoc x y z = q-ring (envQ x y z) (qmulP (qmulP qx qy) qz) (qmulP qx (qmulP qy qz)) refl

qmul-one : (x : QExpr) → qEq (qmul x qone) x
qmul-one x = q-ring (envQ x x x) (qmulP qx qoneP) qx refl

qone-mul : (x : QExpr) → qEq (qmul qone x) x
qone-mul x = q-ring (envQ x x x) (qmulP qoneP qx) qx refl

qmul-add : (x y z : QExpr) → qEq (qmul x (qadd y z)) (qadd (qmul x y) (qmul x z))
qmul-add x y z = q-ring (envQ x y z) (qmulP qx (qaddP qy qz)) (qaddP (qmulP qx qy) (qmulP qx qz)) refl

qadd-mul : (x y z : QExpr) → qEq (qmul (qadd x y) z) (qadd (qmul x z) (qmul y z))
qadd-mul x y z = q-ring (envQ x y z) (qmulP (qaddP qx qy) qz) (qaddP (qmulP qx qz) (qmulP qy qz)) refl

qzero-mul : (x : QExpr) → qEq (qmul qzero x) qzero
qzero-mul x = q-ring (envQ x x x) (qmulP qzeroP qx) qzeroP refl

qmul-zero : (x : QExpr) → qEq (qmul x qzero) qzero
qmul-zero x = q-ring (envQ x x x) (qmulP qx qzeroP) qzeroP refl

qmul-inv-cancel : (x : QExpr) (h : ¬ intEq (num x) zeroI) → qEq (qmul x (qinv x h)) qone
qmul-inv-cancel x h with intPos-dec (num x)
... | yes hp = q-ring (envQ x x x) (qmulP qx (atom 1 , atom 0)) qoneP refl
... | no hp = q-ring (envQ x x x) (qmulP qx (pneg (atom 1) , pneg (atom 0))) qoneP refl

-- x + (−x) ≈ 0 — the one law that needs cancellation.
qadd-neg : (x : QExpr) → qEq (qadd x (qneg x)) qzero
qadd-neg x = q-ring (envQ x x x) (qaddP qx (qnegP qx)) qzeroP refl

qzero-ne-one : ¬ qEq qzero qone
qzero-ne-one ()

qofInt-add : (e f : IntExpr) → qEq (qofInt (iadd e f)) (qadd (qofInt e) (qofInt f))
qofInt-add e f = q-ring (envI (e ∷ f ∷ [])) (padd (atom 0) (atom 1) , pone) (qaddP (atom 0 , pone) (atom 1 , pone)) refl

qofInt-mul : (e f : IntExpr) → qEq (qofInt (imul e f)) (qmul (qofInt e) (qofInt f))
qofInt-mul e f = q-ring (envI (e ∷ f ∷ [])) (pmul (atom 0) (atom 1) , pone) (qmulP (atom 0 , pone) (atom 1 , pone)) refl

qofInt-respects : (e f : IntExpr) → intEq e f → qEq (qofInt e) (qofInt f)
qofInt-respects e f h = imul-congr-left e f oneI h

------------------------------------------------------------------------
-- The order: a/b ≤ c/d ⟺ a·d ≤ c·b (denominators positive)

qle qlt : QExpr → QExpr → Set
qle x y = intLe (imul (num x) (den y)) (imul (num y) (den x))
qlt x y = intLt (imul (num x) (den y)) (imul (num y) (den x))

qle-dec : (x y : QExpr) → Dec (qle x y)
qle-dec x y = intLe-dec (imul (num x) (den y)) (imul (num y) (den x))

qlt-dec : (x y : QExpr) → Dec (qlt x y)
qlt-dec x y = intLt-dec (imul (num x) (den y)) (imul (num y) (den x))

qle-refl : (x : QExpr) → qle x x
qle-refl x = intLe-refl (imul (num x) (den x))

qle-antisymm : (x y : QExpr) → qle x y → qle y x → qEq x y
qle-antisymm x y h1 h2 = intLe-antisymm (imul (num x) (den y)) (imul (num y) (den x)) h1 h2

qle-total : (x y : QExpr) → qle x y ⊎ qle y x
qle-total x y = intLe-total (imul (num x) (den y)) (imul (num y) (den x))

qle-of-qEq : (x y : QExpr) → qEq x y → qle x y
qle-of-qEq x y h = intLe-of-intEq (imul (num x) (den y)) (imul (num y) (den x)) h

qle-trans : (x y z : QExpr) → qle x y → qle y z → qle x z
qle-trans x y z h1 h2 = intLe-of-mul-le-mul-right (imul X dz) (imul W dx) dy (den-pos y)
    (intLe-trans (imul (imul X dz) dy) (imul (imul Y dz) dx) (imul (imul W dx) dy) h1' h2')
  where
  X Y W dx dy dz : IntExpr
  X = num x
  Y = num y
  W = num z
  dx = den x
  dy = den y
  dz = den z
  env : ℕ → IntExpr
  env = envQ x y z
  h1' : intLe (imul (imul X dz) dy) (imul (imul Y dz) dx)
  h1' = intLe-respects (imul (imul X dy) dz) (imul (imul X dz) dy) (imul (imul Y dx) dz) (imul (imul Y dz) dx)
          (int-ring env (pmul (pmul (atom 0) (atom 3)) (atom 5)) (pmul (pmul (atom 0) (atom 5)) (atom 3)) refl)
          (int-ring env (pmul (pmul (atom 2) (atom 1)) (atom 5)) (pmul (pmul (atom 2) (atom 5)) (atom 1)) refl)
          (intLe-mul-right (imul X dy) (imul Y dx) dz (den-pos z) h1)
  h2' : intLe (imul (imul Y dz) dx) (imul (imul W dx) dy)
  h2' = intLe-respects (imul (imul Y dz) dx) (imul (imul Y dz) dx) (imul (imul W dy) dx) (imul (imul W dx) dy)
          (intEq-refl _)
          (int-ring env (pmul (pmul (atom 4) (atom 3)) (atom 1)) (pmul (pmul (atom 4) (atom 1)) (atom 3)) refl)
          (intLe-mul-right (imul Y dz) (imul W dy) dx (den-pos x) h2)

qle-respects : (x x' y y' : QExpr) → qEq x x' → qEq y y' → qle x y → qle x' y'
qle-respects x x' y y' hx hy h = intLe-of-mul-le-mul-right (imul X' dy') (imul Y' dx') (imul dx dy) (intPos-mul dx dy (den-pos x) (den-pos y)) h2
  where
  X Y X' Y' dx dy dx' dy' : IntExpr
  X = num x
  Y = num y
  X' = num x'
  Y' = num y'
  dx = den x
  dy = den y
  dx' = den x'
  dy' = den y'
  env : ℕ → IntExpr
  env = envQ' x y x' y'
  h1 : intLe (imul (imul X dy) (imul dx' dy')) (imul (imul Y dx) (imul dx' dy'))
  h1 = intLe-mul-right (imul X dy) (imul Y dx) (imul dx' dy') (intPos-mul dx' dy' (den-pos x') (den-pos y')) h
  l : intEq (imul (imul X dy) (imul dx' dy')) (imul (imul X' dy') (imul dx dy))
  l = beginᵢ
    imul (imul X dy) (imul dx' dy')    ≈⟨ int-ring env (pmul (pmul (atom 0) (atom 3)) (pmul (atom 7) (atom 9))) (pmul (pmul (atom 0) (atom 7)) (pmul (atom 3) (atom 9))) refl ⟩
    imul (imul X dx') (imul dy dy')    ≈⟨ imul-congr-left (imul X dx') (imul X' dx) (imul dy dy') hx ⟩
    imul (imul X' dx) (imul dy dy')    ≈⟨ int-ring env (pmul (pmul (atom 6) (atom 1)) (pmul (atom 3) (atom 9))) (pmul (pmul (atom 6) (atom 9)) (pmul (atom 1) (atom 3))) refl ⟩
    imul (imul X' dy') (imul dx dy)    ∎ᵢ
  rr : intEq (imul (imul Y dx) (imul dx' dy')) (imul (imul Y' dx') (imul dx dy))
  rr = beginᵢ
    imul (imul Y dx) (imul dx' dy')    ≈⟨ int-ring env (pmul (pmul (atom 2) (atom 1)) (pmul (atom 7) (atom 9))) (pmul (pmul (atom 2) (atom 9)) (pmul (atom 1) (atom 7))) refl ⟩
    imul (imul Y dy') (imul dx dx')    ≈⟨ imul-congr-left (imul Y dy') (imul Y' dy) (imul dx dx') hy ⟩
    imul (imul Y' dy) (imul dx dx')    ≈⟨ int-ring env (pmul (pmul (atom 8) (atom 3)) (pmul (atom 1) (atom 7))) (pmul (pmul (atom 8) (atom 7)) (pmul (atom 1) (atom 3))) refl ⟩
    imul (imul Y' dx') (imul dx dy)    ∎ᵢ
  h2 : intLe (imul (imul X' dy') (imul dx dy)) (imul (imul Y' dx') (imul dx dy))
  h2 = intLe-respects _ _ _ _ l rr h1

qlt-iff-le-not-le : (x y : QExpr) → qlt x y ↔ (qle x y × ¬ qle y x)
qlt-iff-le-not-le x y = intLt-iff-le-not-le (imul (num x) (den y)) (imul (num y) (den x))

qlt-respects : (x x' y y' : QExpr) → qEq x x' → qEq y y' → qlt x y → qlt x' y'
qlt-respects x x' y y' hx hy h with to (qlt-iff-le-not-le x y) h
... | h1 , h2 = from (qlt-iff-le-not-le x' y')
      (qle-respects x x' y y' hx hy h1 , λ h3 → h2 (qle-respects y' y x' x (qEq-symm y y' hy) (qEq-symm x x' hx) h3))

qlt-trichotomy : (x y : QExpr) → qlt x y ⊎ qEq x y ⊎ qlt y x
qlt-trichotomy x y with qle-dec x y | qle-dec y x
... | yes h1 | yes h2 = inr (inl (qle-antisymm x y h1 h2))
... | yes h1 | no h2 = inl (from (qlt-iff-le-not-le x y) (h1 , h2))
... | no h1 | _ with qle-total x y
...   | inl h = ⊥-elim (h1 h)
...   | inr h = inr (inr (from (qlt-iff-le-not-le y x) (h , h1)))

qlt-irrefl : (x : QExpr) → ¬ qlt x x
qlt-irrefl x h = snd (to (qlt-iff-le-not-le x x) h) (qle-refl x)

qle-add-right : (x y : QExpr) (z : QExpr) → qle x y → qle (qadd x z) (qadd y z)
qle-add-right x y z h = intLe-respects _ _ _ _ l rr h2
  where
  X Y W dx dy dz : IntExpr
  X = num x
  Y = num y
  W = num z
  dx = den x
  dy = den y
  dz = den z
  env : ℕ → IntExpr
  env = envQ x y z
  h1 : intLe (imul (imul X dy) (imul dz dz)) (imul (imul Y dx) (imul dz dz))
  h1 = intLe-mul-right (imul X dy) (imul Y dx) (imul dz dz) (intPos-mul dz dz (den-pos z) (den-pos z)) h
  h2 : intLe (iadd (imul (imul X dy) (imul dz dz)) (imul (imul W dx) (imul dy dz)))
             (iadd (imul (imul Y dx) (imul dz dz)) (imul (imul W dx) (imul dy dz)))
  h2 = intLe-add-right _ _ (imul (imul W dx) (imul dy dz)) h1
  l : intEq (iadd (imul (imul X dy) (imul dz dz)) (imul (imul W dx) (imul dy dz)))
            (imul (iadd (imul X dz) (imul W dx)) (imul dy dz))
  l = int-ring env (padd (pmul (pmul (atom 0) (atom 3)) (pmul (atom 5) (atom 5))) (pmul (pmul (atom 4) (atom 1)) (pmul (atom 3) (atom 5))))
                   (pmul (padd (pmul (atom 0) (atom 5)) (pmul (atom 4) (atom 1))) (pmul (atom 3) (atom 5))) refl
  rr : intEq (iadd (imul (imul Y dx) (imul dz dz)) (imul (imul W dx) (imul dy dz)))
             (imul (iadd (imul Y dz) (imul W dy)) (imul dx dz))
  rr = int-ring env (padd (pmul (pmul (atom 2) (atom 1)) (pmul (atom 5) (atom 5))) (pmul (pmul (atom 4) (atom 1)) (pmul (atom 3) (atom 5))))
                    (pmul (padd (pmul (atom 2) (atom 5)) (pmul (atom 4) (atom 3))) (pmul (atom 1) (atom 5))) refl

qpos-iff : (x : QExpr) → qlt qzero x ↔ intPos (num x)
qpos-iff x = mk↔
  (intLe-respects (iadd (imul zeroI (den x)) oneI) (iadd zeroI oneI) (imul (num x) oneI) (num x)
     (int-ring env (padd (pmul pzero (atom 1)) pone) (padd pzero pone) refl) (imul-one (num x)))
  (intLe-respects (iadd zeroI oneI) (iadd (imul zeroI (den x)) oneI) (num x) (imul (num x) oneI)
     (int-ring env (padd pzero pone) (padd (pmul pzero (atom 1)) pone) refl) (intEq-symm (imul (num x) oneI) (num x) (imul-one (num x))))
  where
  env : ℕ → IntExpr
  env = envQ x x x

qmul-pos : (x y : QExpr) → qlt qzero x → qlt qzero y → qlt qzero (qmul x y)
qmul-pos x y hx hy = from (qpos-iff (qmul x y)) (intPos-mul (num x) (num y) (to (qpos-iff x) hx) (to (qpos-iff y) hy))

qadd-pos : (x y : QExpr) → qlt qzero x → qlt qzero y → qlt qzero (qadd x y)
qadd-pos x y hx hy = from (qpos-iff (qadd x y))
  (intPos-add (imul (num x) (den y)) (imul (num y) (den x))
    (intPos-mul (num x) (den y) (to (qpos-iff x) hx) (den-pos y)) (intPos-mul (num y) (den x) (to (qpos-iff y) hy) (den-pos x)))

qEq-dec : (x y : QExpr) → Dec (qEq x y)
qEq-dec x y = intEq-dec (imul (num x) (den y)) (imul (num y) (den x))

qEq-zero-iff : (x : QExpr) → qEq x qzero ↔ intEq (num x) zeroI
qEq-zero-iff x = mk↔
  (λ h → intEq-trans (num x) (imul (num x) oneI) zeroI (intEq-symm (imul (num x) oneI) (num x) (imul-one (num x)))
           (intEq-trans (imul (num x) oneI) (imul zeroI (den x)) zeroI h (zero-imul (den x))))
  (λ h → intEq-trans (imul (num x) oneI) (num x) (imul zeroI (den x)) (imul-one (num x))
           (intEq-trans (num x) zeroI (imul zeroI (den x)) h (intEq-symm (imul zeroI (den x)) zeroI (zero-imul (den x)))))

-- The non-zero proof is not read by qEq: num and den of qinv do not depend on it.
qinv-irr : (x : QExpr) (p q : ¬ intEq (num x) zeroI) → qEq (qinv x p) (qinv x q)
qinv-irr x p q with intPos-dec (num x)
... | yes hp = intEq-refl (imul (den x) (num x))
... | no hp = intEq-refl (imul (ineg (den x)) (ineg (num x)))

-- Total inverse: 0⁻¹ = 0, otherwise qinv.
qinv' : QExpr → QExpr
qinv' x with intEq-dec (num x) zeroI
... | yes _ = qzero
... | no h = qinv x h

qinv'-respects : (x x' : QExpr) → qEq x x' → qEq (qinv' x) (qinv' x')
qinv'-respects x x' hx with intEq-dec (num x) zeroI | intEq-dec (num x') zeroI
... | yes h | yes h' = qEq-refl qzero
... | yes h | no h' = ⊥-elim (num-nz-respects x' x (qEq-symm x x' hx) h' h)
... | no h | yes h' = ⊥-elim (num-nz-respects x x' hx h h')
... | no h | no h' = qEq-trans (qinv x h) (qinv x' (num-nz-respects x x' hx h)) (qinv x' h') (qinv-respects x x' hx h) (qinv-irr x' _ h')

qmul-inv'-cancel : (x : QExpr) → ¬ qEq x qzero → qEq (qmul x (qinv' x)) qone
qmul-inv'-cancel x h with intEq-dec (num x) zeroI
... | yes h0 = ⊥-elim (h (from (qEq-zero-iff x) h0))
... | no h0 = qmul-inv-cancel x h0

qinv'-zero : qEq (qinv' qzero) qzero
qinv'-zero with intEq-dec (num qzero) zeroI
... | yes _ = qEq-refl qzero
... | no h = ⊥-elim (h (intEq-refl zeroI))

qle-of-qlt : (x y : QExpr) → qlt x y → qle x y
qle-of-qlt x y h = fst (to (qlt-iff-le-not-le x y) h)

qnonneg-iff : (x : QExpr) → qle qzero x ↔ intLe zeroI (num x)
qnonneg-iff x = mk↔
  (intLe-respects (imul zeroI (den x)) zeroI (imul (num x) oneI) (num x) (zero-imul (den x)) (imul-one (num x)))
  (intLe-respects zeroI (imul zeroI (den x)) (num x) (imul (num x) oneI)
    (intEq-symm (imul zeroI (den x)) zeroI (zero-imul (den x))) (intEq-symm (imul (num x) oneI) (num x) (imul-one (num x))))

qmul-self-nonneg : (x : QExpr) → qle qzero (qmul x x)
qmul-self-nonneg x = from (qnonneg-iff (qmul x x)) (intNonneg-mul-self (num x))

qmul-self-pos : (x : QExpr) → ¬ qEq x qzero → qlt qzero (qmul x x)
qmul-self-pos x h = from (qpos-iff (qmul x x)) (intPos-mul-self (num x) (λ e → h (from (qEq-zero-iff x) e)))

qadd-pos-of-pos-of-nonneg : (x y : QExpr) → qlt qzero x → qle qzero y → qlt qzero (qadd x y)
qadd-pos-of-pos-of-nonneg x y hx hy = from (qpos-iff (qadd x y))
  (intPos-add-nonneg (imul (num x) (den y)) (imul (num y) (den x))
    (intPos-mul (num x) (den y) (to (qpos-iff x) hx) (den-pos y))
    (intNonneg-mul (num y) (den x) (to (qnonneg-iff y) hy) (intNonneg-of-pos (den x) (den-pos x))))

-- Pre-rationals as a commutative ring up to qEq (csr at the next floor), and with cancellation.
qcsr : CSR QExpr
qcsr = record
  { r = qEq ; r-refl = qEq-refl ; r-symm = λ {a} {b} → qEq-symm a b ; r-trans = λ {a} {b} {c} → qEq-trans a b c
  ; add = qadd ; mul = qmul ; neg = qneg ; zer = qzero ; one = qone
  ; add-congr = λ {a} {a'} {b} {b'} → qadd-respects a a' b b' ; mul-congr = λ {a} {a'} {b} {b'} → qmul-respects a a' b b'
  ; neg-congr = λ {a} {a'} → qneg-respects a a'
  ; add-comm = qadd-comm ; add-assoc = qadd-assoc ; zero-add = qzero-add
  ; mul-comm = qmul-comm ; mul-assoc = qmul-assoc ; one-mul = qone-mul ; zero-mul = qzero-mul ; mul-add = qmul-add
  ; neg-add = λ x y → q-ring (envQ x y y) (qnegP (qaddP qx qy)) (qaddP (qnegP qx) (qnegP qy)) refl
  ; neg-mul = λ x y → q-ring (envQ x y y) (qmulP (qnegP qx) qy) (qnegP (qmulP qx qy)) refl
  ; neg-neg = λ x → q-ring (envQ x x x) (qnegP (qnegP qx)) qx refl
  ; neg-zero = q-ring (envQ qzero qzero qzero) (qnegP qzeroP) qzeroP refl }

qcr : CR QExpr
qcr = record { csr = qcsr ; add-neg = qadd-neg }

qone-pos : qlt qzero qone
qone-pos = from (qpos-iff qone) intPos-one

open CRN qcr using () renaming (numeral to qnumeral)

qnumeral-succ-pos : (c : ℕ) → qlt qzero (qnumeral (suc c))
qnumeral-succ-pos zero = qlt-respects qzero qzero qone (qadd qone qzero) (qEq-refl qzero) (qEq-symm (qadd qone qzero) qone (qadd-zero qone)) qone-pos
qnumeral-succ-pos (suc c) = qadd-pos qone (qnumeral (suc c)) qone-pos (qnumeral-succ-pos c)
