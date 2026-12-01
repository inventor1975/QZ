-- VR.Numbers.ZNumBin — binary numbers the kernel computes with, read into any ordered ring with a half. Twin of
-- ../ZTL/lean/ZNumBin.lean (2026-11-27), module 1 of the Lean-checked check_none. THE DISCIPLINE (Lean's, kept): the
-- kernel COMPUTES a difference or a quotient however it likes, then CHECKS a plain relation (beq, ble); soundness rests
-- on the check, never on how the candidate was found. Here that is made explicit: the outward roundings are proved
-- sound for EVERY drop rule and EVERY quotient (rnd-dn-le, le-rnd-up) — Lean's rdn/rup, rdnP/rupP, rdnA/rupA are its
-- instances; the concrete rules (dropK, lg2, qdn, qup — the kernel's computation, not its soundness) are not ported.
-- Over VR's ordered commutative ring OCR with a half and the product law, as module parameters.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZNumBin where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _^_; _≤_; z≤n; s≤s; subst; +-comm)
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZExpAdd2 using (_∸_)

-- the kernel's checks on ℕ, and what they mean
beq : ℕ → ℕ → Bool
beq zero zero = true
beq zero (suc b) = false
beq (suc a) zero = false
beq (suc a) (suc b) = beq a b

beq-sound : (a b : ℕ) → beq a b ≡ true → a ≡ b
beq-sound zero zero _ = refl
beq-sound zero (suc b) ()
beq-sound (suc a) zero ()
beq-sound (suc a) (suc b) h = cong suc (beq-sound a b h)

ble : ℕ → ℕ → Bool
ble zero b = true
ble (suc a) zero = false
ble (suc a) (suc b) = ble a b

ble-sound : (a b : ℕ) → ble a b ≡ true → a ≤ b
ble-sound zero b _ = z≤n
ble-sound (suc a) zero ()
ble-sound (suc a) (suc b) h = s≤s (ble-sound a b h)

and-split : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
and-split true true _ = refl , refl
and-split true false ()
and-split false b ()

-- signed integers: a pair (positive part, negative part)
record BZ : Set where
  constructor bz
  field p n : ℕ
open BZ

zadd : BZ → BZ → BZ
zadd z w = bz (p z + p w) (n z + n w)
zneg : BZ → BZ
zneg z = bz (n z) (p z)
zmul : BZ → BZ → BZ
zmul z w = bz (p z * p w + n z * n w) (p z * n w + n z * p w)
zofNat : ℕ → BZ
zofNat k = bz k 0
-- normalise to one zero part: the difference computed, then CHECKED by beq
znormH : BZ → Bool → Bool → BZ
znormH z true _ = bz (p z ∸ n z) 0
znormH z false true = bz 0 (n z ∸ p z)
znormH z false false = z
znorm : BZ → BZ
znorm z = znormH z (beq ((p z ∸ n z) + n z) (p z)) (beq ((n z ∸ p z) + p z) (n z))
-- the kernel's ≤ on signed integers
zle : BZ → BZ → Bool
zle z w = ble (p z + n w) (p w + n z)

-- dyadics m · ½ᵉ
record D : Set where
  constructor dy
  field m : BZ ; e : ℕ
open D

dneg : D → D
dneg d = dy (zneg (m d)) (e d)
dmul : D → D → D
dmul a b = dy (zmul (m a) (m b)) (e a + e b)
-- exact sum at the exponent a.e + b.e (the fallback; always sound)
daddX : D → D → D
daddX a b = dy (zadd (zmul (m a) (zofNat (2 ^ e b))) (zmul (m b) (zofNat (2 ^ e a)))) (e a + e b)
-- a lifted to exponent a.e + k
lift : D → ℕ → D
lift a k = dy (zmul (m a) (zofNat (2 ^ k))) (e a + k)
-- sum aligned to the larger exponent: the gap computed, then CHECKED (gap + small = large)
daddH : D → D → Bool → Bool → D
daddH a b true _ = dy (zadd (m (lift a (e b ∸ e a))) (m b)) (e b)
daddH a b false true = dy (zadd (m a) (m (lift b (e a ∸ e b)))) (e a)
daddH a b false false = daddX a b
dadd : D → D → D
dadd a b = daddH a b (beq ((e b ∸ e a) + e a) (e b)) (beq ((e a ∸ e b) + e b) (e a))
-- the kernel's ≤ on dyadics
dle : D → D → Bool
dle a b = zle (zmul (m a) (zofNat (2 ^ e b))) (zmul (m b) (zofNat (2 ^ e a)))

-- OUTWARD ROUNDING, for any drop rule kf and quotients qd, qu: the candidate ⟨q, e − k⟩ is kept only when
-- q·2ᵏ ≤ m (down) or m ≤ q·2ᵏ (up) and (e − k) + k = e are CHECKED; otherwise the value is unchanged
rndH : D → BZ → ℕ → BZ → Bool → D
rndH d z k q true = dy q (e d ∸ k)
rndH d z k q false = d
rnd-dn : (D → ℕ) → (BZ → ℕ → BZ) → D → D
rnd-dn kf qd d = rndH d (znorm (m d)) k q (zle (zmul q (zofNat (2 ^ k))) (znorm (m d)) && beq ((e d ∸ k) + k) (e d))
  where
  k = kf (dy (znorm (m d)) (e d)) ; q = qd (znorm (m d)) k
rnd-up : (D → ℕ) → (BZ → ℕ → BZ) → D → D
rnd-up kf qu d = rndH d (znorm (m d)) k q (zle (znorm (m d)) (zmul q (zofNat (2 ^ k))) && beq ((e d ∸ k) + k) (e d))
  where
  k = kf (dy (znorm (m d)) (e d)) ; q = qu (znorm (m d)) k

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (numeral; numeral-add; eq-of-normC)
  open OCRN S using (sub-nonneg-of-le; le-of-sub-nonneg; nonneg-numeral)
  open Norm csr using (mul-one)

  module Read (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) where

    E : List A → ℕ → A
    E = envOf zer

    -- §1 naturals read into the ring
    nI : ℕ → A
    nI = numeral

    nI-mul : (a b : ℕ) → r (nI (a * b)) (mul (nI a) (nI b))
    nI-mul zero b = r-symm (zero-mul (nI b))
    nI-mul (suc a) b = r-trans (numeral-add b (a * b))
      (r-trans (add-congr (r-refl (nI b)) (nI-mul a b))
        (eq-of-normC (E (nI a ∷ nI b ∷ [])) (padd (atom 1) (pmul (atom 0) (atom 1))) (pmul (padd pone (atom 0)) (atom 1)) refl))

    nI-le : {a b : ℕ} → a ≤ b → le (nI a) (nI b)
    nI-le {zero} {b} z≤n = nonneg-numeral b
    nI-le {suc a} {suc b} (s≤s h) = le-respects (add-comm (nI a) one) (add-comm (nI b) one) (le-add-right one (nI-le h))

    nI-congr : {a b : ℕ} → a ≡ b → r (nI a) (nI b)
    nI-congr refl = r-refl _

    -- §2 two facts of the ring
    le-mul-right : {a b c : A} → le a b → le zer c → le (mul a c) (mul b c)
    le-mul-right {a} {b} {c} hab hc = le-of-sub-nonneg (le-respects (r-refl zer)
      (eq-of-normC (E (a ∷ b ∷ c ∷ [])) (pmul (padd (atom 1) (pneg (atom 0))) (atom 2)) (padd (pmul (atom 1) (atom 2)) (pneg (pmul (atom 0) (atom 2)))) refl)
      (mul-nonneg (sub-nonneg-of-le hab) hc))

    half-nonneg : le zer half
    half-nonneg = le-of-smul 1 (le-respects (r-refl zer)
      (r-symm (r-trans (eq-of-normC (E (half ∷ [])) (pmul (padd pone (padd pone pzero)) (atom 0)) (padd (atom 0) (atom 0)) refl) half-spec))
      zero-le-one)

    -- §3 signed integers
    zv : BZ → A
    zv z = add (nI (p z)) (neg (nI (n z)))

    zv-add : (z w : BZ) → r (zv (zadd z w)) (add (zv z) (zv w))
    zv-add z w = r-trans (add-congr (numeral-add (p z) (p w)) (neg-congr (numeral-add (n z) (n w))))
      (eq-of-normC (E (nI (p z) ∷ nI (n z) ∷ nI (p w) ∷ nI (n w) ∷ [])) (padd (padd (atom 0) (atom 2)) (pneg (padd (atom 1) (atom 3))))
        (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))) refl)

    zv-neg : (z : BZ) → r (zv (zneg z)) (neg (zv z))
    zv-neg z = eq-of-normC (E (nI (p z) ∷ nI (n z) ∷ [])) (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 0) (pneg (atom 1)))) refl

    zv-mul : (z w : BZ) → r (zv (zmul z w)) (mul (zv z) (zv w))
    zv-mul z w = r-trans
      (add-congr (r-trans (numeral-add (p z * p w) (n z * n w)) (add-congr (nI-mul (p z) (p w)) (nI-mul (n z) (n w))))
        (neg-congr (r-trans (numeral-add (p z * n w) (n z * p w)) (add-congr (nI-mul (p z) (n w)) (nI-mul (n z) (p w))))))
      (eq-of-normC (E (nI (p z) ∷ nI (n z) ∷ nI (p w) ∷ nI (n w) ∷ []))
        (padd (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) (pneg (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2)))))
        (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))) refl)

    zv-ofNat : (k : ℕ) → r (zv (zofNat k)) (nI k)
    zv-ofNat k = eq-of-normC (E (nI k ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl

    zv-normH : (z : BZ) (b1 b2 : Bool) → b1 ≡ beq ((p z ∸ n z) + n z) (p z) → b2 ≡ beq ((n z ∸ p z) + p z) (n z) →
      r (zv (znormH z b1 b2)) (zv z)
    zv-normH z true b2 e1 _ = r-trans (eq-of-normC (E (nI (p z ∸ n z) ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl)
      (r-trans (eq-of-normC (E (nI (p z ∸ n z) ∷ nI (n z) ∷ [])) (atom 0) (padd (padd (atom 0) (atom 1)) (pneg (atom 1))) refl)
        (add-congr (r-trans (r-symm (numeral-add (p z ∸ n z) (n z))) (nI-congr (beq-sound ((p z ∸ n z) + n z) (p z) (sym e1)))) (r-refl _)))
    zv-normH z false true _ e2 = r-trans (eq-of-normC (E (nI (n z ∸ p z) ∷ [])) (padd pzero (pneg (atom 0))) (pneg (atom 0)) refl)
      (r-trans (eq-of-normC (E (nI (n z ∸ p z) ∷ nI (p z) ∷ [])) (pneg (atom 0)) (padd (atom 1) (pneg (padd (atom 0) (atom 1)))) refl)
        (add-congr (r-refl _) (neg-congr (r-trans (r-symm (numeral-add (n z ∸ p z) (p z))) (nI-congr (beq-sound ((n z ∸ p z) + p z) (n z) (sym e2)))))))
    zv-normH z false false _ _ = r-refl _

    zv-norm : (z : BZ) → r (zv (znorm z)) (zv z)
    zv-norm z = zv-normH z (beq ((p z ∸ n z) + n z) (p z)) (beq ((n z ∸ p z) + p z) (n z)) refl refl

    zle-sound : {z w : BZ} → zle z w ≡ true → le (zv z) (zv w)
    zle-sound {z} {w} h = le-of-sub-nonneg (le-respects (r-refl zer)
      (eq-of-normC (E (nI (p z) ∷ nI (n z) ∷ nI (p w) ∷ nI (n w) ∷ [])) (padd (padd (atom 2) (atom 1)) (pneg (padd (atom 0) (atom 3))))
        (padd (padd (atom 2) (pneg (atom 3))) (pneg (padd (atom 0) (pneg (atom 1))))) refl)
      (sub-nonneg-of-le (le-respects (numeral-add (p z) (n w)) (numeral-add (p w) (n z)) (nI-le (ble-sound (p z + n w) (p w + n z) h)))))

    -- §4 powers of the half
    hp : ℕ → A
    hp zero = one
    hp (suc k) = mul half (hp k)

    hp-nonneg : (k : ℕ) → le zer (hp k)
    hp-nonneg zero = zero-le-one
    hp-nonneg (suc k) = mul-nonneg half-nonneg (hp-nonneg k)

    hp-add : (a b : ℕ) → r (hp (a + b)) (mul (hp a) (hp b))
    hp-add zero b = r-symm (one-mul (hp b))
    hp-add (suc a) b = r-trans (mul-congr (r-refl half) (hp-add a b))
      (eq-of-normC (E (half ∷ hp a ∷ hp b ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (pmul (atom 0) (atom 1)) (atom 2)) refl)

    -- 2ᵏ · ½ᵏ = 1
    two-hp : (k : ℕ) → r (mul (nI (2 ^ k)) (hp k)) one
    two-hp zero = eq-of-normC (E []) (pmul (padd pone pzero) pone) pone refl
    two-hp (suc k) = r-trans (mul-congr (nI-mul (2 ^ k) 2) (r-refl (mul half (hp k))))
      (r-trans (eq-of-normC (E (nI (2 ^ k) ∷ half ∷ hp k ∷ [])) (pmul (pmul (atom 0) (padd pone (padd pone pzero))) (pmul (atom 1) (atom 2)))
                 (pmul (pmul (atom 0) (atom 2)) (padd (atom 1) (atom 1))) refl)
        (r-trans (mul-congr (two-hp k) half-spec) (one-mul one)))

    -- §5 dyadics
    dv : D → A
    dv d = mul (zv (m d)) (hp (e d))

    dv-neg : (d : D) → r (dv (dneg d)) (neg (dv d))
    dv-neg d = r-trans (mul-congr (zv-neg (m d)) (r-refl _))
      (eq-of-normC (E (zv (m d) ∷ hp (e d) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl)

    dv-mul : (a b : D) → r (dv (dmul a b)) (mul (dv a) (dv b))
    dv-mul a b = r-trans (mul-congr (zv-mul (m a) (m b)) (hp-add (e a) (e b)))
      (eq-of-normC (E (zv (m a) ∷ zv (m b) ∷ hp (e a) ∷ hp (e b) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3)))
        (pmul (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) refl)

    -- lifting does not change the value: m·2ᵏ · ½^(e+k) = m · ½ᵉ
    dv-lift : (a : D) (k : ℕ) → r (dv (lift a k)) (dv a)
    dv-lift a k = r-trans (mul-congr (r-trans (zv-mul (m a) (zofNat (2 ^ k))) (mul-congr (r-refl _) (zv-ofNat (2 ^ k)))) (hp-add (e a) k))
      (r-trans (eq-of-normC (E (zv (m a) ∷ nI (2 ^ k) ∷ hp (e a) ∷ hp k ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3)))
                 (pmul (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) refl)
        (r-trans (mul-congr (r-refl _) (two-hp k)) (mul-one _)))

    hp-comm : (a b : ℕ) → r (hp (a + b)) (hp (b + a))
    hp-comm a b = subst (λ t → r (hp (a + b)) (hp t)) (+-comm a b) (r-refl _)

    dv-addX : (a b : D) → r (dv (daddX a b)) (add (dv a) (dv b))
    dv-addX a b = r-trans (mul-congr (zv-add (zmul (m a) (zofNat (2 ^ e b))) (zmul (m b) (zofNat (2 ^ e a)))) (r-refl _))
      (r-trans (eq-of-normC (E (zv (zmul (m a) (zofNat (2 ^ e b))) ∷ zv (zmul (m b) (zofNat (2 ^ e a))) ∷ hp (e a + e b) ∷ []))
                 (pmul (padd (atom 0) (atom 1)) (atom 2)) (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) refl)
        (add-congr (dv-lift a (e b)) (r-trans (mul-congr (r-refl _) (hp-comm (e a) (e b))) (dv-lift b (e a)))))

    dv-addH : (a b : D) (b1 b2 : Bool) → b1 ≡ beq ((e b ∸ e a) + e a) (e b) → b2 ≡ beq ((e a ∸ e b) + e b) (e a) →
      r (dv (daddH a b b1 b2)) (add (dv a) (dv b))
    dv-addH a b true b2 e1 _ = r-trans (mul-congr (zv-add (m (lift a (e b ∸ e a))) (m b)) (r-refl _))
      (r-trans (eq-of-normC (E (zv (m (lift a (e b ∸ e a))) ∷ zv (m b) ∷ hp (e b) ∷ [])) (pmul (padd (atom 0) (atom 1)) (atom 2))
                 (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) refl)
        (add-congr (r-trans (mul-congr (r-refl _) he) (dv-lift a (e b ∸ e a))) (r-refl _)))
      where
      he : r (hp (e b)) (hp (e a + (e b ∸ e a)))
      he = subst (λ t → r (hp (e b)) (hp t)) (trans (sym (beq-sound ((e b ∸ e a) + e a) (e b) (sym e1))) (+-comm (e b ∸ e a) (e a))) (r-refl _)
    dv-addH a b false true _ e2 = r-trans (mul-congr (zv-add (m a) (m (lift b (e a ∸ e b)))) (r-refl _))
      (r-trans (eq-of-normC (E (zv (m a) ∷ zv (m (lift b (e a ∸ e b))) ∷ hp (e a) ∷ [])) (pmul (padd (atom 0) (atom 1)) (atom 2))
                 (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) refl)
        (add-congr (r-refl _) (r-trans (mul-congr (r-refl _) he) (dv-lift b (e a ∸ e b)))))
      where
      he : r (hp (e a)) (hp (e b + (e a ∸ e b)))
      he = subst (λ t → r (hp (e a)) (hp t)) (trans (sym (beq-sound ((e a ∸ e b) + e b) (e a) (sym e2))) (+-comm (e a ∸ e b) (e b))) (r-refl _)
    dv-addH a b false false _ _ = dv-addX a b

    dv-add : (a b : D) → r (dv (dadd a b)) (add (dv a) (dv b))
    dv-add a b = dv-addH a b (beq ((e b ∸ e a) + e a) (e b)) (beq ((e a ∸ e b) + e b) (e a)) refl refl

    dle-sound : {a b : D} → dle a b ≡ true → le (dv a) (dv b)
    dle-sound {a} {b} h = le-respects (dv-lift a (e b)) (r-trans (mul-congr (r-refl _) (hp-comm (e a) (e b))) (dv-lift b (e a)))
      (le-mul-right (zle-sound {zmul (m a) (zofNat (2 ^ e b))} {zmul (m b) (zofNat (2 ^ e a))} h) (hp-nonneg (e a + e b)))

    -- §6 outward rounding, for any drop rule and quotient
    -- the value of ⟨q·2ᵏ, e⟩ is that of ⟨q, e − k⟩ when (e − k) + k = e
    dv-shift : {q : BZ} {k ex : ℕ} → (ex ∸ k) + k ≡ ex → r (dv (dy (zmul q (zofNat (2 ^ k))) ex)) (dv (dy q (ex ∸ k)))
    dv-shift {q} {k} {ex} g = r-trans (mul-congr (r-refl _) (subst (λ t → r (hp ex) (hp t)) (sym g) (r-refl _))) (dv-lift (dy q (ex ∸ k)) k)

    rnd-dn-le : (kf : D → ℕ) (qd : BZ → ℕ → BZ) (d : D) → le (dv (rnd-dn kf qd d)) (dv d)
    rnd-dn-le kf qd d = go (zle (zmul q (zofNat (2 ^ k))) z && beq ((e d ∸ k) + k) (e d)) refl
      where
      z = znorm (m d) ; k = kf (dy z (e d)) ; q = qd z k
      go : (b : Bool) → b ≡ (zle (zmul q (zofNat (2 ^ k))) z && beq ((e d ∸ k) + k) (e d)) → le (dv (rndH d z k q b)) (dv d)
      go true eb = le-respects (dv-shift {q} {k} {e d} (beq-sound ((e d ∸ k) + k) (e d) (snd hh))) (mul-congr (zv-norm (m d)) (r-refl _))
          (le-mul-right (zle-sound {zmul q (zofNat (2 ^ k))} {z} (fst hh)) (hp-nonneg (e d)))
        where
        hh = and-split (zle (zmul q (zofNat (2 ^ k))) z) (beq ((e d ∸ k) + k) (e d)) (sym eb)
      go false _ = le-refl _

    le-rnd-up : (kf : D → ℕ) (qu : BZ → ℕ → BZ) (d : D) → le (dv d) (dv (rnd-up kf qu d))
    le-rnd-up kf qu d = go (zle z (zmul q (zofNat (2 ^ k))) && beq ((e d ∸ k) + k) (e d)) refl
      where
      z = znorm (m d) ; k = kf (dy z (e d)) ; q = qu z k
      go : (b : Bool) → b ≡ (zle z (zmul q (zofNat (2 ^ k))) && beq ((e d ∸ k) + k) (e d)) → le (dv d) (dv (rndH d z k q b))
      go true eb = le-respects (mul-congr (zv-norm (m d)) (r-refl _)) (dv-shift {q} {k} {e d} (beq-sound ((e d ∸ k) + k) (e d) (snd hh)))
          (le-mul-right (zle-sound {z} {zmul q (zofNat (2 ^ k))} (fst hh)) (hp-nonneg (e d)))
        where
        hh = and-split (zle z (zmul q (zofNat (2 ^ k)))) (beq ((e d ∸ k) + k) (e d)) (sym eb)
      go false _ = le-refl _
