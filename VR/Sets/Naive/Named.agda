{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Named — Stage N11: the BRIDGE carrier → naive language. Naive comprehension over NAMES of operational
-- sets (nm X names an OpSet of SetsOp) with an identity atom; atoms between NAMES are valued by the carrier (Mem,
-- Equiv), fixed in advance — the jump stays monotone, nothing circular. An atom with a naive side: Z.
-- Twin of ../VR/VRCycle/VR/SetsNaive/Named.lean.
-- AGDA: a name carries an OpSet lzero : Set₁, so the named syntax NTm/NFm and its register NVal live in Set₁ (Lean:
-- Type 1 too, silently). Constructors are prefixed (nvar nabs nm ntop nmem neq nneg nand nall) to keep them apart
-- from the plain syntax of N1.
module VR.Sets.Naive.Named where

open import Prelude.Base hiding (all)
open import Prelude.Level using (lzero; ⊥ℓ-elim; Σℓ; _×ℓ_; _↔ℓ_; mk↔ℓ; _,_; inl; inr) renaming (to to toℓ; from to fromℓ; fst to fstℓ; snd to sndℓ)
open import VR.Sets.Naive.Syntax using (Fm; mem; S; ble; blt; blt-ble-absurd; band-l; band-r; ble-zero)
open import VR.Sets.Naive.Passport using (Underdetermined; S-underdetermined)
open import VR.Sets.Op.Pointed using (OpSet; Mem; Equiv; equiv-refl; quine; quine-self-mem)
open import VR.Sets.Op.Builder using (not-mem-emptySup)
open import VR.Sets.Op.Closure using (mem-succ)
open import VR.Sets.Op.Omega using (vn; omega; mem-omega)
open import VR.Sets.Op.Becoming using (vn-inj)

data NTm : Set₁
data NFm : Set₁
data NTm where
  nvar : ℕ → NTm
  nabs : NFm → NTm
  nm : OpSet lzero → NTm
data NFm where
  ntop : NFm
  nmem : NTm → NTm → NFm
  neq : NTm → NTm → NFm
  nneg : NFm → NFm
  nand : NFm → NFm → NFm
  nall : NFm → NFm

ntsubst : ℕ → NTm → NTm → NTm
nfsubst : ℕ → NTm → NFm → NFm
ntsubst k c (nvar n) with n ≟ℕ k
... | yes _ = c
... | no _ = nvar n
ntsubst k c (nabs φ) = nabs (nfsubst (suc k) c φ)
ntsubst k c (nm X) = nm X
nfsubst k c ntop = ntop
nfsubst k c (nmem a b) = nmem (ntsubst k c a) (ntsubst k c b)
nfsubst k c (neq a b) = neq (ntsubst k c a) (ntsubst k c b)
nfsubst k c (nneg φ) = nneg (nfsubst k c φ)
nfsubst k c (nand φ ψ) = nand (nfsubst k c φ) (nfsubst k c ψ)
nfsubst k c (nall φ) = nall (nfsubst (suc k) c φ)

ninst : NFm → NTm → NFm
ninst φ c = nfsubst 0 c φ

ntclosedAt : ℕ → NTm → Bool
nfclosedAt : ℕ → NFm → Bool
ntclosedAt d (nvar n) = blt n d
ntclosedAt d (nabs φ) = nfclosedAt (suc d) φ
ntclosedAt d (nm _) = true
nfclosedAt d ntop = true
nfclosedAt d (nmem a b) = ntclosedAt d a && ntclosedAt d b
nfclosedAt d (neq a b) = ntclosedAt d a && ntclosedAt d b
nfclosedAt d (nneg φ) = nfclosedAt d φ
nfclosedAt d (nand φ ψ) = nfclosedAt d φ && nfclosedAt d ψ
nfclosedAt d (nall φ) = nfclosedAt (suc d) φ

NCl : NTm → Set
NCl t = ntclosedAt 0 t ≡ true

ntsubst-closed : (c t : NTm) (d k : ℕ) → ntclosedAt d t ≡ true → ble d k ≡ true → ntsubst k c t ≡ t
nfsubst-closed : (c : NTm) (φ : NFm) (d k : ℕ) → nfclosedAt d φ ≡ true → ble d k ≡ true → nfsubst k c φ ≡ φ
ntsubst-closed c (nvar n) d k h hk with n ≟ℕ k
... | yes refl = ⊥-elim (blt-ble-absurd n d h hk)
... | no _ = refl
ntsubst-closed c (nabs φ) d k h hk = cong nabs (nfsubst-closed c φ (suc d) (suc k) h hk)
ntsubst-closed c (nm X) d k h hk = refl
nfsubst-closed c ntop d k h hk = refl
nfsubst-closed c (nmem a b) d k h hk = cong₂ nmem (ntsubst-closed c a d k (band-l h) hk) (ntsubst-closed c b d k (band-r {ntclosedAt d a} h) hk)
nfsubst-closed c (neq a b) d k h hk = cong₂ neq (ntsubst-closed c a d k (band-l h) hk) (ntsubst-closed c b d k (band-r {ntclosedAt d a} h) hk)
nfsubst-closed c (nneg φ) d k h hk = cong nneg (nfsubst-closed c φ d k h hk)
nfsubst-closed c (nand φ ψ) d k h hk = cong₂ nand (nfsubst-closed c φ d k (band-l h) hk) (nfsubst-closed c ψ d k (band-r {nfclosedAt d φ} h) hk)
nfsubst-closed c (nall φ) d k h hk = cong nall (nfsubst-closed c φ (suc d) (suc k) h hk)

NCl-subst : {t : NTm} → NCl t → (k : ℕ) (c : NTm) → ntsubst k c t ≡ t
NCl-subst {t} h k c = ntsubst-closed c t 0 k h (ble-zero k)

-- The grounded register of the named language.
data NVal : Bool → NFm → Set₁ where
  top : NVal true ntop
  memT : {a : NTm} {φ : NFm} → NVal true (ninst φ a) → NVal true (nmem a (nabs φ))
  memF : {a : NTm} {φ : NFm} → NVal false (ninst φ a) → NVal false (nmem a (nabs φ))
  memNT : {X Y : OpSet lzero} → Mem X Y → NVal true (nmem (nm X) (nm Y))
  memNF : {X Y : OpSet lzero} → ¬ Mem X Y → NVal false (nmem (nm X) (nm Y))
  eqNT : {X Y : OpSet lzero} → Equiv X Y → NVal true (neq (nm X) (nm Y))
  eqNF : {X Y : OpSet lzero} → ¬ Equiv X Y → NVal false (neq (nm X) (nm Y))
  negT : {φ : NFm} → NVal false φ → NVal true (nneg φ)
  negF : {φ : NFm} → NVal true φ → NVal false (nneg φ)
  andT : {φ ψ : NFm} → NVal true φ → NVal true ψ → NVal true (nand φ ψ)
  andFl : {φ ψ : NFm} → NVal false φ → NVal false (nand φ ψ)
  andFr : {φ ψ : NFm} → NVal false ψ → NVal false (nand φ ψ)
  allT : {φ : NFm} → ((c : NTm) → NCl c → NVal true (ninst φ c)) → NVal true (nall φ)
  allF : {φ : NFm} (c : NTm) → NCl c → NVal false (ninst φ c) → NVal false (nall φ)

-- Consistency survives the extension.
nconsistent : {b : Bool} {φ : NFm} → NVal b φ → NVal (not b) φ → ⊥
nconsistent top ()
nconsistent (memT h) (memF h') = nconsistent h h'
nconsistent (memF h) (memT h') = nconsistent h h'
nconsistent (memNT h) (memNF h') = h' h
nconsistent (memNF h) (memNT h') = h h'
nconsistent (eqNT h) (eqNF h') = h' h
nconsistent (eqNF h) (eqNT h') = h h'
nconsistent (negT h) (negF h') = nconsistent h h'
nconsistent (negF h) (negT h') = nconsistent h h'
nconsistent (andT h1 h2) (andFl h') = nconsistent h1 h'
nconsistent (andT h1 h2) (andFr h') = nconsistent h2 h'
nconsistent (andFl h) (andT h' _) = nconsistent h h'
nconsistent (andFr h) (andT _ h') = nconsistent h h'
nconsistent (allT f) (allF c hc h') = nconsistent (f c hc) h'
nconsistent (allF c hc h) (allT f) = nconsistent h (f c hc)

-- Naive comprehension is still a law in every cell.
ncomprehension : (b : Bool) (a : NTm) (φ : NFm) → NVal b (nmem a (nabs φ)) ↔ℓ NVal b (ninst φ a)
ncomprehension true a φ = mk↔ℓ (λ { (memT h) → h }) memT
ncomprehension false a φ = mk↔ℓ (λ { (memF h) → h }) memF

-- ON NAMES THE LANGUAGE REFLECTS THE CARRIER: membership …
reflect-mem : (X Y : OpSet lzero) →
  (NVal true (nmem (nm X) (nm Y)) ↔ℓ Mem X Y) ×ℓ (NVal false (nmem (nm X) (nm Y)) ↔ℓ (¬ Mem X Y))
reflect-mem X Y = mk↔ℓ (λ { (memNT h) → h }) memNT , mk↔ℓ (λ { (memNF h) → h }) memNF

-- … and identity.
reflect-eq : (X Y : OpSet lzero) →
  (NVal true (neq (nm X) (nm Y)) ↔ℓ Equiv X Y) ×ℓ (NVal false (neq (nm X) (nm Y)) ↔ℓ (¬ Equiv X Y))
reflect-eq X Y = mk↔ℓ (λ { (eqNT h) → h }) eqNT , mk↔ℓ (λ { (eqNF h) → h }) eqNF

------------------------------------------------------------------------
-- The carrier's numerals in the naive language

N : ℕ → NTm
N n = nm (vn n)

nor : NFm → NFm → NFm
nor φ ψ = nneg (nand (nneg φ) (nneg ψ))

-- x ≈ 0 ∨ … ∨ x ≈ n−1 (x = index 0).
segBody : ℕ → NFm
segBody zero = nneg ntop
segBody (suc n) = nor (segBody n) (neq (nvar 0) (N n))

seg : ℕ → NTm
seg n = nabs (segBody n)

segBody-inst : (n : ℕ) (c : NTm) → ninst (segBody (suc n)) c ≡ nor (ninst (segBody n) c) (neq c (N n))
segBody-inst n c = refl

-- Boolean ℕ order, hand-rolled.
blt-zero-false : (k : ℕ) → ¬ (blt k 0 ≡ true)
blt-zero-false k ()

ble-refl : (k : ℕ) → ble k k ≡ true
ble-refl zero = refl
ble-refl (suc k) = ble-refl k

blt-self-succ : (k : ℕ) → blt k (suc k) ≡ true
blt-self-succ k = ble-refl k

ble-succ-right : (a b : ℕ) → ble a b ≡ true → ble a (suc b) ≡ true
ble-succ-right zero b _ = refl
ble-succ-right (suc a) zero ()
ble-succ-right (suc a) (suc b) h = ble-succ-right a b h

blt-succ-of-blt : (k n : ℕ) → blt k n ≡ true → blt k (suc n) ≡ true
blt-succ-of-blt k n h = ble-succ-right (suc k) n h

ble-cases : (k n : ℕ) → ble k n ≡ true → (ble (suc k) n ≡ true) ⊎ (k ≡ n)
ble-cases zero zero _ = inr refl
ble-cases zero (suc n) _ = inl refl
ble-cases (suc k) zero ()
ble-cases (suc k) (suc n) h with ble-cases k n h
... | inl h' = inl h'
... | inr e = inr (cong suc e)

blt-succ-cases : (k n : ℕ) → blt k (suc n) ≡ true → (blt k n ≡ true) ⊎ (k ≡ n)
blt-succ-cases k n h = ble-cases k n h

ble-false-succ : (k n : ℕ) → ble k n ≡ false → ble (suc k) n ≡ false
ble-false-succ zero n ()
ble-false-succ (suc k) zero _ = refl
ble-false-succ (suc k) (suc n) h = ble-false-succ k n h

-- vn k ∈ vn n iff k < n (as blt).
vn-mem-blt : (n k : ℕ) → (Mem (vn k) (vn n) → blt k n ≡ true) × (blt k n ≡ true → Mem (vn k) (vn n))
vn-mem-blt zero k = (λ h → ⊥ℓ-elim (not-mem-emptySup (vn k) h)) , (λ h → ⊥-elim (blt-zero-false k h))
vn-mem-blt (suc n) k = f , g
  where
  ih = vn-mem-blt n k
  f : Mem (vn k) (vn (suc n)) → blt k (suc n) ≡ true
  f h with toℓ (mem-succ (vn k) (vn n)) h
  ... | inl h' = blt-succ-of-blt k n (fst ih h')
  ... | inr e with vn-inj e
  ...   | refl = blt-self-succ k
  g : blt k (suc n) ≡ true → Mem (vn k) (vn (suc n))
  g h with blt-succ-cases k n h
  ... | inl h' = fromℓ (mem-succ (vn k) (vn n)) (inl (snd ih h'))
  ... | inr refl = fromℓ (mem-succ (vn k) (vn k)) (inr (equiv-refl (vn k)))

-- THE NAIVE SEGMENT REFLECTS THE CARRIER NUMERAL on every carrier numeral probe.
seg-decides : (n k : ℕ) → (blt k n ≡ true → NVal true (nmem (N k) (seg n))) ×ℓ (blt k n ≡ false → NVal false (nmem (N k) (seg n)))
seg-decides zero k = (λ h → ⊥-elim (blt-zero-false k h)) , (λ _ → memF (negF top))
seg-decides (suc n) k = f , g
  where
  ih = seg-decides n k
  f : blt k (suc n) ≡ true → NVal true (nmem (N k) (seg (suc n)))
  f h with blt-succ-cases k n h
  ... | inl h' = memT (negT (andFl (negF (toℓ (ncomprehension true (N k) (segBody n)) (fstℓ ih h')))))
  ... | inr refl = memT (negT (andFr (negF (eqNT (equiv-refl (vn k))))))
  g : blt k (suc n) ≡ false → NVal false (nmem (N k) (seg (suc n)))
  g h = memF (negF (andT (negT (toℓ (ncomprehension false (N k) (segBody n)) (sndℓ ih (ble-false-succ k n h))))
                         (negT (eqNF (λ e → hne (vn-inj e))))))
    where
    hne : ¬ (k ≡ n)
    hne refl = true≢false (trans (sym (blt-self-succ k)) h)

-- BRIDGE THEOREM: on carrier numerals, k ∈ seg n is EARNED exactly when vn k ∈ vn n, REFUTED exactly when not.
seg-reflects : (n k : ℕ) →
  (NVal true (nmem (N k) (seg n)) ↔ℓ Mem (vn k) (vn n)) ×ℓ (NVal false (nmem (N k) (seg n)) ↔ℓ (¬ Mem (vn k) (vn n)))
seg-reflects n k = mk↔ℓ t1 (λ h → fstℓ hd (fst hc h)) , mk↔ℓ (λ h hm → nconsistent (fstℓ hd (fst hc hm)) h) f2
  where
  hc = vn-mem-blt n k
  hd = seg-decides n k
  t1 : NVal true (nmem (N k) (seg n)) → Mem (vn k) (vn n)
  t1 h with blt k n in eq
  ... | true = snd hc eq
  ... | false = ⊥-elim (nconsistent (sndℓ hd eq) h)
  f2 : ¬ Mem (vn k) (vn n) → NVal false (nmem (N k) (seg n))
  f2 h with blt k n in eq
  ... | true = ⊥-elim (h (snd hc eq))
  ... | false = sndℓ hd eq

-- N10's wall is gone on carrier probes: 1 ∈ seg 2 is EARNED.
one-in-seg-two : NVal true (nmem (N 1) (seg 2))
one-in-seg-two = fstℓ (seg-decides 2 1) refl

-- Every carrier numeral is an earned member of the named ω.
omega-named : (k : ℕ) → NVal true (nmem (N k) (nm omega))
omega-named k = memNT (fromℓ (mem-omega (vn k)) (k , equiv-refl (vn k)))

------------------------------------------------------------------------
-- The carrier supplies the stipulation naive comprehension leaves open

Om : NTm
Om = nm quine

-- Ω ∈ Ω and Ω ≈ Ω are EARNED, whereas the naive truth-teller S ∈ S is UNDERDETERMINED.
quine-named : NVal true (nmem Om Om) ×₁ (NVal true (neq Om Om) ×₁ Underdetermined (mem S S))
quine-named = memNT quine-self-mem ,₁ (eqNT (equiv-refl quine) ,₁ S-underdetermined)

------------------------------------------------------------------------
-- The boundary: a naive term is not identified with a carrier set

NE : NTm
NE = nabs (nneg ntop)

-- NE ∈ seg 1 is quarantined: the atom NE ≈ 0 has a naive side.
naive-not-identified : (b : Bool) → NVal b (nmem NE (seg 1)) → ⊥
naive-not-identified true (memT (negT (andFl (negF (negT ())))))
naive-not-identified true (memT (negT (andFr (negF ()))))
naive-not-identified false (memF (negF (andT _ (negT ()))))
