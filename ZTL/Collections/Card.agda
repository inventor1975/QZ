-- ZTL.Collections.Card — the cardinality interval is FORCED, not chosen. Twin of ../ZTL/lean/ZCard.lean
-- (and of the interval cardLo / cardHi of ../ZTL/lean/ZSets.lean).
--   card-sound   every reading of the unverified identities gives a count inside [cardLo, cardHi];
--   card-tight   every value in [cardLo, cardHi] is the count of some reading (both ends attained);
--   single-mark  |{Z}| = 1 under every reading — the number is earned although no identity is;
--   two-marks    |{Z, Z}| is 1 under one reading and 2 under another — "two" is not earned.
module ZTL.Collections.Card where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List

-- ZSets' interval: k verified, pairwise distinct elements and q marked ones.
cardLo : ℕ → ℕ → ℕ
cardLo zero q = min q 1
cardLo (suc k) q = suc k

cardHi : ℕ → ℕ → ℕ
cardHi k q = k + q

decB : {P : Set} → Dec P → Bool → Bool → Bool
decB (yes _) a b = a
decB (no _) a b = b

memB : ℕ → List ℕ → Bool
memB a [] = false
memB a (x ∷ xs) = decB (a ≟ℕ x) true (memB a xs)

-- Number of distinct labels.
ndist : List ℕ → ℕ
ndist [] = zero
ndist (x ∷ xs) = if memB x xs then ndist xs else suc (ndist xs)

Nodup : List ℕ → Set
Nodup [] = ⊤
Nodup (x ∷ xs) = (memB x xs ≡ false) × Nodup xs

ndist-nodup : (l : List ℕ) → Nodup l → ndist l ≡ length l
ndist-nodup [] _ = refl
ndist-nodup (x ∷ xs) (h , hs) rewrite h = cong suc (ndist-nodup xs hs)

ndist-cons-ge : (x : ℕ) (xs : List ℕ) → ndist xs ≤ ndist (x ∷ xs)
ndist-cons-ge x xs with memB x xs
... | true = ≤-refl
... | false = ≤-suc

ndist-cons-le : (x : ℕ) (xs : List ℕ) → ndist (x ∷ xs) ≤ suc (ndist xs)
ndist-cons-le x xs with memB x xs
... | true = ≤-suc
... | false = ≤-refl

one-le-of-mem : (xs : List ℕ) (x : ℕ) → memB x xs ≡ true → 1 ≤ ndist xs
one-le-of-mem [] x ()
one-le-of-mem (y ∷ ys) x _ with memB y ys in eq
... | true = one-le-of-mem ys y eq
... | false = s≤s z≤n

one-le-cons : (x : ℕ) (xs : List ℕ) → 1 ≤ ndist (x ∷ xs)
one-le-cons x xs with memB x xs in eq
... | true = one-le-of-mem xs x eq
... | false = s≤s z≤n

ndist-append-ge : (r c : List ℕ) → ndist c ≤ ndist (r ++ c)
ndist-append-ge [] c = ≤-refl
ndist-append-ge (x ∷ xs) c = ≤-trans (ndist-append-ge xs c) (ndist-cons-ge x (xs ++ c))

ndist-append-le : (r c : List ℕ) → ndist (r ++ c) ≤ length r + ndist c
ndist-append-le [] c = ≤-refl
ndist-append-le (x ∷ xs) c = ≤-trans (ndist-cons-le x (xs ++ c)) (s≤s (ndist-append-le xs c))

-- Soundness: under every reading r of the marked elements, the count lies in the interval.
card-sound : (c r : List ℕ) → Nodup c →
             (cardLo (length c) (length r) ≤ ndist (r ++ c)) × (ndist (r ++ c) ≤ cardHi (length c) (length r))
card-sound c r hc = lo c r hc , hi
  where
  hk : ndist c ≡ length c
  hk = ndist-nodup c hc
  lo : (c r : List ℕ) → Nodup c → cardLo (length c) (length r) ≤ ndist (r ++ c)
  lo [] [] _ = z≤n
  lo [] (x ∷ xs) _ = ≤-trans (min-le-1 (suc (length xs))) (one-le-cons x (xs ++ []))
  lo (y ∷ ys) r h = subst (λ t → t ≤ ndist (r ++ (y ∷ ys))) (ndist-nodup (y ∷ ys) h) (ndist-append-ge r (y ∷ ys))
  hi : ndist (r ++ c) ≤ length c + length r
  hi = subst (λ t → ndist (r ++ c) ≤ t) (trans (cong (length r +_) hk) (+-comm (length r) (length c)))
             (ndist-append-le r c)

------------------------------------------------------------------------
-- Tightness, on the canonical core 0, 1, …, k−1 (labels are names; any core is a renaming of it)

down : ℕ → List ℕ
down zero = []
down (suc n) = n ∷ down n

fresh : ℕ → ℕ → List ℕ
fresh k zero = []
fresh k (suc j) = (k + j) ∷ fresh k j

length-down : (n : ℕ) → length (down n) ≡ n
length-down zero = refl
length-down (suc n) = cong suc (length-down n)

length-fresh : (k j : ℕ) → length (fresh k j) ≡ j
length-fresh k zero = refl
length-fresh k (suc j) = cong suc (length-fresh k j)

fresh-down : (k j : ℕ) → fresh k j ++ down k ≡ down (k + j)
fresh-down k zero = cong down (sym (+-zero k))
fresh-down k (suc j) = trans (cong ((k + j) ∷_) (fresh-down k j)) (cong down (sym (+-suc k j)))

-- Labels at or above n are not in down n.
memB-down-ge : (n m : ℕ) → n ≤ m → memB m (down n) ≡ false
memB-down-ge zero m _ = refl
memB-down-ge (suc n) m h with m ≟ℕ n
... | yes e = ⊥-elim (suc≰ (subst (λ t → suc n ≤ t) e h))
... | no _ = memB-down-ge n m (≤-pred h)

nodup-down : (n : ℕ) → Nodup (down n)
nodup-down zero = tt
nodup-down (suc n) = memB-down-ge n n ≤-refl , nodup-down n

memB-zero-down : (n : ℕ) → memB 0 (down (suc n)) ≡ true
memB-zero-down zero = refl
memB-zero-down (suc n) = memB-zero-down n

memB-zero-pos : (t : ℕ) → 1 ≤ t → memB 0 (down t) ≡ true
memB-zero-pos (suc n) _ = memB-zero-down n

rep : ℕ → ℕ → List ℕ
rep a zero = []
rep a (suc m) = a ∷ rep a m

length-rep : (a m : ℕ) → length (rep a m) ≡ m
length-rep a zero = refl
length-rep a (suc m) = cong suc (length-rep a m)

decB-self : (a : ℕ) → decB (a ≟ℕ a) true false ≡ true
decB-self a with a ≟ℕ a
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

memB-head : (a : ℕ) (l : List ℕ) → memB a (a ∷ l) ≡ true
memB-head a l with a ≟ℕ a
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

memB-rep : {a : ℕ} {l : List ℕ} (m : ℕ) → memB a l ≡ true → memB a (rep a m ++ l) ≡ true
memB-rep zero h = h
memB-rep {a} {l} (suc m) h = memB-head a (rep a m ++ l)

-- Copies of an existing label do not change the count.
ndist-rep : {a : ℕ} {l : List ℕ} (m : ℕ) → memB a l ≡ true → ndist (rep a m ++ l) ≡ ndist l
ndist-rep zero h = refl
ndist-rep {a} {l} (suc m) h rewrite memB-rep {a} {l} m h = ndist-rep m h

-- Tightness: with k core and q = m + j marked elements, the count k + j is attained by a reading.
card-tight : (k m j : ℕ) → (m ≡ 0) ⊎ (1 ≤ k + j) →
             Σ (List ℕ) (λ r → (length r ≡ m + j) × (ndist (r ++ down k) ≡ k + j))
card-tight k m j h = (rep 0 m ++ fresh k j) , len , cnt h
  where
  len : length (rep 0 m ++ fresh k j) ≡ m + j
  len = trans (length-++ (rep 0 m) (fresh k j)) (cong₂ _+_ (length-rep 0 m) (length-fresh k j))
  shape : (rep 0 m ++ fresh k j) ++ down k ≡ rep 0 m ++ down (k + j)
  shape = trans (++-assoc (rep 0 m) (fresh k j) (down k)) (cong (rep 0 m ++_) (fresh-down k j))
  hd : ndist (down (k + j)) ≡ k + j
  hd = trans (ndist-nodup (down (k + j)) (nodup-down (k + j))) (length-down (k + j))
  cnt : (m ≡ 0) ⊎ (1 ≤ k + j) → ndist ((rep 0 m ++ fresh k j) ++ down k) ≡ k + j
  cnt (inl refl) = trans (cong ndist shape) hd
  cnt (inr hp) = trans (cong ndist shape) (trans (ndist-rep m (memB-zero-pos (k + j) hp)) hd)

-- Both ends of the interval are attained: the top (every marked element new)…
card-hi-attained : (k q : ℕ) → Σ (List ℕ) (λ r → (length r ≡ q) × (ndist (r ++ down k) ≡ cardHi k q))
card-hi-attained k q = card-tight k 0 q (inl refl)

-- …and the bottom with a nonempty core (every marked element one of the core).
card-lo-attained : (k q : ℕ) → 1 ≤ k → Σ (List ℕ) (λ r → (length r ≡ q) × (ndist (r ++ down k) ≡ cardLo k q))
card-lo-attained (suc k) q _ with card-tight (suc k) q 0 (inr (subst (λ t → 1 ≤ t) (sym (+-zero (suc k))) (s≤s z≤n)))
... | r , hl , hn = r , trans hl (+-zero q) , trans hn (+-zero (suc k))

-- |{Z}| = 1 under every reading.
single-mark : (r : List ℕ) → length r ≡ 1 → ndist r ≡ 1
single-mark (x ∷ []) _ = refl
single-mark (x ∷ y ∷ ys) ()

-- |{Z, Z}| is not earned: one reading counts one, another counts two.
two-marks : (ndist (0 ∷ 0 ∷ []) ≡ 1) × (ndist (1 ∷ 0 ∷ []) ≡ 2)
two-marks = refl , refl
