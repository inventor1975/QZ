-- VR.Numbers.Sperner — Sperner's lemma on the square grid by parity, the triangle FOUND by a search
-- (2026-12-19, Brouwer on the square, stage S1 of ZTL addendum 49, 72b864c). Twin of
-- ../VR/VRCycle/VR/Numbers/Sperner.lean.
--   the xor of a triangle's three {0,1}-doors is "fully labelled"                                  (tri-parity)
--   per cell the diagonal cancels                                                                   (Grid.cell-eq)
--   over the grid only the boundary is left (telescoping + xor-Fubini)                              (Grid.total)
--   with the boundary conditions, the parity is odd and findI, findJ give a fully labelled triangle (Grid.sperner)
-- Booleans only; every table written out. --safe --without-K, no postulates.
module VR.Numbers.Sperner where

open import Prelude.Base
open import Prelude.Nat

data Lab : Set where
  l0 l1 l2 : Lab

bx : Bool → Bool → Bool
bx true true = false
bx true false = true
bx false true = true
bx false false = false

bx-false : (a : Bool) → bx a false ≡ a
bx-false true = refl
bx-false false = refl

bx-self : (a : Bool) → bx a a ≡ false
bx-self true = refl
bx-self false = refl

bx-swap4 : (a b c d : Bool) → bx (bx a b) (bx c d) ≡ bx (bx a c) (bx b d)
bx-swap4 true true true true = refl
bx-swap4 true true true false = refl
bx-swap4 true true false true = refl
bx-swap4 true true false false = refl
bx-swap4 true false true true = refl
bx-swap4 true false true false = refl
bx-swap4 true false false true = refl
bx-swap4 true false false false = refl
bx-swap4 false true true true = refl
bx-swap4 false true true false = refl
bx-swap4 false true false true = refl
bx-swap4 false true false false = refl
bx-swap4 false false true true = refl
bx-swap4 false false true false = refl
bx-swap4 false false false true = refl
bx-swap4 false false false false = refl

bx-tele : (a b c : Bool) → bx (bx a b) (bx b c) ≡ bx a c
bx-tele true true true = refl
bx-tele true true false = refl
bx-tele true false true = refl
bx-tele true false false = refl
bx-tele false true true = refl
bx-tele false true false = refl
bx-tele false false true = refl
bx-tele false false false = refl

cell-alg : (a b c e f : Bool) → bx (bx (bx a b) c) (bx (bx e f) c) ≡ bx (bx a f) (bx e b)
cell-alg true true true true true = refl
cell-alg true true true true false = refl
cell-alg true true true false true = refl
cell-alg true true true false false = refl
cell-alg true true false true true = refl
cell-alg true true false true false = refl
cell-alg true true false false true = refl
cell-alg true true false false false = refl
cell-alg true false true true true = refl
cell-alg true false true true false = refl
cell-alg true false true false true = refl
cell-alg true false true false false = refl
cell-alg true false false true true = refl
cell-alg true false false true false = refl
cell-alg true false false false true = refl
cell-alg true false false false false = refl
cell-alg false true true true true = refl
cell-alg false true true true false = refl
cell-alg false true true false true = refl
cell-alg false true true false false = refl
cell-alg false true false true true = refl
cell-alg false true false true false = refl
cell-alg false true false false true = refl
cell-alg false true false false false = refl
cell-alg false false true true true = refl
cell-alg false false true true false = refl
cell-alg false false true false true = refl
cell-alg false false true false false = refl
cell-alg false false false true true = refl
cell-alg false false false true false = refl
cell-alg false false false false true = refl
cell-alg false false false false false = refl

bx-true : (a b : Bool) → bx a b ≡ true → (a ≡ true) ⊎ (b ≡ true)
bx-true true b h = inl refl
bx-true false true h = inr refl
bx-true false false ()

-- A door: an edge labelled {0,1}.
door : Lab → Lab → Bool
door l0 l0 = false
door l0 l1 = true
door l0 l2 = false
door l1 l0 = true
door l1 l1 = false
door l1 l2 = false
door l2 l0 = false
door l2 l1 = false
door l2 l2 = false

-- A fully labelled triangle: labels 0, 1, 2 in some order.
full : Lab → Lab → Lab → Bool
full l0 l0 l0 = false
full l0 l0 l1 = false
full l0 l0 l2 = false
full l0 l1 l0 = false
full l0 l1 l1 = false
full l0 l1 l2 = true
full l0 l2 l0 = false
full l0 l2 l1 = true
full l0 l2 l2 = false
full l1 l0 l0 = false
full l1 l0 l1 = false
full l1 l0 l2 = true
full l1 l1 l0 = false
full l1 l1 l1 = false
full l1 l1 l2 = false
full l1 l2 l0 = true
full l1 l2 l1 = false
full l1 l2 l2 = false
full l2 l0 l0 = false
full l2 l0 l1 = true
full l2 l0 l2 = false
full l2 l1 l0 = true
full l2 l1 l1 = false
full l2 l1 l2 = false
full l2 l2 l0 = false
full l2 l2 l1 = false
full l2 l2 l2 = false

tri-parity : (a b c : Lab) → full a b c ≡ bx (bx (door a b) (door b c)) (door a c)
tri-parity l0 l0 l0 = refl
tri-parity l0 l0 l1 = refl
tri-parity l0 l0 l2 = refl
tri-parity l0 l1 l0 = refl
tri-parity l0 l1 l1 = refl
tri-parity l0 l1 l2 = refl
tri-parity l0 l2 l0 = refl
tri-parity l0 l2 l1 = refl
tri-parity l0 l2 l2 = refl
tri-parity l1 l0 l0 = refl
tri-parity l1 l0 l1 = refl
tri-parity l1 l0 l2 = refl
tri-parity l1 l1 l0 = refl
tri-parity l1 l1 l1 = refl
tri-parity l1 l1 l2 = refl
tri-parity l1 l2 l0 = refl
tri-parity l1 l2 l1 = refl
tri-parity l1 l2 l2 = refl
tri-parity l2 l0 l0 = refl
tri-parity l2 l0 l1 = refl
tri-parity l2 l0 l2 = refl
tri-parity l2 l1 l0 = refl
tri-parity l2 l1 l1 = refl
tri-parity l2 l1 l2 = refl
tri-parity l2 l2 l0 = refl
tri-parity l2 l2 l1 = refl
tri-parity l2 l2 l2 = refl

is1 : Lab → Bool
is1 l0 = false
is1 l1 = true
is1 l2 = false

door-01 : (a b : Lab) → ¬ (a ≡ l2) → ¬ (b ≡ l2) → door a b ≡ bx (is1 a) (is1 b)
door-01 l0 l0 ha hb = refl
door-01 l0 l1 ha hb = refl
door-01 l0 l2 ha hb = ⊥-elim (hb refl)
door-01 l1 l0 ha hb = refl
door-01 l1 l1 ha hb = refl
door-01 l1 l2 ha hb = ⊥-elim (hb refl)
door-01 l2 l0 ha hb = ⊥-elim (ha refl)
door-01 l2 l1 ha hb = ⊥-elim (ha refl)
door-01 l2 l2 ha hb = ⊥-elim (ha refl)

door-no1 : (a b : Lab) → ¬ (a ≡ l1) → ¬ (b ≡ l1) → door a b ≡ false
door-no1 l0 l0 ha hb = refl
door-no1 l0 l1 ha hb = ⊥-elim (hb refl)
door-no1 l0 l2 ha hb = refl
door-no1 l1 l0 ha hb = ⊥-elim (ha refl)
door-no1 l1 l1 ha hb = ⊥-elim (ha refl)
door-no1 l1 l2 ha hb = ⊥-elim (ha refl)
door-no1 l2 l0 ha hb = refl
door-no1 l2 l1 ha hb = ⊥-elim (hb refl)
door-no1 l2 l2 ha hb = refl

door-no0 : (a b : Lab) → ¬ (a ≡ l0) → ¬ (b ≡ l0) → door a b ≡ false
door-no0 l0 l0 ha hb = ⊥-elim (ha refl)
door-no0 l0 l1 ha hb = ⊥-elim (ha refl)
door-no0 l0 l2 ha hb = ⊥-elim (ha refl)
door-no0 l1 l0 ha hb = ⊥-elim (hb refl)
door-no0 l1 l1 ha hb = refl
door-no0 l1 l2 ha hb = refl
door-no0 l2 l0 ha hb = ⊥-elim (hb refl)
door-no0 l2 l1 ha hb = refl
door-no0 l2 l2 ha hb = refl

-- ── xor over 0..n−1 ───────────────────────────────────────────────────────────────────────────────────────────────
xs : (ℕ → Bool) → ℕ → Bool
xs g zero = false
xs g (suc n) = bx (xs g n) (g n)

xs-zero : (n : ℕ) → xs (λ _ → false) n ≡ false
xs-zero zero = refl
xs-zero (suc n) = trans (cong (λ t → bx t false) (xs-zero n)) refl

xs-bx : (g h : ℕ → Bool) (n : ℕ) → xs (λ i → bx (g i) (h i)) n ≡ bx (xs g n) (xs h n)
xs-bx g h zero = refl
xs-bx g h (suc n) = trans (cong (λ t → bx t (bx (g n) (h n))) (xs-bx g h n)) (bx-swap4 (xs g n) (xs h n) (g n) (h n))

xs-tele : (h : ℕ → Bool) (n : ℕ) → xs (λ j → bx (h j) (h (suc j))) n ≡ bx (h 0) (h n)
xs-tele h zero = sym (bx-self (h 0))
xs-tele h (suc n) = trans (cong (λ t → bx t (bx (h n) (h (suc n)))) (xs-tele h n)) (bx-tele (h 0) (h n) (h (suc n)))

xs-congr : (g h : ℕ → Bool) (n : ℕ) → ((i : ℕ) → suc i ≤ n → g i ≡ h i) → xs g n ≡ xs h n
xs-congr g h zero H = refl
xs-congr g h (suc n) H = cong₂ bx (xs-congr g h n (λ i hi → H i (≤-trans hi ≤-suc))) (H n ≤-refl)

xs-false : (g : ℕ → Bool) (n : ℕ) → ((i : ℕ) → suc i ≤ n → g i ≡ false) → xs g n ≡ false
xs-false g n H = trans (xs-congr g (λ _ → false) n H) (xs-zero n)

-- xor-Fubini.
xs-comm : (g : ℕ → ℕ → Bool) (m n : ℕ) → xs (λ i → xs (λ j → g i j) m) n ≡ xs (λ j → xs (λ i → g i j) n) m
xs-comm g m zero = sym (xs-zero m)
xs-comm g m (suc n) = trans (cong (λ t → bx t (xs (λ j → g n j) m)) (xs-comm g m n))
  (sym (xs-bx (λ j → xs (λ i → g i j) n) (λ j → g n j) m))

sel : Bool → ℕ → ℕ → ℕ
sel true a b = a
sel false a b = b

-- The last index below n where g is true (0 if none).
search : (ℕ → Bool) → ℕ → ℕ
search g zero = 0
search g (suc n) = sel (g n) n (search g n)

search-spec : (g : ℕ → Bool) (n : ℕ) → xs g n ≡ true → (suc (search g n) ≤ n) × (g (search g n) ≡ true)
search-spec g zero ()
search-spec g (suc n) h with g n in eq
... | true = ≤-refl , eq
... | false = ≤-trans (fst r) ≤-suc , snd r
  where
  r = search-spec g n (trans (sym (bx-false (xs g n))) h)

-- ── the grid ──────────────────────────────────────────────────────────────────────────────────────────────────────
module Grid (L : ℕ → ℕ → Lab) where

  hE : ℕ → ℕ → Bool
  hE i j = door (L i j) (L (suc i) j)
  vE : ℕ → ℕ → Bool
  vE i j = door (L i j) (L i (suc j))
  fullLo : ℕ → ℕ → Bool
  fullLo i j = full (L i j) (L (suc i) j) (L (suc i) (suc j))
  fullUp : ℕ → ℕ → Bool
  fullUp i j = full (L i j) (L i (suc j)) (L (suc i) (suc j))
  cell : ℕ → ℕ → Bool
  cell i j = bx (fullLo i j) (fullUp i j)

  -- Per cell the diagonal cancels.
  cell-eq : (i j : ℕ) → cell i j ≡ bx (bx (hE i j) (hE i (suc j))) (bx (vE i j) (vE (suc i) j))
  cell-eq i j = trans (cong₂ bx (tri-parity (L i j) (L (suc i) j) (L (suc i) (suc j)))
                                (tri-parity (L i j) (L i (suc j)) (L (suc i) (suc j))))
    (cell-alg (hE i j) (vE (suc i) j) (door (L i j) (L (suc i) (suc j))) (vE i j) (hE i (suc j)))

  row-eq : (n i : ℕ) → xs (λ j → cell i j) n ≡ bx (bx (hE i 0) (hE i n)) (xs (λ j → bx (vE i j) (vE (suc i) j)) n)
  row-eq n i =
    trans (xs-congr (λ j → cell i j) (λ j → bx (bx (hE i j) (hE i (suc j))) (bx (vE i j) (vE (suc i) j))) n (λ j _ → cell-eq i j))
    (trans (xs-bx (λ j → bx (hE i j) (hE i (suc j))) (λ j → bx (vE i j) (vE (suc i) j)) n)
      (cong (λ t → bx t (xs (λ j → bx (vE i j) (vE (suc i) j)) n)) (xs-tele (λ j → hE i j) n)))

  -- Only the boundary is left.
  total : (n : ℕ) → xs (λ i → xs (λ j → cell i j) n) n ≡
    bx (bx (xs (λ i → hE i 0) n) (xs (λ i → hE i n) n)) (bx (xs (λ j → vE 0 j) n) (xs (λ j → vE n j) n))
  total n =
    trans (xs-congr _ (λ i → bx (bx (hE i 0) (hE i n)) (xs (λ j → bx (vE i j) (vE (suc i) j)) n)) n (λ i _ → row-eq n i))
    (trans (xs-bx (λ i → bx (hE i 0) (hE i n)) (λ i → xs (λ j → bx (vE i j) (vE (suc i) j)) n) n)
      (cong₂ bx (xs-bx (λ i → hE i 0) (λ i → hE i n) n)
        (trans (xs-comm (λ i j → bx (vE i j) (vE (suc i) j)) n n)
          (trans (xs-congr _ (λ j → bx (vE 0 j) (vE n j)) n (λ j _ → xs-tele (λ i → vE i j) n))
            (xs-bx (λ j → vE 0 j) (λ j → vE n j) n)))))

  record Boundary (n : ℕ) : Set where
    field
      bottom : (i : ℕ) → i ≤ n → ¬ (L i 0 ≡ l2)
      corner0 : L 0 0 ≡ l0
      corner1 : L n 0 ≡ l1
      left : (j : ℕ) → j ≤ n → ¬ (L 0 j ≡ l1)
      right : (j : ℕ) → j ≤ n → ¬ (L n j ≡ l0)
      top : (i : ℕ) → i ≤ n → L i n ≡ l2

  module _ {n : ℕ} (hB : Boundary n) where
    open Boundary hB

    bottom-true : xs (λ i → hE i 0) n ≡ true
    bottom-true =
      trans (xs-congr (λ i → hE i 0) (λ i → bx (is1 (L i 0)) (is1 (L (suc i) 0))) n
              (λ i hi → door-01 (L i 0) (L (suc i) 0) (bottom i (≤-pred hi)) (bottom (suc i) hi)))
        (trans (xs-tele (λ i → is1 (L i 0)) n) (cong₂ (λ a b → bx (is1 a) (is1 b)) corner0 corner1))

    top-false : xs (λ i → hE i n) n ≡ false
    top-false = xs-false (λ i → hE i n) n (λ i hi → cong₂ door (top i (≤-pred hi)) (top (suc i) hi))

    left-false : xs (λ j → vE 0 j) n ≡ false
    left-false = xs-false (λ j → vE 0 j) n (λ j hj → door-no1 (L 0 j) (L 0 (suc j)) (left j (≤-pred hj)) (left (suc j) hj))

    right-false : xs (λ j → vE n j) n ≡ false
    right-false = xs-false (λ j → vE n j) n (λ j hj → door-no0 (L n j) (L n (suc j)) (right j (≤-pred hj)) (right (suc j) hj))

    -- The parity of fully labelled triangles is odd.
    odd-full : xs (λ i → xs (λ j → cell i j) n) n ≡ true
    odd-full = trans (total n)
      (trans (cong₂ (λ a b → bx (bx a b) (bx (xs (λ j → vE 0 j) n) (xs (λ j → vE n j) n))) bottom-true top-false)
        (cong₂ (λ c d → bx (bx true false) (bx c d)) left-false right-false))

  findI : ℕ → ℕ
  findI n = search (λ i → xs (λ j → cell i j) n) n
  findJ : ℕ → ℕ
  findJ n = search (λ j → cell (findI n) j) n

  -- Sperner's lemma on the square, with the triangle computed.
  sperner : {n : ℕ} → Boundary n →
    (suc (findI n) ≤ n) × (suc (findJ n) ≤ n) × ((fullLo (findI n) (findJ n) ≡ true) ⊎ (fullUp (findI n) (findJ n) ≡ true))
  sperner {n} hB = fst si , fst sj , bx-true (fullLo (findI n) (findJ n)) (fullUp (findI n) (findJ n)) (snd sj)
    where
    si = search-spec (λ i → xs (λ j → cell i j) n) n (odd-full hB)
    sj = search-spec (λ j → cell (findI n) j) n (snd si)
