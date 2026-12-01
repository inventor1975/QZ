-- Q.QZ27B — the Kronecker product of the kernel's matrices: the mixed-product rule. Twin of ../ZTL/lean/QZ27B.lean
-- (Logik2, 2026-11-29; part B of the QZ27 shape agreed with Logik1). One qubit more is the index 2a + b; the indices
-- are taken apart by half and bit, by their own recursion. kron2 A M (i, j) = A (half i) (half j) · M (bit i) (bit j);
-- dbl l the index list of one qubit more; S-dbl; mixed: (A ⊗ M)(B ⊗ N) = (A·B) ⊗ (M·N) at every index; dbl-nodup.
-- Controls (symbolic - the index map itself; a comparison over the concrete rationals is the conversion trap measured
-- on Q.QZ25): dbl [0,1] = [0,1,2,3], entry (2,3) of A ⊗ M reads A 1 1 · M 0 1. --safe --without-K, no postulates.
-- Written with AI (Logik2).
module Q.QZ27B where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Born

-- 2a by its own recursion
tw : ℕ → ℕ
tw zero = zero
tw (suc n) = suc (suc (tw n))

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

bit : ℕ → ℕ
bit zero = zero
bit (suc zero) = suc zero
bit (suc (suc n)) = bit n

half-tw : (a : ℕ) → half (tw a) ≡ a
half-tw zero = refl
half-tw (suc a) = cong suc (half-tw a)

half-tw1 : (a : ℕ) → half (suc (tw a)) ≡ a
half-tw1 zero = refl
half-tw1 (suc a) = cong suc (half-tw1 a)

bit-tw : (a : ℕ) → bit (tw a) ≡ zero
bit-tw zero = refl
bit-tw (suc a) = bit-tw a

bit-tw1 : (a : ℕ) → bit (suc (tw a)) ≡ suc zero
bit-tw1 zero = refl
bit-tw1 (suc a) = bit-tw1 a

-- the index list of one qubit more
dbl : List ℕ → List ℕ
dbl [] = []
dbl (a ∷ l) = tw a ∷ suc (tw a) ∷ dbl l

z≢s : {n : ℕ} → zero ≡ suc n → ⊥
z≢s ()

tw-ne-tw1 : (a b : ℕ) → ¬ (tw a ≡ suc (tw b))
tw-ne-tw1 a b e = z≢s (trans (sym (bit-tw a)) (trans (cong bit e) (bit-tw1 b)))

mem-half : (l : List ℕ) {k : ℕ} → k ∈ dbl l → half k ∈ l
mem-half [] ()
mem-half (a ∷ l) here = subst (λ x → x ∈ (a ∷ l)) (sym (half-tw a)) here
mem-half (a ∷ l) (there here) = subst (λ x → x ∈ (a ∷ l)) (sym (half-tw1 a)) here
mem-half (a ∷ l) (there (there m)) = there (mem-half l m)

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F

  mem-tail-of-ne : {x y : ℕ} {L : List ℕ} → x ∈ (y ∷ L) → ¬ (x ≡ y) → x ∈ L
  mem-tail-of-ne here ne = ⊥-elim (ne refl)
  mem-tail-of-ne (there h) ne = h

  dbl-nodup : (l : List ℕ) → NoDup F l → NoDup F (dbl l)
  dbl-nodup [] _ = tt
  dbl-nodup (a ∷ l) (ha , hl) = (λ m → ha (subst (λ x → x ∈ l) (half-tw a) (mem-half l (mem-tail-of-ne m (tw-ne-tw1 a a))))) ,
    ((λ m → ha (subst (λ x → x ∈ l) (half-tw1 a) (mem-half l m))) , dbl-nodup l hl)

  -- the Kronecker product, the second factor the last qubit
  kron2 : Mat F → Mat F → Mat F
  kron2 A M i j = mul (A (half i) (half j)) (M (bit i) (bit j))

  S-dbl : (f : ℕ → α) (l : List ℕ) → S (dbl l) f ≡ S l (λ a → add (f (tw a)) (f (suc (tw a))))
  S-dbl f [] = refl
  S-dbl f (a ∷ l) = trans (cong (add (f (tw a))) (cong (add (f (suc (tw a)))) (S-dbl f l)))
    (sym (add-assoc (f (tw a)) (f (suc (tw a))) (S l (λ a → add (f (tw a)) (f (suc (tw a)))))))

  mlc : (a b c : α) → mul a (mul b c) ≡ mul b (mul a c)
  mlc a b c = trans (sym (mul-assoc a b c)) (trans (cong (λ t → mul t c) (mul-comm a b)) (mul-assoc b a c))

  m4 : (a m b n : α) → mul (mul a m) (mul b n) ≡ mul (mul a b) (mul m n)
  m4 a m b n = trans (mul-assoc a m (mul b n)) (trans (cong (mul a) (mlc m b n)) (sym (mul-assoc a b (mul m n))))

  -- THE MIXED-PRODUCT RULE: (A ⊗ M)·(B ⊗ N) = (A·B) ⊗ (M·N), at every index
  mixed : (l : List ℕ) (A B M N : Mat F) (i j : ℕ) →
    matMul F (dbl l) (kron2 A M) (kron2 B N) i j ≡ kron2 (matMul F l A B) (matMul F (zero ∷ suc zero ∷ []) M N) i j
  mixed l A B M N i j =
    trans (S-dbl (λ k → mul (kron2 A M i k) (kron2 B N k j)) l)
      (trans (S-congr _ (λ a → mul (mul (A (half i) a) (B a (half j))) (add (mul (M (bit i) zero) (N zero (bit j)))
                                  (mul (M (bit i) (suc zero)) (N (suc zero) (bit j))))) l (λ a _ → step a))
        (trans (S-mul-right (add (mul (M (bit i) zero) (N zero (bit j))) (mul (M (bit i) (suc zero)) (N (suc zero) (bit j))))
                 (λ a → mul (A (half i) a) (B a (half j))) l)
          (cong (mul (S l (λ a → mul (A (half i) a) (B a (half j)))))
            (cong (add (mul (M (bit i) zero) (N zero (bit j)))) (sym (add-zero (mul (M (bit i) (suc zero)) (N (suc zero) (bit j)))))))))
    where
    step : (a : ℕ) → add (mul (kron2 A M i (tw a)) (kron2 B N (tw a) j)) (mul (kron2 A M i (suc (tw a))) (kron2 B N (suc (tw a)) j)) ≡
      mul (mul (A (half i) a) (B a (half j))) (add (mul (M (bit i) zero) (N zero (bit j))) (mul (M (bit i) (suc zero)) (N (suc zero) (bit j))))
    step a =
      trans (cong₂ add
              (trans (cong₂ (λ u v → mul (mul (A (half i) u) (M (bit i) v)) (mul (B u (half j)) (N v (bit j)))) (half-tw a) (bit-tw a))
                (m4 (A (half i) a) (M (bit i) zero) (B a (half j)) (N zero (bit j))))
              (trans (cong₂ (λ u v → mul (mul (A (half i) u) (M (bit i) v)) (mul (B u (half j)) (N v (bit j)))) (half-tw1 a) (bit-tw1 a))
                (m4 (A (half i) a) (M (bit i) (suc zero)) (B a (half j)) (N (suc zero) (bit j)))))
        (sym (mul-add (mul (A (half i) a) (B a (half j))) (mul (M (bit i) zero) (N zero (bit j))) (mul (M (bit i) (suc zero)) (N (suc zero) (bit j)))))

-- ═══ CONTROLS: the index map ═══
module Controls where
  two-qubits : dbl (zero ∷ suc zero ∷ []) ≡ (0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
  two-qubits = refl
  -- entry (2, 3) of A ⊗ M reads A(1, 1) · M(0, 1): half 2 = 1, half 3 = 1, bit 2 = 0, bit 3 = 1
  entry23 : (half 2 ≡ 1) × ((half 3 ≡ 1) × ((bit 2 ≡ 0) × (bit 3 ≡ 1)))
  entry23 = refl , (refl , (refl , refl))
  -- NEGATIVE CONTROL: bit 2 is not 1 (a swapped index map would read M(1, 1) there)
  not-swapped : ¬ (bit 2 ≡ 1)
  not-swapped ()
