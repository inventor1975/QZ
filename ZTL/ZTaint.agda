-- ZTL.ZTaint — taint mode: no chain of functions launders a mark (the only sanitizer is a substitution from outside),
-- and the cardinality of a collection with marked members is earned exactly when nothing is quarantined or the core is
-- empty with one quarantined member.
-- Twin of ../ZTL/lean/ZTaint.lean (Logik2, 2026-11-28).
module ZTL.ZTaint where

open import Prelude.Base
open import Prelude.Nat using (_+_; +-zero; min)
import ZTL.ZSets as S
open import ZTL.ZExped using (taint)

isMark : S.El → Bool
isMark (S.v _) = false
isMark (S.z _) = true

taints : List (ℕ → ℕ) → S.El → S.El
taints [] x = x
taints (f ∷ r) x = taint f (taints r x)

no-laundering : (fs : List (ℕ → ℕ)) (i : ℕ) → Σ ℕ (λ j → taints fs (S.z i) ≡ S.z j)
no-laundering [] i = i , refl
no-laundering (f ∷ r) i with no-laundering r i
... | j , hj = suc j , cong (taint f) hj

no-laundering-mark : (fs : List (ℕ → ℕ)) (i : ℕ) → isMark (taints fs (S.z i)) ≡ true
no-laundering-mark fs i with no-laundering fs i
... | j , hj = cong isMark hj

sanitizer-is-substitution : (n : ℕ) → isMark (S.v n) ≡ false
sanitizer-is-substitution n = refl

cardLo' : ℕ → ℕ → ℕ
cardLo' zero zero = 0
cardLo' zero (suc _) = 1
cardLo' (suc c) _ = suc c

cardHi' : ℕ → ℕ → ℕ
cardHi' core quar = core + quar

cardLo-agrees : (c q : ℕ) → S.cardLo c q ≡ cardLo' c q
cardLo-agrees zero zero = refl
cardLo-agrees zero (suc zero) = refl
cardLo-agrees zero (suc (suc _)) = refl
cardLo-agrees (suc _) _ = refl

cardHi-agrees : (c q : ℕ) → S.cardHi c q ≡ cardHi' c q
cardHi-agrees _ _ = refl

self-add-eq : (n m : ℕ) → n ≡ n + m → m ≡ 0
self-add-eq zero m h = sym h
self-add-eq (suc n) m h = self-add-eq n m (suc-inj h)

card-earned-iff : (c q : ℕ) → (cardLo' c q ≡ cardHi' c q) ↔ ((q ≡ 0) ⊎ ((c ≡ 0) × (q ≡ 1)))
card-earned-iff zero zero = mk↔ (λ _ → inl refl) (λ _ → refl)
card-earned-iff zero (suc zero) = mk↔ (λ _ → inr (refl , refl)) (λ _ → refl)
card-earned-iff zero (suc (suc q)) = mk↔ (λ h → ⊥-elim (Z≢S (suc-inj h))) bwd
  where
  Z≢S : {k : ℕ} → ¬ (0 ≡ suc k)
  Z≢S ()
  bwd : (suc (suc q) ≡ 0) ⊎ ((0 ≡ 0) × (suc (suc q) ≡ 1)) → 1 ≡ suc (suc q)
  bwd (inl ())
  bwd (inr (_ , ()))
card-earned-iff (suc c) zero = mk↔ (λ _ → inl refl) (λ _ → sym (cong suc (+-zero c)))
card-earned-iff (suc c) (suc q) = mk↔ (λ h → ⊥-elim (S≢Z (self-add-eq c (suc q) (suc-inj h)))) bwd
  where
  S≢Z : {k : ℕ} → ¬ (suc k ≡ 0)
  S≢Z ()
  bwd : (suc q ≡ 0) ⊎ ((suc c ≡ 0) × (suc q ≡ 1)) → suc c ≡ suc c + suc q
  bwd (inl ())
  bwd (inr (() , _))

card-instances : ((cardLo' 2 0 ≡ 2) × (cardHi' 2 0 ≡ 2)) × ((cardLo' 2 1 ≡ 2) × (cardHi' 2 1 ≡ 3))
               × ((cardLo' 0 1 ≡ 1) × (cardHi' 0 1 ≡ 1)) × ((cardLo' 0 2 ≡ 1) × (cardHi' 0 2 ≡ 2))
card-instances = (refl , refl) , (refl , refl) , (refl , refl) , (refl , refl)
