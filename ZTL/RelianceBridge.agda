-- ZTL.RelianceBridge — "proved" is not "eligible to rely on": a reliance bundle (proof, warrant, authority, epoch) is
-- judged as one conjunction; reliance is a multiset (commutative, no contraction, no weakening), inert on verified
-- data (no new laws), and no chain of lemmas launders a mark.
-- Twin of ../ZTL/lean/RelianceBridge.lean (Logik2, 2026-11-28). The markings by patterns on n (Lean: if n = k).
module ZTL.RelianceBridge where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide)
open import ZTL.Classical using (emb; cval; evalF-agrees; ztl-taut-is-classical)
import ZTL.ZSets as S
open import ZTL.ZTaint using (isMark; taints; no-laundering-mark; sanitizer-is-substitution)

bundle : List Fm → Fm
bundle [] = top
bundle (φ ∷ []) = φ
bundle (φ ∷ ψ ∷ r) = conj φ (bundle (ψ ∷ r))

verdict : (ℕ → V) → List Fm → V
verdict m Γ = evalF m (bundle Γ)

eligible : (ℕ → V) → List Fm → Bool
eligible m Γ = verdict m Γ ==V T

proofValid sourceWarrant authoritySufficient epochCurrent : Fm
proofValid = atom 0
sourceWarrant = atom 1
authoritySufficient = atom 2
epochCurrent = atom 3

relianceBundle : List Fm
relianceBundle = proofValid ∷ sourceWarrant ∷ authoritySufficient ∷ epochCurrent ∷ []

mAuthorized mNoWarrant mWeakAuthority mEpochThen mEpochNow : ℕ → V
mAuthorized _ = T
mNoWarrant (suc zero) = Z
mNoWarrant zero = T
mNoWarrant (suc (suc _)) = T
mWeakAuthority (suc (suc zero)) = Z
mWeakAuthority zero = T
mWeakAuthority (suc zero) = T
mWeakAuthority (suc (suc (suc _))) = T
mEpochThen _ = T
mEpochNow (suc (suc (suc zero))) = Z
mEpochNow zero = T
mEpochNow (suc zero) = T
mEpochNow (suc (suc zero)) = T
mEpochNow (suc (suc (suc (suc _)))) = T

case1-authorized : eligible mAuthorized relianceBundle ≡ true
case1-authorized = refl

case2-missing-warrant : (evalF mNoWarrant proofValid ≡ T) × (eligible mNoWarrant relianceBundle ≡ false)
case2-missing-warrant = refl , refl

case3-weak-authority : (evalF mWeakAuthority proofValid ≡ T) × (eligible mWeakAuthority relianceBundle ≡ false)
case3-weak-authority = refl , refl

case4-epoch-change : (evalF mEpochThen proofValid ≡ T) × (evalF mEpochNow proofValid ≡ T)
                   × (eligible mEpochThen relianceBundle ≡ true) × (eligible mEpochNow relianceBundle ≡ false)
case4-epoch-change = refl , refl , refl , refl

proved-does-not-imply-eligible : Σ (ℕ → V) (λ m → (evalF m proofValid ≡ T) × (eligible m relianceBundle ≡ false))
proved-does-not-imply-eligible = mNoWarrant , refl , refl

and-contract-classical : (a c : Bool) → (a && (a && c)) ≡ (a && c)
and-contract-classical true c = refl
and-contract-classical false c = refl

contraction-proof-side : (φ ψ : Fm) (b : ℕ → Bool) → cval b (conj φ (conj φ ψ)) ≡ cval b (conj φ ψ)
contraction-proof-side φ ψ b = and-contract-classical (cval b φ) (cval b ψ)

bundle-commutative : (x y : V) → zand x y ≡ zand y x
bundle-commutative = decide

contraction-fails-reliance : Σ V (λ x → ¬ (zand x x ≡ x))
contraction-fails-reliance = Z , (λ ())

same-grounds-two-verdicts : (verdict (λ _ → Z) (proofValid ∷ []) ≡ Z) × (verdict (λ _ → Z) (proofValid ∷ proofValid ∷ []) ≡ F)
same-grounds-two-verdicts = refl , refl

reliance-is-multiset-not-set : ((x y : V) → zand x y ≡ zand y x) × Σ V (λ x → ¬ (zand x x ≡ x))
reliance-is-multiset-not-set = bundle-commutative , contraction-fails-reliance

excludedMiddle : ℕ → Fm
excludedMiddle a = disj (atom a) (neg (atom a))

mOneUnchecked : ℕ → V
mOneUnchecked zero = T
mOneUnchecked (suc _) = Z

and-true-r : (a : Bool) → (a && true) ≡ a
and-true-r true = refl
and-true-r false = refl

weakening-proof-side : (φ ψ : Fm) (b : ℕ → Bool) → cval b ψ ≡ true → cval b (conj φ ψ) ≡ cval b φ
weakening-proof-side φ ψ b h rewrite h = and-true-r (cval b φ)

weakening-fails-reliance : (verdict mOneUnchecked (proofValid ∷ []) ≡ T) × (verdict mOneUnchecked (proofValid ∷ excludedMiddle 1 ∷ []) ≡ F)
weakening-fails-reliance = refl , refl

neither-weakening-nor-contraction : ((x y : V) → zand x y ≡ zand y x) × Σ V (λ x → ¬ (zand x x ≡ x))
  × ¬ (verdict mOneUnchecked (proofValid ∷ []) ≡ verdict mOneUnchecked (proofValid ∷ excludedMiddle 1 ∷ []))
neither-weakening-nor-contraction = bundle-commutative , contraction-fails-reliance , (λ ())

inert-when-all-verified : (b : ℕ → Bool) (φ : Fm) → evalF (λ k → emb (b k)) φ ≡ emb (cval b φ)
inert-when-all-verified b φ = evalF-agrees b φ

no-new-laws : (φ : Fm) → ((v : ℕ → V) → evalF v φ ≡ T) → (b : ℕ → Bool) → cval b φ ≡ true
no-new-laws φ h = ztl-taut-is-classical φ h

no-chain-of-lemmas-launders : (fs : List (ℕ → ℕ)) (i : ℕ) → isMark (taints fs (S.z i)) ≡ true
no-chain-of-lemmas-launders fs i = no-laundering-mark fs i

sanitiser-is-outside-the-graph : (k : ℕ) → isMark (S.v k) ≡ false
sanitiser-is-outside-the-graph k = sanitizer-is-substitution k
