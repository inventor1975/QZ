-- ZTL.Strength — ZTL is a PROPER CONSERVATIVE EXTENSION of classical logic, in the marked language; strictly more
-- laws.  Twin of ../ZTL/lean/ZStrength.lean.
--   (i)   on the verified layer the laws are exactly the classical laws;
--   (ii)  every law, under any marking, implies the classical law;
--   (iii) there is a law with no atom verified (non-contradiction);
--   (iv)  the two layers differ (p → p).
module ZTL.Strength where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Classical

-- A valuation RESPECTS a marking (true = verified) when every verified atom carries T or F.
Respects : (ℕ → Bool) → (ℕ → V) → Set
Respects m v = (n : ℕ) → m n ≡ true → ¬ (v n ≡ Z)

-- A LAW UNDER A MARKING: T on every valuation that respects the marking.
Law : (ℕ → Bool) → Fm → Set
Law m φ = (v : ℕ → V) → Respects m v → evalF v φ ≡ T

-- A classical law.
CLaw : Fm → Set
CLaw φ = (b : ℕ → Bool) → cval b φ ≡ true

allVerified noneVerified : ℕ → Bool
allVerified _ = true
noneVerified _ = false

-- The classical bit of a value that carries no mark.
bitOf : V → Bool
bitOf T = true
bitOf F = false
bitOf Z = false

emb-bitOf : (x : V) → ¬ (x ≡ Z) → x ≡ emb (bitOf x)
emb-bitOf T _ = refl
emb-bitOf F _ = refl
emb-bitOf Z h = ⊥-elim (h refl)

emb-ne-Z : (a : Bool) → ¬ (emb a ≡ Z)
emb-ne-Z true = diff T Z refl
emb-ne-Z false = diff F Z refl

-- 1. The verified layer is classical logic.
law-all-iff-classical : (φ : Fm) → Law allVerified φ ↔ CLaw φ
law-all-iff-classical φ = mk↔ fwd bwd
  where
  fwd : Law allVerified φ → CLaw φ
  fwd h b = emb-T (cval b φ) (trans (sym (evalF-agrees b φ)) (h (λ n → emb (b n)) (λ n _ → emb-ne-Z (b n))))
  bwd : CLaw φ → Law allVerified φ
  bwd h v hr = trans (evalF-congr (λ n → emb-bitOf (v n) (hr n refl)) φ)
                 (trans (evalF-agrees (λ n → bitOf (v n)) φ) (cong emb (h (λ n → bitOf (v n)))))

-- 2. Verification never loses a law.
law-weaken : (m m' : ℕ → Bool) → ((n : ℕ) → m n ≡ true → m' n ≡ true) → (φ : Fm) → Law m φ → Law m' φ
law-weaken m m' hm φ h v hr = h v (λ n hn → hr n (hm n hn))

-- 3. Every ZTL law implies its classical counterpart.
law-implies-classical : (m : ℕ → Bool) (φ : Fm) → Law m φ → CLaw φ
law-implies-classical m φ h = to (law-all-iff-classical φ) (law-weaken m allVerified (λ _ _ → refl) φ h)

lnc : Fm
lnc = neg (conj (atom 0) (neg (atom 0)))

-- 4. The new layer is not empty: non-contradiction is a law with NO atom verified.
lnc-none : Law noneVerified lnc
lnc-none v _ = no-contradiction (v 0)

-- 5. The new layer is not a copy of the old: p → p splits.
identity-splits : Law allVerified (imp (atom 0) (atom 0)) × ¬ Law noneVerified (imp (atom 0) (atom 0))
identity-splits = from (law-all-iff-classical (imp (atom 0) (atom 0))) (fst not-conversely) ,
                  (λ h → diff F T refl (h (λ _ → Z) (λ n ())))

layers-differ : ¬ ((φ : Fm) → Law noneVerified φ ↔ Law allVerified φ)
layers-differ h = snd identity-splits (from (h (imp (atom 0) (atom 0))) (fst identity-splits))

proper-conservative-extension :
  ((φ : Fm) → Law allVerified φ ↔ CLaw φ) ×
  ((m : ℕ → Bool) (φ : Fm) → Law m φ → CLaw φ) ×
  Law noneVerified lnc ×
  ¬ ((φ : Fm) → Law noneVerified φ ↔ Law allVerified φ)
proper-conservative-extension = law-all-iff-classical , law-implies-classical , lnc-none , layers-differ

-- Strictly more laws.
strictly-more-laws :
  ((φ : Fm) → CLaw φ → Law allVerified φ) ×
  Σ (ℕ → Bool) (λ m → Σ Fm (λ φ → Law m φ × (m 0 ≡ false) × (φ ≡ lnc)))
strictly-more-laws = (λ φ → from (law-all-iff-classical φ)) , noneVerified , lnc , lnc-none , refl , refl
