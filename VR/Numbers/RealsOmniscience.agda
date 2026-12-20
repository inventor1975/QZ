-- VR.Numbers.RealsOmniscience — the zero test on VR's reals is an omniscience principle (curator 2026-12-16). Twin of
-- ../VR/VRCycle/VR/Numbers/RealsOmniscience.lean. A branch α (the top row of the square) names the real x α: ε_j at the
-- first j ≤ n with α j = true, 0 while there is none. x α ≈ 0 iff α is all zeros; 0 < x α finds a 1 (bounded search).
-- Hence a zero test gives WLPO and a sign test gives LPO. Not claimed: that the tests are refuted — only what they cost.
-- --safe --without-K, no postulates.
module VR.Numbers.RealsOmniscience where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Continuum.Branch using (Branch)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

nj : {j : ℕ} → nothing ≡ just j → ⊥
nj ()

le-total : (a b : ℕ) → (a ≤ b) ⊎ (b ≤ a)
le-total zero b = inl z≤n
le-total (suc a) zero = inr z≤n
le-total (suc a) (suc b) with le-total a b
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

-- The first 1 of the row up to n, if any.
pick : Bool → ℕ → Maybe ℕ
pick true n = just n
pick false n = nothing

step : Maybe ℕ → Bool → ℕ → Maybe ℕ
step (just j) b n = just j
step nothing b n = pick b n

hit : Branch → ℕ → Maybe ℕ
hit α zero = pick (α zero) zero
hit α (suc n) = step (hit α n) (α (suc n)) (suc n)

hit-succ-some : {α : Branch} {n j : ℕ} → hit α n ≡ just j → hit α (suc n) ≡ just j
hit-succ-some h rewrite h = refl

hit-mono : {α : Branch} {n j : ℕ} → hit α n ≡ just j → {m : ℕ} → n ≤ m → hit α m ≡ just j
hit-mono {α} {.zero} {j} h {zero} z≤n = h
hit-mono {α} {n} {j} h {suc m} hm with ≤-split hm
... | inl refl = h
... | inr (s≤s h') = hit-succ-some {α} {m} (hit-mono {α} {n} h h')

hit-spec : (α : Branch) (n j : ℕ) → hit α n ≡ just j → (α j ≡ true) × (j ≤ n)
hit-spec α zero j h with α zero in e
... | true with just-inj h
...   | refl = e , z≤n
hit-spec α zero j h | false = ⊥-elim (nj h)
hit-spec α (suc n) j h with hit α n in e1
... | just j' with just-inj h
...   | refl = fst (hit-spec α n j' e1) , ≤-trans (snd (hit-spec α n j' e1)) ≤-suc
hit-spec α (suc n) j h | nothing with α (suc n) in e2
...   | true with just-inj h
...     | refl = e2 , ≤-refl
hit-spec α (suc n) j h | nothing | false = ⊥-elim (nj h)

hit-at-true : {α : Branch} {j : ℕ} → α j ≡ true → Σ ℕ (λ j' → hit α j ≡ just j')
hit-at-true {α} {zero} ha rewrite ha = zero , refl
hit-at-true {α} {suc i} ha with hit α i
... | just j' = j' , refl
... | nothing rewrite ha = suc i , refl

hit-none-false : {α : Branch} {m j : ℕ} → hit α m ≡ nothing → α j ≡ true → j ≤ m → ⊥
hit-none-false {α} {m} {j} hm ha hj with hit-at-true {α} {j} ha
... | j' , h = nj (trans (sym hm) (hit-mono {α} {j} h hj))

hit-unique : {α : Branch} {m n j j' : ℕ} → hit α m ≡ just j → hit α n ≡ just j' → j ≡ j'
hit-unique {α} {m} {n} h h' = just-inj (trans (sym (hit-mono {α} {m} h (≤-+-r m n))) (hit-mono {α} {n} h' (≤-+-l m n)))

hit-none-of-all : {α : Branch} → ((n : ℕ) → α n ≡ false) → (n : ℕ) → hit α n ≡ nothing
hit-none-of-all h zero rewrite h zero = refl
hit-none-of-all h (suc n) rewrite hit-none-of-all h n | h (suc n) = refl

-- The value read off the first 1.
val : Maybe ℕ → QExpr
val (just j) = qeps j
val nothing = qzero

close-zero-eps : {j k : ℕ} → k ≤ j → qclose qzero (qeps j) (qeps k)
close-zero-eps {j} {k} h =
  lin env ((pzero , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pzero ⊟ q₀) q₁ (qeps-nonneg j , qeps-nonneg k , tt) refl ,
  lin env ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 (⊟ q₁) (pzero ⊟ q₀) (rc-qeps-anti h , tt) refl
  where
  env : ℕ → QExpr
  env = envR (qeps j ∷ qeps k ∷ [])

k-le-of-none-some : {α : Branch} {m n j k : ℕ} → hit α m ≡ nothing → hit α n ≡ just j → k ≤ m → k ≤ j
k-le-of-none-some {α} {m} {n} {j} {k} hm hn hk with le-total j m
... | inl hjm = ⊥-elim (hit-none-false hm (fst (hit-spec α n j hn)) hjm)
... | inr hmj = ≤-trans hk hmj

cauchy-aux : (α : Branch) (k m n : ℕ) → k ≤ m → k ≤ n → (a b : Maybe ℕ) → hit α m ≡ a → hit α n ≡ b →
  qclose (val a) (val b) (qeps k)
cauchy-aux α k m n hm hn nothing nothing e1 e2 = qclose-refl qzero (qeps k) (qeps-nonneg k)
cauchy-aux α k m n hm hn nothing (just j) e1 e2 = close-zero-eps (k-le-of-none-some {α} {m} {n} {j} {k} e1 e2 hm)
cauchy-aux α k m n hm hn (just j) nothing e1 e2 =
  qclose-symm qzero (qeps j) (qeps k) (close-zero-eps (k-le-of-none-some {α} {n} {m} {j} {k} e2 e1 hn))
cauchy-aux α k m n hm hn (just j) (just j') e1 e2 with hit-unique {α} {m} {n} e1 e2
... | refl = qclose-refl (qeps j) (qeps k) (qeps-nonneg k)

-- The real named by the row.
xr : Branch → RExpr
xr α = rexpr (λ n → val (hit α n))
  (λ k → k , λ m n hm hn → cauchy-aux α k m n hm hn (hit α m) (hit α n) refl refl)

not-le-zero : (k : ℕ) → qle (qeps k) qzero → ⊥
not-le-zero k h = snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k)) h

-- An upper bound x α ≤ 0 kills every 1 of the row.
xr-upper-kills : {α : Branch} →
  ((k : ℕ) → Σ ℕ (λ N → (n : ℕ) → N ≤ n → qle (qsub (val (hit α n)) qzero) (qeps k))) → (j : ℕ) → α j ≡ false
xr-upper-kills {α} h j with α j in ej
... | false = refl
... | true = ⊥-elim (not-le-zero (suc j) hle)
  where
  N = fst (h (suc j))
  j' = fst (hit-at-true {α} {j} ej)
  hh = snd (hit-at-true {α} {j} ej)
  e = cong val (hit-mono {α} {j} hh (≤-+-l N j))
  hb : qle (qsub (qeps j') qzero) (qeps (suc j))
  hb = subst (λ q → qle (qsub q qzero) (qeps (suc j))) e (snd (h (suc j)) (N + j) (≤-+-r N j))
  hle : qle (qeps (suc j)) qzero
  hle = lin (envR (qeps j' ∷ qeps j ∷ qeps (suc j) ∷ []))
    ((q₀ ⊟ pzero , q₂) ∷ (q₁ , q₀) ∷ (q₂ ⊞ q₂ , q₁) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₂ pzero
    (hb , rc-qeps-anti (snd (hit-spec α j j' hh)) , qle-of-qEq (qadd (qeps (suc j)) (qeps (suc j))) (qeps j) (qeps-succ-add j) , tt)
    refl

-- The top row: x α ≈ 0 iff the row is all zeros.
xr-zero-to : {α : Branch} → rEq (xr α) rzero → (n : ℕ) → α n ≡ false
xr-zero-to {α} h = xr-upper-kills {α} (λ k → fst (h k) , λ n hn → fst (snd (h k) n hn))

xr-zero-from : {α : Branch} → ((n : ℕ) → α n ≡ false) → rEq (xr α) rzero
xr-zero-from {α} h k = 0 , λ n _ →
  subst (λ q → qclose q qzero (qeps k)) (sym (cong val (hit-none-of-all h n))) (qclose-refl qzero (qeps k) (qeps-nonneg k))

pos-aux : (α : Branch) (N k : ℕ) (m : Maybe ℕ) → hit α N ≡ m → qle (qeps k) (qsub (val m) qzero) →
  Σ ℕ (λ n → α n ≡ true)
pos-aux α N k (just j) e _ = j , fst (hit-spec α N j e)
pos-aux α N k nothing e hb = ⊥-elim (not-le-zero k
  (lin (envR (qeps k ∷ [])) ((q₀ , pzero ⊟ pzero) ∷ []) (1 ∷ []) 0 0 q₀ pzero (hb , tt) refl))

-- 0 < x α finds a 1 in the row (a bounded search, an act).
xr-pos-found : {α : Branch} → rlt rzero (xr α) → Σ ℕ (λ n → α n ≡ true)
xr-pos-found {α} (k , N , hN) = pos-aux α N k (hit α N) refl (hN N ≤-refl)

-- A zero test on the reals decides every branch's top row: WLPO.
wlpo-of-zero-test : ((x : RExpr) → rEq x rzero ⊎ ¬ rEq x rzero) → (α : Branch) →
  ((n : ℕ) → α n ≡ false) ⊎ ¬ ((n : ℕ) → α n ≡ false)
wlpo-of-zero-test D α with D (xr α)
... | inl h = inl (xr-zero-to {α} h)
... | inr h = inr (λ hall → h (xr-zero-from {α} hall))

-- A sign test on the reals finds the 1 or proves there is none: LPO.
lpo-of-sign-test : ((x : RExpr) → rlt rzero x ⊎ rle x rzero) → (α : Branch) →
  ((n : ℕ) → α n ≡ false) ⊎ Σ ℕ (λ n → α n ≡ true)
lpo-of-sign-test D α with D (xr α)
... | inl h = inr (xr-pos-found {α} h)
... | inr h = inl (xr-upper-kills {α} h)
