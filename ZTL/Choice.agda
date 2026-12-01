-- ZTL.Choice — the axiom of choice read in ZTL: EARNED IF STABLE against EARNED, and where they meet. (2026-11-25)
-- The third twin in the series ZReplace (propext) / ZTL.Quot (Quot.sound). Lean neighbours: ../ZTL/lean/ZChoiceRead.lean,
-- ../ZTL/lean/ZRead.lean (stableT / stableF / selfEq_stable).
--
-- THE CURATOR'S WORDING (25.11): this is NOT a proof that the axiom of choice exists. It says only that IF a choice
-- were given, it would be correct for classical logic: EARNED IF STABLE / REFUTED IF STABLE are the classical
-- earned / refuted (ZRead's definition: classical truth in every cleaning, one value per atom).
--
-- PROVED here:
--   (b) boundary          IF STABLE ⇔ the claim holds on every pair of uses whose IDENTITY is earned (a ≡ b):
--                          the whole difference from EARNED is the self-identity of the unexhibited pick;
--   (c) verification      once the pick is exhibited (X a singleton), IF STABLE = EARNED;
--   (e) witnesses         with two candidates "both uses are the same" is IF STABLE and not EARNED; "the pick is 0"
--                          is neither EARNED IF STABLE nor REFUTED IF STABLE — OPEN;
--   (d) a rule            from any family of non-empty lists a choice function is given by a rule — no axiom;
--   (g) classical layer   on verified data IF STABLE (classical truth in every cleaning) = EARNED (ZTL's T);
--                          on unverified data self-identity p ↔ p is IF STABLE and NOT EARNED.
-- NOT claimed: the existence of a choice function for a family with no rule — not a formula over atoms; a postulate
-- (Cohen 1963: independent of ZF; Gödel 1938: consistent relative to ZF — cited, not proved).
-- The link to Hilbert's ε-calculus: ZTL.ZEpsilon (its finite semantic face; the epsilon theorems themselves are not here).
module ZTL.Choice where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Classical
open import ZTL.Strength using (bitOf; emb-bitOf)

------------------------------------------------------------------------
-- Picks from a finite list: claims about two uses

-- EARNED: true whatever element each use is read as.
Earned : {A : Set} → List A → (A → A → Bool) → Set
Earned X φ = (a b : _) → a ∈ X → b ∈ X → φ a b ≡ true

-- EARNED IF STABLE: true whenever both uses are read as the same element.
IfStable : {A : Set} → List A → (A → A → Bool) → Set
IfStable X φ = (a : _) → a ∈ X → φ a a ≡ true

RefutedIfStable : {A : Set} → List A → (A → A → Bool) → Set
RefutedIfStable X φ = (a : _) → a ∈ X → φ a a ≡ false

earned-stable : {A : Set} (X : List A) (φ : A → A → Bool) → Earned X φ → IfStable X φ
earned-stable X φ h a ha = h a a ha ha

-- (b) THE BOUNDARY: IF STABLE is exactly "true on every pair of uses whose identity is earned".
stable-iff-identity : {A : Set} (X : List A) (φ : A → A → Bool) →
  IfStable X φ ↔ ((a b : A) → a ∈ X → b ∈ X → a ≡ b → φ a b ≡ true)
stable-iff-identity X φ = mk↔ (λ h a b ha hb e → subst (λ t → φ a t ≡ true) e (h a ha)) (λ h a ha → h a a ha ha refl)

-- (c) VERIFICATION: an exhibited pick (a singleton) turns IF STABLE into EARNED.
in-single : {A : Set} {a c : A} → a ∈ (c ∷ []) → a ≡ c
in-single here = refl
in-single (there ())

verified-stable-earned : {A : Set} (c : A) (φ : A → A → Bool) → IfStable (c ∷ []) φ ↔ Earned (c ∷ []) φ
verified-stable-earned c φ = mk↔ fwd (earned-stable (c ∷ []) φ)
  where
  fwd : IfStable (c ∷ []) φ → Earned (c ∷ []) φ
  fwd h a b ha hb with in-single ha | in-single hb
  ... | refl | refl = h a ha

-- (e) WITNESSES, with two candidates 0 and 1.
two : List ℕ
two = 0 ∷ 1 ∷ []

eqB : ℕ → ℕ → Bool
eqB m n with m ≟ℕ n
... | yes _ = true
... | no _ = false

eqB-refl : (n : ℕ) → eqB n n ≡ true
eqB-refl n with n ≟ℕ n
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

-- "Both uses are the same element": IF STABLE, not EARNED.
same-pick : IfStable two eqB × ¬ Earned two eqB
same-pick = (λ a _ → eqB-refl a) , (λ h → true≢false (sym (h 0 1 here (there here))))

isZero : ℕ → ℕ → Bool
isZero zero _ = true
isZero (suc _) _ = false

-- "The pick is 0": neither EARNED IF STABLE nor REFUTED IF STABLE — OPEN.
which-pick : ¬ IfStable two isZero × ¬ RefutedIfStable two isZero
which-pick = (λ h → true≢false (sym (h 1 (there here)))) , (λ h → true≢false (h 0 here))

-- (d) A RULE: from any family of non-empty lists, a choice function is given — the head of each list. No axiom,
-- whatever the index set (Russell's socks are exactly the case with no such rule).
NonEmpty : {A : Set} → List A → Set
NonEmpty [] = ⊥
NonEmpty (x ∷ xs) = ⊤

headOf : {A : Set} (l : List A) → NonEmpty l → A
headOf (x ∷ xs) _ = x

headOf-mem : {A : Set} (l : List A) (h : NonEmpty l) → headOf l h ∈ l
headOf-mem (x ∷ xs) _ = here

choice-by-rule : {I A : Set} (L : I → List A) → ((i : I) → NonEmpty (L i)) → Σ (I → A) (λ f → (i : I) → f i ∈ L i)
choice-by-rule L h = (λ i → headOf (L i) (h i)) , (λ i → headOf-mem (L i) (h i))

-- (Added 26.11 from ../ZTL/lean/ZChoiceRead.lean, cited by the article "axioms".)
-- The infinite case written out: a choice function for a SEQUENCE of non-empty lists, no axiom.
choice-sequence : {A : Set} (L : ℕ → List A) → ((n : ℕ) → NonEmpty (L n)) → Σ (ℕ → A) (λ f → (n : ℕ) → f n ∈ L n)
choice-sequence L h = choice-by-rule L h

-- The first element of a list, or d for the empty list.
firstOr : {A : Set} → A → List A → A
firstOr d [] = d
firstOr d (a ∷ _) = a

firstOr-mem : {A : Set} (d : A) (L : List A) → ¬ (L ≡ []) → firstOr d L ∈ L
firstOr-mem d [] h = ⊥-elim (h refl)
firstOr-mem d (_ ∷ t) _ = here

-- Finite choice is a theorem: from finitely many non-empty lists a choice function exists, built, not posited.
finite-choice : {A : Set} (d : A) (Ls : List (List A)) → ((L : List A) → L ∈ Ls → ¬ (L ≡ [])) →
                Σ (List A → A) (λ f → (L : List A) → L ∈ Ls → f L ∈ L)
finite-choice d Ls h = firstOr d , (λ L hL → firstOr-mem d L (h L hL))

-- A property of every element is earned of the pick, read anyhow (a sanity check of the encoding).
invariant-earned : {A : Set} (X : List A) (P : A → Bool) → ((a : A) → a ∈ X → P a ≡ true) → Earned X (λ a _ → P a)
invariant-earned X P h a _ ha _ = h a ha

------------------------------------------------------------------------
-- (g) Formulas: IF STABLE is classical truth in every cleaning (ZRead's definition)

-- A cleaning keeps every verified atom and gives a dirty one either value.
Cl : V → Bool → Set
Cl T b = b ≡ true
Cl F b = b ≡ false
Cl Z b = ⊤

cleans : (ℕ → V) → (ℕ → Bool) → Set
cleans v c = (n : ℕ) → Cl (v n) (c n)

-- EARNED IF STABLE / REFUTED IF STABLE: classically true / false in every cleaning.
stableT stableF : (ℕ → V) → Fm → Set
stableT v φ = (c : ℕ → Bool) → cleans v c → cval c φ ≡ true
stableF v φ = (c : ℕ → Bool) → cleans v c → cval c φ ≡ false

Verified : (ℕ → V) → Set
Verified v = (n : ℕ) → ¬ (v n ≡ Z)

cl-bitOf : (x : V) → ¬ (x ≡ Z) → Cl x (bitOf x)
cl-bitOf T _ = refl
cl-bitOf F _ = refl
cl-bitOf Z h = ⊥-elim (h refl)

cl-emb : (x : V) (b : Bool) → ¬ (x ≡ Z) → Cl x b → emb b ≡ x
cl-emb T b _ h = cong emb h
cl-emb F b _ h = cong emb h
cl-emb Z b hz _ = ⊥-elim (hz refl)

-- On verified data, IF STABLE is EARNED: the classical verdict and ZTL's verdict coincide.
verified-stableT-iff : (v : ℕ → V) → Verified v → (φ : Fm) → stableT v φ ↔ (evalF v φ ≡ T)
verified-stableT-iff v hv φ = mk↔ fwd bwd
  where
  c₀ : ℕ → Bool
  c₀ n = bitOf (v n)
  fwd : stableT v φ → evalF v φ ≡ T
  fwd h = trans (evalF-congr (λ n → emb-bitOf (v n) (hv n)) φ) (trans (evalF-agrees c₀ φ) (cong emb (h c₀ (λ n → cl-bitOf (v n) (hv n)))))
  bwd : evalF v φ ≡ T → stableT v φ
  bwd h c hc = emb-T (cval c φ) (trans (sym (evalF-agrees c φ)) (trans (evalF-congr (λ n → cl-emb (v n) (c n) (hv n) (hc n)) φ) h))

-- Self-identity on unverified data: p ↔ p is IF STABLE (classically valid) and NOT EARNED (ZTL: Z ↔ Z is F).
allZ : ℕ → V
allZ _ = Z

==B-refl : (b : Bool) → (b ==B b) ≡ true
==B-refl true = refl
==B-refl false = refl

self-identity-stable : stableT allZ (xnor (atom 0) (atom 0)) × ¬ (evalF allZ (xnor (atom 0) (atom 0)) ≡ T)
self-identity-stable = (λ c _ → ==B-refl (c 0)) , diff F T refl
