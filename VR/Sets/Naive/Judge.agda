{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Judge — Stage N8: the VERDICT register — ZTL dispositions over COMPLETIONS (decided two-valued oracles
-- agreeing with every grounded cell). "x ⊆ x for all x" and "A is empty" by definition: NOT earned but EARNED IF
-- STABLE; "A is empty" by the atom D∈A: OPEN. A completion of the infinite universe needs excluded middle — an
-- explicit HYPOTHESIS (LEM below), never an axiom. Twin of ../VR/VRCycle/VR/SetsNaive/Judge.lean.
module VR.Sets.Naive.Judge where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D; Empt)
open import VR.Sets.Naive.Strength
open import VR.Sets.Naive.Leak

-- Excluded middle as a hypothesis (the classical floor).
LEM : Set₁
LEM = (P : Set) → P ⊎ ¬ P

-- Reading of a formula under a two-valued membership oracle o.
data Rd (o : Tm → Tm → Set) : Bool → Fm → Set where
  top : Rd o true top
  memT : {a b : Tm} → o a b → Rd o true (mem a b)
  memF : {a b : Tm} → ¬ o a b → Rd o false (mem a b)
  negT : {φ : Fm} → Rd o false φ → Rd o true (neg φ)
  negF : {φ : Fm} → Rd o true φ → Rd o false (neg φ)
  andT : {φ ψ : Fm} → Rd o true φ → Rd o true ψ → Rd o true (and φ ψ)
  andFl : {φ ψ : Fm} → Rd o false φ → Rd o false (and φ ψ)
  andFr : {φ ψ : Fm} → Rd o false ψ → Rd o false (and φ ψ)
  allT : {φ : Fm} → ((c : Tm) → Cl c → Rd o true (inst φ c)) → Rd o true (all φ)
  allF : {φ : Fm} (c : Tm) → Cl c → Rd o false (inst φ c) → Rd o false (all φ)

-- A completion: a DECIDED two-valued oracle agreeing with every grounded cell.
record Completion : Set₁ where
  field
    o : Tm → Tm → Set
    dec : (a b : Tm) → o a b ⊎ ¬ o a b
    agreeT : {a b : Tm} → Val true (mem a b) → o a b
    agreeF : {a b : Tm} → Val false (mem a b) → ¬ o a b
open Completion public

StableT StableF : Fm → Set₁
StableT φ = (M : Completion) → Rd (o M) true φ
StableF φ = (M : Completion) → Rd (o M) false φ

-- Given excluded middle, the lfp's own T-cells form a completion.
lfpC : LEM → Completion
lfpC lem = record { o = λ a b → Val true (mem a b) ; dec = λ _ _ → lem _ ; agreeT = λ h → h ; agreeF = λ h h' → consistent h h' }

-- The two registers agree where both speak.
val-rd : (M : Completion) {b : Bool} {φ : Fm} → Val b φ → Rd (o M) b φ
val-rd M top = top
val-rd M (memT h) = memT (agreeT M (memT h))
val-rd M (memF h) = memF (agreeF M (memF h))
val-rd M (negT h) = negT (val-rd M h)
val-rd M (negF h) = negF (val-rd M h)
val-rd M (andT h1 h2) = andT (val-rd M h1) (val-rd M h2)
val-rd M (andFl h) = andFl (val-rd M h)
val-rd M (andFr h) = andFr (val-rd M h)
val-rd M (allT f) = allT (λ c hc → val-rd M (f c hc))
val-rd M (allF c hc h) = allF c hc (val-rd M h)

-- EARNED ⇒ EARNED IF STABLE; REFUTED ⇒ REFUTED IF STABLE.
earned-stable : {φ : Fm} → Val true φ → StableT φ
earned-stable h M = val-rd M h

refuted-stable : {φ : Fm} → Val false φ → StableF φ
refuted-stable h M = val-rd M h

-- Material implication p → q := ¬(p ∧ ¬q).
imp : Fm → Fm → Fm
imp φ ψ = neg (and φ (neg ψ))

-- Under a decided oracle p → p reads TRUE at every atom.
rd-self-imp : (M : Completion) (a b : Tm) → Rd (o M) true (imp (mem a b) (mem a b))
rd-self-imp M a b with dec M a b
... | inl h = negT (andFr (negF (memT h)))
... | inr h = negT (andFl (memF h))

------------------------------------------------------------------------
-- "Every set is a subset of itself"

subsetRefl : Fm
subsetRefl = all (all (imp (mem x0 (var 1)) (mem x0 (var 1))))

-- Not earned: the instance at the dirty probe D withholds the T.
subsetRefl-not-earned : ¬ Val true subsetRefl
subsetRefl-not-earned (allT f) with f D D-closed
... | allT f2 with f2 E refl
...   | negT (andFl h5) = D-no-value E false h5
...   | negT (andFr (negF h6)) = D-no-value E true h6

subsetRefl-inst : (x z : Tm) → Cl x → inst (imp (mem x0 x) (mem x0 x)) z ≡ imp (mem z x) (mem z x)
subsetRefl-inst x z hx = cong (λ y → imp (mem z y) (mem z y)) (Cl-subst hx 0 z)

subsetRefl-outer : (x : Tm) → Cl x → inst (all (imp (mem x0 (var 1)) (mem x0 (var 1)))) x ≡ all (imp (mem x0 x) (mem x0 x))
subsetRefl-outer x hx = refl

-- … but EARNED IF STABLE: under every completion each instance is p → p.
subsetRefl-stable : StableT subsetRefl
subsetRefl-stable M = allT (λ x hx → subst (Rd (o M) true) (sym (subsetRefl-outer x hx))
  (allT (λ z _ → subst (Rd (o M) true) (sym (subsetRefl-inst x z hx)) (rd-self-imp M z x))))

------------------------------------------------------------------------
-- "A is empty", two spellings

A-empty-def A-empty-atom : Fm
A-empty-def = all (imp (mem x0 Empt) (mem x0 Empt))   -- by the definition of A
A-empty-atom = all (neg (mem x0 A))                    -- by the atom

A-empty-atom-inst : (c : Tm) → inst (neg (mem x0 A)) c ≡ neg (mem c A)
A-empty-atom-inst c = refl

-- By definition: not earned (D∈Empt is dirty) …
A-empty-def-not-earned : ¬ Val true A-empty-def
A-empty-def-not-earned (allT f) with f D D-closed
... | negT (andFl h3) = Empt-dirty-at-D false h3
... | negT (andFr (negF h4)) = Empt-dirty-at-D true h4

-- … but EARNED IF STABLE.
A-empty-def-stable : StableT A-empty-def
A-empty-def-stable M = allT (λ c _ → rd-self-imp M c Empt)

-- Given excluded middle, a completion reading the dirty cell D∈A as TRUE.
DinA : LEM → Completion
DinA lem = record { o = λ a b → Val true (mem a b) ⊎ ((a ≡ D) × (b ≡ A)) ; dec = λ _ _ → lem _ ; agreeT = inl ; agreeF = aF }
  where
  aF : {a b : Tm} → Val false (mem a b) → ¬ (Val true (mem a b) ⊎ ((a ≡ D) × (b ≡ A)))
  aF h (inl h') = consistent h h'
  aF h (inr (refl , refl)) = A-dirty-at-D false h

-- BY THE ATOM THE SAME CLAIM IS OPEN: one completion reads it true, another false.
A-empty-atom-open : (lem : LEM) → Rd (o (lfpC lem)) true A-empty-atom × Rd (o (DinA lem)) false A-empty-atom
A-empty-atom-open lem = allT (λ c _ → negT (memF (A-no-member c))) , allF D D-closed (negF (memT (inr (refl , refl))))

-- THE CUT CANNOT BE REMOVED: no oracle respects comprehension at every cell (Russell).
no-comprehension-completion : (o : Tm → Tm → Set) → ((a : Tm) (φ : Fm) → o a (abs φ) ↔ Rd o true (inst φ a)) → ⊥
no-comprehension-completion o h = hn (from hR (negT (memF hn)))
  where
  hR : o R R ↔ Rd o true (neg (mem R R))
  hR = h R (neg (mem x0 x0))
  to' : Rd o true (neg (mem R R)) → ¬ o R R
  to' (negT (memF hr)) = hr
  hn : ¬ o R R
  hn hr = to' (to hR hr) hr
