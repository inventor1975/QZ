-- VR.Sets.Naive.Passport — Stage N3: the PASSPORT of a dirty cell. Twin of ../VR/VRCycle/VR/SetsNaive/Passport.lean.
--   PARADOX — decided in NO consistent fixed point (Russell, R∈R);
--   UNDERDETERMINED — T in one consistent fixed point and F in another (the truth-teller S∈S): a stipulation is owed.
-- A clean cell is ABSOLUTE: the same value in every consistent fixed point.
module VR.Sets.Naive.Passport where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground

-- A consistent fixed point of the jump: a three-valued model of naive comprehension.
record FixPt : Set₁ where
  field
    P : Bool → Fm → Set
    fix : (b : Bool) (φ : Fm) → P b φ ↔ Jump P b φ
    cons : (b : Bool) (φ : Fm) → P b φ → P (not b) φ → ⊥
open FixPt public

least : FixPt
least = record { P = Val ; fix = val-fix ; cons = λ _ _ h h' → consistent h h' }

-- Clean cells are absolute.
grounded-absolute : {b : Bool} {φ : Fm} → Val b φ → (M : FixPt) → P M b φ × ¬ P M (not b) φ
grounded-absolute {b} {φ} h M = hb , (λ h' → cons M b φ hb h')
  where
  hb : P M b φ
  hb = val-least (P M) (λ b φ hj → from (fix M b φ) hj) h

Paradox : Fm → Set₁
Paradox φ = (M : FixPt) (b : Bool) → ¬ P M b φ

Underdetermined : Fm → Set₁
Underdetermined φ = Σ₁ FixPt (λ M → Lift₁ (P M true φ)) ×₁ Σ₁ FixPt (λ M → Lift₁ (P M false φ))

-- RUSSELL IS A PARADOX: decided in no consistent fixed point.
russell-paradox : Paradox (mem R R)
russell-paradox M true h = cons M true _ h (to (fix M true (neg (mem R R))) (to (fix M true (mem R R)) h))
russell-paradox M false h = cons M false _ h (to (fix M false (neg (mem R R))) (to (fix M false (mem R R)) h))

------------------------------------------------------------------------
-- The truth-teller set: two consistent stipulations

-- The least fixed point of the jump above the seed "S∈S has value s".
data ValS (s : Bool) : Bool → Fm → Set where
  seed : ValS s s (mem S S)
  top : ValS s true top
  memT : {a : Tm} {φ : Fm} → ValS s true (inst φ a) → ValS s true (mem a (abs φ))
  memF : {a : Tm} {φ : Fm} → ValS s false (inst φ a) → ValS s false (mem a (abs φ))
  negT : {φ : Fm} → ValS s false φ → ValS s true (neg φ)
  negF : {φ : Fm} → ValS s true φ → ValS s false (neg φ)
  andT : {φ ψ : Fm} → ValS s true φ → ValS s true ψ → ValS s true (and φ ψ)
  andFl : {φ ψ : Fm} → ValS s false φ → ValS s false (and φ ψ)
  andFr : {φ ψ : Fm} → ValS s false ψ → ValS s false (and φ ψ)
  allT : {φ : Fm} → ((c : Tm) → Cl c → ValS s true (inst φ c)) → ValS s true (all φ)
  allF : {φ : Fm} (c : Tm) → Cl c → ValS s false (inst φ c) → ValS s false (all φ)

-- In the seeded fixed point S∈S can only carry the seeded value.
valS-SS : {s b : Bool} → ValS s b (mem S S) → b ≡ s
valS-SS seed = refl
valS-SS (memT h) = valS-SS h
valS-SS (memF h) = valS-SS h

seedJ : {s : Bool} → Jump (ValS s) s (mem S S)
seedJ {true} = seed
seedJ {false} = seed

fixS-to : {s b : Bool} {φ : Fm} → ValS s b φ → Jump (ValS s) b φ
fixS-to {s} seed = seedJ {s}
fixS-to top = tt
fixS-to (memT h) = h
fixS-to (memF h) = h
fixS-to (negT h) = h
fixS-to (negF h) = h
fixS-to (andT h1 h2) = h1 , h2
fixS-to (andFl h) = inl h
fixS-to (andFr h) = inr h
fixS-to (allT f) = f
fixS-to (allF c hc h) = c , hc , h

fixS-from : (s b : Bool) (φ : Fm) → Jump (ValS s) b φ → ValS s b φ
fixS-from s true top _ = top
fixS-from s false top ()
fixS-from s true (mem a (abs φ)) h = memT h
fixS-from s false (mem a (abs φ)) h = memF h
fixS-from s true (mem _ (var _)) ()
fixS-from s false (mem _ (var _)) ()
fixS-from s true (neg φ) h = negT h
fixS-from s false (neg φ) h = negF h
fixS-from s true (and φ ψ) (h1 , h2) = andT h1 h2
fixS-from s false (and φ ψ) (inl h) = andFl h
fixS-from s false (and φ ψ) (inr h) = andFr h
fixS-from s true (all φ) f = allT f
fixS-from s false (all φ) (c , hc , h) = allF c hc h

valS-fix : (s b : Bool) (φ : Fm) → ValS s b φ ↔ Jump (ValS s) b φ
valS-fix s b φ = mk↔ fixS-to (fixS-from s b φ)

not-fix : (s : Bool) → ¬ (not s ≡ s)
not-fix true ()
not-fix false ()

valS-cons : {s b : Bool} {φ : Fm} → ValS s b φ → ValS s (not b) φ → ⊥
valS-cons {s} seed h' = not-fix s (valS-SS h')
valS-cons top ()
valS-cons (memT h) h' = valS-cons h (fixS-to h')
valS-cons (memF h) h' = valS-cons h (fixS-to h')
valS-cons (negT h) (negF h') = valS-cons h h'
valS-cons (negF h) (negT h') = valS-cons h h'
valS-cons (andT h1 h2) (andFl h') = valS-cons h1 h'
valS-cons (andT h1 h2) (andFr h') = valS-cons h2 h'
valS-cons (andFl h) (andT h' _) = valS-cons h h'
valS-cons (andFr h) (andT _ h') = valS-cons h h'
valS-cons (allT f) (allF c hc h') = valS-cons (f c hc) h'
valS-cons (allF c hc h) (allT f) = valS-cons h (f c hc)

seeded : Bool → FixPt
seeded s = record { P = ValS s ; fix = valS-fix s ; cons = λ _ _ h h' → valS-cons h h' }

-- THE TRUTH-TELLER IS UNDERDETERMINED: T in one consistent model, F in another.
S-underdetermined : Underdetermined (mem S S)
S-underdetermined = (seeded true ,₁ lift₁ seed) ,₁ (seeded false ,₁ lift₁ seed)

-- THE PASSPORT SEPARATES THE TWO DIRTY CELLS: both Z in the grounded register; Russell a paradox, S underdetermined.
passport-separates : ((b : Bool) → ¬ Val b (mem R R)) × ((b : Bool) → ¬ Val b (mem S S))
passport-separates = russell-quarantine , S-quarantine

passport-separates₁ : Paradox (mem R R) ×₁ (Underdetermined (mem S S) ×₁ (Paradox (mem S S) → ⊥))
passport-separates₁ = russell-paradox ,₁ (S-underdetermined ,₁ (λ h → h (seeded true) true seed))
