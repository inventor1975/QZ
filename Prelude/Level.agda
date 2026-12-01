-- Prelude.Level — level-polymorphic connectives, for VR.Sets.Op (operational sets of any universe).
-- Base keeps its Set-level Σ / × / ⊎ / ↔ (everything before SetsOp lives in Set); here are their twins at
-- every level, with the subscript ℓ. WHY NEEDED: Lean's Prop is impredicative — a proposition quantifying
-- over all relations or all sets is still a Prop. Agda is predicative: such a statement climbs a universe.
-- SetsOp is the first place where that climb is load-bearing (see VR/Sets/Op/Pointed.agda, Power.agda).
module Prelude.Level where

open import Prelude.Base using (Level; lzero; lsuc; _⊔_; _≡_; refl; Bool; true; false; ℕ; zero; suc) public

data ⊥ℓ {ℓ : Level} : Set ℓ where

⊥ℓ-elim : {a b : Level} {A : Set b} → ⊥ℓ {a} → A
⊥ℓ-elim ()

¬ℓ_ : {ℓ : Level} → Set ℓ → Set ℓ
¬ℓ_ {ℓ} A = A → ⊥ℓ {ℓ}

record ⊤ℓ {ℓ : Level} : Set ℓ where
  constructor ttℓ

infixr 4 _,_
record Σℓ {a b : Level} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σℓ public

infixr 2 _×ℓ_
_×ℓ_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
A ×ℓ B = Σℓ A (λ _ → B)

infixr 1 _⊎ℓ_
data _⊎ℓ_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inl : A → A ⊎ℓ B
  inr : B → A ⊎ℓ B

infix 0 _↔ℓ_
record _↔ℓ_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor mk↔ℓ
  field
    to : A → B
    from : B → A
open _↔ℓ_ public

↔ℓ-trans : {a b c : Level} {A : Set a} {B : Set b} {C : Set c} → A ↔ℓ B → B ↔ℓ C → A ↔ℓ C
↔ℓ-trans f g = mk↔ℓ (λ x → to g (to f x)) (λ x → from f (from g x))

↔ℓ-sym : {a b : Level} {A : Set a} {B : Set b} → A ↔ℓ B → B ↔ℓ A
↔ℓ-sym f = mk↔ℓ (from f) (to f)

data Maybeℓ {ℓ : Level} (A : Set ℓ) : Set ℓ where
  nothing : Maybeℓ A
  just : A → Maybeℓ A

record Liftℓ {a : Level} (b : Level) (A : Set a) : Set (a ⊔ b) where
  constructor liftℓ
  field lowerℓ : A
open Liftℓ public

-- Accessibility: every descent along R from x terminates (well-foundedness at x, no axiom).
data Acc {a r : Level} {A : Set a} (R : A → A → Set r) (x : A) : Set (a ⊔ r) where
  acc : ((y : A) → R y x → Acc R y) → Acc R x
