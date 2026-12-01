-- Prelude.Decide — our own `decide`: a proposition with a Dec instance is proved by running the decision. Lean's
-- `decide` evaluates a Decidable instance in the kernel; here instance search assembles the Dec, and the implicit
-- argument So (isYes d) is ⊤ exactly when the decision says yes — then Agda fills it by itself, and `decide` returns the
-- witness. A wrong claim does not type-check (the implicit is ⊥). Nothing is trusted beyond the type checker: the
-- proof is the computed witness. Instances here: ⊤, ⊥, ×, ⊎, →, ↔, and ≡ / ≤ on Bool and ℕ; finite quantifiers over
-- Bool. Domain types (V) add their own instances next to their definition (ZTL.Decide).
module Prelude.Decide where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s)

So : Bool → Set
So true = ⊤
So false = ⊥

isYes : {A : Set} → Dec A → Bool
isYes (yes _) = true
isYes (no _) = false

toWitness : {A : Set} (d : Dec A) → So (isYes d) → A
toWitness (yes a) _ = a
toWitness (no _) ()

-- THE TACTIC. Usage: `claim = decide`.
decide : {A : Set} {{d : Dec A}} {_ : So (isYes d)} → A
decide {{d}} {t} = toWitness d t

-- For a claim the decision refutes: `¬claim = refute`.
isNo : {A : Set} → Dec A → Bool
isNo (yes _) = false
isNo (no _) = true

refute : {A : Set} {{d : Dec A}} {_ : So (isNo d)} → ¬ A
refute {{yes _}} {()}
refute {{no na}} = na

------------------------------------------------------------------------
-- Connectives

dec-× : {A B : Set} → Dec A → Dec B → Dec (A × B)
dec-× (yes a) (yes b) = yes (a , b)
dec-× (yes _) (no nb) = no (λ p → nb (snd p))
dec-× (no na) _ = no (λ p → na (fst p))

dec-⊎ : {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
dec-⊎ (yes a) _ = yes (inl a)
dec-⊎ (no _) (yes b) = yes (inr b)
dec-⊎ (no na) (no nb) = no λ { (inl a) → na a ; (inr b) → nb b }

dec-→ : {A B : Set} → Dec A → Dec B → Dec (A → B)
dec-→ _ (yes b) = yes (λ _ → b)
dec-→ (yes a) (no nb) = no (λ f → nb (f a))
dec-→ (no na) (no _) = yes (λ a → ⊥-elim (na a))

dec-↔ : {A B : Set} → Dec A → Dec B → Dec (A ↔ B)
dec-↔ da db with dec-→ da db | dec-→ db da
... | yes f | yes g = yes (mk↔ f g)
... | no nf | _ = no (λ e → nf (to e))
... | yes _ | no ng = no (λ e → ng (from e))

_≟B_ : (a b : Bool) → Dec (a ≡ b)
true ≟B true = yes refl
true ≟B false = no (λ ())
false ≟B true = no (λ ())
false ≟B false = yes refl

_≤?_ : (m n : ℕ) → Dec (m ≤ n)
zero ≤? n = yes z≤n
suc m ≤? zero = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no np = no (λ { (s≤s p) → np p })

dec-∀B : {P : Bool → Set} → Dec (P true) → Dec (P false) → Dec ((b : Bool) → P b)
dec-∀B (yes pt) (yes pf) = yes λ { true → pt ; false → pf }
dec-∀B (no n) _ = no (λ h → n (h true))
dec-∀B (yes _) (no n) = no (λ h → n (h false))

dec-∃B : {P : Bool → Set} → Dec (P true) → Dec (P false) → Dec (Σ Bool P)
dec-∃B (yes pt) _ = yes (true , pt)
dec-∃B (no _) (yes pf) = yes (false , pf)
dec-∃B (no nt) (no nf) = no λ { (true , p) → nt p ; (false , p) → nf p }

instance
  i-⊤ : Dec ⊤
  i-⊤ = yes _

  i-⊥ : Dec ⊥
  i-⊥ = no (λ x → x)

  i-× : {A B : Set} {{_ : Dec A}} {{_ : Dec B}} → Dec (A × B)
  i-× {{da}} {{db}} = dec-× da db

  i-⊎ : {A B : Set} {{_ : Dec A}} {{_ : Dec B}} → Dec (A ⊎ B)
  i-⊎ {{da}} {{db}} = dec-⊎ da db

  i-→ : {A B : Set} {{_ : Dec A}} {{_ : Dec B}} → Dec (A → B)
  i-→ {{da}} {{db}} = dec-→ da db

  i-↔ : {A B : Set} {{_ : Dec A}} {{_ : Dec B}} → Dec (A ↔ B)
  i-↔ {{da}} {{db}} = dec-↔ da db

  i-≡B : {a b : Bool} → Dec (a ≡ b)
  i-≡B {a} {b} = a ≟B b

  i-≡ℕ : {m n : ℕ} → Dec (m ≡ n)
  i-≡ℕ {m} {n} = m ≟ℕ n

  i-≤ℕ : {m n : ℕ} → Dec (m ≤ n)
  i-≤ℕ {m} {n} = m ≤? n

  i-∀B : {P : Bool → Set} {{_ : Dec (P true)}} {{_ : Dec (P false)}} → Dec ((b : Bool) → P b)
  i-∀B {{dt}} {{df}} = dec-∀B dt df

  i-∃B : {P : Bool → Set} {{_ : Dec (P true)}} {{_ : Dec (P false)}} → Dec (Σ Bool P)
  i-∃B {{dt}} {{df}} = dec-∃B dt df

-- When a ∀ over Bool (or V) has a body that does not depend on the variable, it is also a plain arrow Bool → B, and
-- both the quantifier and the arrow instance match. The arrow is marked INCOHERENT, so the quantifier is chosen (there
-- is no Dec Bool for the arrow to use). Harmless for proofs: any Dec gives a correct witness.
{-# INCOHERENT i-→ #-}
