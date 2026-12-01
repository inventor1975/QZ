-- VR.Prelude.Pred — a family of elements as a predicate (Lean: VRCycle.Set α := α → Prop), and the unique-existence
-- form. Twin of ../VR/VRCycle/VR/Prelude/Set.lean and Prelude/Logic.lean. ("Set" is Agda's universe, hence Pred.)
-- Membership is application, so every Lean `Iff.rfl` here is the identity.
module VR.Prelude.Pred where

open import Prelude.Base

Pred : Set → Set₁
Pred A = A → Set

module _ {A : Set} where

  setOf : (A → Set) → Pred A
  setOf p = p

  _∈ₛ_ : A → Pred A → Set
  a ∈ₛ s = s a

  univ : Pred A
  univ _ = ⊤

  ∅ₛ : Pred A
  ∅ₛ _ = ⊥

  _⊆_ : Pred A → Pred A → Set
  s ⊆ t = {a : A} → a ∈ₛ s → a ∈ₛ t

  _∪_ _∩_ : Pred A → Pred A → Pred A
  (s ∪ t) a = a ∈ₛ s ⊎ a ∈ₛ t
  (s ∩ t) a = a ∈ₛ s × a ∈ₛ t

  ⟦_⟧ : A → Pred A
  ⟦ b ⟧ a = a ≡ b

  insert : A → Pred A → Pred A
  insert b s a = (a ≡ b) ⊎ a ∈ₛ s

  Nonempty : Pred A → Set
  Nonempty s = Σ A (λ a → a ∈ₛ s)

  mem-setOf : {a : A} {p : A → Set} → (a ∈ₛ setOf p) ↔ p a
  mem-setOf = mk↔ (λ h → h) (λ h → h)

  mem-univ : (a : A) → a ∈ₛ univ
  mem-univ a = tt

  not-mem-empty : (a : A) → ¬ (a ∈ₛ ∅ₛ)
  not-mem-empty a h = h

  mem-union : {a : A} {s t : Pred A} → (a ∈ₛ (s ∪ t)) ↔ (a ∈ₛ s ⊎ a ∈ₛ t)
  mem-union = mk↔ (λ h → h) (λ h → h)

  mem-inter : {a : A} {s t : Pred A} → (a ∈ₛ (s ∩ t)) ↔ (a ∈ₛ s × a ∈ₛ t)
  mem-inter = mk↔ (λ h → h) (λ h → h)

  mem-singleton-iff : {a b : A} → (a ∈ₛ ⟦ b ⟧) ↔ (a ≡ b)
  mem-singleton-iff = mk↔ (λ h → h) (λ h → h)

  mem-singleton : (a : A) → a ∈ₛ ⟦ a ⟧
  mem-singleton a = refl

  mem-insert-iff : {a b : A} {s : Pred A} → (a ∈ₛ insert b s) ↔ ((a ≡ b) ⊎ a ∈ₛ s)
  mem-insert-iff = mk↔ (λ h → h) (λ h → h)

  subset-refl : (s : Pred A) → s ⊆ s
  subset-refl s h = h

  subset-trans : {s t u : Pred A} → s ⊆ t → t ⊆ u → s ⊆ u
  subset-trans h₁ h₂ h = h₂ (h₁ h)

  subset-univ : (s : Pred A) → s ⊆ univ
  subset-univ s _ = tt

  empty-subset : (s : Pred A) → ∅ₛ ⊆ s
  empty-subset s ()

  subset-union-left : (s t : Pred A) → s ⊆ (s ∪ t)
  subset-union-left s t h = inl h

  subset-union-right : (s t : Pred A) → t ⊆ (s ∪ t)
  subset-union-right s t h = inr h

  union-subset : {s t u : Pred A} → s ⊆ u → t ⊆ u → (s ∪ t) ⊆ u
  union-subset h₁ h₂ (inl h) = h₁ h
  union-subset h₁ h₂ (inr h) = h₂ h

image : {A B : Set} → (A → B) → Pred A → Pred B
image f s b = Σ _ (λ a → s a × f a ≡ b)

preimage : {A B : Set} → (A → B) → Pred B → Pred A
preimage f t a = t (f a)

mem-image : {A B : Set} {f : A → B} {s : Pred A} {b : B} → (b ∈ₛ image f s) ↔ Σ A (λ a → a ∈ₛ s × f a ≡ b)
mem-image = mk↔ (λ h → h) (λ h → h)

mem-image-of-mem : {A B : Set} (f : A → B) {s : Pred A} {a : A} → a ∈ₛ s → f a ∈ₛ image f s
mem-image-of-mem f {a = a} h = a , h , refl

image-subset : {A B : Set} (f : A → B) {s t : Pred A} → s ⊆ t → image f s ⊆ image f t
image-subset f h (a , ha , e) = a , h ha , e

mem-preimage : {A B : Set} {f : A → B} {t : Pred B} {a : A} → (a ∈ₛ preimage f t) ↔ (f a ∈ₛ t)
mem-preimage = mk↔ (λ h → h) (λ h → h)

-- ∃! (Prelude/Logic.lean)
ExistsUnique : {A : Set} → (A → Set) → Set
ExistsUnique {A} p = Σ A (λ x → p x × ((y : A) → p y → y ≡ x))
