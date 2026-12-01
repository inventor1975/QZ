-- Prelude.Base — our own minimal base (no stdlib). Flags from qz.agda-lib: --safe --without-K --exact-split.
module Prelude.Base where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_) public

-- Empty, negation, unit
data ⊥ : Set where

⊥-elim : {ℓ : Level} {A : Set ℓ} → ⊥ → A
⊥-elim ()

infix 3 ¬_
¬_ : Set → Set
¬ A = A → ⊥

record ⊤ : Set where
  constructor tt

-- Booleans
data Bool : Set where
  true false : Bool

not : Bool → Bool
not true = false
not false = true

infixr 6 _&&_
_&&_ : Bool → Bool → Bool
true && b = b
false && b = false

infixr 5 _||_
_||_ : Bool → Bool → Bool
true || b = true
false || b = b

_==B_ : Bool → Bool → Bool
true ==B true = true
true ==B false = false
false ==B true = false
false ==B false = true

_!=B_ : Bool → Bool → Bool
a !=B b = not (a ==B b)

infix 0 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- Natural numbers: Agda's builtin Nat (the same data type: zero, suc), so that Agda.Builtin.String (VR.Forms) can be
-- imported — it brings Agda.Builtin.Nat, and NATURAL can be bound only once.
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

-- Equality (level-polymorphic: VR.Sets.Op needs it on vertex types of any universe)
infix 4 _≡_
data _≡_ {ℓ : Level} {A : Set ℓ} (x : A) : A → Set ℓ where
  refl : x ≡ x
{-# BUILTIN EQUALITY _≡_ #-}

sym : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {ℓ : Level} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

cong : {a b : Level} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {a b c : Level} {A : Set a} {B : Set b} {C : Set c} (f : A → B → C) {x x' : A} {y y' : B} → x ≡ x' → y ≡ y' → f x y ≡ f x' y'
cong₂ f refl refl = refl

true≢false : ¬ (true ≡ false)
true≢false ()

-- Sums, pairs, iff
infixr 1 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

infixr 4 _,_
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public

infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

infix 1 _↔_
record _↔_ (A B : Set) : Set where
  constructor mk↔
  field
    to : A → B
    from : B → A
open _↔_ public

-- Decisions
data Dec (A : Set) : Set where
  yes : A → Dec A
  no : ¬ A → Dec A

suc-inj : {m n : ℕ} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

_≟ℕ_ : (m n : ℕ) → Dec (m ≡ n)
zero ≟ℕ zero = yes refl
zero ≟ℕ suc n = no (λ ())
suc m ≟ℕ zero = no (λ ())
suc m ≟ℕ suc n with m ≟ℕ n
... | yes refl = yes refl
... | no ne = no (λ e → ne (suc-inj e))

-- Lists
infixr 5 _∷_
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

all : {A : Set} → (A → Bool) → List A → Bool
all p [] = true
all p (x ∷ xs) = p x && all p xs

-- Equational reasoning (the twin of Lean's calc)
infix 1 begin_
infixr 2 _≡⟨_⟩_
infix 3 _∎

begin_ : {A : Set} {x y : A} → x ≡ y → x ≡ y
begin p = p

_≡⟨_⟩_ : {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : {A : Set} (x : A) → x ≡ x
x ∎ = refl

-- Maybe
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A

just-inj : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

-- Lifting a small type one universe up (Agda has no cumulativity).
record Lift₁ (A : Set) : Set₁ where
  constructor lift₁
  field lower₁ : A
open Lift₁ public

-- Pairs one universe up (the prelude is not universe-polymorphic).
record Σ₁ (A : Set₁) (B : A → Set₁) : Set₁ where
  constructor _,₁_
  field
    fst₁ : A
    snd₁ : B fst₁
open Σ₁ public

infixr 2 _×₁_
_×₁_ : Set₁ → Set₁ → Set₁
A ×₁ B = Σ₁ A (λ _ → B)
