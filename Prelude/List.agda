-- Prelude.List — length, append, and their lemmas. Our own; no stdlib.
module Prelude.List where

open import Prelude.Base
open import Prelude.Nat

length : {A : Set} → List A → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : {A : Set} (a b c : List A) → (a ++ b) ++ c ≡ a ++ (b ++ c)
++-assoc [] b c = refl
++-assoc (x ∷ xs) b c = cong (x ∷_) (++-assoc xs b c)

length-++ : {A : Set} (a b : List A) → length (a ++ b) ≡ length a + length b
length-++ [] b = refl
length-++ (x ∷ xs) b = cong suc (length-++ xs b)

∷-injˡ : {A : Set} {x y : A} {xs ys : List A} → (x ∷ xs) ≡ (y ∷ ys) → x ≡ y
∷-injˡ refl = refl

∷-injʳ : {A : Set} {x y : A} {xs ys : List A} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
∷-injʳ refl = refl

_≟L_ : (a b : List ℕ) → Dec (a ≡ b)
[] ≟L [] = yes refl
[] ≟L (y ∷ ys) = no (λ ())
(x ∷ xs) ≟L [] = no (λ ())
(x ∷ xs) ≟L (y ∷ ys) with x ≟ℕ y
... | no ne = no (λ e → ne (∷-injˡ e))
... | yes refl with xs ≟L ys
...   | no ne = no (λ e → ne (∷-injʳ e))
...   | yes refl = yes refl

-- Membership
infix 4 _∈_
data _∈_ {A : Set} (x : A) : List A → Set where
  here : {xs : List A} → x ∈ (x ∷ xs)
  there : {y : A} {xs : List A} → x ∈ xs → x ∈ (y ∷ xs)

map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

take : {A : Set} → ℕ → List A → List A
take zero l = []
take (suc k) [] = []
take (suc k) (x ∷ xs) = x ∷ take k xs

filter : {A : Set} → (A → Bool) → List A → List A
filter p [] = []
filter p (x ∷ xs) = if p x then (x ∷ filter p xs) else filter p xs

flatMap : {A B : Set} → (A → List B) → List A → List B
flatMap f [] = []
flatMap f (x ∷ xs) = f x ++ flatMap f xs

range : ℕ → List ℕ
range zero = []
range (suc n) = range n ++ (n ∷ [])

-- Lists one universe up (lists of families).
infixr 5 _∷₁_
data List₁ (A : Set₁) : Set₁ where
  []₁ : List₁ A
  _∷₁_ : A → List₁ A → List₁ A

map₁ : {A : Set} {B : Set₁} → (A → B) → List A → List₁ B
map₁ f [] = []₁
map₁ f (x ∷ xs) = f x ∷₁ map₁ f xs
