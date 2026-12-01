-- VR.Apparatus.Reference — the reference-semantics apparatus class: objects of a quotient of pre-sets, identified by
-- their class; a membership predicate on the quotient and extensionality. Twin of
-- ../VR/VRCycle/VR/Apparatus/Reference.lean.
--
-- AGDA (Lean built-in made explicit). Lean's `Quotient s` is a built-in type former; --safe Agda (no cubical) has
-- none. As with Lean's other built-ins and hypotheses, it becomes an EXPLICIT PARAMETER: a record `Quotient S` of a
-- carrier with mk, lift, its computation rule lift-β (definitional in Lean, a field here) and the induction
-- principle. Lean's axiom `Quot.sound` is NOT a field: the apparatus code never uses it (measured: only
-- Quotient.mk / lift / inductionOn₂ occur in the Lean code). The theorems therefore hold for every quotient
-- structure, Lean's among them.
module VR.Apparatus.Reference where

open import Prelude.Base
open import VR.Apparatus.Identity

-- Lean's Setoid class: an equivalence relation.
record Setoid (Q : Set) : Set₁ where
  field
    _≈_ : Q → Q → Set
    ≈-refl : (a : Q) → a ≈ a
    ≈-sym : {a b : Q} → a ≈ b → b ≈ a
    ≈-trans : {a b c : Q} → a ≈ b → b ≈ c → a ≈ c
open Setoid public

-- A quotient of Q by S, as an explicit structure (no Quot.sound).
record Quotient {Q : Set} (S : Setoid Q) : Set₁ where
  field
    Carrier : Set
    mk : Q → Carrier
    lift : {B : Set} (f : Q → B) → ((a b : Q) → _≈_ S a b → f a ≡ f b) → Carrier → B
    lift-β : {B : Set} (f : Q → B) (h : (a b : Q) → _≈_ S a b → f a ≡ f b) (a : Q) → lift f h (mk a) ≡ f a
    ind : (P : Carrier → Set) → ((a : Q) → P (mk a)) → (x : Carrier) → P x
open Quotient public

-- ReferenceOperationality Q S QS: membership on the quotient and extensionality.
record ReferenceOperationality {Q : Set} (S : Setoid Q) (QS : Quotient S) : Set₁ where
  field
    membership : Carrier QS → Carrier QS → Set
    ext : (x y : Carrier QS) → ((z : Carrier QS) → membership z x ↔ membership z y) → x ≡ y
open ReferenceOperationality public

-- The private Lean instance: the trivial setoid on Unit, its quotient, and the class inhabited.
trivialUnitSetoid : Setoid ⊤
trivialUnitSetoid = record { _≈_ = λ _ _ → ⊤ ; ≈-refl = λ _ → tt ; ≈-sym = λ _ → tt ; ≈-trans = λ _ _ → tt }

trivialQuotient : Quotient trivialUnitSetoid
trivialQuotient = record { Carrier = ⊤ ; mk = λ x → x ; lift = λ f _ x → f x ; lift-β = λ f h a → refl ; ind = λ P h x → h x }

unitRef : ReferenceOperationality trivialUnitSetoid trivialQuotient
unitRef = record { membership = λ _ _ → ⊤ ; ext = λ _ _ _ → refl }

-- The identity nature of every reference-semantics apparatus is AsReference.
identityNature : {Q : Set} {S : Setoid Q} {QS : Quotient S} → ReferenceOperationality S QS → IdentityNature
identityNature _ = AsReference
