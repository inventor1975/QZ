-- ZTL.ZLawvere — what makes a paradox: self-reference plus an operation with no fixed point. Twin of
-- ../ZTL/lean/ZLawvere.lean (2026-12-14). Lawvere's fixed-point theorem and its contrapositive (Cantor's form); ZTL's
-- table negation has no fixed point (¬Z = F), so no language expresses every ZTL predicate of its own sentences at
-- the table level (the liar is the witness); the judge's phase negation has exactly one fixed point, n — the
-- quarantine — and the liar's step on phases is that negation.
module ZTL.ZLawvere where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZGround

lawvere : {A B : Set} (e : A → A → B) → ((h : A → B) → Σ A (λ a → (x : A) → e a x ≡ h x)) →
  (g : B → B) → Σ B (λ b → g b ≡ b)
lawvere e surj g with surj (λ x → g (e x x))
... | a , ha = e a a , sym (ha a)

cantor : {A B : Set} (g : B → B) → ((b : B) → ¬ (g b ≡ b)) → (e : A → A → B) →
  ¬ ((h : A → B) → Σ A (λ a → (x : A) → e a x ≡ h x))
cantor g hg e surj with lawvere e surj g
... | b , hb = hg b hb

ztl-table-no-fixed : (v : V) → ¬ (znot v ≡ v)
ztl-table-no-fixed T ()
ztl-table-no-fixed F ()
ztl-table-no-fixed Z ()

ztl-table-no-selfref : {A : Set} (e : A → A → V) → ¬ ((h : A → V) → Σ A (λ a → (x : A) → e a x ≡ h x))
ztl-table-no-selfref e = cantor znot ztl-table-no-fixed e

ztl-liar-witness : {A : Set} (e : A → A → V) (a : A) → ¬ ((x : A) → e a x ≡ znot (e x x))
ztl-liar-witness e a h = ztl-table-no-fixed (e a a) (sym (h a))

bool-unfixed : (b : Bool) → ¬ (not b ≡ b)
bool-unfixed true ()
bool-unfixed false ()

bool-no-selfref : {A : Set} (e : A → A → Bool) → ¬ ((h : A → Bool) → Σ A (λ a → (x : A) → e a x ≡ h x))
bool-no-selfref e = cantor not bool-unfixed e

phNeg : Ph → Ph
phNeg t = f
phNeg f = t
phNeg n = n

phase-neg-fixed : phNeg n ≡ n
phase-neg-fixed = refl

phase-neg-only-n : (p : Ph) → phNeg p ≡ p → p ≡ n
phase-neg-only-n t ()
phase-neg-only-n f ()
phase-neg-only-n n _ = refl

liar-lands-on-n : (jumpS (neg (atom 0) ∷ []) (n ∷ []) ≡ phNeg n ∷ []) ×
  ((jumpS (neg (atom 0) ∷ []) (t ∷ []) ≡ phNeg t ∷ []) × (jumpS (neg (atom 0) ∷ []) (f ∷ []) ≡ phNeg f ∷ []))
liar-lands-on-n = refl , refl , refl
