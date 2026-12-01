{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Ext — Stage N5: EXTENSIONALITY as a META congruence of the grounded register.
-- Twin of ../VR/VRCycle/VR/SetsNaive/Ext.lean. Not an object-language "=" (Gilmore's setting is not treated):
-- co-extensional sets — the three-valued extension, the mark included — are indiscernible by every formula.
module VR.Sets.Naive.Ext where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D; E-no-member)

-- The congruence closure of ρ through the whole syntax.
data TC (ρ : Tm → Tm → Set) : Tm → Tm → Set
data FC (ρ : Tm → Tm → Set) : Fm → Fm → Set
data TC ρ where
  base : {s s' : Tm} → ρ s s' → TC ρ s s'
  var : (n : ℕ) → TC ρ (var n) (var n)
  abs : {φ φ' : Fm} → FC ρ φ φ' → TC ρ (abs φ) (abs φ')
data FC ρ where
  top : FC ρ top top
  mem : {a a' b b' : Tm} → TC ρ a a' → TC ρ b b' → FC ρ (mem a b) (mem a' b')
  neg : {φ φ' : Fm} → FC ρ φ φ' → FC ρ (neg φ) (neg φ')
  and : {φ φ' ψ ψ' : Fm} → FC ρ φ φ' → FC ρ ψ ψ' → FC ρ (and φ ψ) (and φ' ψ')
  all : {φ φ' : Fm} → FC ρ φ φ' → FC ρ (all φ) (all φ')

-- ρ-pairs are inert under substitution (closed terms).
Inert : (Tm → Tm → Set) → Set
Inert ρ = (s s' : Tm) → ρ s s' → (k : ℕ) (c : Tm) → (tsubst k c s ≡ s) × (tsubst k c s' ≡ s')

TC-subst : {ρ : Tm → Tm → Set} → Inert ρ → {c c' : Tm} → TC ρ c c' → {t t' : Tm} (k : ℕ) → TC ρ t t' → TC ρ (tsubst k c t) (tsubst k c' t')
FC-subst : {ρ : Tm → Tm → Set} → Inert ρ → {c c' : Tm} → TC ρ c c' → {φ φ' : Fm} (k : ℕ) → FC ρ φ φ' → FC ρ (fsubst k c φ) (fsubst k c' φ')
TC-subst hρ {c} {c'} hc {s} {s'} k (base h) rewrite fst (hρ s s' h k c) | snd (hρ s s' h k c') = base h
TC-subst hρ hc k (var n) with n ≟ℕ k
... | yes _ = hc
... | no _ = var n
TC-subst hρ hc k (abs h) = abs (FC-subst hρ hc (suc k) h)
FC-subst hρ hc k top = top
FC-subst hρ hc k (mem ha hb) = mem (TC-subst hρ hc k ha) (TC-subst hρ hc k hb)
FC-subst hρ hc k (neg h) = neg (FC-subst hρ hc k h)
FC-subst hρ hc k (and h1 h2) = and (FC-subst hρ hc k h1) (FC-subst hρ hc k h2)
FC-subst hρ hc k (all h) = all (FC-subst hρ hc (suc k) h)

TC-refl : (ρ : Tm → Tm → Set) (t : Tm) → TC ρ t t
FC-refl : (ρ : Tm → Tm → Set) (φ : Fm) → FC ρ φ φ
TC-refl ρ (var n) = var n
TC-refl ρ (abs φ) = abs (FC-refl ρ φ)
FC-refl ρ top = top
FC-refl ρ (mem a b) = mem (TC-refl ρ a) (TC-refl ρ b)
FC-refl ρ (neg φ) = neg (FC-refl ρ φ)
FC-refl ρ (and φ ψ) = and (FC-refl ρ φ) (FC-refl ρ ψ)
FC-refl ρ (all φ) = all (FC-refl ρ φ)

-- ρ is co-extensional: a ρ-pair carries every grounded membership verdict, members compared up to the closure.
Ext : (Tm → Tm → Set) → Set
Ext ρ = (s s' : Tm) → ρ s s' → (a a' : Tm) → TC ρ a a' → (b : Bool) → Val b (mem a s) → Val b (mem a' s')

-- EXTENSIONALITY AS A CONGRUENCE: along a co-extensional relation every grounded verdict is carried through every formula.
val-cong : {ρ : Tm → Tm → Set} → Inert ρ → Ext ρ → {b : Bool} {φ : Fm} → Val b φ → {ψ : Fm} → FC ρ φ ψ → Val b ψ
val-cong hρ H top top = top
val-cong hρ H (memT h) (mem ha (base hr)) = H _ _ hr _ _ ha true (memT h)
val-cong hρ H (memT h) (mem ha (abs hφ)) = memT (val-cong hρ H h (FC-subst hρ ha 0 hφ))
val-cong hρ H (memF h) (mem ha (base hr)) = H _ _ hr _ _ ha false (memF h)
val-cong hρ H (memF h) (mem ha (abs hφ)) = memF (val-cong hρ H h (FC-subst hρ ha 0 hφ))
val-cong hρ H (negT h) (neg h') = negT (val-cong hρ H h h')
val-cong hρ H (negF h) (neg h') = negF (val-cong hρ H h h')
val-cong hρ H (andT h1 h2) (and k1 k2) = andT (val-cong hρ H h1 k1) (val-cong hρ H h2 k2)
val-cong hρ H (andFl h) (and k1 _) = andFl (val-cong hρ H h k1)
val-cong hρ H (andFr h) (and _ k2) = andFr (val-cong hρ H h k2)
val-cong {ρ} hρ H (allT f) (all h') = allT (λ c hc → val-cong hρ H (f c hc) (FC-subst hρ (TC-refl ρ c) 0 h'))
val-cong {ρ} hρ H (allF c hc h) (all h') = allF c hc (val-cong hρ H h (FC-subst hρ (TC-refl ρ c) 0 h'))

-- Indiscernibility: substituting a ρ-partner into any context carries every verdict.
indiscernible : {ρ : Tm → Tm → Set} → Inert ρ → Ext ρ → {s s' : Tm} → ρ s s' → (χ : Fm) (b : Bool) → Val b (inst χ s) → Val b (inst χ s')
indiscernible {ρ} hρ H hs χ b h = val-cong hρ H h (FC-subst hρ (base hs) 0 (FC-refl ρ χ))

------------------------------------------------------------------------
-- Two clean empty sets are one set

E' : Tm
E' = abs (neg (mem x0 VSet))

E-inert : (k : ℕ) (c : Tm) → tsubst k c E ≡ E
E-inert k c = refl

E'-inert : (k : ℕ) (c : Tm) → tsubst k c E' ≡ E'
E'-inert k c = refl

E'-no-member : (a : Tm) → ¬ Val true (mem a E')
E'-no-member a (memT (negT (memF ())))

rEE' rE'E : Tm → Tm → Set
rEE' s s' = (s ≡ E) × (s' ≡ E')
rE'E s s' = (s ≡ E') × (s' ≡ E)

inert-EE' : Inert rEE'
inert-EE' .E .E' (refl , refl) k c = E-inert k c , E'-inert k c

inert-E'E : Inert rE'E
inert-E'E .E' .E (refl , refl) k c = E'-inert k c , E-inert k c

ext-EE' : Ext rEE'
ext-EE' .E .E' (refl , refl) a a' _ true hv = ⊥-elim (E-no-member a hv)
ext-EE' .E .E' (refl , refl) a a' _ false hv = memF (negF (memT top))

ext-E'E : Ext rE'E
ext-E'E .E' .E (refl , refl) a a' _ true hv = ⊥-elim (E'-no-member a hv)
ext-E'E .E' .E (refl , refl) a a' _ false hv = memF (negF top)

-- THE TWO CLEAN EMPTY SETS ARE INDISCERNIBLE by every naive formula, both ways.
E-E'-indiscernible : (χ : Fm) (b : Bool) → Val b (inst χ E) ↔ Val b (inst χ E')
E-E'-indiscernible χ b = mk↔ (indiscernible inert-EE' ext-EE' (refl , refl) χ b) (indiscernible inert-E'E ext-E'E (refl , refl) χ b)

-- The boundary: the clean ∅ and the dirty D are NOT co-extensional.
E-D-not-coextensional : ¬ Ext (λ s s' → (s ≡ E) × (s' ≡ D))
E-D-not-coextensional H with H E D (refl , refl) E E (TC-refl _ E) false (memF (negF top))
... | memF h = russell-quarantine false h
