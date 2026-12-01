{-# OPTIONS --guardedness #-}
-- VR.Forms.Realisability — operational realisability of formal terms (§II.7), over the operational set universe OpSet.
-- Twin of ../VR/VRCycle/VR/Forms/Realisability.lean. Closed world: unnamed descriptions are non-realisable (⊥).
-- Agda: the realisability statements quantify over OpSet lzero : Set₁, so they live in Set₁ (Lean: Prop).
-- Constructors of the classifier are prefixed k (kempty …) to keep them apart from the set operations.
module VR.Forms.Realisability where

open import Prelude.Base using (Bool; true; false; if_then_else_)
open import Prelude.Level
open import VR.Forms.Language
open import VR.Sets.Op.Pointed using (OpSet; Mem; Equiv; empty; not-mem-empty)
open import VR.Sets.Op.Builder using (pair; mem-pair)
open import VR.Sets.Op.Closure using (succ)
open import VR.Sets.Op.Omega using (vn; omega; empty-mem-omega)
open import VR.Sets.Op.Congruence using (omega-succ-closed)
open import VR.Sets.Op.AFA using (decorate; IsDecoration; decorate-isDecoration)

-- The formal terms with a non-trivial realisability status in this cycle (closed world).
data Named : Set where
  kempty komega kpair kafa kother : Named

-- Classification by description (a Boolean test on the builtin strings).
named : FormalTerm → Named
named t = if ftEq t ⌜ "∅" ⌝ then kempty else (if ftEq t ⌜ "omega" ⌝ then komega else
          (if ftEq t ⌜ "pair" ⌝ then kpair else (if ftEq t ⌜ "AFA" ⌝ then kafa else kother)))

-- The existential predicate per class: there is an operational set whose functionality the description names.
isRealisableN : Named → Set₁
isRealisableN kempty = Σℓ (OpSet lzero) (λ s → (x : OpSet lzero) → ¬ℓ (Mem x s))
isRealisableN komega = Σℓ (OpSet lzero) (λ s → Mem (vn 0) s ×ℓ ((n : OpSet lzero) → Mem n s → Mem (succ n) s))
isRealisableN kpair = (a b : OpSet lzero) → Σℓ (OpSet lzero) (λ s → (x : OpSet lzero) → Mem x s ↔ℓ (Equiv x a ⊎ℓ Equiv x b))
isRealisableN kafa = (W : Set) (R : W → W → Set) → Σℓ (W → OpSet lzero) (λ d → IsDecoration R d)
isRealisableN kother = ⊥ℓ

-- OPERATIONAL REALISABILITY (§II.7, Definition II.3).
isRealisable : FormalTerm → Set₁
isRealisable t = isRealisableN (named t)

isRealisable-empty : isRealisable ⌜ "∅" ⌝
isRealisable-empty = empty , (λ x → not-mem-empty x)

isRealisable-omega : isRealisable ⌜ "omega" ⌝
isRealisable-omega = omega , empty-mem-omega , (λ _ hn → omega-succ-closed hn)

isRealisable-pair : isRealisable ⌜ "pair" ⌝
isRealisable-pair a b = pair a b , (λ x → mem-pair x a b)

-- ⌜AFA⌝ is realisable in the operational universe (contrast the ZFC register, where it is refuted).
isRealisable-AFA : isRealisable ⌜ "AFA" ⌝
isRealisable-AFA W R = decorate R , decorate-isDecoration R
