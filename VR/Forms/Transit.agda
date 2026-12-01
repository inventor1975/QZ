{-# OPTIONS --guardedness #-}
-- VR.Forms.Transit — the translation π (§III.2) in the shallow embedding: the SPECIFIC defining predicate per class;
-- the transit pattern specific ⟹ existential (the converse fails: T→O asymmetry). Theorem III.1 itself is in the
-- three storeys Conservativity{,FOL,Comprehension}. Twin of ../VR/VRCycle/VR/Forms/Transit.lean.
module VR.Forms.Transit where

open import Prelude.Level
open import VR.Forms.Language
open import VR.Forms.Realisability
open import VR.Sets.Op.Pointed using (OpSet; Mem; Equiv; empty; not-mem-empty)
open import VR.Sets.Op.Builder using (pair; mem-pair)
open import VR.Sets.Op.Closure using (succ)
open import VR.Sets.Op.Omega using (vn; omega; empty-mem-omega)
open import VR.Sets.Op.Congruence using (omega-succ-closed)
open import VR.Sets.Op.AFA using (decorate; IsDecoration; decorate-isDecoration)

translateN : Named → Set₁
translateN kempty = (x : OpSet lzero) → ¬ℓ (Mem x (empty {lzero}))
translateN komega = Mem (vn 0) omega ×ℓ ((n : OpSet lzero) → Mem n omega → Mem (succ n) omega)
translateN kpair = (a b x : OpSet lzero) → Mem x (pair a b) ↔ℓ (Equiv x a ⊎ℓ Equiv x b)
translateN kafa = (W : Set) (R : W → W → Set) → IsDecoration R (decorate R)
translateN kother = ⊥ℓ

-- THE TRANSLATION π (shallow, rule (ii)).
translate-pi : FormalTerm → Set₁
translate-pi t = translateN (named t)

translate-pi-empty : translate-pi ⌜ "∅" ⌝
translate-pi-empty x = not-mem-empty x

translate-pi-omega : translate-pi ⌜ "omega" ⌝
translate-pi-omega = empty-mem-omega , (λ _ hn → omega-succ-closed hn)

translate-pi-pair : translate-pi ⌜ "pair" ⌝
translate-pi-pair a b x = mem-pair x a b

translate-pi-AFA : translate-pi ⌜ "AFA" ⌝
translate-pi-AFA _ R = decorate-isDecoration R

translateN-implies-realisableN : (n : Named) → translateN n → isRealisableN n
translateN-implies-realisableN kempty h = empty , h
translateN-implies-realisableN komega h = omega , h
translateN-implies-realisableN kpair h a b = pair a b , h a b
translateN-implies-realisableN kafa h W R = decorate R , h W R
translateN-implies-realisableN kother ()

-- THE TRANSIT PATTERN, specific ⟹ existential: π(⌜τ⌝) gives realisability of ⌜τ⌝.
translate-implies-realisable : (t : FormalTerm) → translate-pi t → isRealisable t
translate-implies-realisable t h = translateN-implies-realisableN (named t) h
