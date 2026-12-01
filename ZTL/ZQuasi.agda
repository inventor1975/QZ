-- ZTL.ZQuasi — a detector clicked twice: two occurrences are earned, the number of objects is open.
-- Twin of ../ZTL/lean/ZQuasi.lean (Logik2, 2026-11-28).
module ZTL.ZQuasi where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZTopology

clicks : ℕ → V
clicks zero = T
clicks (suc zero) = T
clicks (suc (suc _)) = Z

twoOccurrences twoObjects oneObject oneOrTwo : Fm
twoOccurrences = conj (atom 0) (atom 1)
twoObjects = conj twoOccurrences (neg (atom 2))
oneObject = conj twoOccurrences (atom 2)
oneOrTwo = conj twoOccurrences (disj (atom 2) (neg (atom 2)))

sameT sameF : ℕ → V
sameT _ = T
sameF zero = T
sameF (suc zero) = T
sameF (suc (suc _)) = F

refines-sameT : refines clicks sameT
refines-sameT zero = refl
refines-sameT (suc zero) = refl
refines-sameT (suc (suc _)) = refl

refines-sameF : refines clicks sameF
refines-sameF zero = refl
refines-sameF (suc zero) = refl
refines-sameF (suc (suc _)) = refl

TF : ¬ (T ≡ F)
TF ()

occurrences-earned : earned twoOccurrences clicks
occurrences-earned = forced-sub-earned {twoOccurrences} {clicks} refl

two-objects-not-earned : ¬ earned twoObjects clicks
two-objects-not-earned h = TF (sym (h sameT refines-sameT))

two-objects-not-refuted : ¬ refuted twoObjects clicks
two-objects-not-refuted h = TF (h sameF refines-sameF)

two-objects-open : ¬ earned twoObjects clicks × ¬ refuted twoObjects clicks
two-objects-open = two-objects-not-earned , two-objects-not-refuted

one-object-open : ¬ earned oneObject clicks × ¬ refuted oneObject clicks
one-object-open = (λ h → TF (sym (h sameF refines-sameF))) , (λ h → TF (h sameT refines-sameT))

one-or-two-not-earned : ¬ earned oneOrTwo clicks
one-or-two-not-earned h = TF (sym (earned-now {oneOrTwo} {clicks} h))

count-follows-identity : earned twoObjects sameF
count-follows-identity = forced-sub-earned {twoObjects} {sameF} refl
