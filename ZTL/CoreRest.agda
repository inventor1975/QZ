-- ZTL.CoreRest — the rest of the kernel's table facts (ZTL.lean) that had no Agda row: the remaining Z-cells, the laws
-- that survive, those that need ground, the rules, no gluts, the eager non-monotonicity, and the cover tables of →(F),
-- ⊕, ↔. Every fact by running the decision (Lean: by decide).
-- Twin of ../ZTL/lean/ZTL.lean, the theorems found missing by the 28.11 coverage audit (Logik2, 2026-11-28).
module ZTL.CoreRest where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Decide using (decide)
open import ZTL.ZForced using (leqb)

ax-xnor-ZT : zxnor Z T ≡ F
ax-xnor-ZT = refl
ax-xor-ZF : zxor Z F ≡ F
ax-xor-ZF = refl
ax-xor-ZT : zxor Z T ≡ F
ax-xor-ZT = refl

xnor-imps : (p q : V) → zxnor p q ≡ zand (zimp p q) (zimp q p)
xnor-imps = decide
or-assoc' : (p q r : V) → zor (zor p q) r ≡ zor p (zor q r)
or-assoc' = decide
or-distrib : (p q r : V) → zor p (zand q r) ≡ zand (zor p q) (zor p r)
or-distrib = decide
imp-trans-law : (p q r : V) → zimp (zand (zimp p q) (zimp q r)) (zimp p r) ≡ T
imp-trans-law = decide
modus-ponens : (p q : V) → p ≡ T → zimp p q ≡ T → q ≡ T
modus-ponens = decide

deMorgan1-needs-ground : ¬ ((p q : V) → znot (zand p q) ≡ zor (znot p) (znot q))
deMorgan1-needs-ground = decide
deMorgan2-needs-ground : ¬ ((p q : V) → znot (zor p q) ≡ zand (znot p) (znot q))
deMorgan2-needs-ground = decide
contraposition-needs-ground : ¬ ((p q : V) → zimp p q ≡ zimp (znot q) (znot p))
contraposition-needs-ground = decide
xor-as-not-xnor-needs-ground : ¬ ((p q : V) → zxor p q ≡ znot (zxnor p q))
xor-as-not-xnor-needs-ground = decide
or-idem-needs-ground : ¬ ((p : V) → zor p p ≡ p)
or-idem-needs-ground = decide
absorption-needs-ground : ¬ ((p q : V) → zand p (zor p q) ≡ p)
absorption-needs-ground = decide
and-true-needs-ground : ¬ ((p : V) → zand p T ≡ p)
and-true-needs-ground = decide
or-false-needs-ground : ¬ ((p : V) → zor p F ≡ p)
or-false-needs-ground = decide
peirce-needs-ground : ¬ ((p q : V) → zimp (zimp (zimp p q) p) p ≡ T)
peirce-needs-ground = decide
k-axiom-needs-ground : ¬ ((p q : V) → zimp q (zimp p q) ≡ T)
k-axiom-needs-ground = decide

isZ-detects : (isZ Z ≡ T) × (isZ T ≡ F) × (isZ F ≡ F)
isZ-detects = refl , refl , refl
dt-one-way : zimp Z Z ≡ F
dt-one-way = refl

allq exq : V → V
allq T = T
allq F = F
allq Z = F
exq T = T
exq F = F
exq Z = F

ui-law : (v : V) → zimp (allq v) v ≡ T
ui-law = decide
eg-law-needs-ground : ¬ ((v : V) → zimp v (exq v) ≡ T)
eg-law-needs-ground = decide

rule-modus-tollens : (p q : V) → zimp p q ≡ T → znot q ≡ T → znot p ≡ T
rule-modus-tollens = decide
rule-contraposition : (p q : V) → zimp p q ≡ T → zimp (znot q) (znot p) ≡ T
rule-contraposition = decide
rule-disj-syllogism : (p q : V) → zor p q ≡ T → znot p ≡ T → q ≡ T
rule-disj-syllogism = decide
rule-and-intro : (p q : V) → p ≡ T → q ≡ T → zand p q ≡ T
rule-and-intro = decide
rule-and-elim : (p q : V) → zand p q ≡ T → p ≡ T
rule-and-elim = decide
rule-or-intro : (p q : V) → p ≡ T → zor p q ≡ T
rule-or-intro = decide
rule-dn-intro : (p : V) → p ≡ T → znot (znot p) ≡ T
rule-dn-intro = decide
rule-transitivity : (p q r : V) → zimp p q ≡ T → zimp q r ≡ T → zimp p r ≡ T
rule-transitivity = decide
rule-K : (p q : V) → q ≡ T → zimp p q ≡ T
rule-K = decide
rule-explosion : (p q : V) → p ≡ T → znot p ≡ T → q ≡ T
rule-explosion = decide
rule-resolution : (p q r : V) → zor p q ≡ T → zor (znot p) r ≡ T → zor q r ≡ T
rule-resolution = decide
rule-dn-elim-needs-ground : ¬ ((p : V) → znot (znot p) ≡ T → p ≡ T)
rule-dn-elim-needs-ground = decide
rule-taut-concl-needs-ground : ¬ ((p q : V) → p ≡ T → zor q (znot q) ≡ T)
rule-taut-concl-needs-ground = decide

no-gluts : (p : V) → ¬ ((p ≡ T) × (znot p ≡ T))
no-gluts = decide
eager-and-not-monotone : ¬ ((a b c d : V) → leqb a c ≡ true → leqb b d ≡ true → leqb (zand a b) (zand c d) ≡ true)
eager-and-not-monotone = decide
eager-not-not-monotone : ¬ ((a b : V) → leqb a b ≡ true → leqb (znot a) (znot b) ≡ true)
eager-not-not-monotone = decide
carousel-no-model : (a b : V) → ¬ ((a ≡ b) × (b ≡ znot a))
carousel-no-model = decide
revenge-bullet : zor (znot Z) (isZ Z) ≡ T
revenge-bullet = refl

cover-imp-F : (a b : V) → (zimp a b ≡ F) ↔ (((a ≡ T) ⊎ (a ≡ Z)) × ((b ≡ F) ⊎ (b ≡ Z)))
cover-imp-F = decide
cover-xor-T : (a b : V) → (zxor a b ≡ T) ↔ (((a ≡ T) × (b ≡ F)) ⊎ ((a ≡ F) × (b ≡ T)))
cover-xor-T = decide
cover-xor-F : (a b : V) → (zxor a b ≡ F) ↔ ((((a ≡ T) ⊎ (a ≡ Z)) × ((b ≡ T) ⊎ (b ≡ Z))) ⊎ (((a ≡ F) ⊎ (a ≡ Z)) × ((b ≡ F) ⊎ (b ≡ Z))))
cover-xor-F = decide
cover-xnor-T : (a b : V) → (zxnor a b ≡ T) ↔ (((a ≡ T) × (b ≡ T)) ⊎ ((a ≡ F) × (b ≡ F)))
cover-xnor-T = decide
cover-xnor-F : (a b : V) → (zxnor a b ≡ F) ↔ ((((a ≡ T) ⊎ (a ≡ Z)) × ((b ≡ F) ⊎ (b ≡ Z))) ⊎ (((a ≡ F) ⊎ (a ≡ Z)) × ((b ≡ T) ⊎ (b ≡ Z))))
cover-xnor-F = decide

equiv-not-identical : ((x : V) → (zand x x ≡ T) ↔ (x ≡ T)) × ¬ (zand Z Z ≡ Z) × ¬ (isZ (zand Z Z) ≡ isZ Z)
equiv-not-identical = decide
