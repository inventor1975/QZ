-- ZTL.ZTopology — hereditary verdicts as the topology of partial information. A valuation is a state of partial
-- information; refines v w says w knows at least what v knows (Z below T and F); upward-closed sets are the open sets of
-- the Alexandrov (= Scott) topology. Hereditary T / F are OPEN (more data never overturns them — exact from partial
-- data); forced T ⊆ hereditary T ⊆ supervaluation-T, both STRICT (¬(a ∧ ¬a) hereditary but not forced; a ∨ ¬a
-- supervaluation-T but F as written). Twin of ../ZTL/lean/ZTopology.lean (identifiers earned/refuted = hereditary).
module ZTL.ZTopology where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (earnedR; refutedR; refinesR; earnedR-open; refutedR-open; earnedR-verdict; refutedR-verdict)
open import ZTL.ZForced using (leqb; leqb-to-refinesR)

refines : (ℕ → V) → (ℕ → V) → Set
refines v w = (n : ℕ) → leqb (v n) (w n) ≡ true

leqb-refl : (a : V) → leqb a a ≡ true
leqb-refl T = refl
leqb-refl F = refl
leqb-refl Z = refl

leqb-trans : (a b c : V) → leqb a b ≡ true → leqb b c ≡ true → leqb a c ≡ true
leqb-trans T T T _ _ = refl
leqb-trans T T F _ ()
leqb-trans T T Z _ ()
leqb-trans T F T () _
leqb-trans T F F () _
leqb-trans T F Z () _
leqb-trans T Z T () _
leqb-trans T Z F () _
leqb-trans T Z Z () _
leqb-trans F T T () _
leqb-trans F T F () _
leqb-trans F T Z () _
leqb-trans F F T _ ()
leqb-trans F F F _ _ = refl
leqb-trans F F Z _ ()
leqb-trans F Z T () _
leqb-trans F Z F () _
leqb-trans F Z Z () _
leqb-trans Z T T _ _ = refl
leqb-trans Z T F _ ()
leqb-trans Z T Z _ ()
leqb-trans Z F T _ ()
leqb-trans Z F F _ _ = refl
leqb-trans Z F Z _ ()
leqb-trans Z Z T _ _ = refl
leqb-trans Z Z F _ _ = refl
leqb-trans Z Z Z _ _ = refl

refines-refl : (v : ℕ → V) → refines v v
refines-refl v n = leqb-refl (v n)

refines-trans : {u v w : ℕ → V} → refines u v → refines v w → refines u w
refines-trans {u} {v} {w} h1 h2 n = leqb-trans (u n) (v n) (w n) (h1 n) (h2 n)

total : (ℕ → V) → Set
total w = (n : ℕ) → ¬ (w n ≡ Z)

-- Hereditary T / F; supervaluation T.
earned refuted superT : Fm → (ℕ → V) → Set
earned φ v = (w : ℕ → V) → refines v w → evalF w φ ≡ T
refuted φ v = (w : ℕ → V) → refines v w → evalF w φ ≡ F
superT φ v = (w : ℕ → V) → refines v w → total w → evalF w φ ≡ T

earned-now : {φ : Fm} {v : ℕ → V} → earned φ v → evalF v φ ≡ T
earned-now {φ} {v} h = h v (refines-refl v)

refuted-now : {φ : Fm} {v : ℕ → V} → refuted φ v → evalF v φ ≡ F
refuted-now {φ} {v} h = h v (refines-refl v)

-- 1. Hereditary T and F are open: new data never overturns them.
earned-open : {φ : Fm} {v w : ℕ → V} → earned φ v → refines v w → earned φ w
earned-open {φ} {v} {w} h hw u hu = h u (refines-trans {v} {w} {u} hw hu)

refuted-open : {φ : Fm} {v w : ℕ → V} → refuted φ v → refines v w → refuted φ w
refuted-open {φ} {v} {w} h hw u hu = h u (refines-trans {v} {w} {u} hw hu)

-- 2. Hereditary T ⊆ supervaluation-T.
earned-sub-super : {φ : Fm} {v : ℕ → V} → earned φ v → superT φ v
earned-sub-super h w hw _ = h w hw

leqb-refinesR : (a b : V) → leqb a b ≡ true → ¬ (a ≡ Z) → b ≡ a
leqb-refinesR = leqb-to-refinesR

toR : {v w : ℕ → V} → refines v w → refinesR v w
toR {v} {w} h n = leqb-refinesR (v n) (w n) (h n)

-- 3. Forced T / F (the judge's EARNED / REFUTED) ⊆ hereditary T / F.
forced-sub-earned : {φ : Fm} {v : ℕ → V} → earnedR v φ → earned φ v
forced-sub-earned {φ} {v} h w hw = earnedR-verdict {w} {φ} (earnedR-open {v} {w} {φ} (toR hw) h)

forced-sub-refuted : {φ : Fm} {v : ℕ → V} → refutedR v φ → refuted φ v
forced-sub-refuted {φ} {v} h w hw = refutedR-verdict {w} {φ} (refutedR-open {v} {w} {φ} (toR hw) h)

-- 4. Both inclusions are strict.
blank : ℕ → V
blank _ = Z

nonContradiction excludedMiddle : Fm
nonContradiction = neg (conj (atom 0) (neg (atom 0)))
excludedMiddle = disj (atom 0) (neg (atom 0))

nc-value : (a : V) → znot (zand a (znot a)) ≡ T
nc-value T = refl
nc-value F = refl
nc-value Z = refl

not-a-and-not-a-earned : earned nonContradiction blank
not-a-and-not-a-earned w _ = nc-value (w 0)

not-a-and-not-a-not-forced : ¬ earnedR blank nonContradiction
not-a-and-not-a-not-forced ()

em-total : (a : V) → ¬ (a ≡ Z) → zor a (znot a) ≡ T
em-total T _ = refl
em-total F _ = refl
em-total Z h = ⊥-elim (h refl)

excluded-middle-super : superT excludedMiddle blank
excluded-middle-super w _ ht = em-total (w 0) (ht 0)

excluded-middle-not-earned : ¬ earned excludedMiddle blank
excluded-middle-not-earned h = FT (trans (sym (refl {x = evalF blank excludedMiddle})) (earned-now {excludedMiddle} {blank} h))
  where
  FT : ¬ (F ≡ T)
  FT ()
