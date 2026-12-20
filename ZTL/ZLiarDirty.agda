-- ZTL.ZLiarDirty — the liar is a dirty parameter in the judge's register, not the value Z in the table.
-- Twin of ../ZTL/lean/ZLiarDirty.lean (2026-12-14). Dirty (after the canon of 25.10, "its owner may change it between
-- two reads; verification cleans it"): every clean reading is overturned at the next read, and at every fixed point
-- the phase is n. The liar is dirty; the truth-teller and the strong liar are not; the liar's two reads are one true
-- and one false, the only table value with both readings is Z; but in the table ¬Z = F ≠ Z.
module ZTL.ZLiarDirty where

open import Prelude.Base
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZGround
open import ZTL.ZRead using (containsB)
open import ZTL.ZLiar using (liarS; tellerS; strongS; liar-fixed)
open import ZTL.ZOne using (flip-needs-dirty)
open import ZTL.ZLawvere using (ztl-table-no-fixed)

Dirty : Sys → Set
Dirty d = (¬ (getP (jumpS d (t ∷ [])) 0 ≡ t) × ¬ (getP (jumpS d (f ∷ [])) 0 ≡ f))
        × ((M : PVal) → jumpS d M ≡ M → getP M 0 ≡ n)

liar-dirty : Dirty liarS
liar-dirty = ((λ ()) , (λ ())) , λ M h → cong (λ v → getP v 0) (liar-fixed M h)

teller-not-dirty : ¬ Dirty tellerS
teller-not-dirty h = fst (fst h) refl

strong-not-dirty : ¬ Dirty strongS
strong-not-dirty h = snd (fst h) refl

rdP : Ph → List Bool
rdP t = true ∷ []
rdP f = false ∷ []
rdP n = []

reads : Sys → Ph → List Bool
reads d p = rdP p ++ rdP (getP (jumpS d (p ∷ [])) 0)

liar-reads-both : (reads liarS t ≡ true ∷ false ∷ []) × (reads liarS f ≡ false ∷ true ∷ [])
liar-reads-both = refl , refl

liar-reads-are-Z : ((x : V) → containsB true (subs x) ≡ true → containsB false (subs x) ≡ true → x ≡ Z)
  × ((a : Bool) → containsB a (subs Z) ≡ containsB a (reads liarS t))
liar-reads-are-Z = (λ x h1 h2 → flip-needs-dirty x true h1 h2) , λ { true → refl ; false → refl }

liar-not-Z-in-table : ¬ (znot Z ≡ Z)
liar-not-Z-in-table = ztl-table-no-fixed Z
