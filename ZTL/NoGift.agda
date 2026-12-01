-- ZTL.NoGift — no gift from refinement: on formulas whose marked atoms occur only positively, a T earned under the
-- marks survives every refinement (no-gift); F is not protected; the fragment is sufficient, not necessary; an F on
-- a mark-free conjunct is locked. Twin of ../ZTL/lean/NoGift.lean.
module ZTL.NoGift where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover
open import ZTL.ContextClosure using (eqb; eqb-refl; occurs; negFree; notT; andT)

or-l : {x : Bool} (y : Bool) → x ≡ true → (x || y) ≡ true
or-l y refl = refl

or-r : (x : Bool) {y : Bool} → y ≡ true → (x || y) ≡ true
or-r true _ = refl
or-r false h = h

-- Evaluation depends only on the atoms that occur.
evalF-congr-occ : (v w : ℕ → V) (φ : Fm) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → evalF v φ ≡ evalF w φ
evalF-congr-occ v w (atom n) h = h n (eqb-refl n)
evalF-congr-occ v w top h = refl
evalF-congr-occ v w bot h = refl
evalF-congr-occ v w (neg φ) h = cong znot (evalF-congr-occ v w φ h)
evalF-congr-occ v w (conj φ ψ) h = cong₂ zand (evalF-congr-occ v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (evalF-congr-occ v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
evalF-congr-occ v w (disj φ ψ) h = cong₂ zor (evalF-congr-occ v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (evalF-congr-occ v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
evalF-congr-occ v w (imp φ ψ) h = cong₂ zimp (evalF-congr-occ v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (evalF-congr-occ v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
evalF-congr-occ v w (xor φ ψ) h = cong₂ zxor (evalF-congr-occ v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (evalF-congr-occ v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
evalF-congr-occ v w (xnor φ ψ) h = cong₂ zxnor (evalF-congr-occ v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (evalF-congr-occ v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))

decZ : (x : V) → (x ≡ Z) ⊎ ¬ (x ≡ Z)
decZ T = inr (λ ())
decZ F = inr (λ ())
decZ Z = inl refl

-- A refinement does not move a formula none of whose atoms is marked.
frozen : (v w : ℕ → V) (φ : Fm) → ((n : ℕ) → ¬ (v n ≡ Z) → w n ≡ v n) → ((n : ℕ) → v n ≡ Z → occurs n φ ≡ false) → evalF w φ ≡ evalF v φ
frozen v w φ hr hno = evalF-congr-occ w v φ k
  where
  k : (n : ℕ) → occurs n φ ≡ true → w n ≡ v n
  k n hn with decZ (v n)
  ... | inl hz = ⊥-elim (ft (trans (sym (hno n hz)) hn))
    where
    ft : ¬ (false ≡ true)
    ft ()
  ... | inr hnz = hr n hnz

posMarks : (ℕ → V) → Fm → Set
posMarks v φ = (n : ℕ) → v n ≡ Z → negFree n φ ≡ true

refines : (ℕ → V) → (ℕ → V) → Set
refines v w = (n : ℕ) → ¬ (v n ≡ Z) → w n ≡ v n

-- NO GIFT: on the positive fragment an earned T survives every refinement of the marks.
no-gift : (v w : ℕ → V) → refines v w → (φ : Fm) → posMarks v φ → evalF v φ ≡ T → evalF w φ ≡ T
no-gift v w hr (atom n) _ hT = trans (hr n (λ e → TZ (trans (sym hT) e))) hT
  where
  TZ : ¬ (T ≡ Z)
  TZ ()
no-gift v w hr top _ _ = refl
no-gift v w hr bot _ ()
no-gift v w hr (neg φ) hp hT = trans (cong znot (frozen v w φ hr (λ n hn → notT (hp n hn)))) hT
no-gift v w hr (conj φ ψ) hp hT with and-T-split (evalF v φ) (evalF v ψ) hT
... | h1 , h2 = and-T-intro (no-gift v w hr φ (λ n hn → fst (andT (hp n hn))) h1) (no-gift v w hr ψ (λ n hn → snd (andT (hp n hn))) h2)
no-gift v w hr (disj φ ψ) hp hT with or-T-split (evalF v φ) (evalF v ψ) hT
... | inl h1 = or-T-l (evalF w ψ) (no-gift v w hr φ (λ n hn → fst (andT (hp n hn))) h1)
... | inr h2 = or-T-r (evalF w φ) (no-gift v w hr ψ (λ n hn → snd (andT (hp n hn))) h2)
no-gift v w hr (imp φ ψ) hp hT with imp-T-split (evalF v φ) (evalF v ψ) hT
... | inl h1 = imp-T-l (evalF w ψ) (trans (frozen v w φ hr (λ n hn → notT (fst (andT {not (occurs n φ)} (hp n hn))))) h1)
... | inr h2 = imp-T-r (evalF w φ) (no-gift v w hr ψ (λ n hn → snd (andT {not (occurs n φ)} (hp n hn))) h2)
no-gift v w hr (xor φ ψ) hp hT = trans (frozen v w (xor φ ψ) hr (λ n hn → notT (hp n hn))) hT
no-gift v w hr (xnor φ ψ) hp hT = trans (frozen v w (xnor φ ψ) hr (λ n hn → notT (hp n hn))) hT

allZ allT : ℕ → V
allZ _ = Z
allT _ = T

-- F IS NOT PROTECTED: a ∧ a is F under the mark and T after refining it to T.
F-is-not-protected : posMarks allZ (conj (atom 0) (atom 0)) × (evalF allZ (conj (atom 0) (atom 0)) ≡ F) ×
  refines allZ allT × (evalF allT (conj (atom 0) (atom 0)) ≡ T)
F-is-not-protected = (λ _ _ → refl) , refl , (λ _ h → ⊥-elim (h refl)) , refl

vGap : ℕ → V
vGap zero = Z
vGap (suc _) = T

-- The fragment is sufficient, NOT necessary: a → b with a marked is outside it, yet survives every refinement.
fragment-is-not-necessary : (¬ posMarks vGap (imp (atom 0) (atom 1))) × (evalF vGap (imp (atom 0) (atom 1)) ≡ T) ×
  ((w : ℕ → V) → refines vGap w → evalF w (imp (atom 0) (atom 1)) ≡ T)
fragment-is-not-necessary = (λ h → ft (h 0 refl)) , refl , (λ w hr → imp-T-r (w 0) (hr 1 (λ ())))
  where
  ft : ¬ (false ≡ true)
  ft ()

-- An F on a mark-free conjunct is LOCKED under refinement.
f-locked : (v w : ℕ → V) (ψ χ : Fm) → refines v w → ((n : ℕ) → v n ≡ Z → occurs n ψ ≡ false) → evalF v ψ ≡ F → evalF w (conj ψ χ) ≡ F
f-locked v w ψ χ hr hno hF = from (and-F (evalF w ψ) (evalF w χ)) (inl (inl (trans (frozen v w ψ hr hno) hF)))

f-locked-right : (v w : ℕ → V) (ψ χ : Fm) → refines v w → ((n : ℕ) → v n ≡ Z → occurs n χ ≡ false) → evalF v χ ≡ F → evalF w (conj ψ χ) ≡ F
f-locked-right v w ψ χ hr hno hF = from (and-F (evalF w ψ) (evalF w χ)) (inr (inl (trans (frozen v w χ hr hno) hF)))
