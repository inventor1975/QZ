-- ZTL.ZDempster — Dempster–Shafer belief read as a ZTL verdict: T exactly when belief is total, F exactly when
-- plausibility is zero, Z otherwise (for positive masses whose focal sets are non-empty on the frame).
-- Twin of ../ZTL/lean/ZDempster.lean (Logik2, 2026-11-28). Lean's match on a Bool is if_then_else_. CHANGED:
-- addRightCancel goes through the left cancellation (Agda's + recurses on its first argument, Lean's on its second).
module ZTL.ZDempster where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; suc≰; ≤-+-l; +-comm; subst)
open import ZTL.Values
open import ZTL.ZNumPrice using (left-cancel)

Sub : Set
Sub = ℕ → Bool

record Focal : Set where
  constructor focal
  field
    set : Sub
    w : ℕ
open Focal

Mass : Set
Mass = List Focal

allOn anyOn : (ℕ → Bool) → List ℕ → Bool
allOn p [] = true
allOn p (x ∷ r) = p x && allOn p r
anyOn p [] = false
anyOn p (x ∷ r) = p x || anyOn p r

subsetOn meetsOn : List ℕ → Sub → Sub → Bool
subsetOn frame A B = allOn (λ x → if A x then B x else true) frame
meetsOn frame A B = anyOn (λ x → if A x then B x else false) frame

total : Mass → ℕ
total [] = 0
total (f ∷ r) = w f + total r

bel pl : List ℕ → Sub → Mass → ℕ
bel frame A [] = 0
bel frame A (f ∷ r) = (if subsetOn frame (set f) A then w f else 0) + bel frame A r
pl frame A [] = 0
pl frame A (f ∷ r) = (if meetsOn frame (set f) A then w f else 0) + pl frame A r

positive : Mass → Set
positive [] = ⊤
positive (f ∷ r) = (1 ≤ w f) × positive r

allIn noneMeets : List ℕ → Sub → Mass → Bool
allIn frame A [] = true
allIn frame A (f ∷ r) = subsetOn frame (set f) A && allIn frame A r
noneMeets frame A [] = true
noneMeets frame A (f ∷ r) = (if meetsOn frame (set f) A then false else true) && noneMeets frame A r

verdict : List ℕ → Sub → Mass → V
verdict frame A m = if allIn frame A m then T else (if noneMeets frame A m then F else Z)

addRightCancel : (b c a : ℕ) → b + a ≡ c + a → b ≡ c
addRightCancel b c a h = left-cancel a (trans (+-comm a b) (trans h (+-comm c a)))

addLeftCancel : (a b c : ℕ) → a + b ≡ a + c → b ≡ c
addLeftCancel a b c h = left-cancel a h

add-le-add-left : (k : ℕ) {a b : ℕ} → a ≤ b → k + a ≤ k + b
add-le-add-left zero h = h
add-le-add-left (suc k) h = s≤s (add-le-add-left k h)

add-le-add-right : {a b : ℕ} (c : ℕ) → a ≤ b → a + c ≤ b + c
add-le-add-right {b = b} c z≤n = ≤-+-l b c
add-le-add-right c (s≤s h) = s≤s (add-le-add-right c h)

bel-le-total : (frame : List ℕ) (A : Sub) (m : Mass) → bel frame A m ≤ total m
bel-le-total frame A [] = z≤n
bel-le-total frame A (f ∷ r) with subsetOn frame (set f) A
... | true = add-le-add-left (w f) (bel-le-total frame A r)
... | false = ≤-trans (bel-le-total frame A r) (≤-+-l (w f) (total r))

okFocal : List ℕ → Focal → Set
okFocal frame f = (1 ≤ w f) × (anyOn (set f) frame ≡ true)

allOk : List ℕ → Mass → Set
allOk frame [] = ⊤
allOk frame (f ∷ r) = okFocal frame f × allOk frame r

allOk-positive : (frame : List ℕ) (m : Mass) → allOk frame m → positive m
allOk-positive frame [] _ = tt
allOk-positive frame (f ∷ r) ho = fst (fst ho) , allOk-positive frame r (snd ho)

||-l : {a : Bool} (b : Bool) → a ≡ true → (a || b) ≡ true
||-l b refl = refl

subset-nonempty-meets : (A B : Sub) (frame : List ℕ) → subsetOn frame A B ≡ true → anyOn A frame ≡ true → meetsOn frame A B ≡ true
subset-nonempty-meets A B [] _ ()
subset-nonempty-meets A B (x ∷ r) hs he with A x
... | true = ||-l (meetsOn r A B) (&&-l (B x) _ hs)
... | false = subset-nonempty-meets A B r hs he

forced-not-excluded : (frame : List ℕ) (A : Sub) (f : Focal) (r : Mass) → allOk frame (f ∷ r) →
                      allIn frame A (f ∷ r) ≡ true → noneMeets frame A (f ∷ r) ≡ false
forced-not-excluded frame A f r ho ha
  rewrite subset-nonempty-meets (set f) A frame (&&-l (subsetOn frame (set f) A) (allIn frame A r) ha) (snd (fst ho)) = refl

bel-full-iff : (frame : List ℕ) (A : Sub) (m : Mass) → positive m → (bel frame A m ≡ total m) ↔ (allIn frame A m ≡ true)
bel-full-iff frame A [] _ = mk↔ (λ _ → refl) (λ _ → refl)
bel-full-iff frame A (f ∷ r) hp with subsetOn frame (set f) A
... | true = mk↔ (λ h → _↔_.to (bel-full-iff frame A r (snd hp)) (left-cancel (w f) h))
                 (λ h → cong (λ q → w f + q) (_↔_.from (bel-full-iff frame A r (snd hp)) h))
... | false = mk↔ fwd (λ ())
  where
  fwd : bel frame A r ≡ w f + total r → false ≡ true
  fwd h = ⊥-elim (suc≰ (≤-trans (add-le-add-right (total r) (fst hp)) (subst (λ q → q ≤ total r) h (bel-le-total frame A r))))

pos-sum-ne-zero : {a : ℕ} (b : ℕ) → 1 ≤ a → ¬ (a + b ≡ 0)
pos-sum-ne-zero b (s≤s _) ()

pl-zero-iff : (frame : List ℕ) (A : Sub) (m : Mass) → positive m → (pl frame A m ≡ 0) ↔ (noneMeets frame A m ≡ true)
pl-zero-iff frame A [] _ = mk↔ (λ _ → refl) (λ _ → refl)
pl-zero-iff frame A (f ∷ r) hp with meetsOn frame (set f) A
... | true = mk↔ (λ h → ⊥-elim (pos-sum-ne-zero (pl frame A r) (fst hp) h)) (λ ())
... | false = pl-zero-iff frame A r (snd hp)

verdict-is-threshold : (frame : List ℕ) (A : Sub) (f : Focal) (r : Mass) → allOk frame (f ∷ r) →
    ((verdict frame A (f ∷ r) ≡ T) ↔ (bel frame A (f ∷ r) ≡ total (f ∷ r)))
  × ((verdict frame A (f ∷ r) ≡ F) ↔ (pl frame A (f ∷ r) ≡ 0))
  × ((verdict frame A (f ∷ r) ≡ Z) ↔ (¬ (bel frame A (f ∷ r) ≡ total (f ∷ r)) × ¬ (pl frame A (f ∷ r) ≡ 0)))
verdict-is-threshold frame A f r ho = go (allIn frame A (f ∷ r)) refl (noneMeets frame A (f ∷ r)) refl
  where
  hp = allOk-positive frame (f ∷ r) ho
  B = bel frame A (f ∷ r) ≡ total (f ∷ r)
  P = pl frame A (f ∷ r) ≡ 0
  belI = bel-full-iff frame A (f ∷ r) hp
  plI = pl-zero-iff frame A (f ∷ r) hp
  go : (b : Bool) → allIn frame A (f ∷ r) ≡ b → (c : Bool) → noneMeets frame A (f ∷ r) ≡ c →
       let x = (if b then T else (if c then F else Z)) in ((x ≡ T) ↔ B) × ((x ≡ F) ↔ P) × ((x ≡ Z) ↔ (¬ B × ¬ P))
  go true ha c hn = mk↔ (λ _ → hb) (λ _ → refl) , mk↔ (λ ()) (λ h → ⊥-elim (hz h)) , mk↔ (λ ()) (λ h → ⊥-elim (fst h hb))
    where
    hb : B
    hb = _↔_.from belI ha
    hz : ¬ P
    hz h = true≢false (trans (sym (_↔_.to plI h)) (forced-not-excluded frame A f r ho ha))
  go false ha true hn = mk↔ (λ ()) (λ h → ⊥-elim (hb h)) , mk↔ (λ _ → hz) (λ _ → refl) , mk↔ (λ ()) (λ h → ⊥-elim (snd h hz))
    where
    hb : ¬ B
    hb h = true≢false (trans (sym (_↔_.to belI h)) ha)
    hz : P
    hz = _↔_.from plI hn
  go false ha false hn = mk↔ (λ ()) (λ h → ⊥-elim (hb h)) , mk↔ (λ ()) (λ h → ⊥-elim (hz h)) , mk↔ (λ _ → hb , hz) (λ _ → refl)
    where
    hb : ¬ B
    hb h = true≢false (trans (sym (_↔_.to belI h)) ha)
    hz : ¬ P
    hz h = true≢false (trans (sym (_↔_.to plI h)) hn)
