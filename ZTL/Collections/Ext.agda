-- ZTL.Collections.Ext — extensionality of sets read in ZTL. Twin of ../ZTL/lean/ZExt.lean.
-- One-sided extensionality (same EARNED members) fails on unverified data, and only through ¬ (F against Z);
-- two-sided extensionality (same members AND same non-members) is the identity of sets, Z included.
module ZTL.Collections.Ext where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Replace using (verdict-eq)

-- A set over α read in ZTL: membership earned (T), refuted (F), or unverified (Z).
ZSet : Set → Set
ZSet α = α → V

compl : {α : Set} → ZSet α → ZSet α
compl A x = znot (A x)

inter union : {α : Set} → ZSet α → ZSet α → ZSet α
inter A B x = zand (A x) (B x)
union A B x = zor (A x) (B x)

Coext : {α : Set} → ZSet α → ZSet α → Set
Coext A B = ∀ x → (A x ≡ T) ↔ (B x ≡ T)

SCoext : {α : Set} → ZSet α → ZSet α → Set
SCoext A B = ∀ x → ((A x ≡ T) ↔ (B x ≡ T)) × ((A x ≡ F) ↔ (B x ≡ F))

Same : {α : Set} → ZSet α → ZSet α → Set
Same A B = ∀ x → A x ≡ B x

Clean : {α : Set} → ZSet α → Set
Clean A = ∀ x → ¬ (A x ≡ Z)

------------------------------------------------------------------------
-- The three values, once

v-not-T : (a : V) → (znot a ≡ T) ↔ (a ≡ F)
v-not-T T = mk↔ (λ ()) (λ ())
v-not-T F = mk↔ (λ _ → refl) (λ _ → refl)
v-not-T Z = mk↔ (λ ()) (λ ())

and-T-to : (a b : V) → zand a b ≡ T → (a ≡ T) × (b ≡ T)
and-T-to T T _ = refl , refl
and-T-to T F ()
and-T-to T Z ()
and-T-to F T ()
and-T-to F F ()
and-T-to F Z ()
and-T-to Z T ()
and-T-to Z F ()
and-T-to Z Z ()

and-T-from : {a b : V} → (a ≡ T) × (b ≡ T) → zand a b ≡ T
and-T-from (refl , refl) = refl

or-T-to : (a b : V) → zor a b ≡ T → (a ≡ T) ⊎ (b ≡ T)
or-T-to T b _ = inl refl
or-T-to F T _ = inr refl
or-T-to F F ()
or-T-to F Z ()
or-T-to Z T _ = inr refl
or-T-to Z F ()
or-T-to Z Z ()

or-T-from : (a b : V) → (a ≡ T) ⊎ (b ≡ T) → zor a b ≡ T
or-T-from T T _ = refl
or-T-from T F _ = refl
or-T-from T Z _ = refl
or-T-from F T _ = refl
or-T-from F F (inl ())
or-T-from F F (inr ())
or-T-from F Z (inl ())
or-T-from F Z (inr ())
or-T-from Z T _ = refl
or-T-from Z F (inl ())
or-T-from Z F (inr ())
or-T-from Z Z (inl ())
or-T-from Z Z (inr ())

absurd : {a b : V} → (a ==V b) ≡ false → a ≡ b → {A : Set} → A
absurd {a} {b} e h = ⊥-elim (diff a b e h)

-- One-sided agreement that is not equality is exactly F against Z.
pt-gap : (a b : V) → (a ≡ T) ↔ (b ≡ T) → ¬ (a ≡ b) → ((a ≡ F) × (b ≡ Z)) ⊎ ((a ≡ Z) × (b ≡ F))
pt-gap T T i ne = ⊥-elim (ne refl)
pt-gap T F i ne = absurd refl (to i refl)
pt-gap T Z i ne = absurd refl (to i refl)
pt-gap F T i ne = absurd refl (from i refl)
pt-gap F F i ne = ⊥-elim (ne refl)
pt-gap F Z i ne = inl (refl , refl)
pt-gap Z T i ne = absurd refl (from i refl)
pt-gap Z F i ne = inr (refl , refl)
pt-gap Z Z i ne = ⊥-elim (ne refl)

-- Two-sided agreement is equality, the unverified value included.
pt-strong : (a b : V) → (((a ≡ T) ↔ (b ≡ T)) × ((a ≡ F) ↔ (b ≡ F))) ↔ (a ≡ b)
pt-strong a b = mk↔ (fwd a b) bwd
  where
  fwd : (a b : V) → ((a ≡ T) ↔ (b ≡ T)) × ((a ≡ F) ↔ (b ≡ F)) → a ≡ b
  fwd T T h = refl
  fwd T F h = absurd refl (to (fst h) refl)
  fwd T Z h = absurd refl (to (fst h) refl)
  fwd F T h = absurd refl (from (fst h) refl)
  fwd F F h = refl
  fwd F Z h = absurd refl (to (snd h) refl)
  fwd Z T h = absurd refl (from (fst h) refl)
  fwd Z F h = absurd refl (from (snd h) refl)
  fwd Z Z h = refl
  bwd : a ≡ b → ((a ≡ T) ↔ (b ≡ T)) × ((a ≡ F) ↔ (b ≡ F))
  bwd refl = mk↔ (λ x → x) (λ x → x) , mk↔ (λ x → x) (λ x → x)

------------------------------------------------------------------------
-- The classical theorem, refuted on unverified data

compl-ext-fails-dirty : Σ (ZSet ⊤) (λ A → Σ (ZSet ⊤) (λ B → Coext A B × ¬ Coext (compl A) (compl B)))
compl-ext-fails-dirty = (λ _ → F) , (λ _ → Z) , (λ _ → mk↔ (λ ()) (λ ())) , (λ h → diff F T refl (to (h tt) refl))

not-compl-ext : ¬ ((A B : ZSet ⊤) → Coext A B → Coext (compl A) (compl B))
not-compl-ext h with compl-ext-fails-dirty
... | A , B , hc , hn = hn (h A B hc)

coext-gap : {α : Set} (A B : ZSet α) → Coext A B → (x : α) → ¬ (A x ≡ B x) →
            ((A x ≡ F) × (B x ≡ Z)) ⊎ ((A x ≡ Z) × (B x ≡ F))
coext-gap A B h x hx = pt-gap (A x) (B x) (h x) hx

------------------------------------------------------------------------
-- What holds

same-coext : {α : Set} {A B : ZSet α} → Same A B → Coext A B
same-coext h x = mk↔ (λ hx → trans (sym (h x)) hx) (λ hx → trans (h x) hx)

same-compl : {α : Set} {A B : ZSet α} → Same A B → Same (compl A) (compl B)
same-compl h x = cong znot (h x)

same-inter : {α : Set} {A B C D : ZSet α} → Same A B → Same C D → Same (inter A C) (inter B D)
same-inter h1 h2 x = cong₂ zand (h1 x) (h2 x)

same-union : {α : Set} {A B C D : ZSet α} → Same A B → Same C D → Same (union A C) (union B D)
same-union h1 h2 x = cong₂ zor (h1 x) (h2 x)

coext-clean-same : {α : Set} (A B : ZSet α) → Clean A → Clean B → Coext A B → Same A B
coext-clean-same A B hA hB h x = verdict-eq (A x) (B x) (hA x) (hB x) (h x)

compl-ext-clean : {α : Set} (A B : ZSet α) → Clean A → Clean B → Coext A B → Coext (compl A) (compl B)
compl-ext-clean A B hA hB h = same-coext (same-compl (coext-clean-same A B hA hB h))

scoext-iff-same : {α : Set} (A B : ZSet α) → SCoext A B ↔ Same A B
scoext-iff-same A B = mk↔ (λ h x → to (pt-strong (A x) (B x)) (h x)) (λ h x → from (pt-strong (A x) (B x)) (h x))

compl-ext-strong : {α : Set} (A B : ZSet α) → SCoext A B → SCoext (compl A) (compl B)
compl-ext-strong A B h = from (scoext-iff-same (compl A) (compl B)) (same-compl (to (scoext-iff-same A B) h))

inter-ext-strong : {α : Set} (A B C D : ZSet α) → SCoext A B → SCoext C D → SCoext (inter A C) (inter B D)
inter-ext-strong A B C D h1 h2 =
  from (scoext-iff-same (inter A C) (inter B D)) (same-inter (to (scoext-iff-same A B) h1) (to (scoext-iff-same C D) h2))

union-ext-strong : {α : Set} (A B C D : ZSet α) → SCoext A B → SCoext C D → SCoext (union A C) (union B D)
union-ext-strong A B C D h1 h2 =
  from (scoext-iff-same (union A C) (union B D)) (same-union (to (scoext-iff-same A B) h1) (to (scoext-iff-same C D) h2))

------------------------------------------------------------------------
-- One-sided extensionality survives ∩ and ∪: only ¬ lets the unverified through

inter-coext : {α : Set} (A B C D : ZSet α) → Coext A B → Coext C D → Coext (inter A C) (inter B D)
inter-coext A B C D h1 h2 x = mk↔ fwd bwd
  where
  fwd : zand (A x) (C x) ≡ T → zand (B x) (D x) ≡ T
  fwd h with and-T-to (A x) (C x) h
  ... | p , q = and-T-from (to (h1 x) p , to (h2 x) q)
  bwd : zand (B x) (D x) ≡ T → zand (A x) (C x) ≡ T
  bwd h with and-T-to (B x) (D x) h
  ... | p , q = and-T-from (from (h1 x) p , from (h2 x) q)

union-coext : {α : Set} (A B C D : ZSet α) → Coext A B → Coext C D → Coext (union A C) (union B D)
union-coext A B C D h1 h2 x = mk↔ fwd bwd
  where
  fwd : zor (A x) (C x) ≡ T → zor (B x) (D x) ≡ T
  fwd h with or-T-to (A x) (C x) h
  ... | inl p = or-T-from (B x) (D x) (inl (to (h1 x) p))
  ... | inr q = or-T-from (B x) (D x) (inr (to (h2 x) q))
  bwd : zor (B x) (D x) ≡ T → zor (A x) (C x) ≡ T
  bwd h with or-T-to (B x) (D x) h
  ... | inl p = or-T-from (A x) (C x) (inl (from (h1 x) p))
  ... | inr q = or-T-from (A x) (C x) (inr (from (h2 x) q))

-- The earned members of a complement are exactly the REFUTED members — not the "non-members".
compl-members : {α : Set} (A : ZSet α) (x : α) → (compl A x ≡ T) ↔ (A x ≡ F)
compl-members A x = v-not-T (A x)
