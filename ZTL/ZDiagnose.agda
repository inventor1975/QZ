-- ZTL.ZDiagnose — zdiagnose.py: the diagnoses are the minimal hitting sets of the conflicts. Twin of
-- ../ZTL/lean/ZDiagnose.lean (2026-11-27). --safe --without-K, no postulates.
--
-- On the claim ⋀_c ⋁_{p∈c} ¬p (every conflict has a false premise), a set H of premises can EARN it (some filling of
-- H does) exactly when H meets every conflict: possible-iff-hits. So zbackward's possible family IS the family of
-- minimal hitting sets: diagnoses-are-hitting-sets (Reiter, 1987, as a theorem about this encoding).
module ZTL.ZDiagnose where

open import Prelude.Base
open import Prelude.List
open import ZTL.ZBackward

meets : List Bool → List Bool → Bool
meets [] [] = false
meets (a ∷ c) (b ∷ h) = (a && b) || meets c h
meets [] (_ ∷ _) = false
meets (_ ∷ _) [] = false

hitsAll : List (List Bool) → List Bool → Bool
hitsAll cs h = all (λ c → meets c h) cs

isF : Maybe Bool → Bool
isF nothing = false
isF (just false) = true
isF (just true) = false

hasF : List Bool → List (Maybe Bool) → Bool
hasF [] [] = false
hasF (a ∷ c) (x ∷ w) = (a && isF x) || hasF c w
hasF [] (_ ∷ _) = false
hasF (_ ∷ _) [] = false

earnedW : List (List Bool) → List (Maybe Bool) → Bool
earnedW cs w = all (λ c → hasF c w) cs

allF : List Bool → List (Maybe Bool)
allF [] = []
allF (false ∷ h) = nothing ∷ allF h
allF (true ∷ h) = just false ∷ allF h

allF-mem : (h : List Bool) → allF h ∈ fills h
allF-mem [] = here
allF-mem (false ∷ h) = ∈-map _ (allF-mem h)
allF-mem (true ∷ h) = ∈-++ˡ _ (∈-map _ (allF-mem h))

-- inverses of ∈ over map and ++
∈-map⁻ : {A B : Set} (f : A → B) {y : B} (l : List A) → y ∈ map f l → Σ A (λ x → (x ∈ l) × (f x ≡ y))
∈-map⁻ f (x ∷ l) here = x , (here , refl)
∈-map⁻ f (x ∷ l) (there m) with ∈-map⁻ f l m
... | z , (mz , e) = z , (there mz , e)

∈-++⁻ : {A : Set} {x : A} (l₁ l₂ : List A) → x ∈ (l₁ ++ l₂) → (x ∈ l₁) ⊎ (x ∈ l₂)
∈-++⁻ [] l₂ m = inr m
∈-++⁻ (_ ∷ l₁) l₂ here = inl here
∈-++⁻ (_ ∷ l₁) l₂ (there m) with ∈-++⁻ l₁ l₂ m
... | inl a = inl (there a)
... | inr b = inr b

meets-hasF : (c h : List Bool) → meets c h ≡ true → hasF c (allF h) ≡ true
meets-hasF [] [] ()
meets-hasF (a ∷ c) (false ∷ h) e with a
... | true = meets-hasF c h e
... | false = meets-hasF c h e
meets-hasF (a ∷ c) (true ∷ h) e with a
... | true = refl
... | false = meets-hasF c h e
meets-hasF [] (_ ∷ _) ()
meets-hasF (_ ∷ _) [] ()

hasF-meets : (c h : List Bool) (w : List (Maybe Bool)) → w ∈ fills h → hasF c w ≡ true → meets c h ≡ true
hasF-meets [] [] .[] here ()
hasF-meets [] [] _ (there ())
hasF-meets (a ∷ c) (false ∷ h) w m e with ∈-map⁻ _ (fills h) m
... | u , (mu , refl) with a
...   | true = hasF-meets c h u mu e
...   | false = hasF-meets c h u mu e
hasF-meets (a ∷ c) (true ∷ h) w m e with ∈-++⁻ (map (just false ∷_) (fills h)) _ m
... | inl m1 with ∈-map⁻ _ (fills h) m1
...   | u , (mu , refl) with a
...     | true = refl
...     | false = hasF-meets c h u mu e
hasF-meets (a ∷ c) (true ∷ h) w m e | inr m2 with ∈-map⁻ _ (fills h) m2
...   | u , (mu , refl) with a
...     | true = refl
...     | false = hasF-meets c h u mu e
hasF-meets [] (false ∷ h) w m e with ∈-map⁻ _ (fills h) m
... | u , (mu , refl) = ⊥-elim (true≢false (sym e))
hasF-meets [] (true ∷ h) w m e with ∈-++⁻ (map (just false ∷_) (fills h)) _ m
... | inl m1 with ∈-map⁻ _ (fills h) m1
...   | u , (mu , refl) = ⊥-elim (true≢false (sym e))
hasF-meets [] (true ∷ h) w m e | inr m2 with ∈-map⁻ _ (fills h) m2
...   | u , (mu , refl) = ⊥-elim (true≢false (sym e))
hasF-meets (_ ∷ _) [] .[] here ()
hasF-meets (_ ∷ _) [] _ (there ())

all-of : {A : Set} (p : A → Bool) (l : List A) → ((x : A) → x ∈ l → p x ≡ true) → all p l ≡ true
all-of p [] _ = refl
all-of p (x ∷ l) h rewrite h x here = all-of p l (λ y m → h y (there m))

-- (1) a set can earn the claim iff it meets every conflict
possible-iff-hits : (cs : List (List Bool)) (h : List Bool) → possibleB (earnedW cs) h ≡ hitsAll cs h
possible-iff-hits cs h with hitsAll cs h in hh
... | true = any-of-mem (earnedW cs) (allF-mem h)
               (all-of _ cs (λ c m → meets-hasF c h (all-mem (λ c → meets c h) cs hh m)))
... | false with possibleB (earnedW cs) h in hp
...   | false = refl
...   | true with any-exists (earnedW cs) (fills h) hp
...     | w , (mw , ew) = ⊥-elim (true≢false (trans (sym (all-of _ cs (λ c m →
            hasF-meets c h w mw (all-mem (λ c → hasF c w) cs ew m)))) hh))

filter-congr : {A : Set} (p q : A → Bool) → ((x : A) → p x ≡ q x) → (l : List A) → filter p l ≡ filter q l
filter-congr p q e [] = refl
filter-congr p q e (x ∷ l) rewrite e x | filter-congr p q e l = refl

any-congr : {A : Set} (p q : A → Bool) → ((x : A) → p x ≡ q x) → (l : List A) → anyL p l ≡ anyL q l
any-congr p q e [] = refl
any-congr p q e (x ∷ l) rewrite e x | any-congr p q e l = refl

fam-congr : (P Q : List Bool → Bool) (n : ℕ) → ((s : List Bool) → P s ≡ Q s) → fam P n ≡ fam Q n
fam-congr P Q n e = filter-congr _ _ (λ s → step s) (masks n)
  where
  step : (s : List Bool) → minimalB P n s ≡ minimalB Q n s
  step s rewrite e s | any-congr (λ t → psub t s && P t) (λ t → psub t s && Q t)
                         (λ t → cong (psub t s &&_) (e t)) (masks n) = refl

-- (2) THE DIAGNOSES ARE THE MINIMAL HITTING SETS
diagnoses-are-hitting-sets : (cs : List (List Bool)) (n : ℕ) → fam (possibleB (earnedW cs)) n ≡ fam (hitsAll cs) n
diagnoses-are-hitting-sets cs n = fam-congr _ _ n (possible-iff-hits cs)
