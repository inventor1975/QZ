-- ZTL.ZBackward — the backward pass of zbackward.py: minimal sets of grounds. Twin of ../ZTL/lean/ZBackward.lean
-- (2026-11-27; the curator: «после всего леан ещё и в Агда»). --safe --without-K, no postulates.
--
-- A set of n grounds is a mask (List Bool of length n). P is any property of masks (the judge, read as an oracle:
-- possible = some filling hits, guaranteed = every filling hits). fam P n = the minimal masks with P.
-- PROVED: fam-sound (members have P, no proper subset has P), fam-antichain, exists-minimal (every mask with P
-- contains a member — so an empty family means no mask has P; no monotonicity of P needed), guaranteed-possible,
-- already-iff (if the empty set has P, the family is exactly {∅}).
module ZTL.ZBackward where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc)
open import Prelude.List

-- ── masks, inclusion, size ─────────────────────────────────────────────────
masks : ℕ → List (List Bool)
masks zero = [] ∷ []
masks (suc n) = map (false ∷_) (masks n) ++ map (true ∷_) (masks n)

sub : List Bool → List Bool → Bool
sub [] [] = true
sub (a ∷ s) (b ∷ t) = (not a || b) && sub s t
sub [] (_ ∷ _) = false
sub (_ ∷ _) [] = false

pop : List Bool → ℕ
pop [] = zero
pop (true ∷ s) = suc (pop s)
pop (false ∷ s) = pop s

ltB : ℕ → ℕ → Bool
ltB _ zero = false
ltB zero (suc _) = true
ltB (suc a) (suc b) = ltB a b

psub : List Bool → List Bool → Bool
psub t s = sub t s && ltB (pop t) (pop s)

anyL : {A : Set} → (A → Bool) → List A → Bool
anyL p [] = false
anyL p (x ∷ xs) = p x || anyL p xs

minimalB : (List Bool → Bool) → ℕ → List Bool → Bool
minimalB P n s = P s && not (anyL (λ t → psub t s && P t) (masks n))

fam : (List Bool → Bool) → ℕ → List (List Bool)
fam P n = filter (minimalB P n) (masks n)

zeros : ℕ → List Bool
zeros zero = []
zeros (suc n) = false ∷ zeros n

-- ── Bool and list bookkeeping ──────────────────────────────────────────────
&&-split : {a b : Bool} → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
&&-split {true} {true} _ = refl , refl
&&-split {true} {false} ()
&&-split {false} ()

||-split : {a b : Bool} → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
||-split {true} _ = inl refl
||-split {false} h = inr h

any-exists : {A : Set} (p : A → Bool) (l : List A) → anyL p l ≡ true → Σ A (λ x → (x ∈ l) × (p x ≡ true))
any-exists p [] ()
any-exists p (x ∷ l) h with ||-split {p x} h
... | inl px = x , (here , px)
... | inr hl with any-exists p l hl
...   | y , (m , py) = y , (there m , py)

any-of-mem : {A : Set} (p : A → Bool) {x : A} {l : List A} → x ∈ l → p x ≡ true → anyL p l ≡ true
any-of-mem p {x} here px rewrite px = refl
any-of-mem p {l = y ∷ l} (there m) px with p y
... | true = refl
... | false = any-of-mem p m px

filter-l : {A : Set} (p : A → Bool) {x : A} (l : List A) → x ∈ filter p l → x ∈ l
filter-l p [] ()
filter-l p (y ∷ l) m with p y
filter-l p (y ∷ l) here | true = here
filter-l p (y ∷ l) (there m) | true = there (filter-l p l m)
filter-l p (y ∷ l) m | false = there (filter-l p l m)

filter-p : {A : Set} (p : A → Bool) {x : A} (l : List A) → x ∈ filter p l → p x ≡ true
filter-p p [] ()
filter-p p (y ∷ l) m with p y in eq
filter-p p (y ∷ l) here | true = eq
filter-p p (y ∷ l) (there m) | true = filter-p p l m
filter-p p (y ∷ l) m | false = filter-p p l m

filter-of : {A : Set} (p : A → Bool) {x : A} (l : List A) → x ∈ l → p x ≡ true → x ∈ filter p l
filter-of p (y ∷ l) here px rewrite px = here
filter-of p (y ∷ l) (there m) px with p y
... | true = there (filter-of p l m px)
... | false = filter-of p l m px

∈-++ˡ : {A : Set} {x : A} {l₁ : List A} (l₂ : List A) → x ∈ l₁ → x ∈ (l₁ ++ l₂)
∈-++ˡ l₂ here = here
∈-++ˡ l₂ (there m) = there (∈-++ˡ l₂ m)

∈-++ʳ : {A : Set} {x : A} (l₁ : List A) {l₂ : List A} → x ∈ l₂ → x ∈ (l₁ ++ l₂)
∈-++ʳ [] m = m
∈-++ʳ (_ ∷ l₁) m = there (∈-++ʳ l₁ m)

∈-map : {A B : Set} (f : A → B) {x : A} {l : List A} → x ∈ l → f x ∈ map f l
∈-map f here = here
∈-map f (there m) = there (∈-map f m)

-- ── inclusion ──────────────────────────────────────────────────────────────
sub-refl : (s : List Bool) → sub s s ≡ true
sub-refl [] = refl
sub-refl (true ∷ s) = sub-refl s
sub-refl (false ∷ s) = sub-refl s

sub-trans : (u t s : List Bool) → sub u t ≡ true → sub t s ≡ true → sub u s ≡ true
sub-trans [] [] [] _ _ = refl
sub-trans (a ∷ u) (b ∷ t) (c ∷ s) h1 h2 with &&-split {not a || b} h1 | &&-split {not b || c} h2
... | (x1 , y1) | (x2 , y2) with a | b | c
... | false | _ | false = sub-trans u t s y1 y2
... | false | _ | true = sub-trans u t s y1 y2
... | true | true | true = sub-trans u t s y1 y2
... | true | false | _ = ⊥-elim (true≢false (sym x1))
... | true | true | false = ⊥-elim (true≢false (sym x2))
sub-trans [] [] (_ ∷ _) _ ()
sub-trans [] (_ ∷ _) _ () _
sub-trans (_ ∷ _) [] _ () _
sub-trans (_ ∷ _) (_ ∷ _) [] _ ()

ltB-sound : (a b : ℕ) → ltB a b ≡ true → suc a ≤ b
ltB-sound _ zero ()
ltB-sound zero (suc b) _ = s≤s z≤n
ltB-sound (suc a) (suc b) h = s≤s (ltB-sound a b h)

≤-zero-suc : {a : ℕ} → suc a ≤ zero → ⊥
≤-zero-suc ()

-- ── the family ─────────────────────────────────────────────────────────────
fam-sound : (P : List Bool → Bool) (n : ℕ) (s : List Bool) → s ∈ fam P n →
  (s ∈ masks n) × ((P s ≡ true) × ((t : List Bool) → t ∈ masks n → psub t s ≡ true → P t ≡ false))
fam-sound P n s h = filter-l (minimalB P n) (masks n) h , (Ps , noP)
  where
  hmin = filter-p (minimalB P n) (masks n) h
  Ps : P s ≡ true
  Ps = fst (&&-split {P s} hmin)
  hno : not (anyL (λ t → psub t s && P t) (masks n)) ≡ true
  hno = snd (&&-split {P s} hmin)
  noP : (t : List Bool) → t ∈ masks n → psub t s ≡ true → P t ≡ false
  noP t tm hps with P t in eq
  ... | false = refl
  ... | true with any-of-mem (λ t → psub t s && P t) tm (subst-and hps eq)
    where
    subst-and : psub t s ≡ true → P t ≡ true → (psub t s && P t) ≡ true
    subst-and a b rewrite a | b = refl
  ...   | any = ⊥-elim (true≢false (trans (sym hno) (cong not any)))

fam-antichain : (P : List Bool → Bool) (n : ℕ) (s t : List Bool) → s ∈ fam P n → t ∈ fam P n →
  psub t s ≡ true → ⊥
fam-antichain P n s t hs ht hts with fam-sound P n s hs | fam-sound P n t ht
... | (_ , (_ , noP)) | (tm , (Pt , _)) = true≢false (trans (sym Pt) (noP t tm hts))

not-false : (a b : Bool) → (a && not b) ≡ false → a ≡ true → b ≡ true
not-false a true _ _ = refl
not-false a false h ha rewrite ha = ⊥-elim (true≢false h)

pred-≤ : {a b : ℕ} → suc a ≤ suc b → a ≤ b
pred-≤ (s≤s h) = h

exists-minimal : (P : List Bool → Bool) (n k : ℕ) (s : List Bool) → pop s ≤ k → s ∈ masks n → P s ≡ true →
  Σ (List Bool) (λ t → (t ∈ fam P n) × (sub t s ≡ true))
exists-minimal P n k s hk hm hP with minimalB P n s in hmin
... | true = s , (filter-of (minimalB P n) (masks n) hm hmin , sub-refl s)
... | false with any-exists (λ t → psub t s && P t) (masks n)
                  (not-false (P s) (anyL (λ t → psub t s && P t) (masks n)) hmin hP)
...   | t , (tm , ht) with &&-split {psub t s} ht
...     | (hps , hPt) with &&-split {sub t s} hps
...       | (hst , hlt) = go k hk
  where
  lt : suc (pop t) ≤ pop s
  lt = ltB-sound (pop t) (pop s) hlt
  go : (k : ℕ) → pop s ≤ k → Σ (List Bool) (λ u → (u ∈ fam P n) × (sub u s ≡ true))
  go zero h0 = ⊥-elim (≤-zero-suc (≤-trans lt h0))
  go (suc k) hk' with exists-minimal P n k t (pred-≤ (≤-trans lt hk')) tm hPt
  ... | u , (uf , hut) = u , (uf , sub-trans u t s hut hst)

-- ── possible and guaranteed ────────────────────────────────────────────────
fills : List Bool → List (List (Maybe Bool))
fills [] = [] ∷ []
fills (false ∷ s) = map (nothing ∷_) (fills s)
fills (true ∷ s) = map (just false ∷_) (fills s) ++ map (just true ∷_) (fills s)

possibleB guaranteedB : (List (Maybe Bool) → Bool) → List Bool → Bool
possibleB hits s = anyL hits (fills s)
guaranteedB hits s = all hits (fills s)

fills-nonempty : (s : List Bool) → Σ (List (Maybe Bool)) (λ w → w ∈ fills s)
fills-nonempty [] = [] , here
fills-nonempty (false ∷ s) with fills-nonempty s
... | w , m = (nothing ∷ w) , ∈-map _ m
fills-nonempty (true ∷ s) with fills-nonempty s
... | w , m = (just false ∷ w) , ∈-++ˡ _ (∈-map _ m)

all-mem : {A : Set} (p : A → Bool) {x : A} (l : List A) → all p l ≡ true → x ∈ l → p x ≡ true
all-mem p (y ∷ l) h here = fst (&&-split {p y} h)
all-mem p (y ∷ l) h (there m) = all-mem p l (snd (&&-split {p y} h)) m

guaranteed-possible : (hits : List (Maybe Bool) → Bool) (s : List Bool) →
  guaranteedB hits s ≡ true → possibleB hits s ≡ true
guaranteed-possible hits s h with fills-nonempty s
... | w , m = any-of-mem hits m (all-mem hits (fills s) h m)

-- ── psub is proper inclusion; the already-reached case ─────────────────────
≤-suc-r : {a b : ℕ} → a ≤ b → a ≤ suc b
≤-suc-r z≤n = z≤n
≤-suc-r (s≤s h) = s≤s (≤-suc-r h)

sub-pop-le : (t s : List Bool) → sub t s ≡ true → pop t ≤ pop s
sub-pop-le [] [] _ = z≤n
sub-pop-le (a ∷ t) (b ∷ s) h with &&-split {not a || b} h
... | (ha , hb) with a | b
... | false | false = sub-pop-le t s hb
... | false | true = ≤-suc-r (sub-pop-le t s hb)
... | true | true = s≤s (sub-pop-le t s hb)
... | true | false = ⊥-elim (true≢false (sym ha))
sub-pop-le [] (_ ∷ _) ()
sub-pop-le (_ ∷ _) [] ()

suc-not-le : {a : ℕ} → suc a ≤ a → ⊥
suc-not-le {suc a} (s≤s h) = suc-not-le h

sub-pop-eq : (t s : List Bool) → sub t s ≡ true → pop t ≡ pop s → t ≡ s
sub-pop-eq [] [] _ _ = refl
sub-pop-eq (a ∷ t) (b ∷ s) h hp with &&-split {not a || b} h
... | (ha , hb) with a | b
... | false | false = cong (false ∷_) (sub-pop-eq t s hb hp)
... | true | true = cong (true ∷_) (sub-pop-eq t s hb (suc-inj hp))
... | true | false = ⊥-elim (true≢false (sym ha))
... | false | true = ⊥-elim (suc-not-le (substL hp (sub-pop-le t s hb)))
  where
  substL : {x y z : ℕ} → x ≡ y → x ≤ z → y ≤ z
  substL refl h = h
sub-pop-eq [] (_ ∷ _) ()
sub-pop-eq (_ ∷ _) [] ()

ltB-of : (a b : ℕ) → suc a ≤ b → ltB a b ≡ true
ltB-of zero (suc b) _ = refl
ltB-of (suc a) (suc b) (s≤s h) = ltB-of a b h

le-or-gt : (a b : ℕ) → (suc a ≤ b) ⊎ (b ≤ a)
le-or-gt a zero = inr z≤n
le-or-gt zero (suc b) = inl (s≤s z≤n)
le-or-gt (suc a) (suc b) with le-or-gt a b
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

le-antisym : {a b : ℕ} → a ≤ b → b ≤ a → a ≡ b
le-antisym z≤n z≤n = refl
le-antisym (s≤s h) (s≤s h') = cong suc (le-antisym h h')

psub-iff : (t s : List Bool) → (psub t s ≡ true) ↔ ((sub t s ≡ true) × ¬ (t ≡ s))
psub-iff t s = mk↔ to' from'
  where
  to' : psub t s ≡ true → (sub t s ≡ true) × ¬ (t ≡ s)
  to' h with &&-split {sub t s} h
  ... | (h1 , h2) = h1 , λ { refl → suc-not-le (ltB-sound (pop t) (pop t) h2) }
  from' : (sub t s ≡ true) × ¬ (t ≡ s) → psub t s ≡ true
  from' (h1 , hne) with le-or-gt (pop t) (pop s)
  ... | inl lt rewrite h1 | ltB-of (pop t) (pop s) lt = refl
  ... | inr ge = ⊥-elim (hne (sub-pop-eq t s h1 (le-antisym (sub-pop-le t s h1) ge)))

zeros-mem : (n : ℕ) → zeros n ∈ masks n
zeros-mem zero = here
zeros-mem (suc n) = ∈-++ˡ _ (∈-map _ (zeros-mem n))

pop-zeros : (n : ℕ) → pop (zeros n) ≡ zero
pop-zeros zero = refl
pop-zeros (suc n) = pop-zeros n

∈-map⁻' : {A B : Set} (f : A → B) {y : B} (l : List A) → y ∈ map f l → Σ A (λ x → (x ∈ l) × (f x ≡ y))
∈-map⁻' f (x ∷ l) here = x , (here , refl)
∈-map⁻' f (x ∷ l) (there m) with ∈-map⁻' f l m
... | z , (mz , e) = z , (there mz , e)

∈-++⁻' : {A : Set} {x : A} (l₁ l₂ : List A) → x ∈ (l₁ ++ l₂) → (x ∈ l₁) ⊎ (x ∈ l₂)
∈-++⁻' [] l₂ m = inr m
∈-++⁻' (_ ∷ l₁) l₂ here = inl here
∈-++⁻' (_ ∷ l₁) l₂ (there m) with ∈-++⁻' l₁ l₂ m
... | inl a = inl (there a)
... | inr b = inr b

zeros-sub : (n : ℕ) (s : List Bool) → s ∈ masks n → sub (zeros n) s ≡ true
zeros-sub zero .[] here = refl
zeros-sub zero _ (there ())
zeros-sub (suc n) s m with ∈-++⁻' (map (false ∷_) (masks n)) _ m
... | inl m1 with ∈-map⁻' _ (masks n) m1
...   | u , (mu , refl) = zeros-sub n u mu
zeros-sub (suc n) s m | inr m2 with ∈-map⁻' _ (masks n) m2
...   | u , (mu , refl) = zeros-sub n u mu

-- if the empty set already has P, the family is exactly {∅}
already-iff : (P : List Bool → Bool) (n : ℕ) → P (zeros n) ≡ true → (s : List Bool) → (s ∈ fam P n) ↔ (s ≡ zeros n)
already-iff P n h0 s = mk↔ to' from'
  where
  to' : s ∈ fam P n → s ≡ zeros n
  to' hs with fam-sound P n s hs
  ... | (hm , (_ , noP)) with le-or-gt zero (pop s)
  ...   | inl lt = ⊥-elim (true≢false (trans (sym h0) (noP (zeros n) (zeros-mem n) hps)))
    where
    hps : psub (zeros n) s ≡ true
    hps rewrite zeros-sub n s hm | pop-zeros n = ltB-of zero (pop s) lt
  ...   | inr ge = sym (sub-pop-eq (zeros n) s (zeros-sub n s hm) (trans (pop-zeros n) (le-antisym z≤n ge)))
  from' : s ≡ zeros n → s ∈ fam P n
  from' refl = filter-of (minimalB P n) (masks n) (zeros-mem n) (mk-min' (no-smaller (masks n)))
    where
    mk-min' : anyL (λ t → psub t (zeros n) && P t) (masks n) ≡ false → minimalB P n (zeros n) ≡ true
    mk-min' ha rewrite h0 | ha = refl
    no-smaller : (l : List (List Bool)) → anyL (λ t → psub t (zeros n) && P t) l ≡ false
    no-smaller [] = refl
    no-smaller (t ∷ l) with sub t (zeros n) && ltB (pop t) (pop (zeros n)) in hp
    ... | false = no-smaller l
    ... | true = ⊥-elim (absurd (snd (&&-split {sub t (zeros n)} hp)))
      where
      absurd : ltB (pop t) (pop (zeros n)) ≡ true → ⊥
      absurd h rewrite pop-zeros n with ltB-sound (pop t) zero h
      ... | ()
