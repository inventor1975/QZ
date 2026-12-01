-- VR.Continuum.ListCore — the list library of the operational continuum. Twin of
-- ../VR/VRCycle/VR/Continuum/ListCore.lean (whose reason to exist — core list lemmas carrying propext in Lean —
-- does not arise in Agda; the lemmas are kept because the continuum uses them).
-- Not needed here: range_loop_append / length_range_loop (Lean's List.range implementation; here range (suc n) =
-- range n ++ [n] by definition) and nth_eq_getElem (Lean's getElem). Statement form: Lean's `n + 1` is `suc n`.
module VR.Continuum.ListCore where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List

append-assoc' : {A : Set} (a b c : List A) → (a ++ b) ++ c ≡ a ++ (b ++ c)
append-assoc' = ++-assoc

map-append' : {A B : Set} (f : A → B) (a b : List A) → map f (a ++ b) ≡ map f a ++ map f b
map-append' f [] b = refl
map-append' f (x ∷ t) b = cong (f x ∷_) (map-append' f t b)

length-append-singleton : {A : Set} (b : A) (s : List A) → length (s ++ (b ∷ [])) ≡ suc (length s)
length-append-singleton b [] = refl
length-append-singleton b (x ∷ t) = cong suc (length-append-singleton b t)

range-succ' : (n : ℕ) → range (suc n) ≡ range n ++ (n ∷ [])
range-succ' n = refl

append-nil' : {A : Set} (l : List A) → l ++ [] ≡ l
append-nil' [] = refl
append-nil' (x ∷ t) = cong (x ∷_) (append-nil' t)

length-map' : {A B : Set} (f : A → B) (l : List A) → length (map f l) ≡ length l
length-map' f [] = refl
length-map' f (x ∷ t) = cong suc (length-map' f t)

length-range' : (n : ℕ) → length (range n) ≡ n
length-range' zero = refl
length-range' (suc n) = trans (length-append-singleton n (range n)) (cong suc (length-range' n))

nil-ne-snoc : {A : Set} (bs : List A) (y : A) → ¬ ([] ≡ bs ++ (y ∷ []))
nil-ne-snoc [] y ()
nil-ne-snoc (b ∷ bs) y ()

-- a ++ [x] = b ++ [y] forces a = b.
append-singleton-inj-left : {A : Set} {x y : A} (a b : List A) → a ++ (x ∷ []) ≡ b ++ (y ∷ []) → a ≡ b
append-singleton-inj-left [] [] h = refl
append-singleton-inj-left {x = x} {y} [] (b ∷ bs) h = ⊥-elim (nil-ne-snoc bs y (∷-injʳ h))
append-singleton-inj-left {x = x} {y} (a ∷ as) [] h = ⊥-elim (nil-ne-snoc as x (sym (∷-injʳ h)))
append-singleton-inj-left (a ∷ as) (b ∷ bs) h = cong₂ _∷_ (∷-injˡ h) (append-singleton-inj-left as bs (∷-injʳ h))

-- Halving without / and %: the quotient and the parity bit, two steps at a time.
halve : ℕ → ℕ × Bool
halve zero = 0 , false
halve (suc zero) = 0 , true
halve (suc (suc n)) = suc (fst (halve n)) , snd (halve n)

halve-double : (q : ℕ) → halve (q + q) ≡ (q , false)
halve-double zero = refl
halve-double (suc q) rewrite +-suc q q | halve-double q = refl

halve-double-succ : (q : ℕ) → halve (suc (q + q)) ≡ (q , true)
halve-double-succ zero = refl
halve-double-succ (suc q) rewrite +-suc q q | halve-double-succ q = refl

halve-fst-le : (n : ℕ) → fst (halve n) ≤ n
halve-fst-le zero = z≤n
halve-fst-le (suc zero) = z≤n
halve-fst-le (suc (suc n)) = s≤s (≤-trans (halve-fst-le n) ≤-suc)

-- The i-th entry, or nothing past the end.
nth : {A : Set} → List A → ℕ → Maybe A
nth [] i = nothing
nth (a ∷ l) zero = just a
nth (a ∷ l) (suc i) = nth l i

nth-append-left : {A : Set} (l m : List A) (i : ℕ) → suc i ≤ length l → nth (l ++ m) i ≡ nth l i
nth-append-left [] m i ()
nth-append-left (a ∷ l) m zero _ = refl
nth-append-left (a ∷ l) m (suc i) (s≤s h) = nth-append-left l m i h

nth-append-length : {A : Set} (x : A) (l : List A) → nth (l ++ (x ∷ [])) (length l) ≡ just x
nth-append-length x [] = refl
nth-append-length x (a ∷ l) = nth-append-length x l

nth-eq-none : {A : Set} (l : List A) (i : ℕ) → length l ≤ i → nth l i ≡ nothing
nth-eq-none [] i _ = refl
nth-eq-none (a ∷ l) zero ()
nth-eq-none (a ∷ l) (suc i) (s≤s h) = nth-eq-none l i h

-- Two lists of equal length that read the same everywhere are equal.
nth-ext : {A : Set} (l m : List A) → length l ≡ length m → ((i : ℕ) → nth l i ≡ nth m i) → l ≡ m
nth-ext [] [] _ _ = refl
nth-ext [] (b ∷ m) () _
nth-ext (a ∷ l) [] () _
nth-ext (a ∷ l) (b ∷ m) h hn = cong₂ _∷_ (just-inj (hn 0)) (nth-ext l m (suc-inj h) (λ i → hn (suc i)))

length-append' : {A : Set} (a b : List A) → length (a ++ b) ≡ length a + length b
length-append' = length-++

take-length' : {A : Set} (l : List A) → take (length l) l ≡ l
take-length' [] = refl
take-length' (a ∷ l) = cong (a ∷_) (take-length' l)

take-append-of-le : {A : Set} (l m : List A) (k : ℕ) → k ≤ length l → take k (l ++ m) ≡ take k l
take-append-of-le l m zero _ = refl
take-append-of-le [] m (suc k) ()
take-append-of-le (a ∷ l) m (suc k) (s≤s h) = cong (a ∷_) (take-append-of-le l m k h)

-- A just-reading is a member; a member is read at some index.
mem-of-nth : {A : Set} (l : List A) (n : ℕ) {x : A} → nth l n ≡ just x → x ∈ l
mem-of-nth [] n ()
mem-of-nth (a ∷ l) zero h with just-inj h
... | refl = here
mem-of-nth (a ∷ l) (suc n) h = there (mem-of-nth l n h)

nth-of-mem : {A : Set} {x : A} {l : List A} → x ∈ l → Σ ℕ (λ n → nth l n ≡ just x)
nth-of-mem here = 0 , refl
nth-of-mem (there h) = suc (fst (nth-of-mem h)) , snd (nth-of-mem h)

mem-cons-iff : {A : Set} {a b : A} {l : List A} → a ∈ (b ∷ l) ↔ ((a ≡ b) ⊎ a ∈ l)
mem-cons-iff = mk↔ (λ { here → inl refl ; (there h) → inr h }) (λ { (inl refl) → here ; (inr h) → there h })

mem-++-to : {A : Set} {a : A} (l m : List A) → a ∈ (l ++ m) → a ∈ l ⊎ a ∈ m
mem-++-to [] m h = inr h
mem-++-to (b ∷ l) m here = inl here
mem-++-to (b ∷ l) m (there h) with mem-++-to l m h
... | inl hl = inl (there hl)
... | inr hm = inr hm

mem-++-from : {A : Set} {a : A} (l m : List A) → a ∈ l ⊎ a ∈ m → a ∈ (l ++ m)
mem-++-from [] m (inl ())
mem-++-from [] m (inr h) = h
mem-++-from (b ∷ l) m (inl here) = here
mem-++-from (b ∷ l) m (inl (there hl)) = there (mem-++-from l m (inl hl))
mem-++-from (b ∷ l) m (inr hm) = there (mem-++-from l m (inr hm))

mem-append-iff : {A : Set} {a : A} (l m : List A) → a ∈ (l ++ m) ↔ (a ∈ l ⊎ a ∈ m)
mem-append-iff l m = mk↔ (mem-++-to l m) (mem-++-from l m)

mem-map-to : {A B : Set} (f : A → B) {b : B} (l : List A) → b ∈ map f l → Σ A (λ a → a ∈ l × f a ≡ b)
mem-map-to f [] ()
mem-map-to f (a ∷ l) here = a , here , refl
mem-map-to f (a ∷ l) (there h) with mem-map-to f l h
... | a' , ha' , e = a' , there ha' , e

mem-map-from : {A B : Set} (f : A → B) {b : B} (l : List A) → Σ A (λ a → a ∈ l × f a ≡ b) → b ∈ map f l
mem-map-from f (x ∷ l) (a , here , refl) = here
mem-map-from f (x ∷ l) (a , there ha , e) = there (mem-map-from f l (a , ha , e))

mem-map-iff : {A B : Set} (f : A → B) {b : B} (l : List A) → b ∈ map f l ↔ Σ A (λ a → a ∈ l × f a ≡ b)
mem-map-iff f l = mk↔ (mem-map-to f l) (mem-map-from f l)

mem-filter-to : {A : Set} (p : A → Bool) {a : A} (l : List A) → a ∈ filter p l → a ∈ l × p a ≡ true
mem-filter-to p [] ()
mem-filter-to p (b ∷ l) h with p b in eq
mem-filter-to p (b ∷ l) here | true = here , eq
mem-filter-to p (b ∷ l) (there h) | true = there (fst (mem-filter-to p l h)) , snd (mem-filter-to p l h)
mem-filter-to p (b ∷ l) h | false = there (fst (mem-filter-to p l h)) , snd (mem-filter-to p l h)

mem-filter-from : {A : Set} (p : A → Bool) {a : A} (l : List A) → a ∈ l → p a ≡ true → a ∈ filter p l
mem-filter-from p (b ∷ l) here hp with p b
mem-filter-from p (b ∷ l) here refl | .true = here
mem-filter-from p (b ∷ l) (there h) hp with p b
... | true = there (mem-filter-from p l h hp)
... | false = mem-filter-from p l h hp

mem-filter-iff : {A : Set} (p : A → Bool) {a : A} (l : List A) → a ∈ filter p l ↔ (a ∈ l × p a ≡ true)
mem-filter-iff p l = mk↔ (mem-filter-to p l) (λ { (h , hp) → mem-filter-from p l h hp })

mem-flatMap-to : {A B : Set} (f : A → List B) {b : B} (l : List A) → b ∈ flatMap f l → Σ A (λ a → a ∈ l × b ∈ f a)
mem-flatMap-to f [] ()
mem-flatMap-to f (a ∷ l) h with mem-++-to (f a) (flatMap f l) h
... | inl h' = a , here , h'
... | inr h' with mem-flatMap-to f l h'
...   | a' , ha' , hb = a' , there ha' , hb

mem-flatMap-from : {A B : Set} (f : A → List B) {b : B} (l : List A) → Σ A (λ a → a ∈ l × b ∈ f a) → b ∈ flatMap f l
mem-flatMap-from f (x ∷ l) (a , here , hb) = mem-++-from (f x) (flatMap f l) (inl hb)
mem-flatMap-from f (x ∷ l) (a , there ha , hb) = mem-++-from (f x) (flatMap f l) (inr (mem-flatMap-from f l (a , ha , hb)))

mem-flatMap-iff : {A B : Set} (f : A → List B) {b : B} (l : List A) → b ∈ flatMap f l ↔ Σ A (λ a → a ∈ l × b ∈ f a)
mem-flatMap-iff f l = mk↔ (mem-flatMap-to f l) (mem-flatMap-from f l)

bnot-eq-true-iff : {b : Bool} → (not b ≡ true) ↔ (b ≡ false)
bnot-eq-true-iff {true} = mk↔ (λ ()) (λ ())
bnot-eq-true-iff {false} = mk↔ (λ _ → refl) (λ _ → refl)

isYesD : {P : Set} → Dec P → Bool
isYesD (yes _) = true
isYesD (no _) = false

bnot-decide-eq-true-iff : {P : Set} (d : Dec P) → (not (isYesD d) ≡ true) ↔ ¬ P
bnot-decide-eq-true-iff (yes p) = mk↔ (λ ()) (λ np → ⊥-elim (np p))
bnot-decide-eq-true-iff (no np) = mk↔ (λ _ → np) (λ _ → refl)

-- Decidable membership by structural recursion.
decMem : {A : Set} → ((a b : A) → Dec (a ≡ b)) → (a : A) (l : List A) → Dec (a ∈ l)
decMem eq a [] = no (λ ())
decMem eq a (b ∷ l) with eq a b
... | yes refl = yes here
... | no ne with decMem eq a l
...   | yes h = yes (there h)
...   | no nh = no (λ { here → ne refl ; (there h) → nh h })

-- All sublists: subl (a ∷ l) = subl l ++ map (a ∷_) (subl l).
subl : {A : Set} → List A → List (List A)
subl [] = [] ∷ []
subl (a ∷ l) = subl l ++ map (a ∷_) (subl l)

filter-mem-subl : {A : Set} (p : A → Bool) (l : List A) → filter p l ∈ subl l
filter-mem-subl p [] = here
filter-mem-subl p (a ∷ l) with p a
... | true = mem-++-from (subl l) (map (a ∷_) (subl l)) (inr (mem-map-from (a ∷_) (subl l) (filter p l , filter-mem-subl p l , refl)))
... | false = mem-++-from (subl l) (map (a ∷_) (subl l)) (inl (filter-mem-subl p l))
