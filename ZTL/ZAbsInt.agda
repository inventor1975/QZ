-- ZTL.ZAbsInt — abstract interpretation (Cousot & Cousot 1977), and where our verdict is exact. (1) The Galois
-- connection α(S) ⊑ [a,b] ⟺ S ⊆ γ([a,b]), both directions. (2) For a threshold atom the verdict computed from the
-- interval alone EQUALS the verdict over the whole concrete value set — T, F and Z: nothing is paid. (3) The price is
-- paid exactly where a variable repeats: on [1,3] every v − v is 0 (concrete T), the decorrelated interval gives [0,2]
-- and Z. Not done: widening, narrowing, fixpoint transfer — one atom over one domain, not the method.
-- Twin of ../ZTL/lean/ZAbsInt.lean (own Boolean ≤ and truncated subtraction).
module ZTL.ZAbsInt where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-trans; ≤-refl)
open import Prelude.List using (_∈_; here; there; map)
open import ZTL.Values

bleN : ℕ → ℕ → Bool
bleN zero _ = true
bleN (suc _) zero = false
bleN (suc a) (suc b) = bleN a b

_∸_ : ℕ → ℕ → ℕ
zero ∸ _ = zero
suc a ∸ zero = suc a
suc a ∸ suc b = a ∸ b

le-of-ble : (a b : ℕ) → bleN a b ≡ true → a ≤ b
le-of-ble zero b _ = z≤n
le-of-ble (suc _) zero ()
le-of-ble (suc a) (suc b) h = s≤s (le-of-ble a b h)

ble-of-le : (a b : ℕ) → a ≤ b → bleN a b ≡ true
ble-of-le zero _ _ = refl
ble-of-le (suc a) zero ()
ble-of-le (suc a) (suc b) (s≤s h) = ble-of-le a b h

ble-false-of-lt : (a b : ℕ) → suc b ≤ a → bleN a b ≡ false
ble-false-of-lt zero _ ()
ble-false-of-lt (suc _) zero _ = refl
ble-false-of-lt (suc a) (suc b) (s≤s h) = ble-false-of-lt a b h

lt-of-ble-false : (a b : ℕ) → bleN a b ≡ false → suc b ≤ a
lt-of-ble-false zero _ ()
lt-of-ble-false (suc _) zero _ = s≤s z≤n
lt-of-ble-false (suc a) (suc b) h = s≤s (lt-of-ble-false a b h)

------------------------------------------------------------------------
-- The two domains and the connection

-- [lo,hi] is the BEST interval abstraction of S: it contains S and both endpoints are attained.
record Abstracts (S : List ℕ) (lo hi : ℕ) : Set where
  field
    low-mem : lo ∈ S
    high-mem : hi ∈ S
    bounded : (v : ℕ) → v ∈ S → (lo ≤ v) × (v ≤ hi)
open Abstracts public

inGamma : ℕ → ℕ → ℕ → Set
inGamma a b v = (a ≤ v) × (v ≤ b)

-- THE GALOIS CONNECTION.
galois : (S : List ℕ) (lo hi a b : ℕ) → Abstracts S lo hi → ((a ≤ lo) × (hi ≤ b)) ↔ ((v : ℕ) → v ∈ S → inGamma a b v)
galois S lo hi a b hA = mk↔
  (λ p v hv → ≤-trans (fst p) (fst (bounded hA v hv)) , ≤-trans (snd (bounded hA v hv)) (snd p))
  (λ h → fst (h lo (low-mem hA)) , snd (h hi (high-mem hA)))

------------------------------------------------------------------------
-- The atom, both sides

-- The verdict of x < c from the INTERVAL alone.
absLt : ℕ → ℕ → ℕ → V
absLt lo hi c = if bleN (suc hi) c then T else (if bleN c lo then F else Z)

allLt noneLt : ℕ → List ℕ → Bool
allLt c [] = true
allLt c (v ∷ r) = bleN (suc v) c && allLt c r
noneLt c [] = true
noneLt c (v ∷ r) = not (bleN (suc v) c) && noneLt c r

-- The verdict of x < c over the WHOLE concrete value set, by the generating principle.
conLt : ℕ → List ℕ → V
conLt c S = if allLt c S then T else (if noneLt c S then F else Z)

and-false-r : (a : Bool) → (a && false) ≡ false
and-false-r true = refl
and-false-r false = refl

allLt-true : (c : ℕ) (S : List ℕ) → ((v : ℕ) → v ∈ S → suc v ≤ c) → allLt c S ≡ true
allLt-true c [] _ = refl
allLt-true c (v ∷ r) h rewrite ble-of-le (suc v) c (h v here) = allLt-true c r (λ x hx → h x (there hx))

allLt-false : (c : ℕ) (S : List ℕ) (v : ℕ) → v ∈ S → c ≤ v → allLt c S ≡ false
allLt-false c (w ∷ r) .w here hc rewrite ble-false-of-lt (suc w) c (s≤s hc) = refl
allLt-false c (w ∷ r) v (there ht) hc rewrite allLt-false c r v ht hc = and-false-r (bleN (suc w) c)

noneLt-true : (c : ℕ) (S : List ℕ) → ((v : ℕ) → v ∈ S → c ≤ v) → noneLt c S ≡ true
noneLt-true c [] _ = refl
noneLt-true c (v ∷ r) h rewrite ble-false-of-lt (suc v) c (s≤s (h v here)) = noneLt-true c r (λ x hx → h x (there hx))

noneLt-false : (c : ℕ) (S : List ℕ) (v : ℕ) → v ∈ S → suc v ≤ c → noneLt c S ≡ false
noneLt-false c (w ∷ r) .w here hc rewrite ble-of-le (suc w) c hc = refl
noneLt-false c (w ∷ r) v (there ht) hc rewrite noneLt-false c r v ht hc = and-false-r (not (bleN (suc w) c))

if-true : {A : Set} {x y : A} (c : Bool) → c ≡ true → (if c then x else y) ≡ x
if-true .true refl = refl

if-false : {A : Set} {x y : A} (c : Bool) → c ≡ false → (if c then x else y) ≡ y
if-false .false refl = refl

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s h) = h

-- THE VERDICT IS EXACT ON THE ABSTRACT VALUE, in all three cells.
verdict-exact : (S : List ℕ) (lo hi c : ℕ) → Abstracts S lo hi → absLt lo hi c ≡ conLt c S
verdict-exact S lo hi c hA = go (bleN (suc hi) c) refl
  where
  go : (b : Bool) → bleN (suc hi) c ≡ b → absLt lo hi c ≡ conLt c S
  go true h1 = trans (if-true {x = T} _ h1) (sym (if-true {x = T} _ hall))
    where
    hall : allLt c S ≡ true
    hall = allLt-true c S (λ v hv → ≤-trans (s≤s (snd (bounded hA v hv))) (le-of-ble (suc hi) c h1))
  go false h1 = trans (if-false {x = T} _ h1) (trans (go2 (bleN c lo) refl) (sym (if-false {x = T} _ hallF)))
    where
    hallF : allLt c S ≡ false
    hallF = allLt-false c S hi (high-mem hA) (unsuc (lt-of-ble-false (suc hi) c h1))
    go2 : (b : Bool) → bleN c lo ≡ b → (if bleN c lo then F else Z) ≡ (if noneLt c S then F else Z)
    go2 true h2 = trans (if-true {x = F} _ h2) (sym (if-true {x = F} _ (noneLt-true c S (λ v hv → ≤-trans (le-of-ble c lo h2) (fst (bounded hA v hv))))))
    go2 false h2 = trans (if-false {x = F} _ h2) (sym (if-false {x = F} _ (noneLt-false c S lo (low-mem hA) (lt-of-ble-false c lo h2))))

------------------------------------------------------------------------
-- And the boundary, in the same file

-- Interval subtraction, decorrelated: the standard abstract operation, not ours.
subI : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
subI lo₁ hi₁ lo₂ hi₂ = (lo₁ ∸ hi₂) , (hi₁ ∸ lo₂)

concrete-self-sub : map (λ v → v ∸ v) (1 ∷ 3 ∷ []) ≡ (0 ∷ 0 ∷ [])
concrete-self-sub = refl

abstract-self-sub : subI 1 3 1 3 ≡ (0 , 2)
abstract-self-sub = refl

-- EXACTNESS ENDS WHERE A VARIABLE REPEATS.
not-exact-on-repeated-variable : (conLt 1 (map (λ v → v ∸ v) (1 ∷ 3 ∷ [])) ≡ T) × (absLt (fst (subI 1 3 1 3)) (snd (subI 1 3 1 3)) 1 ≡ Z)
not-exact-on-repeated-variable = refl , refl
