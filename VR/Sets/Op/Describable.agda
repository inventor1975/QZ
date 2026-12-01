{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Describable — the DESCRIBABLE register is countable (the corrected §VI.1): the sets given by a
-- FINITE description are enumerated by an explicit rule; the whole universe is not (Becoming.agda).
-- Twin of ../VR/VRCycle/VR/SetsOp/Describable.lean: nested finite stages, descEnum k = the k-th entry of stage k.
-- Agda: depth (pair a b) = suc (depth a + depth b) and the prefix lemma reads stage (k + n) — + recurses on the
-- left here (Lean: on the right); the same numbers, a different side of the sum.
module VR.Sets.Op.Describable where

open import Prelude.Level
open import Prelude.Base using (_,_; inl; inr; Maybe; just; nothing; sym; trans; cong; List; []; _∷_)
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-trans; ≤-+-l; subst; _+_; +-zero; +-suc; +-comm)
open import Prelude.List
open import VR.Continuum.ListCore using (append-nil'; append-assoc'; nth; nth-append-left; nth-eq-none; nth-of-mem;
  mem-++-from; mem-map-from; mem-flatMap-from; length-append')
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Builder
open import VR.Sets.Op.Closure
open import VR.Sets.Op.Omega

-- A finite description: ∅, unordered pair, union, ω.
data Desc : Set where
  dempty : Desc
  dpair : Desc → Desc → Desc
  dunion : Desc → Desc
  domega : Desc

eval : Desc → OpSet lzero
eval dempty = emptySup
eval (dpair a b) = pair (eval a) (eval b)
eval (dunion a) = union (eval a)
eval domega = omega

IsDescribable : OpSet lzero → Set
IsDescribable x = Σℓ Desc (λ d → Equiv x (eval d))

depth : Desc → ℕ
depth dempty = zero
depth domega = zero
depth (dpair a b) = suc (depth a + depth b)
depth (dunion a) = suc (depth a)

newAt : List Desc → List Desc
newAt l = map dunion l ++ flatMap (λ a → map (dpair a) l) l

stage : ℕ → List Desc
stage zero = dempty ∷ domega ∷ []
stage (suc n) = stage n ++ newAt (stage n)

stage-prefix : (n k : ℕ) → Σℓ (List Desc) (λ t → stage (k + n) ≡ stage n ++ t)
stage-prefix n zero = [] , sym (append-nil' (stage n))
stage-prefix n (suc k) with stage-prefix n k
... | t , ht = (t ++ newAt (stage (k + n))) ,
  trans (cong (λ s → s ++ newAt (stage (k + n))) ht) (append-assoc' (stage n) t (newAt (stage (k + n))))

mem-stage-mono : {d : Desc} {n : ℕ} → d ∈ stage n → (k : ℕ) → d ∈ stage (k + n)
mem-stage-mono {d} {n} h k with stage-prefix n k
... | t , ht = subst (d ∈_) (sym ht) (mem-++-from (stage n) t (inl h))

mem-stage : (d : Desc) → d ∈ stage (depth d)
mem-stage dempty = here
mem-stage domega = there here
mem-stage (dpair a b) = mem-++-from (stage s) (newAt (stage s)) (inr (mem-++-from (map dunion (stage s)) _
  (inr (mem-flatMap-from (λ a' → map (dpair a') (stage s)) (stage s) (a , ha , mem-map-from (dpair a) (stage s) (b , hb , refl))))))
  where
  s = depth a + depth b
  ha : a ∈ stage s
  ha = subst (λ m → a ∈ stage m) (+-comm (depth b) (depth a)) (mem-stage-mono (mem-stage a) (depth b))
  hb : b ∈ stage s
  hb = mem-stage-mono (mem-stage b) (depth a)
mem-stage (dunion a) = mem-++-from (stage (depth a)) _ (inr (mem-++-from (map dunion (stage (depth a))) _
  (inl (mem-map-from dunion (stage (depth a)) (a , mem-stage a , refl)))))

-- Stage n has more than n entries.
prefix-len : (l X : List Desc) → length l ≤ length (map dunion l ++ X)
prefix-len [] X = z≤n
prefix-len (x ∷ l) X = s≤s (prefix-len l X)

len-step : {n L N : ℕ} → n ≤ L → suc zero ≤ N → suc n ≤ L + N
len-step {L = L} {N} z≤n h1 = ≤-trans h1 (≤-+-l L N)
len-step (s≤s p) h1 = s≤s (len-step p h1)

length-stage : (n : ℕ) → suc n ≤ length (stage n)
length-stage zero = s≤s z≤n
length-stage (suc n) = subst (suc (suc n) ≤_) (sym (length-append' (stage n) (newAt (stage n))))
  (s≤s' (length-stage n) (≤-trans (≤-trans (s≤s z≤n) (length-stage n)) (prefix-len (stage n) _)))
  where
  s≤s' : {L N : ℕ} → suc n ≤ L → suc zero ≤ N → suc (suc n) ≤ L + N
  s≤s' (s≤s p) h1 = s≤s (len-step p h1)

nth-stage-stable : (n k i : ℕ) → suc i ≤ length (stage n) → nth (stage (k + n)) i ≡ nth (stage n) i
nth-stage-stable n k i hi with stage-prefix n k
... | t , ht = trans (cong (λ s → nth s i) ht) (nth-append-left (stage n) t i hi)

orEmpty : Maybe Desc → Desc
orEmpty (just d) = d
orEmpty nothing = dempty

-- An EXPLICIT enumeration of the descriptions: the k-th entry of stage k.
descEnum : ℕ → Desc
descEnum k = orEmpty (nth (stage k) k)

-- order helpers
≤-dest : {m n : ℕ} → m ≤ n → Σℓ ℕ (λ k → n ≡ k + m)
≤-dest {n = n} z≤n = n , sym (+-zero n)
≤-dest (s≤s {m} p) with ≤-dest p
... | k , e = k , trans (cong suc e) (sym (+-suc k m))

le-total : (m n : ℕ) → (m ≤ n) ⊎ℓ (n ≤ m)
le-total zero n = inl z≤n
le-total (suc m) zero = inr z≤n
le-total (suc m) (suc n) with le-total m n
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

lt-or-ge : (i L : ℕ) → (suc i ≤ L) ⊎ℓ (L ≤ i)
lt-or-ge i zero = inr z≤n
lt-or-ge zero (suc L) = inl (s≤s z≤n)
lt-or-ge (suc i) (suc L) with lt-or-ge i L
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

just≢nothing : {d : Desc} → _≡_ {A = Maybe Desc} (just d) nothing → ⊥ℓ {lzero}
just≢nothing ()

descEnum-surjective : (d : Desc) → Σℓ ℕ (λ i → descEnum i ≡ d)
descEnum-surjective d with nth-of-mem (mem-stage d)
... | i , hi = i , cong orEmpty (key (le-total i D))
  where
  D = depth d
  key : (i ≤ D) ⊎ℓ (D ≤ i) → nth (stage i) i ≡ just d
  key (inl h) with ≤-dest h
  ... | k , e = trans (sym (subst (λ m → nth (stage m) i ≡ nth (stage i) i) (sym e) (nth-stage-stable i k i (length-stage i)))) hi
  key (inr h) with ≤-dest h
  ... | k , e = trans (subst (λ m → nth (stage m) i ≡ nth (stage D) i) (sym e) (nth-stage-stable D k i hlt)) hi
    where
    hlt : suc i ≤ length (stage D)
    hlt with lt-or-ge i (length (stage D))
    ... | inl h' = h'
    ... | inr h' = ⊥ℓ-elim (just≢nothing (trans (sym hi) (nth-eq-none (stage D) i h')))

-- THE DESCRIBABLE REGISTER IS COUNTABLE: one explicit ℕ-enumeration reaches every describable set, up to ≈.
describable-countable : Σℓ (ℕ → OpSet lzero) (λ f → (x : OpSet lzero) → IsDescribable x → Σℓ ℕ (λ n → Equiv (f n) x))
describable-countable = (λ n → eval (descEnum n)) , g
  where
  g : (x : OpSet lzero) → IsDescribable x → Σℓ ℕ (λ n → Equiv (eval (descEnum n)) x)
  g x (d , hd) with descEnum-surjective d
  ... | n , e = n , subst (λ d' → Equiv (eval d') x) (sym e) (equiv-symm hd)

emptySup-describable : IsDescribable emptySup
emptySup-describable = dempty , equiv-refl _

omega-describable : IsDescribable omega
omega-describable = domega , equiv-refl _
