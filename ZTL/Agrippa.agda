-- ZTL.Agrippa — the trilemma on a finite justification base. A justification system gives every statement x a nullary
-- ground (`ground b`, the FORCED stop) or a reference (`ref j s`: x holds iff (s ⊕) j holds). A chosen stop "p because
-- p" is `ref p false` — a self-reference, NOT a ground: the split of the third horn. A READING of x's chain is a
-- valuation obeying every support met along it. THE THEOREMS: on a closed base of n statements the chain repeats within
-- n steps (no regress, pigeonhole); a chain reaching a ground has exactly one reading; a loop with an odd return has
-- none (the paradox); a loop whose every return is even has two that disagree (the fork) — dogma, the even circle and
-- the regress on an infinite base all read twice; and the converse: x has exactly one reading IFF its chain reaches a
-- nullary ground (decided by a bounded search, no excluded middle). Acts and posits: a value resting on an ACT is the
-- same under every base; one resting on a POSIT has a rival base reading it the other way. The skeptic's engine in
-- the three values: F1 is T at every marking; F2 is OPEN on j alone. THE LIMITS, said: which real statement is an act
-- and which a posit is decided outside these theorems. Twin of ../ZTL/lean/Agrippa.lean.
module ZTL.Agrippa where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-pred; ≤-split; suc≰; +-zero; +-suc; ≤-+-r; ≤-+-l; subst)
open import ZTL.Values using (V; T; F; Z; lift2; znot; zand; zor; zimp; _==V_; allV; allV-sound; ==V-sound)

------------------------------------------------------------------------
-- Bool lemmas

infixl 6 _⊕_
_⊕_ : Bool → Bool → Bool
false ⊕ b = b
true ⊕ b = not b

fx : (b : Bool) → (false ⊕ b) ≡ b
fx b = refl

xf : (b : Bool) → (b ⊕ false) ≡ b
xf true = refl
xf false = refl

xx : (b : Bool) → (b ⊕ b) ≡ false
xx true = refl
xx false = refl

xa : (a b c : Bool) → (a ⊕ (b ⊕ c)) ≡ ((a ⊕ b) ⊕ c)
xa true true c with c
... | true = refl
... | false = refl
xa true false c = refl
xa false b c = refl

xc : (a b : Bool) → (a ⊕ b) ≡ (b ⊕ a)
xc true true = refl
xc true false = refl
xc false true = refl
xc false false = refl

------------------------------------------------------------------------
-- Justification systems

data Just : Set where
  ground : Bool → Just
  ref : ℕ → Bool → Just

Sys : Set
Sys = ℕ → Just

stepJ : ℕ → Just → ℕ
stepJ x (ground _) = x
stepJ x (ref j _) = j

signJ : Just → Bool
signJ (ground _) = false
signJ (ref _ s) = s

valJ : (ℕ → Bool) → Just → Bool
valJ v (ground b) = b
valJ v (ref j s) = s ⊕ v j

-- The reason x rests on (a ground rests on itself: the chain stops there).
step : Sys → ℕ → ℕ
step J x = stepJ x (J x)

-- Whether x rests on its reason's negation.
sign : Sys → ℕ → Bool
sign J x = signJ (J x)

-- What x's support demands of x under v.
val : Sys → (ℕ → Bool) → ℕ → Bool
val J v x = valJ v (J x)

Holds : Sys → (ℕ → Bool) → ℕ → Set
Holds J v x = v x ≡ val J v x

-- The chain of reasons from x.
path : Sys → ℕ → ℕ → ℕ
path J x zero = x
path J x (suc k) = step J (path J x k)

-- The parity of the negations met on the first k links.
par : Sys → ℕ → ℕ → Bool
par J x zero = false
par J x (suc k) = par J x k ⊕ sign J (path J x k)

-- v reads x's chain: every support met along it holds.
Reading : Sys → ℕ → (ℕ → Bool) → Set
Reading J x v = (k : ℕ) → Holds J v (path J x k)

-- A base of n statements: reasons of the first n statements are among them.
Closed : Sys → ℕ → Set
Closed J n = (x : ℕ) → suc x ≤ n → suc (step J x) ≤ n

step-ground : {J : Sys} {x : ℕ} {b : Bool} → J x ≡ ground b → step J x ≡ x
step-ground {J} {x} h rewrite h = refl
step-ref : {J : Sys} {x j : ℕ} {s : Bool} → J x ≡ ref j s → step J x ≡ j
step-ref {J} {x} h rewrite h = refl
sign-ground : {J : Sys} {x : ℕ} {b : Bool} → J x ≡ ground b → sign J x ≡ false
sign-ground {J} {x} h rewrite h = refl
sign-ref : {J : Sys} {x j : ℕ} {s : Bool} → J x ≡ ref j s → sign J x ≡ s
sign-ref {J} {x} h rewrite h = refl
val-ground : {J : Sys} {v : ℕ → Bool} {x : ℕ} {b : Bool} → J x ≡ ground b → val J v x ≡ b
val-ground {J} {v} {x} h rewrite h = refl
val-ref : {J : Sys} {v : ℕ → Bool} {x j : ℕ} {s : Bool} → J x ≡ ref j s → val J v x ≡ (s ⊕ v j)
val-ref {J} {v} {x} h rewrite h = refl

------------------------------------------------------------------------
-- No regress: pigeonhole

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s p) = p

le-ne-lt : {a b : ℕ} → a ≤ b → ¬ (a ≡ b) → suc a ≤ b
le-ne-lt {zero} {zero} z≤n ne = ⊥-elim (ne refl)
le-ne-lt {zero} {suc b} z≤n ne = s≤s z≤n
le-ne-lt (s≤s p) ne = s≤s (le-ne-lt p (λ e → ne (cong suc e)))

-- Value c is hit among g 0 … g m, or missed by all of them.
hit-or-miss : (g : ℕ → ℕ) (c : ℕ) (m : ℕ) → Σ ℕ (λ k → (k ≤ m) × (g k ≡ c)) ⊎ ((k : ℕ) → k ≤ m → ¬ (g k ≡ c))
hit-or-miss g c zero with g 0 ≟ℕ c
... | yes e = inl (0 , z≤n , e)
... | no e = inr miss
  where
  miss : (k : ℕ) → k ≤ 0 → ¬ (g k ≡ c)
  miss zero _ = e
  miss (suc k) ()
hit-or-miss g c (suc m) with hit-or-miss g c m
... | inl (k , hk , e) = inl (k , ≤-trans hk ≤-suc , e)
... | inr h with g (suc m) ≟ℕ c
...   | yes e = inl (suc m , ≤-refl , e)
...   | no e = inr miss
  where
  miss : (k : ℕ) → k ≤ suc m → ¬ (g k ≡ c)
  miss k hk with ≤-split hk
  ... | inl refl = e
  ... | inr lt = h k (unsuc lt)

ifD : {A B : Set} → Dec A → B → B → B
ifD (yes _) x y = x
ifD (no _) x y = y

-- n + 1 values below n: two of them coincide.
pigeon : (n : ℕ) (g : ℕ → ℕ) → ((k : ℕ) → k ≤ n → suc (g k) ≤ n) →
  Σ ℕ (λ a → Σ ℕ (λ b → (suc a ≤ b) × (b ≤ n) × (g a ≡ g b)))
pigeon zero g h with h 0 z≤n
... | ()
pigeon (suc n) g h with hit-or-miss g (g (suc n)) n
... | inl (k , hk , e) = k , suc n , s≤s hk , ≤-refl , e
... | inr hm = finish (pigeon n g' h')
  where
  c : ℕ
  c = g (suc n)
  g' : ℕ → ℕ
  g' k = ifD (g k ≟ℕ n) c (g k)
  hc : suc c ≤ suc n
  hc = h (suc n) ≤-refl
  bound : (k : ℕ) → k ≤ n → (d : Dec (g k ≡ n)) → suc (ifD d c (g k)) ≤ n
  bound k hk (yes e) = le-ne-lt (unsuc hc) (λ ec → hm k hk (trans e (sym ec)))
  bound k hk (no e) = le-ne-lt (unsuc (h k (≤-trans hk ≤-suc))) e
  h' : (k : ℕ) → k ≤ n → suc (g' k) ≤ n
  h' k hk = bound k hk (g k ≟ℕ n)
  resolve : (a b : ℕ) → a ≤ n → b ≤ n → (da : Dec (g a ≡ n)) (db : Dec (g b ≡ n)) → ifD da c (g a) ≡ ifD db c (g b) → g a ≡ g b
  resolve a b ha hb (yes na) (yes nb) e = trans na (sym nb)
  resolve a b ha hb (yes na) (no nb) e = ⊥-elim (hm b hb (sym e))
  resolve a b ha hb (no na) (yes nb) e = ⊥-elim (hm a ha e)
  resolve a b ha hb (no na) (no nb) e = e
  finish : Σ ℕ (λ a → Σ ℕ (λ b → (suc a ≤ b) × (b ≤ n) × (g' a ≡ g' b))) →
    Σ ℕ (λ a → Σ ℕ (λ b → (suc a ≤ b) × (b ≤ suc n) × (g a ≡ g b)))
  finish (a , b , hab , hb , e) = a , b , hab , ≤-trans hb ≤-suc , resolve a b (≤-trans (≤-pred hab) hb) hb (g a ≟ℕ n) (g b ≟ℕ n) e

path-lt : (J : Sys) (n : ℕ) → Closed J n → (x : ℕ) → suc x ≤ n → (k : ℕ) → suc (path J x k) ≤ n
path-lt J n hc x hx zero = hx
path-lt J n hc x hx (suc k) = hc _ (path-lt J n hc x hx k)

-- THE REGRESS HORN ON A FINITE BASE: within n steps the chain of reasons repeats a statement.
no-regress : (J : Sys) (n : ℕ) → Closed J n → (x : ℕ) → suc x ≤ n →
  Σ ℕ (λ a → Σ ℕ (λ b → (suc a ≤ b) × (b ≤ n) × (path J x a ≡ path J x b)))
no-regress J n hc x hx = pigeon n (path J x) (λ k _ → path-lt J n hc x hx k)

------------------------------------------------------------------------
-- Chains: paths and parities

path-succ' : (J : Sys) (x d : ℕ) → path J x (suc d) ≡ path J (step J x) d
path-succ' J x zero = refl
path-succ' J x (suc d) = cong (step J) (path-succ' J x d)

path-add : (J : Sys) (x m d : ℕ) → path J x (m + d) ≡ path J (path J x m) d
path-add J x m zero = cong (path J x) (+-zero m)
path-add J x m (suc d) = trans (cong (path J x) (+-suc m d)) (cong (step J) (path-add J x m d))

par-front : (J : Sys) (x d : ℕ) → par J x (suc d) ≡ (sign J x ⊕ par J (step J x) d)
par-front J x zero = sym (xf (sign J x))
par-front J x (suc d) =
  trans (cong₂ (λ a b → a ⊕ sign J b) (par-front J x d) (path-succ' J x d)) (sym (xa (sign J x) _ _))

-- Any support, read: x's value is its sign ⊕ its reason's value (a ground: x = x).
link : {J : Sys} {v : ℕ → Bool} {x : ℕ} → Holds J v x → v x ≡ (sign J x ⊕ v (step J x))
link {J} {v} {x} h = go (J x) h
  where
  go : (jx : Just) → v x ≡ valJ v jx → v x ≡ (signJ jx ⊕ v (stepJ x jx))
  go (ground b) _ = refl
  go (ref j s) e = e

-- Along a reading, x's value = parity of the first k links ⊕ the value reached.
chain-value : {J : Sys} {x : ℕ} {v : ℕ → Bool} → Reading J x v → (k : ℕ) → v x ≡ (par J x k ⊕ v (path J x k))
chain-value hv zero = refl
chain-value {J} {x} {v} hv (suc k) =
  trans (chain-value hv k) (trans (cong (par J x k ⊕_) (link {J} {v} {path J x k} (hv k))) (xa (par J x k) _ _))

reading-shift : {J : Sys} {x : ℕ} {v : ℕ → Bool} → Reading J x v → (a : ℕ) → Reading J (path J x a) v
reading-shift {J} {x} {v} hv a k = subst (Holds J v) (path-add J x a k) (hv (a + k))

------------------------------------------------------------------------
-- The three counts

no-fix : (b : Bool) → ¬ (b ≡ (true ⊕ b))
no-fix true ()
no-fix false ()

-- THE PARADOX: the chain enters a loop (p returns to itself after r links) with odd parity — no reading.
odd-zero : (J : Sys) (x a r : ℕ) → path J (path J x a) r ≡ path J x a → par J (path J x a) r ≡ true →
  ¬ Σ (ℕ → Bool) (λ v → Reading J x v)
odd-zero J x a r hr hodd (v , hv) =
  no-fix (v (path J x a)) (trans (chain-value {J} {path J x a} {v} (reading-shift {J} {x} {v} hv a) r) (cong₂ _⊕_ hodd (cong v hr)))

-- Reaching p within f links.
Within : Sys → ℕ → ℕ → ℕ → Set
Within J x p f = Σ ℕ (λ d → (d ≤ f) × (path J x d ≡ p))

-- Parity from x to the first arrival at p, with fuel f.
pt : Sys → ℕ → ℕ → ℕ → Bool
pt J p x zero = false
pt J p x (suc f) = ifD (x ≟ℕ p) false (sign J x ⊕ pt J p (step J x) f)

-- The reading the existence theorems build: β at p, and parity-to-p ⊕ β elsewhere.
build : Sys → ℕ → Bool → ℕ → ℕ → Bool
build J p β f x = pt J p x f ⊕ β

within-zero : {J : Sys} {x p : ℕ} → Within J x p 0 → x ≡ p
within-zero (zero , z≤n , e) = e

within-step : {J : Sys} {x p f : ℕ} → Within J x p (suc f) → ¬ (x ≡ p) → Within J (step J x) p f
within-step (zero , _ , e) hx = ⊥-elim (hx e)
within-step {J} {x} (suc d , s≤s hd , e) hx = d , hd , trans (sym (path-succ' J x d)) e

-- Once p is within reach, more fuel changes nothing.
pt-stable : (J : Sys) (p f x : ℕ) → Within J x p f → pt J p x f ≡ pt J p x (suc f)
pt-stable J p zero x h with x ≟ℕ p
... | yes _ = refl
... | no ne = ⊥-elim (ne (within-zero h))
pt-stable J p (suc f) x h with x ≟ℕ p
... | yes _ = refl
... | no e = cong (sign J x ⊕_) (pt-stable J p f (step J x) (within-step h e))

-- The fuelled parity is the parity of an actual arrival at p.
pt-is-par : (J : Sys) (p f y : ℕ) → Within J y p f → Σ ℕ (λ d → (path J y d ≡ p) × (pt J p y f ≡ par J y d))
pt-is-par J p zero y h = 0 , within-zero h , refl
pt-is-par J p (suc f) y h with y ≟ℕ p
... | yes e = 0 , e , refl
... | no e with pt-is-par J p f (step J y) (within-step h e)
...   | d , hd , hp = suc d , trans (path-succ' J y d) hd , trans (cong (sign J y ⊕_) hp) (sym (par-front J y d))

path-fixed : {J : Sys} {x : ℕ} → step J x ≡ x → (d : ℕ) → path J x d ≡ x
path-fixed h zero = refl
path-fixed {J} h (suc d) = trans (cong (step J) (path-fixed h d)) h

-- Away from p, the built valuation obeys every support.
build-off : (J : Sys) (p : ℕ) (β : Bool) (f x : ℕ) → ¬ (x ≡ p) → Within J x p (suc f) → Holds J (build J p β (suc f)) x
build-off J p β f x hx hw with J x in hJ
... | ground b = ⊥-elim (hx (trans (sym (path-fixed (step-ground {J} hJ) (fst hw))) (snd (snd hw))))
... | ref j s with x ≟ℕ p
...   | yes e = ⊥-elim (hx e)
...   | no _ = trans (cong (λ t → (s ⊕ t) ⊕ β) (pt-stable J p f j w)) (sym (xa s (pt J p j (suc f)) β))
  where
  w : Within J j p f
  w = subst (λ t → Within J t p f) (step-ref {J} hJ) (within-step hw hx)

-- Every statement on x's chain reaches p (the chain reaches p after a links; p returns after L + 1).
chain-within : (J : Sys) (x a L : ℕ) → path J (path J x a) (suc L) ≡ path J x a →
  (k : ℕ) → Within J (path J x k) (path J x a) (suc (a + L))
chain-within J x a L hr zero = a , ≤-trans (≤-+-r a L) ≤-suc , refl
chain-within J x a L hr (suc k) with chain-within J x a L hr k
... | zero , hd , e = L , ≤-trans (≤-+-l a L) ≤-suc ,
  trans (sym (path-succ' J (path J x k) L)) (trans (cong (λ t → path J t (suc L)) e) hr)
... | suc d' , hd , e = d' , ≤-pred hd , trans (sym (path-succ' J (path J x k) d')) e

-- The built valuation reads x's chain, provided it holds at p itself.
build-reads : (J : Sys) (x a L : ℕ) (β : Bool) → path J (path J x a) (suc L) ≡ path J x a →
  Holds J (build J (path J x a) β (suc (a + L))) (path J x a) → Reading J x (build J (path J x a) β (suc (a + L)))
build-reads J x a L β hr hp k = go (path J x k ≟ℕ path J x a)
  where
  go : Dec (path J x k ≡ path J x a) → Holds J (build J (path J x a) β (suc (a + L))) (path J x k)
  go (yes e) = subst (Holds J (build J (path J x a) β (suc (a + L)))) (sym e) hp
  go (no e) = build-off J (path J x a) β (a + L) (path J x k) e (chain-within J x a L hr k)

build-p : (J : Sys) (p : ℕ) (β : Bool) (f : ℕ) → build J p β (suc f) p ≡ β
build-p J p β f with p ≟ℕ p
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

Unique : Sys → ℕ → Set
Unique J x = Σ (ℕ → Bool) (λ v → Reading J x v) × ((v w : ℕ → Bool) → Reading J x v → Reading J x w → v x ≡ w x)

-- THE FORCED STOP: the chain reaches a ground — one reading value, and it exists.
forced-one : (J : Sys) (x a : ℕ) (c : Bool) → J (path J x a) ≡ ground c → Unique J x
forced-one J x a c hg = (_ , build-reads J x a 0 c (step-ground {J} hg) hp) , uniq
  where
  hp : Holds J (build J (path J x a) c (suc (a + 0))) (path J x a)
  hp = trans (build-p J (path J x a) c (a + 0)) (sym (val-ground {J} hg))
  uniq : (v w : ℕ → Bool) → Reading J x v → Reading J x w → v x ≡ w x
  uniq v w hv hw = trans (chain-value hv a) (trans (cong (par J x a ⊕_) (trans (trans (hv a) (val-ground {J} hg))
    (sym (trans (hw a) (val-ground {J} hg))))) (sym (chain-value hw a)))

two-ne : (b : Bool) → ¬ ((b ⊕ false) ≡ (b ⊕ true))
two-ne true ()
two-ne false ()

Fork : Sys → ℕ → Set
Fork J x = Σ (ℕ → Bool) (λ v → Σ (ℕ → Bool) (λ w → Reading J x v × Reading J x w × ¬ (v x ≡ w x)))

-- THE FORK: the chain enters a loop (p a reason, returning after L + 1) whose every return is even — two readings,
-- disagreeing on x. With Bool values: exactly two.
even-two : (J : Sys) (x a L j : ℕ) (s : Bool) → J (path J x a) ≡ ref j s → path J (path J x a) (suc L) ≡ path J x a →
  ((r : ℕ) → path J (path J x a) r ≡ path J x a → par J (path J x a) r ≡ false) → Fork J x
even-two J x a L j s hp hr hev = bv false , bv true , rv false , rv true , ne
  where
  p = path J x a
  bv : Bool → ℕ → Bool
  bv β = build J p β (suc (a + L))
  hj : step J p ≡ j
  hj = step-ref {J} hp
  wj : Within J j p (a + L)
  wj = L , ≤-+-l a L , trans (cong (λ t → path J t L) (sym hj)) (trans (sym (path-succ' J p L)) hr)
  from-par : Σ ℕ (λ d → (path J j d ≡ p) × (pt J p j (a + L) ≡ par J j d)) → (β : Bool) → Holds J (bv β) p
  from-par (d , hd , e) β = trans (build-p J p β (a + L)) (sym (trans (val-ref {J} hp) chainEq))
    where
    ret : path J p (suc d) ≡ p
    ret = trans (path-succ' J p d) (trans (cong (λ t → path J t d) hj) hd)
    pe : (s ⊕ par J j d) ≡ false
    pe = trans (sym (cong₂ _⊕_ (sign-ref {J} hp) (cong (λ t → par J t d) hj))) (trans (sym (par-front J p d)) (hev (suc d) ret))
    chainEq : (s ⊕ bv β j) ≡ β
    chainEq = trans (cong (λ t → s ⊕ (t ⊕ β)) (trans (sym (pt-stable J p (a + L) j wj)) e))
      (trans (xa s (par J j d) β) (cong (_⊕ β) pe))
  holds : (β : Bool) → Holds J (bv β) p
  holds = from-par (pt-is-par J p (a + L) j wj)
  rv : (β : Bool) → Reading J x (bv β)
  rv β = build-reads J x a L β hr (holds β)
  ne : ¬ (bv false x ≡ bv true x)
  ne e = two-ne (par J x a) (trans (sym (trans (chain-value (rv false) a) (cong (par J x a ⊕_) (build-p J p false (a + L)))))
    (trans e (trans (chain-value (rv true) a) (cong (par J x a ⊕_) (build-p J p true (a + L))))))

------------------------------------------------------------------------
-- The horns, as instances

-- The forced stop: ∅ is a nullary ground (VR's ∅ = the nullary operation), p := ∅.
nullary : Sys
nullary zero = ground true
nullary (suc _) = ref 0 false

nullary-one : Unique nullary 1
nullary-one = forced-one nullary 1 1 true refl

-- The chosen stop, dogma: f := f, p := f.
dogma : Sys
dogma _ = ref 0 false

dogma-path : (r : ℕ) → path dogma 0 r ≡ 0
dogma-path zero = refl
dogma-path (suc r) = cong (step dogma) (dogma-path r)

dogma-par : (r : ℕ) → par dogma 0 r ≡ false
dogma-par zero = refl
dogma-par (suc r) = cong (_⊕ false) (dogma-par r)

dogma-two : Fork dogma 1
dogma-two = even-two dogma 1 1 0 0 false refl (dogma-path 1) (λ r _ → dogma-par r)

-- The circle a := b, b := a (and p := a).
circle : Sys
circle zero = ref 1 false
circle (suc zero) = ref 0 false
circle (suc (suc _)) = ref 0 false

-- The circle a := ¬b, b := ¬a (and p := a).
twoneg : Sys
twoneg zero = ref 1 true
twoneg (suc zero) = ref 0 true
twoneg (suc (suc _)) = ref 0 false

circle-state : (r : ℕ) → ((path circle 0 r ≡ 0) × (par circle 0 r ≡ false)) ⊎ ((path circle 0 r ≡ 1) × (par circle 0 r ≡ false))
circle-state zero = inl (refl , refl)
circle-state (suc r) with circle-state r
... | inl (h1 , h2) = inr (cong (step circle) h1 , cong₂ (λ a b → a ⊕ sign circle b) h2 h1)
... | inr (h1 , h2) = inl (cong (step circle) h1 , cong₂ (λ a b → a ⊕ sign circle b) h2 h1)

circle-even : (r : ℕ) → par circle 0 r ≡ false
circle-even r with circle-state r
... | inl h = snd h
... | inr h = snd h

circle-two : Fork circle 2
circle-two = even-two circle 2 1 1 1 false refl refl (λ r _ → circle-even r)

twoneg-state : (r : ℕ) → ((path twoneg 0 r ≡ 0) × (par twoneg 0 r ≡ false)) ⊎ ((path twoneg 0 r ≡ 1) × (par twoneg 0 r ≡ true))
twoneg-state zero = inl (refl , refl)
twoneg-state (suc r) with twoneg-state r
... | inl (h1 , h2) = inr (cong (step twoneg) h1 , cong₂ (λ a b → a ⊕ sign twoneg b) h2 h1)
... | inr (h1 , h2) = inl (cong (step twoneg) h1 , cong₂ (λ a b → a ⊕ sign twoneg b) h2 h1)

-- Every return of a to itself is even (an odd number of links ends at b, not a).
twoneg-even : (r : ℕ) → path twoneg 0 r ≡ 0 → par twoneg 0 r ≡ false
twoneg-even r hr with twoneg-state r
... | inl h = snd h
... | inr h = ⊥-elim (one≢zero (trans (sym (fst h)) hr))
  where
  one≢zero : ¬ (1 ≡ 0)
  one≢zero ()

twoneg-two : Fork twoneg 2
twoneg-two = even-two twoneg 2 1 1 1 true refl refl twoneg-even

-- The liar: x := ¬x.
liar : Sys
liar _ = ref 0 true

liar-zero : ¬ Σ (ℕ → Bool) (λ v → Reading liar 0 v)
liar-zero = odd-zero liar 0 0 1 refl refl

------------------------------------------------------------------------
-- Only the ground is knowledge — the converse of forced-one

par-add : (J : Sys) (x m d : ℕ) → par J x (m + d) ≡ (par J x m ⊕ par J (path J x m) d)
par-add J x m zero = trans (cong (par J x) (+-zero m)) (sym (xf (par J x m)))
par-add J x m (suc d) =
  trans (cong (par J x) (+-suc m d))
  (trans (cong₂ (λ a b → a ⊕ sign J b) (par-add J x m d) (path-add J x m d)) (sym (xa (par J x m) _ _)))

oddStep : {A : Set} → Bool → Dec A → Bool → Bool
oddStep true _ _ = true
oddStep false (yes _) b = b
oddStep false (no _) b = false

-- Is there an odd return to p within r links? A bounded search: decided, not assumed.
oddBelow : Sys → ℕ → ℕ → Bool
oddBelow J p zero = false
oddBelow J p (suc k) = oddStep (oddBelow J p k) (path J p (suc k) ≟ℕ p) (par J p (suc k))

oddBelow-true : (J : Sys) (p r : ℕ) → oddBelow J p r ≡ true → Σ ℕ (λ k → (path J p k ≡ p) × (par J p k ≡ true))
oddBelow-true J p zero ()
oddBelow-true J p (suc k) h with oddBelow J p k in hb
... | true = oddBelow-true J p k hb
... | false with path J p (suc k) ≟ℕ p
...   | yes e = suc k , e , h
...   | no _ = ⊥-elim (false≢true h)
  where
  false≢true : ¬ (false ≡ true)
  false≢true ()

oddBelow-false : (J : Sys) (p r : ℕ) → oddBelow J p r ≡ false → (k : ℕ) → k ≤ r → path J p k ≡ p → par J p k ≡ false
oddBelow-false J p zero _ zero _ _ = refl
oddBelow-false J p zero _ (suc k) () _
oddBelow-false J p (suc r) h k hk hp with oddBelow J p r in hb
... | true = ⊥-elim (true≢false h)
... | false with ≤-split hk
...   | inr lt = oddBelow-false J p r hb k (unsuc lt) hp
...   | inl refl with path J p (suc r) ≟ℕ p
...     | yes _ = h
...     | no ne = ⊥-elim (ne hp)

-- a ≤ b gives the distance, by the order's own induction.
le-split : {a b : ℕ} → a ≤ b → Σ ℕ (λ d → (a + d) ≡ b)
le-split {zero} {b} z≤n = b , refl
le-split (s≤s p) with le-split p
... | d , e = d , cong suc e

lt-or-ge : (r k : ℕ) → (suc r ≤ k) ⊎ (k ≤ r)
lt-or-ge r zero = inr z≤n
lt-or-ge zero (suc k) = inl (s≤s z≤n)
lt-or-ge (suc r) (suc k) with lt-or-ge r k
... | inl p = inl (s≤s p)
... | inr p = inr (s≤s p)

-- A loop whose returns within one turn are all even has ONLY even returns.
all-even : (J : Sys) (p r : ℕ) → path J p r ≡ p → suc zero ≤ r →
  ((k : ℕ) → k ≤ r → path J p k ≡ p → par J p k ≡ false) →
  (N k : ℕ) → k ≤ N → path J p k ≡ p → par J p k ≡ false
all-even J p r hr hpos hlow zero zero _ _ = refl
all-even J p r hr hpos hlow zero (suc k) () _
all-even J p (suc r') hr (s≤s z≤n) hlow (suc N) k hk hp with lt-or-ge (suc r') k
... | inr hle = hlow k hle hp
... | inl hlt with le-split (≤-pred hlt)
...   | e , he = trans (sym (cong (par J p) he)) (trans (par-add J p (suc r') e)
                   (trans (cong₂ (λ a t → a ⊕ par J t e) (hlow (suc r') ≤-refl hr) hr) (all-even J p (suc r') hr (s≤s z≤n) hlow N e heN hd)))
  where
  hd : path J p e ≡ p
  hd = trans (cong (λ t → path J t e) (sym hr)) (trans (sym (path-add J p (suc r') e)) (trans (cong (path J p) he) hp))
  heN : e ≤ N
  heN = unsuc (≤-trans (subst (λ t → suc e ≤ t) he (s≤s (≤-+-l r' e))) hk)

-- The ref case of the converse: a reference on a loop never gives one reading.
kig-loop : (J : Sys) (x a L j : ℕ) (s : Bool) → J (path J x a) ≡ ref j s → path J (path J x a) (suc L) ≡ path J x a →
  Unique J x → ⊥
kig-loop J x a L j s hJ hr (hex , huniq) with oddBelow J (path J x a) (suc L) in ho
... | true with oddBelow-true J (path J x a) (suc L) ho
...   | k , hk , hpk = odd-zero J x a k hk hpk hex
kig-loop J x a L j s hJ hr (hex , huniq) | false with even-two J x a L j s hJ hr hall
  where
  hall : (r : ℕ) → path J (path J x a) r ≡ path J x a → par J (path J x a) r ≡ false
  hall r hp' = all-even J (path J x a) (suc L) hr (s≤s z≤n) (oddBelow-false J (path J x a) (suc L) ho) r r ≤-refl hp'
... | v , w , hv , hw , hne = hne (huniq v w hv hw)

kig-ref : (J : Sys) (x a b j : ℕ) (s : Bool) → J (path J x a) ≡ ref j s → suc a ≤ b → path J x a ≡ path J x b →
  Unique J x → ⊥
kig-ref J x a b j s hJ hab heq u with le-split (≤-pred hab)
... | zero , he = suc≰ (subst (λ t → suc a ≤ t) (sym (trans (sym (+-zero a)) he)) hab)
... | suc L , he = kig-loop J x a L j s hJ (trans (sym (path-add J x a (suc L))) (trans (cong (path J x) he) (sym heq))) u

-- ONLY THE GROUND IS KNOWLEDGE. On a closed finite base, x has exactly one reading — one exists and all agree — if
-- and only if its chain of reasons reaches a nullary ground.
knowledge-iff-ground : (J : Sys) (n : ℕ) → Closed J n → (x : ℕ) → suc x ≤ n →
  Unique J x ↔ Σ ℕ (λ a → Σ Bool (λ c → J (path J x a) ≡ ground c))
knowledge-iff-ground J n hc x hx = mk↔ to' from'
  where
  to' : Unique J x → Σ ℕ (λ a → Σ Bool (λ c → J (path J x a) ≡ ground c))
  to' u with no-regress J n hc x hx
  ... | a , b , hab , _ , heq with J (path J x a) in hJ
  ...   | ground c = a , c , hJ
  ...   | ref j s = ⊥-elim (kig-ref J x a b j s hJ hab heq u)
  from' : Σ ℕ (λ a → Σ Bool (λ c → J (path J x a) ≡ ground c)) → Unique J x
  from' (a , c , hg) = forced-one J x a c hg

------------------------------------------------------------------------
-- Acts and posits — the line the count alone cannot draw

data Base : Set where
  act : ℕ → ℕ → Base          -- the claim "m = n", its value computed
  posit : ℕ → Base            -- the i-th posit: its value is the base's choice
  bref : ℕ → Bool → Base      -- rests on j (negated if s), as before

BSys : Set
BSys = ℕ → Base

eqN : ℕ → ℕ → Bool
eqN zero zero = true
eqN zero (suc _) = false
eqN (suc _) zero = false
eqN (suc m) (suc n) = eqN m n

realizeB : (ℕ → Bool) → Base → Just
realizeB β (act m n) = ground (eqN m n)
realizeB β (posit i) = ground (β i)
realizeB β (bref j s) = ref j s

-- A base fixes every posit's value (β); acts are not the base's to fix.
realize : BSys → (ℕ → Bool) → Sys
realize K β x = realizeB β (K x)

realize-act : {K : BSys} {β : ℕ → Bool} {y m n : ℕ} → K y ≡ act m n → realize K β y ≡ ground (eqN m n)
realize-act {K} {β} {y} h rewrite h = refl

realize-posit : {K : BSys} {β : ℕ → Bool} {y i : ℕ} → K y ≡ posit i → realize K β y ≡ ground (β i)
realize-posit {K} {β} {y} h rewrite h = refl

step-realize : (K : BSys) (β β' : ℕ → Bool) (x : ℕ) → step (realize K β) x ≡ step (realize K β') x
step-realize K β β' x = go (K x)
  where
  go : (b : Base) → stepJ x (realizeB β b) ≡ stepJ x (realizeB β' b)
  go (act _ _) = refl
  go (posit _) = refl
  go (bref _ _) = refl

sign-realize : (K : BSys) (β β' : ℕ → Bool) (x : ℕ) → sign (realize K β) x ≡ sign (realize K β') x
sign-realize K β β' x = go (K x)
  where
  go : (b : Base) → signJ (realizeB β b) ≡ signJ (realizeB β' b)
  go (act _ _) = refl
  go (posit _) = refl
  go (bref _ _) = refl

path-realize : (K : BSys) (β β' : ℕ → Bool) (x k : ℕ) → path (realize K β) x k ≡ path (realize K β') x k
path-realize K β β' x zero = refl
path-realize K β β' x (suc k) =
  trans (cong (step (realize K β)) (path-realize K β β' x k)) (step-realize K β β' (path (realize K β') x k))

par-realize : (K : BSys) (β β' : ℕ → Bool) (x k : ℕ) → par (realize K β) x k ≡ par (realize K β') x k
par-realize K β β' x zero = refl
par-realize K β β' x (suc k) =
  cong₂ _⊕_ (par-realize K β β' x k)
    (trans (cong (sign (realize K β)) (path-realize K β β' x k)) (sign-realize K β β' (path (realize K β') x k)))

base0 : ℕ → Bool
base0 _ = false

-- THE ACT IS ABSOLUTE: x's chain reaches an act — every reading under EVERY base gives x the same value.
act-absolute : (K : BSys) (x a m n : ℕ) → K (path (realize K base0) x a) ≡ act m n →
  (β β' v w : ℕ → Bool) → Reading (realize K β) x v → Reading (realize K β') x w → v x ≡ w x
act-absolute K x a m n h β β' v w hv hw =
  trans (chain-value hv a) (trans (cong₂ _⊕_ (par-realize K β β' x a) (trans gv (sym gw))) (sym (chain-value hw a)))
  where
  hβ : K (path (realize K β) x a) ≡ act m n
  hβ = trans (cong K (path-realize K β base0 x a)) h
  hβ' : K (path (realize K β') x a) ≡ act m n
  hβ' = trans (cong K (path-realize K β' base0 x a)) h
  gv : v (path (realize K β) x a) ≡ eqN m n
  gv = trans (hv a) (val-ground {realize K β} (realize-act {K} {β} hβ))
  gw : w (path (realize K β') x a) ≡ eqN m n
  gw = trans (hw a) (val-ground {realize K β'} (realize-act {K} {β'} hβ'))

xor-true-ne-false : (b : Bool) → ¬ ((b ⊕ true) ≡ (b ⊕ false))
xor-true-ne-false true ()
xor-true-ne-false false ()

base1 : ℕ → Bool
base1 _ = true

-- THE POSIT IS RELATIVE: x's chain reaches a posit — two bases read x, each exactly once, with OPPOSITE values.
posit-relative : (K : BSys) (x a i : ℕ) → K (path (realize K base0) x a) ≡ posit i →
  Σ (ℕ → Bool) (λ β → Σ (ℕ → Bool) (λ β' → Σ (ℕ → Bool) (λ v → Σ (ℕ → Bool) (λ w →
    Reading (realize K β) x v × Reading (realize K β') x w × ¬ (v x ≡ w x)))))
posit-relative K x a i h = base1 , base0 , fst (fst uT) , fst (fst uF) , snd (fst uT) , snd (fst uF) , ne
  where
  hT : K (path (realize K base1) x a) ≡ posit i
  hT = trans (cong K (path-realize K base1 base0 x a)) h
  gT : realize K base1 (path (realize K base1) x a) ≡ ground true
  gT = realize-posit {K} {base1} hT
  gF : realize K base0 (path (realize K base0) x a) ≡ ground false
  gF = realize-posit {K} {base0} h
  uT = forced-one (realize K base1) x a true gT
  uF = forced-one (realize K base0) x a false gF
  v = fst (fst uT)
  w = fst (fst uF)
  ne : ¬ (v x ≡ w x)
  ne e = xor-true-ne-false (par (realize K base0) x a)
    (trans (sym (trans (chain-value (snd (fst uT)) a)
      (cong₂ _⊕_ (par-realize K base1 base0 x a) (trans (snd (fst uT) a) (val-ground {realize K base1} gT)))))
    (trans e (trans (chain-value (snd (fst uF)) a) (cong (par (realize K base0) x a ⊕_) (trans (snd (fst uF) a) (val-ground {realize K base0} gF))))))

-- With act-absolute: under EVERY base the act's chain has a reading.
act-reads : (K : BSys) (x a m n : ℕ) → K (path (realize K base0) x a) ≡ act m n →
  (β : ℕ → Bool) → Σ (ℕ → Bool) (λ v → Reading (realize K β) x v)
act-reads K x a m n h β = fst (forced-one (realize K β) x a (eqN m n) (realize-act {K} {β} (trans (cong K (path-realize K β base0 x a)) h)))

-- With posit-relative: under EACH base the posit's chain reads exactly once.
posit-each-once : (K : BSys) (x a i : ℕ) → K (path (realize K base0) x a) ≡ posit i → (β : ℕ → Bool) → Unique (realize K β) x
posit-each-once K x a i h β = forced-one (realize K β) x a (β i) (realize-posit {K} {β} (trans (cong K (path-realize K β base0 x a)) h))

-- THE REGRESS READS TWICE: an infinite chain of distinct reasons, n because n + 1, has two readings.
regress : Sys
regress n = ref (suc n) false

regress-two : Fork regress 0
regress-two = (λ _ → true) , (λ _ → false) , (λ _ → refl) , (λ _ → refl) , (λ ())

------------------------------------------------------------------------
-- The skeptic's engine, in the three values (agrippa.py F1, F2)

-- (j ∧ r) → ¬k : the bridge carrying a horn's lethality.
bridge : V → V → V → V
bridge j k r = zimp (zand j r) (znot k)

-- F1's formula: (bridge_a ∧ bridge_b ∧ bridge_c ∧ j ∧ ((ra ∨ rb) ∨ rc)) → ¬k.
skeptic : V → V → V → V → V → V
skeptic j k ra rb rc =
  zimp (zand (bridge j k ra) (zand (bridge j k rb) (zand (bridge j k rc) (zand j (zor (zor ra rb) rc))))) (znot k)

skeptic-check : (j k : V) → allV (λ p → allV (λ q → allV (λ r → skeptic j k p q r ==V T))) ≡ true
skeptic-check T T = refl
skeptic-check T F = refl
skeptic-check T Z = refl
skeptic-check F T = refl
skeptic-check F F = refl
skeptic-check F Z = refl
skeptic-check Z T = refl
skeptic-check Z F = refl
skeptic-check Z Z = refl

-- F1: T at every marking — a hereditary T.
skeptic-earned : (j k ra rb rc : V) → skeptic j k ra rb rc ≡ T
skeptic-earned j k ra rb rc = ==V-sound _ _
  (allV-sound (λ r → skeptic j k ra rb r ==V T)
    (allV-sound (λ q → allV (λ r → skeptic j k ra q r ==V T))
      (allV-sound (λ p → allV (λ q → allV (λ r → skeptic j k p q r ==V T))) (skeptic-check j k) ra) rb) rc)

-- F2's package: ((j ∧ rc) → ¬k) ∧ j ∧ rc ∧ ¬k.
package : V → V → V → V
package j k rc = zand (bridge j k rc) (zand j (zand rc (znot k)))

-- F2: everything granted but j: F now, T when j := T, F when j := F — OPEN on j alone.
lethality-on-j : (package Z F T ≡ F) × (package T F T ≡ T) × (package F F T ≡ F)
lethality-on-j = refl , refl , refl
