-- ZTL.ZGround — the GROUNDED register for finite systems: Kripke's least fixed point by iteration. Phases t / f / n,
-- the strong-Kleene jump over completions, monotone; the iteration climbs a chain and stops within |d|+1 steps
-- (an information measure); the result is a fixed point and the LEAST one; grounded cells are absolute.
-- Examples: the liar and the truth-teller are n, Curry's system [n, f, n], the strong liar f.
-- Twin of ../ZTL/lean/ZGround.lean. (Lean's list-allB is allL here: ZRead's allB quantifies over Bool.)
module ZTL.ZGround where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; suc≰; subst; +-suc)
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (clEval)

data Ph : Set where
  t f n : Ph

phLeq : Ph → Ph → Bool
phLeq n n = true
phLeq n t = true
phLeq n f = true
phLeq t n = false
phLeq t t = true
phLeq t f = false
phLeq f n = false
phLeq f t = false
phLeq f f = true

phLeq-refl : (a : Ph) → phLeq a a ≡ true
phLeq-refl t = refl
phLeq-refl f = refl
phLeq-refl n = refl

leqN : (b : Ph) → phLeq n b ≡ true
leqN t = refl
leqN f = refl
leqN n = refl

phEq : Ph → Ph → Bool
phEq t t = true
phEq f f = true
phEq n n = true
phEq t f = false
phEq t n = false
phEq f t = false
phEq f n = false
phEq n t = false
phEq n f = false

vbeq : (a b : Ph) → (phEq a b ≡ true) ↔ (a ≡ b)
vbeq t t = mk↔ (λ _ → refl) (λ _ → refl)
vbeq f f = mk↔ (λ _ → refl) (λ _ → refl)
vbeq n n = mk↔ (λ _ → refl) (λ _ → refl)
vbeq t f = mk↔ (λ ()) (λ ())
vbeq t n = mk↔ (λ ()) (λ ())
vbeq f t = mk↔ (λ ()) (λ ())
vbeq f n = mk↔ (λ ()) (λ ())
vbeq n t = mk↔ (λ ()) (λ ())
vbeq n f = mk↔ (λ ()) (λ ())

leq-ne-n : (a b : Ph) → phLeq a b ≡ true → ¬ (a ≡ b) → (a ≡ n) × ¬ (b ≡ n)
leq-ne-n n t _ _ = refl , (λ ())
leq-ne-n n f _ _ = refl , (λ ())
leq-ne-n n n _ h = ⊥-elim (h refl)
leq-ne-n t t _ h = ⊥-elim (h refl)
leq-ne-n f f _ h = ⊥-elim (h refl)
leq-ne-n t n ()
leq-ne-n t f ()
leq-ne-n f n ()
leq-ne-n f t ()

leq-nn : (a b : Ph) → phLeq a b ≡ true → ¬ (a ≡ n) → b ≡ a
leq-nn t t _ _ = refl
leq-nn f f _ _ = refl
leq-nn n _ _ h = ⊥-elim (h refl)
leq-nn t n ()
leq-nn t f ()
leq-nn f n ()
leq-nn f t ()

PVal Sys : Set
PVal = List Ph
Sys = List Fm

getP : PVal → ℕ → Ph
getP [] _ = n
getP (a ∷ _) zero = a
getP (_ ∷ v) (suc k) = getP v k

pvLeq : PVal → PVal → Bool
pvLeq [] [] = true
pvLeq [] (_ ∷ _) = false
pvLeq (_ ∷ _) [] = false
pvLeq (a ∷ v) (b ∷ w) = phLeq a b && pvLeq v w

pvEq : PVal → PVal → Bool
pvEq [] [] = true
pvEq [] (_ ∷ _) = false
pvEq (_ ∷ _) [] = false
pvEq (a ∷ v) (b ∷ w) = phEq a b && pvEq v w

pvEq-iff : (v w : PVal) → (pvEq v w ≡ true) ↔ (v ≡ w)
pvEq-iff [] [] = mk↔ (λ _ → refl) (λ _ → refl)
pvEq-iff [] (_ ∷ _) = mk↔ (λ ()) (λ ())
pvEq-iff (_ ∷ _) [] = mk↔ (λ ()) (λ ())
pvEq-iff (a ∷ v) (b ∷ w) = mk↔ fwd bwd
  where
  fwd : (phEq a b && pvEq v w) ≡ true → (a ∷ v) ≡ (b ∷ w)
  fwd h = cong₂ _∷_ (to (vbeq a b) (&&-l (phEq a b) _ h)) (to (pvEq-iff v w) (&&-r (phEq a b) _ h))
  bwd : (a ∷ v) ≡ (b ∷ w) → (phEq a b && pvEq v w) ≡ true
  bwd refl rewrite from (vbeq a a) refl | from (pvEq-iff v v) refl = refl

getP-mono : (v w : PVal) → pvLeq v w ≡ true → (k : ℕ) → phLeq (getP v k) (getP w k) ≡ true
getP-mono [] [] _ k = refl
getP-mono [] (_ ∷ _) ()
getP-mono (_ ∷ _) [] ()
getP-mono (a ∷ v) (b ∷ w) h zero = &&-l (phLeq a b) _ h
getP-mono (a ∷ v) (b ∷ w) h (suc k) = getP-mono v w (&&-r (phLeq a b) _ h) k

-- The classical completions of a partial valuation.
comps : PVal → List (List Bool)
comps [] = [] ∷ []
comps (n ∷ v) = map (true ∷_) (comps v) ++ map (false ∷_) (comps v)
comps (t ∷ v) = map (true ∷_) (comps v)
comps (f ∷ v) = map (false ∷_) (comps v)

allL : List (List Bool) → (List Bool → Bool) → Bool
allL [] _ = true
allL (c ∷ cs) p = p c && allL cs p

and-mk : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
and-mk refl refl = refl

allL-append : (xs ys : List (List Bool)) (p : List Bool → Bool) → allL (xs ++ ys) p ≡ true → (allL xs p ≡ true) × (allL ys p ≡ true)
allL-append [] ys p h = refl , h
allL-append (x ∷ xs) ys p h with allL-append xs ys p (&&-r (p x) _ h)
... | h1 , h2 = and-mk (&&-l (p x) _ h) h1 , h2

allL-append-mk : (xs ys : List (List Bool)) (p : List Bool → Bool) → allL xs p ≡ true → allL ys p ≡ true → allL (xs ++ ys) p ≡ true
allL-append-mk [] ys p _ h = h
allL-append-mk (x ∷ xs) ys p hx hy = and-mk (&&-l (p x) _ hx) (allL-append-mk xs ys p (&&-r (p x) _ hx) hy)

allL-map : (xs : List (List Bool)) (b : Bool) (p : List Bool → Bool) → allL (map (b ∷_) xs) p ≡ allL xs (λ c → p (b ∷ c))
allL-map [] b p = refl
allL-map (x ∷ xs) b p = cong (p (b ∷ x) &&_) (allL-map xs b p)

substB : {x y : Bool} → x ≡ y → x ≡ true → y ≡ true
substB refl h = h

comps-mono : (v w : PVal) → pvLeq v w ≡ true → (p : List Bool → Bool) → allL (comps v) p ≡ true → allL (comps w) p ≡ true
comps-mono [] [] _ p hp = hp
comps-mono [] (_ ∷ _) ()
comps-mono (_ ∷ _) [] ()
comps-mono (a ∷ v) (b ∷ w) h p hp = go a b (&&-l (phLeq a b) _ h) hp
  where
  hl = &&-r (phLeq a b) _ h
  ihT : allL (comps v) (λ c → p (true ∷ c)) ≡ true → allL (comps w) (λ c → p (true ∷ c)) ≡ true
  ihT = comps-mono v w hl (λ c → p (true ∷ c))
  ihF : allL (comps v) (λ c → p (false ∷ c)) ≡ true → allL (comps w) (λ c → p (false ∷ c)) ≡ true
  ihF = comps-mono v w hl (λ c → p (false ∷ c))
  toT : (xs : List (List Bool)) → allL (map (true ∷_) xs) p ≡ true → allL xs (λ c → p (true ∷ c)) ≡ true
  toT xs h = substB (allL-map xs true p) h
  toF : (xs : List (List Bool)) → allL (map (false ∷_) xs) p ≡ true → allL xs (λ c → p (false ∷ c)) ≡ true
  toF xs h = substB (allL-map xs false p) h
  frT : (xs : List (List Bool)) → allL xs (λ c → p (true ∷ c)) ≡ true → allL (map (true ∷_) xs) p ≡ true
  frT xs h = substB (sym (allL-map xs true p)) h
  frF : (xs : List (List Bool)) → allL xs (λ c → p (false ∷ c)) ≡ true → allL (map (false ∷_) xs) p ≡ true
  frF xs h = substB (sym (allL-map xs false p)) h
  go : (a b : Ph) → phLeq a b ≡ true → allL (comps (a ∷ v)) p ≡ true → allL (comps (b ∷ w)) p ≡ true
  go n b _ hp' with allL-append (map (true ∷_) (comps v)) (map (false ∷_) (comps v)) p hp'
  ... | hs1 , hs2 = fin b
    where
    hT = ihT (toT (comps v) hs1)
    hF = ihF (toF (comps v) hs2)
    fin : (b : Ph) → allL (comps (b ∷ w)) p ≡ true
    fin n = allL-append-mk (map (true ∷_) (comps w)) (map (false ∷_) (comps w)) p (frT (comps w) hT) (frF (comps w) hF)
    fin t = frT (comps w) hT
    fin f = frF (comps w) hF
  go t t _ hp' = frT (comps w) (ihT (toT (comps v) hp'))
  go f f _ hp' = frF (comps w) (ihF (toF (comps v) hp'))
  go t n ()
  go t f ()
  go f n ()
  go f t ()

-- The first completion (n read as true).
firstC : PVal → List Bool
firstC [] = []
firstC (n ∷ v) = true ∷ firstC v
firstC (t ∷ v) = true ∷ firstC v
firstC (f ∷ v) = false ∷ firstC v

allL-first : (v : PVal) (p : List Bool → Bool) → allL (comps v) p ≡ true → p (firstC v) ≡ true
allL-first [] p h = &&-l (p []) _ h
allL-first (n ∷ v) p h = allL-first v (λ c → p (true ∷ c)) (substB (allL-map (comps v) true p) (fst (allL-append (map (true ∷_) (comps v)) _ p h)))
allL-first (t ∷ v) p h = allL-first v (λ c → p (true ∷ c)) (substB (allL-map (comps v) true p) h)
allL-first (f ∷ v) p h = allL-first v (λ c → p (false ∷ c)) (substB (allL-map (comps v) false p) h)

max : ℕ → ℕ → ℕ
max zero b = b
max (suc a) zero = suc a
max (suc a) (suc b) = suc (max a b)

maxAtom : Fm → ℕ
maxAtom (atom k) = k
maxAtom top = 0
maxAtom bot = 0
maxAtom (neg φ) = maxAtom φ
maxAtom (conj φ ψ) = max (maxAtom φ) (maxAtom ψ)
maxAtom (disj φ ψ) = max (maxAtom φ) (maxAtom ψ)
maxAtom (imp φ ψ) = max (maxAtom φ) (maxAtom ψ)
maxAtom (xor φ ψ) = max (maxAtom φ) (maxAtom ψ)
maxAtom (xnor φ ψ) = max (maxAtom φ) (maxAtom ψ)

replicate : {A : Set} → ℕ → A → List A
replicate zero _ = []
replicate (suc k) x = x ∷ replicate k x

_∸_ : ℕ → ℕ → ℕ
zero ∸ _ = zero
suc a ∸ zero = suc a
suc a ∸ suc b = a ∸ b

pad : PVal → ℕ → PVal
pad v k = v ++ replicate (k ∸ length v) n

bget : List Bool → ℕ → Bool
bget [] _ = false
bget (b ∷ _) zero = b
bget (_ ∷ c) (suc k) = bget c k

PT PF : Fm → List Bool → Bool
PT φ c = clEval (bget c) φ
PF φ c = not (clEval (bget c) φ)

-- THE STABLE STEP (pure branch, 2026-11-22): t (f) if φ is classically true (false) under EVERY completion of v, else n.
evalS : PVal → Fm → Ph
evalS v φ = if allL (comps (pad v (suc (maxAtom φ)))) (PT φ) then t else (if allL (comps (pad v (suc (maxAtom φ)))) (PF φ) then f else n)

pvLeq-len : (v w : PVal) → pvLeq v w ≡ true → length v ≡ length w
pvLeq-len [] [] _ = refl
pvLeq-len [] (_ ∷ _) ()
pvLeq-len (_ ∷ _) [] ()
pvLeq-len (a ∷ v) (b ∷ w) h = cong suc (pvLeq-len v w (&&-r (phLeq a b) _ h))

pvLeq-refl : (r : PVal) → pvLeq r r ≡ true
pvLeq-refl [] = refl
pvLeq-refl (a ∷ r) = and-mk (phLeq-refl a) (pvLeq-refl r)

pvLeq-append : (v w r : PVal) → pvLeq v w ≡ true → pvLeq (v ++ r) (w ++ r) ≡ true
pvLeq-append [] [] r _ = pvLeq-refl r
pvLeq-append [] (_ ∷ _) r ()
pvLeq-append (_ ∷ _) [] r ()
pvLeq-append (a ∷ v) (b ∷ w) r h = and-mk (&&-l (phLeq a b) _ h) (pvLeq-append v w r (&&-r (phLeq a b) _ h))

pad-mono : {v w : PVal} → pvLeq v w ≡ true → (k : ℕ) → pvLeq (pad v k) (pad w k) ≡ true
pad-mono {v} {w} h k rewrite pvLeq-len v w h = pvLeq-append v w _ h

not-both : (b : Bool) → b ≡ true → not b ≡ true → ⊥
not-both true _ ()
not-both false ()

-- THE JUMP IS MONOTONE.
evalS-mono : {v w : PVal} → pvLeq v w ≡ true → (φ : Fm) → phLeq (evalS v φ) (evalS w φ) ≡ true
evalS-mono {v} {w} h φ with allL (comps (pad v (suc (maxAtom φ)))) (PT φ) in hT | allL (comps (pad v (suc (maxAtom φ)))) (PF φ) in hF
                         | allL (comps (pad w (suc (maxAtom φ)))) (PT φ) in hTw | allL (comps (pad w (suc (maxAtom φ)))) (PF φ) in hFw
... | true | _ | true | _ = refl
... | true | _ | false | _ = ⊥-elim (tf (trans (sym hTw) (comps-mono (pad v (suc (maxAtom φ))) (pad w (suc (maxAtom φ))) (pad-mono {v} {w} h (suc (maxAtom φ))) (PT φ) hT)))
  where tf : ¬ (false ≡ true)
        tf ()
... | false | true | true | _ = ⊥-elim (not-both _ (allL-first (pad w (suc (maxAtom φ))) (PT φ) hTw) (allL-first (pad w (suc (maxAtom φ))) (PF φ) (comps-mono (pad v (suc (maxAtom φ))) (pad w (suc (maxAtom φ))) (pad-mono {v} {w} h (suc (maxAtom φ))) (PF φ) hF)))
... | false | true | false | true = refl
... | false | true | false | false = ⊥-elim (tf (trans (sym hFw) (comps-mono (pad v (suc (maxAtom φ))) (pad w (suc (maxAtom φ))) (pad-mono {v} {w} h (suc (maxAtom φ))) (PF φ) hF)))
  where tf : ¬ (false ≡ true)
        tf ()
... | false | false | _ | _ = leqN _

jumpS : Sys → PVal → PVal
jumpS d v = map (λ φ → evalS v φ) d

jumpS-mono : (d : Sys) {v w : PVal} → pvLeq v w ≡ true → pvLeq (jumpS d v) (jumpS d w) ≡ true
jumpS-mono [] h = refl
jumpS-mono (φ ∷ d) {v} {w} h = and-mk (evalS-mono {v} {w} h φ) (jumpS-mono d {v} {w} h)

botV : ℕ → PVal
botV k = replicate k n

iter : Sys → ℕ → PVal
iter d zero = botV (length d)
iter d (suc k) = jumpS d (iter d k)

replicate-leq : (w : PVal) → pvLeq (replicate (length w) n) w ≡ true
replicate-leq [] = refl
replicate-leq (b ∷ w) = and-mk (leqN b) (replicate-leq w)

jumpS-length : (d : Sys) (v : PVal) → length (jumpS d v) ≡ length d
jumpS-length [] v = refl
jumpS-length (φ ∷ d) v = cong suc (jumpS-length d v)

bot-leq : {w : PVal} {k : ℕ} → length w ≡ k → pvLeq (botV k) w ≡ true
bot-leq {w} refl = replicate-leq w

length-replicate : {A : Set} (k : ℕ) (x : A) → length (replicate k x) ≡ k
length-replicate zero x = refl
length-replicate (suc k) x = cong suc (length-replicate k x)

iter-length : (d : Sys) (k : ℕ) → length (iter d k) ≡ length d
iter-length d zero = length-replicate (length d) n
iter-length d (suc k) = jumpS-length d (iter d k)

-- The iteration climbs a chain.
chain : (d : Sys) (k : ℕ) → pvLeq (iter d k) (iter d (suc k)) ≡ true
chain d zero = bot-leq (iter-length d 1)
chain d (suc k) = jumpS-mono d {iter d k} {iter d (suc k)} (chain d k)

infoPh : Ph → ℕ
infoPh n = 0
infoPh t = 1
infoPh f = 1

info : PVal → ℕ
info [] = 0
info (a ∷ v) = infoPh a + info v

infoPh-le : (a : Ph) → infoPh a ≤ 1
infoPh-le n = z≤n
infoPh-le t = s≤s z≤n
infoPh-le f = s≤s z≤n

info-le-length : (v : PVal) → info v ≤ length v
info-le-length [] = z≤n
info-le-length (n ∷ v) = ≤-trans (info-le-length v) ≤-suc
info-le-length (t ∷ v) = s≤s (info-le-length v)
info-le-length (f ∷ v) = s≤s (info-le-length v)

+-mono-r : (a : ℕ) {b c : ℕ} → b ≤ c → a + b ≤ a + c
+-mono-r zero h = h
+-mono-r (suc a) h = s≤s (+-mono-r a h)

info-mono : (v w : PVal) → pvLeq v w ≡ true → info v ≤ info w
info-mono [] [] _ = z≤n
info-mono [] (_ ∷ _) ()
info-mono (_ ∷ _) [] ()
info-mono (a ∷ v) (b ∷ w) h = go a b (&&-l (phLeq a b) _ h) (info-mono v w (&&-r (phLeq a b) _ h))
  where
  go : (a b : Ph) → phLeq a b ≡ true → info v ≤ info w → infoPh a + info v ≤ infoPh b + info w
  go n b _ hi = ≤-trans hi (≤-+-l' (infoPh b) (info w))
    where
    ≤-+-l' : (m k : ℕ) → k ≤ m + k
    ≤-+-l' zero k = ≤-refl
    ≤-+-l' (suc m) k = ≤-trans (≤-+-l' m k) ≤-suc
  go t t _ hi = s≤s hi
  go f f _ hi = s≤s hi
  go t n ()
  go t f ()
  go f n ()
  go f t ()

_<_ : ℕ → ℕ → Set
a < b = suc a ≤ b

-- Strict growth: a proper refinement gains information.
one-of : (b : Ph) → ¬ (b ≡ n) → infoPh b ≡ 1
one-of t _ = refl
one-of f _ = refl
one-of n h = ⊥-elim (h refl)

info-strict : (v w : PVal) → pvLeq v w ≡ true → ¬ (v ≡ w) → info v < info w
info-strict [] [] _ hne = ⊥-elim (hne refl)
info-strict [] (_ ∷ _) ()
info-strict (_ ∷ _) [] ()
info-strict (a ∷ v) (b ∷ w) h hne with phEq a b in e
... | true with to (vbeq a b) e
...   | refl = subst (λ k → k ≤ infoPh a + info w) (+-suc (infoPh a) (info v))
                 (+-mono-r (infoPh a) (info-strict v w (&&-r (phLeq a a) _ h) (λ ev → hne (cong (a ∷_) ev))))
info-strict (a ∷ v) (b ∷ w) h hne | false with leq-ne-n a b (&&-l (phLeq a b) _ h) neq
  where
  neq : ¬ (a ≡ b)
  neq refl = tf (trans (sym e) (from (vbeq a a) refl))
    where tf : ¬ (false ≡ true)
          tf ()
... | refl , hbn = subst (λ k → suc (info v) ≤ k + info w) (sym (one-of b hbn)) (s≤s (info-mono v w (&&-r (phLeq n b) _ h)))

persist : (d : Sys) {m : ℕ} → iter d m ≡ iter d (suc m) → iter d (suc m) ≡ iter d (suc (suc m))
persist d h = cong (jumpS d) h

-- Either the iteration has stopped, or it has gained m units of information.
fix-or-grow : (d : Sys) (m : ℕ) → (iter d m ≡ iter d (suc m)) ⊎ (m ≤ info (iter d m))
fix-or-grow d zero = inr z≤n
fix-or-grow d (suc m) with pvEq (iter d m) (iter d (suc m)) in hb
... | true = inl (persist d {m} (to (pvEq-iff (iter d m) (iter d (suc m))) hb))
... | false with fix-or-grow d m
...   | inl hfix = ⊥-elim (tf (trans (sym hb) (from (pvEq-iff (iter d m) (iter d (suc m))) hfix)))
  where tf : ¬ (false ≡ true)
        tf ()
...   | inr hgrow = inr (≤-trans (s≤s hgrow) (info-strict (iter d m) (iter d (suc m)) (chain d m) hne))
  where
  hne : ¬ (iter d m ≡ iter d (suc m))
  hne he = tf (trans (sym hb) (from (pvEq-iff (iter d m) (iter d (suc m))) he))
    where tf : ¬ (false ≡ true)
          tf ()

lfp : Sys → PVal
lfp d = iter d (suc (length d))

-- KRIPKE–TARSKI: the iteration reaches a fixed point …
kt-fixed : (d : Sys) → jumpS d (lfp d) ≡ lfp d
kt-fixed d with fix-or-grow d (suc (length d))
... | inl h = sym h
... | inr h = ⊥-elim (suc≰ (≤-trans h (≤-trans (info-le-length _) (≤-≡ (iter-length d (suc (length d)))))))
  where
  ≤-≡ : {a b : ℕ} → a ≡ b → a ≤ b
  ≤-≡ refl = ≤-refl

-- … and it is the LEAST one.
kt-least : (d : Sys) (w : PVal) → length w ≡ length d → jumpS d w ≡ w → pvLeq (lfp d) w ≡ true
kt-least d w hw hfix = key (suc (length d))
  where
  key : (k : ℕ) → pvLeq (iter d k) w ≡ true
  key zero = bot-leq hw
  key (suc k) = substB (cong (λ x → pvLeq (jumpS d (iter d k)) x) hfix) (jumpS-mono d {iter d k} {w} (key k))

-- GROUNDED CELLS ARE ABSOLUTE: their value is the same in every fixed point.
grounded-absolute : (d : Sys) (w : PVal) → length w ≡ length d → jumpS d w ≡ w → (k : ℕ) → ¬ (getP (lfp d) k ≡ n) → getP w k ≡ getP (lfp d) k
grounded-absolute d w hw hfix k hg = leq-nn (getP (lfp d) k) (getP w k) (getP-mono (lfp d) w (kt-least d w hw hfix) k) hg

liar-lfp : lfp (neg (atom 0) ∷ []) ≡ n ∷ []
liar-lfp = refl
truthteller-lfp : lfp (atom 0 ∷ []) ≡ n ∷ []
truthteller-lfp = refl
curry-lfp : lfp (imp (atom 0) (atom 1) ∷ conj (atom 2) (neg (atom 2)) ∷ atom 2 ∷ []) ≡ n ∷ f ∷ n ∷ []
curry-lfp = refl
foreign-input-lfp : lfp (neg (atom 5) ∷ []) ≡ n ∷ []
foreign-input-lfp = refl
foreign-irrelevant-lfp : lfp (disj (atom 5) (neg (atom 5)) ∷ []) ≡ t ∷ []
foreign-irrelevant-lfp = refl
strong-liar-lfp : lfp (conj (neg (atom 0)) (atom 0) ∷ []) ≡ f ∷ []
strong-liar-lfp = refl
