-- ZTL.ZRead — the DIRTY READING: EARNED / REFUTED / IF STABLE from ZTL alone. A reading rd v φ = (can be true?, can be
-- false?) computed compositionally; it covers the kernel's value, is monotone under refinement, and every cleaning
-- reads within it. Twin of ../ZTL/lean/ZRead.lean. (ZTL.Choice holds the IF-STABLE layer as the curator's reading;
-- this module is the full reading machinery.)
-- Agda: `decide` over Bool/V cells becomes Boolean checkers (named predicates) or a structural monotonicity proof.
module ZTL.ZRead where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

Pair : Set
Pair = Bool × Bool

ok : Bool → Pair → Bool
ok true p = fst p
ok false p = snd p

anyTF : (Bool → Bool) → Bool
anyTF h = h true || h false

comb : (Bool → Bool → Bool) → Pair → Pair → Pair
comb g p q = anyTF (λ a → anyTF (λ c → ok a p && ok c q && g a c)) , anyTF (λ a → anyTF (λ c → ok a p && ok c q && not (g a c)))

containsB : Bool → List Bool → Bool
containsB b [] = false
containsB b (x ∷ xs) = (x ==B b) || containsB b xs

atomR : V → Pair
atomR x = containsB true (subs x) , containsB false (subs x)

-- The reading: can φ be true? can φ be false?
rd : (ℕ → V) → Fm → Pair
rd v (atom n) = atomR (v n)
rd v top = true , false
rd v bot = false , true
rd v (neg φ) = snd (rd v φ) , fst (rd v φ)
rd v (conj φ ψ) = comb _&&_ (rd v φ) (rd v ψ)
rd v (disj φ ψ) = comb _||_ (rd v φ) (rd v ψ)
rd v (imp φ ψ) = comb (λ a b → not a || b) (rd v φ) (rd v ψ)
rd v (xor φ ψ) = comb _!=B_ (rd v φ) (rd v ψ)
rd v (xnor φ ψ) = comb _==B_ (rd v φ) (rd v ψ)

covers : V → Pair → Bool
covers x p = all (λ a → ok a p) (subs x)

allB : (Bool → Bool) → Bool
allB P = P true && P false

allB-sound : (P : Bool → Bool) → allB P ≡ true → (b : Bool) → P b ≡ true
allB-sound P h true = &&-l (P true) _ h
allB-sound P h false = &&-r (P true) _ h

impB : (a b : Bool) → (not a || b) ≡ true → a ≡ true → b ≡ true
impB true b h _ = h
impB false b _ ()

and-intro : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
and-intro refl refl = refl

stepNot : (x : V) (a b : Bool) → covers x (a , b) ≡ true → covers (znot x) (b , a) ≡ true
stepNot T true b _ = refl
stepNot T false b ()
stepNot F a true _ = refl
stepNot F a false ()
stepNot Z true true _ = refl
stepNot Z true false ()
stepNot Z false b ()

-- Binary steps, checked over all cells for a given connective.
module Bin (g : Bool → Bool → Bool) where
  H : V → V → Bool → Bool → Bool → Bool → Bool
  H x y a b c d = not (covers x (a , b) && covers y (c , d)) || covers (lift2 g x y) (comb g (a , b) (c , d))
  H5 : V → V → Bool → Bool → Bool → Bool
  H5 x y a b c = allB (H x y a b c)
  H4 : V → V → Bool → Bool → Bool
  H4 x y a b = allB (H5 x y a b)
  H3 : V → V → Bool → Bool
  H3 x y a = allB (H4 x y a)
  H2 : V → V → Bool
  H2 x y = allB (H3 x y)
  H1 : V → Bool
  H1 x = allV (H2 x)
  check : Bool
  check = allV H1
  sound : check ≡ true → (x y : V) (a b c d : Bool) → covers x (a , b) ≡ true → covers y (c , d) ≡ true →
    covers (lift2 g x y) (comb g (a , b) (c , d)) ≡ true
  sound h x y a b c d hx hy = impB _ _ k (and-intro hx hy)
    where
    k = allB-sound (H x y a b c) (allB-sound (H5 x y a b) (allB-sound (H4 x y a) (allB-sound (H3 x y) (allV-sound (H2 x) (allV-sound H1 h x) y) a) b) c) d

stepBin : (g : Bool → Bool → Bool) → ((x y : V) (a b c d : Bool) → covers x (a , b) ≡ true → covers y (c , d) ≡ true → covers (lift2 g x y) (comb g (a , b) (c , d)) ≡ true) →
  (x y : V) (p q : Pair) → covers x p ≡ true → covers y q ≡ true → covers (lift2 g x y) (comb g p q) ≡ true
stepBin g hg x y (a , b) (c , d) hx hy = hg x y a b c d hx hy

hAnd = Bin.sound _&&_ refl
hOr = Bin.sound _||_ refl
hImp = Bin.sound (λ a b → not a || b) refl
hXor = Bin.sound _!=B_ refl
hXnor = Bin.sound _==B_ refl

atom-covers : (x : V) → covers x (atomR x) ≡ true
atom-covers T = refl
atom-covers F = refl
atom-covers Z = refl

-- THE READING COVERS THE KERNEL'S VALUE.
covers-rd : (v : ℕ → V) (φ : Fm) → covers (evalF v φ) (rd v φ) ≡ true
covers-rd v (atom n) = atom-covers (v n)
covers-rd v top = refl
covers-rd v bot = refl
covers-rd v (neg φ) = stepNot (evalF v φ) (fst (rd v φ)) (snd (rd v φ)) (covers-rd v φ)
covers-rd v (conj φ ψ) = stepBin _&&_ hAnd (evalF v φ) (evalF v ψ) (rd v φ) (rd v ψ) (covers-rd v φ) (covers-rd v ψ)
covers-rd v (disj φ ψ) = stepBin _||_ hOr (evalF v φ) (evalF v ψ) (rd v φ) (rd v ψ) (covers-rd v φ) (covers-rd v ψ)
covers-rd v (imp φ ψ) = stepBin (λ a b → not a || b) hImp (evalF v φ) (evalF v ψ) (rd v φ) (rd v ψ) (covers-rd v φ) (covers-rd v ψ)
covers-rd v (xor φ ψ) = stepBin _!=B_ hXor (evalF v φ) (evalF v ψ) (rd v φ) (rd v ψ) (covers-rd v φ) (covers-rd v ψ)
covers-rd v (xnor φ ψ) = stepBin _==B_ hXnor (evalF v φ) (evalF v ψ) (rd v φ) (rd v ψ) (covers-rd v φ) (covers-rd v ψ)

-- A refusal is witnessed: F means the reading can be false.
refusal-witnessed : (v : ℕ → V) (φ : Fm) → evalF v φ ≡ F → snd (rd v φ) ≡ true
refusal-witnessed v φ h with covers-rd v φ
... | c rewrite h with rd v φ
...   | t , f = trans (sym (&&-true f)) c
  where
  &&-true : (b : Bool) → (b && true) ≡ b
  &&-true true = refl
  &&-true false = refl

-- NEVER STRICTER: what the reading cannot refuse, the kernel earns.
never-stricter : (v : ℕ → V) (φ : Fm) → snd (rd v φ) ≡ false → evalF v φ ≡ T
never-stricter v φ h with evalF v φ in e | covers-rd v φ
... | T | _ = refl
... | F | _ = ⊥-elim (ft (trans (sym h) (refusal-witnessed v φ e)))
  where
  ft : ¬ (false ≡ true)
  ft ()
... | Z | c = ⊥-elim (ft (trans (sym h) (zsnd (rd v φ) c)))
  where
  ft : ¬ (false ≡ true)
  ft ()
  zsnd : (p : Pair) → covers Z p ≡ true → snd p ≡ true
  zsnd (t , true) _ = refl
  zsnd (true , false) ()
  zsnd (false , false) ()
  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  subst P refl p = p

-- The over-grant: ¬¬a under the mark is T, while the reading says it can be false.
over-grant : (evalF (λ _ → Z) (neg (neg (atom 0))) ≡ T) × (snd (rd (λ _ → Z) (neg (neg (atom 0)))) ≡ true)
over-grant = refl , refl

-- NEVER LAXER: what the reading cannot affirm, the kernel refuses.
never-laxer : (v : ℕ → V) (φ : Fm) → fst (rd v φ) ≡ false → evalF v φ ≡ F
never-laxer v φ h with evalF v φ in e | covers-rd v φ
... | F | _ = refl
... | T | c = ⊥-elim (ft (trans (sym h) (tfst (rd v φ) c)))
  where
  ft : ¬ (false ≡ true)
  ft ()
  tfst : (p : Pair) → covers T p ≡ true → fst p ≡ true
  tfst (true , f) _ = refl
  tfst (false , f) ()
  subst' : evalF v φ ≡ T → covers (evalF v φ) (rd v φ) ≡ true → covers T (rd v φ) ≡ true
  subst' e c rewrite e = c
... | Z | c = ⊥-elim (ft (trans (sym h) (zfst (rd v φ) c)))
  where
  ft : ¬ (false ≡ true)
  ft ()
  zfst : (p : Pair) → covers Z p ≡ true → fst p ≡ true
  zfst (true , f) _ = refl
  zfst (false , f) ()
  subst' : evalF v φ ≡ Z → covers (evalF v φ) (rd v φ) ≡ true → covers Z (rd v φ) ≡ true
  subst' e c rewrite e = c

earnedR refutedR : (ℕ → V) → Fm → Set
earnedR v φ = snd (rd v φ) ≡ false
refutedR v φ = fst (rd v φ) ≡ false

earnedR-verdict : {v : ℕ → V} {φ : Fm} → earnedR v φ → evalF v φ ≡ T
earnedR-verdict {v} {φ} h = never-stricter v φ h

refutedR-verdict : {v : ℕ → V} {φ : Fm} → refutedR v φ → evalF v φ ≡ F
refutedR-verdict {v} {φ} h = never-laxer v φ h

refinesR : (ℕ → V) → (ℕ → V) → Set
refinesR v w = (n : ℕ) → ¬ (v n ≡ Z) → w n ≡ v n

-- q ⊑ p componentwise (q is at least as decided as p).
leB : Bool → Bool → Bool
leB x y = not x || y

sub2 : Pair → Pair → Bool
sub2 q p = leB (fst q) (fst p) && leB (snd q) (snd p)

leB-refl : (x : Bool) → leB x x ≡ true
leB-refl true = refl
leB-refl false = refl

and-mono : (x x' y y' : Bool) → leB x x' ≡ true → leB y y' ≡ true → leB (x && y) (x' && y') ≡ true
and-mono true true true true _ _ = refl
and-mono true true true false _ ()
and-mono true true false y' _ _ = refl
and-mono true false y y' ()
and-mono false x' y y' _ _ = refl

or-mono : (x x' y y' : Bool) → leB x x' ≡ true → leB y y' ≡ true → leB (x || y) (x' || y') ≡ true
or-mono true true y y' _ _ = refl
or-mono true false y y' ()
or-mono false true true y' _ _ = refl
or-mono false true false y' _ _ = refl
or-mono false false true true _ _ = refl
or-mono false false true false _ ()
or-mono false false false y' _ _ = refl

ok-mono : (a : Bool) (q p : Pair) → sub2 q p ≡ true → leB (ok a q) (ok a p) ≡ true
ok-mono true q p h = &&-l (leB (fst q) (fst p)) _ h
ok-mono false q p h = &&-r (leB (fst q) (fst p)) _ h

-- comb is monotone: a more decided input gives a more decided output.
tm : (Bool → Bool → Bool) → Pair → Pair → Bool → Bool → Bool
tm h q q' a c = ok a q && ok c q' && h a c

term-mono : (h : Bool → Bool → Bool) (a c : Bool) (q p q' p' : Pair) → sub2 q p ≡ true → sub2 q' p' ≡ true →
  leB (tm h q q' a c) (tm h p p' a c) ≡ true
term-mono h a c q p q' p' h1 h2 = and-mono (ok a q) (ok a p) (ok c q' && h a c) (ok c p' && h a c) (ok-mono a q p h1)
  (and-mono (ok c q') (ok c p') (h a c) (h a c) (ok-mono c q' p' h2) (leB-refl (h a c)))

any-mono : (h : Bool → Bool → Bool) (q p q' p' : Pair) → sub2 q p ≡ true → sub2 q' p' ≡ true →
  leB (anyTF (λ a → anyTF (λ c → ok a q && ok c q' && h a c))) (anyTF (λ a → anyTF (λ c → ok a p && ok c p' && h a c))) ≡ true
any-mono h q p q' p' h1 h2 =
  or-mono (tm h q q' true true || tm h q q' true false) (tm h p p' true true || tm h p p' true false)
          (tm h q q' false true || tm h q q' false false) (tm h p p' false true || tm h p p' false false)
    (or-mono (tm h q q' true true) (tm h p p' true true) (tm h q q' true false) (tm h p p' true false)
       (term-mono h true true q p q' p' h1 h2) (term-mono h true false q p q' p' h1 h2))
    (or-mono (tm h q q' false true) (tm h p p' false true) (tm h q q' false false) (tm h p p' false false)
       (term-mono h false true q p q' p' h1 h2) (term-mono h false false q p q' p' h1 h2))

sub2-comb : (g : Bool → Bool → Bool) (q p q' p' : Pair) → sub2 q p ≡ true → sub2 q' p' ≡ true → sub2 (comb g q q') (comb g p p') ≡ true
sub2-comb g q p q' p' h1 h2 = and-intro (any-mono g q p q' p' h1 h2) (any-mono (λ a c → not (g a c)) q p q' p' h1 h2)

sub2-atom : (a b : V) → (¬ (a ≡ Z) → b ≡ a) → sub2 (atomR b) (atomR a) ≡ true
sub2-atom T b h rewrite h (λ ()) = refl
sub2-atom F b h rewrite h (λ ()) = refl
sub2-atom Z T _ = refl
sub2-atom Z F _ = refl
sub2-atom Z Z _ = refl

sub2-neg : (q p : Pair) → sub2 q p ≡ true → sub2 (snd q , fst q) (snd p , fst p) ≡ true
sub2-neg q p h = and-intro (&&-r (leB (fst q) (fst p)) _ h) (&&-l (leB (fst q) (fst p)) _ h)

-- THE READING IS MONOTONE UNDER REFINEMENT.
rd-mono : {v w : ℕ → V} → refinesR v w → (φ : Fm) → sub2 (rd w φ) (rd v φ) ≡ true
rd-mono {v} {w} hr (atom n) = sub2-atom (v n) (w n) (hr n)
rd-mono hr top = refl
rd-mono hr bot = refl
rd-mono {v} {w} hr (neg φ) = sub2-neg (rd w φ) (rd v φ) (rd-mono hr φ)
rd-mono {v} {w} hr (conj φ ψ) = sub2-comb _&&_ (rd w φ) (rd v φ) (rd w ψ) (rd v ψ) (rd-mono hr φ) (rd-mono hr ψ)
rd-mono {v} {w} hr (disj φ ψ) = sub2-comb _||_ (rd w φ) (rd v φ) (rd w ψ) (rd v ψ) (rd-mono hr φ) (rd-mono hr ψ)
rd-mono {v} {w} hr (imp φ ψ) = sub2-comb (λ a b → not a || b) (rd w φ) (rd v φ) (rd w ψ) (rd v ψ) (rd-mono hr φ) (rd-mono hr ψ)
rd-mono {v} {w} hr (xor φ ψ) = sub2-comb _!=B_ (rd w φ) (rd v φ) (rd w ψ) (rd v ψ) (rd-mono hr φ) (rd-mono hr ψ)
rd-mono {v} {w} hr (xnor φ ψ) = sub2-comb _==B_ (rd w φ) (rd v φ) (rd w ψ) (rd v ψ) (rd-mono hr φ) (rd-mono hr ψ)

leB-false : (x y : Bool) → leB x y ≡ true → y ≡ false → x ≡ false
leB-false false y _ _ = refl
leB-false true .false () refl

sub2-false2 : (q p : Pair) → sub2 q p ≡ true → snd p ≡ false → snd q ≡ false
sub2-false2 q p h hp = leB-false (snd q) (snd p) (&&-r (leB (fst q) (fst p)) _ h) hp

sub2-false1 : (q p : Pair) → sub2 q p ≡ true → fst p ≡ false → fst q ≡ false
sub2-false1 q p h hp = leB-false (fst q) (fst p) (&&-l (leB (fst q) (fst p)) _ h) hp

-- EARNED AND REFUTED ARE OPEN: they survive every refinement.
earnedR-open : {v w : ℕ → V} {φ : Fm} → refinesR v w → earnedR v φ → earnedR w φ
earnedR-open {v} {w} {φ} hr h = sub2-false2 (rd w φ) (rd v φ) (rd-mono hr φ) h

refutedR-open : {v w : ℕ → V} {φ : Fm} → refinesR v w → refutedR v φ → refutedR w φ
refutedR-open {v} {w} {φ} hr h = sub2-false1 (rd w φ) (rd v φ) (rd-mono hr φ) h

-- Cleanings: classical valuations within the marks.
clEval : (ℕ → Bool) → Fm → Bool
clEval c (atom n) = c n
clEval c top = true
clEval c bot = false
clEval c (neg φ) = not (clEval c φ)
clEval c (conj φ ψ) = clEval c φ && clEval c ψ
clEval c (disj φ ψ) = clEval c φ || clEval c ψ
clEval c (imp φ ψ) = not (clEval c φ) || clEval c ψ
clEval c (xor φ ψ) = clEval c φ !=B clEval c ψ
clEval c (xnor φ ψ) = clEval c φ ==B clEval c ψ

cleans : (ℕ → V) → (ℕ → Bool) → Set
cleans v c = (n : ℕ) → containsB (c n) (subs (v n)) ≡ true

stableT stableF : (ℕ → V) → Fm → Set
stableT v φ = (c : ℕ → Bool) → cleans v c → clEval c φ ≡ true
stableF v φ = (c : ℕ → Bool) → cleans v c → clEval c φ ≡ false

ok-atom : (x : V) (b : Bool) → containsB b (subs x) ≡ true → ok b (atomR x) ≡ true
ok-atom T true _ = refl
ok-atom T false ()
ok-atom F true ()
ok-atom F false _ = refl
ok-atom Z true _ = refl
ok-atom Z false _ = refl

ok-neg : (b : Bool) (p : Pair) → ok b p ≡ true → ok (not b) (snd p , fst p) ≡ true
ok-neg true p h = h
ok-neg false p h = h

or-l : {x : Bool} (y : Bool) → x ≡ true → (x || y) ≡ true
or-l y refl = refl

or-r : (x : Bool) {y : Bool} → y ≡ true → (x || y) ≡ true
or-r true _ = refl
or-r false h = h

-- The term (a, c) of comb's first/second component.
pick : (h : Bool → Bool → Bool) (a c : Bool) (p q : Pair) → ok a p ≡ true → ok c q ≡ true → h a c ≡ true →
  anyTF (λ a' → anyTF (λ c' → ok a' p && ok c' q && h a' c')) ≡ true
pick h a c p q ha hc hg = go a c (and-intro ha (and-intro hc hg))
  where
  Tm : Bool → Bool → Bool
  Tm a' c' = ok a' p && ok c' q && h a' c'
  go : (a c : Bool) → Tm a c ≡ true → (Tm true true || Tm true false) || (Tm false true || Tm false false) ≡ true
  go true true t = or-l _ (or-l _ t)
  go true false t = or-l _ (or-r (Tm true true) t)
  go false true t = or-r (Tm true true || Tm true false) (or-l _ t)
  go false false t = or-r (Tm true true || Tm true false) (or-r (Tm false true) t)

ok-comb : (g : Bool → Bool → Bool) (a c : Bool) (p q : Pair) → ok a p ≡ true → ok c q ≡ true → ok (g a c) (comb g p q) ≡ true
ok-comb g a c p q ha hc with g a c in e
... | true = pick g a c p q ha hc e
... | false = pick (λ a' c' → not (g a' c')) a c p q ha hc (cong not e)

-- EVERY CLEANING READS WITHIN THE READING.
cleaning-is-reading : {v : ℕ → V} {c : ℕ → Bool} → cleans v c → (φ : Fm) → ok (clEval c φ) (rd v φ) ≡ true
cleaning-is-reading {v} {c} hc (atom n) = ok-atom (v n) (c n) (hc n)
cleaning-is-reading hc top = refl
cleaning-is-reading hc bot = refl
cleaning-is-reading {v} {c} hc (neg φ) = ok-neg (clEval c φ) (rd v φ) (cleaning-is-reading {v} {c} hc φ)
cleaning-is-reading {v} {c} hc (conj φ ψ) = ok-comb _&&_ (clEval c φ) (clEval c ψ) (rd v φ) (rd v ψ) (cleaning-is-reading {v} {c} hc φ) (cleaning-is-reading {v} {c} hc ψ)
cleaning-is-reading {v} {c} hc (disj φ ψ) = ok-comb _||_ (clEval c φ) (clEval c ψ) (rd v φ) (rd v ψ) (cleaning-is-reading {v} {c} hc φ) (cleaning-is-reading {v} {c} hc ψ)
cleaning-is-reading {v} {c} hc (imp φ ψ) = ok-comb (λ a b → not a || b) (clEval c φ) (clEval c ψ) (rd v φ) (rd v ψ) (cleaning-is-reading {v} {c} hc φ) (cleaning-is-reading {v} {c} hc ψ)
cleaning-is-reading {v} {c} hc (xor φ ψ) = ok-comb _!=B_ (clEval c φ) (clEval c ψ) (rd v φ) (rd v ψ) (cleaning-is-reading {v} {c} hc φ) (cleaning-is-reading {v} {c} hc ψ)
cleaning-is-reading {v} {c} hc (xnor φ ψ) = ok-comb _==B_ (clEval c φ) (clEval c ψ) (rd v φ) (rd v ψ) (cleaning-is-reading {v} {c} hc φ) (cleaning-is-reading {v} {c} hc ψ)

-- EARNED ⇒ EARNED IF STABLE; REFUTED ⇒ REFUTED IF STABLE.
earnedR-stable : {v : ℕ → V} {φ : Fm} → earnedR v φ → stableT v φ
earnedR-stable {v} {φ} h c hc with clEval c φ in e | cleaning-is-reading {v} {c} hc φ
... | true | _ = refl
... | false | k = ⊥-elim (ft (trans (sym h) k))
  where
  ft : ¬ (false ≡ true)
  ft ()

refutedR-stable : {v : ℕ → V} {φ : Fm} → refutedR v φ → stableF v φ
refutedR-stable {v} {φ} h c hc with clEval c φ in e | cleaning-is-reading {v} {c} hc φ
... | false | _ = refl
... | true | k = ⊥-elim (ft (trans (sym h) k))
  where
  ft : ¬ (false ≡ true)
  ft ()

blankR : ℕ → V
blankR _ = Z

selfEq : Fm
selfEq = xnor (atom 0) (atom 0)

-- Self-identity under the mark: not forced, yet stable.
selfEq-not-forced : ¬ earnedR blankR selfEq
selfEq-not-forced ()

selfEq-stable : stableT blankR selfEq
selfEq-stable c _ = ==B-refl' (c 0)
  where
  ==B-refl' : (b : Bool) → (b ==B b) ≡ true
  ==B-refl' true = refl
  ==B-refl' false = refl
