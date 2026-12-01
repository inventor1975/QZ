-- ZTL.ZNaN — IEEE 754's NaN, and which sign each of its predicates is. Their construction as stated (data Fl, the
-- four-way relation, the seven predicates of Table 5.1 as Booleans, NaN propagation for + − ×); their Boolean layer is
-- classical (!= is the complement of ==). INFECTION IS THE MARK FLOWING: the embedding of ZTL's mark-carrying integers
-- is a homomorphism for + and −. EVERY ORDERED PREDICATE IS THE T-SIGN of a ZTL atom (IEEE's false conflates F with Z);
-- the unordered predicate is the mark test; and != is the one N-SIGN — on a mark IEEE affirms x != x, ZTL refuses
-- ¬(x = x) too. The arithmetic boundary: 0 × NaN = NaN, but 0 · mark = 0 (earned). Not modelled: rounding, signed zero,
-- infinities, signalling NaN, flags. Twin of ../ZTL/lean/ZNaN.lean (cmp3 read off an own three-way comparison on ℤ).
module ZTL.ZNaN where

open import Prelude.Base
open import Prelude.Int
open import ZTL.Values
open import ZTL.TableauCert using (SignT; SignN)

------------------------------------------------------------------------
-- One comparison, three outcomes

data Ord3 : Set where
  lt eq gt : Ord3

cmpℕ : ℕ → ℕ → Ord3
cmpℕ zero zero = eq
cmpℕ zero (suc _) = lt
cmpℕ (suc _) zero = gt
cmpℕ (suc m) (suc n) = cmpℕ m n

-- Trichotomy on ℤ.
cmp3 : ℤ → ℤ → Ord3
cmp3 (pos m) (pos n) = cmpℕ m n
cmp3 (pos _) (negsuc _) = gt
cmp3 (negsuc _) (pos _) = lt
cmp3 (negsuc m) (negsuc n) = cmpℕ n m

------------------------------------------------------------------------
-- IEEE 754 — the fragment, as the standard states it

data Fl : Set where
  num : ℤ → Fl
  nan : Fl

-- §5.11: "four mutually exclusive relations are possible".
data Rel : Set where
  rlt req rgt run : Rel

ofOrd3 : Ord3 → Rel
ofOrd3 lt = rlt
ofOrd3 eq = req
ofOrd3 gt = rgt

-- "Every NaN shall compare unordered with everything, including itself."
rel : Fl → Fl → Rel
rel (num a) (num b) = ofOrd3 (cmp3 a b)
rel (num _) nan = run
rel nan (num _) = run
rel nan nan = run

pLT pLE pEQ pGE pGT pNE pUN : Rel → Bool
pLT rlt = true
pLT req = false
pLT rgt = false
pLT run = false
pLE rlt = true
pLE req = true
pLE rgt = false
pLE run = false
pEQ rlt = false
pEQ req = true
pEQ rgt = false
pEQ run = false
pGE rlt = false
pGE req = true
pGE rgt = true
pGE run = false
pGT rlt = false
pGT req = false
pGT rgt = true
pGT run = false
pNE rlt = true
pNE req = false
pNE rgt = true
pNE run = true
pUN rlt = false
pUN req = false
pUN rgt = false
pUN run = true

-- §6.2.3: an operation with a quiet NaN input delivers a quiet NaN.
flop : (ℤ → ℤ → ℤ) → Fl → Fl → Fl
flop o (num a) (num b) = num (o a b)
flop o (num _) nan = nan
flop o nan (num _) = nan
flop o nan nan = nan

fadd fsub fmul : Fl → Fl → Fl
fadd = flop _+ℤ_
fsub = flop _-ℤ_
fmul = flop _*ℤ_

rel-nan-left : (y : Fl) → rel nan y ≡ run
rel-nan-left (num _) = refl
rel-nan-left nan = refl

rel-nan-right : (x : Fl) → rel x nan ≡ run
rel-nan-right (num _) = refl
rel-nan-right nan = refl

nan-not-self-equal : pEQ (rel nan nan) ≡ false
nan-not-self-equal = refl
nan-self-unequal : pNE (rel nan nan) ≡ true
nan-self-unequal = refl

-- THEIR BOOLEAN LAYER IS CLASSICAL.
pNE-compl : (r : Rel) → pNE r ≡ not (pEQ r)
pNE-compl rlt = refl
pNE-compl req = refl
pNE-compl rgt = refl
pNE-compl run = refl

pGE-compl : (r : Rel) → pGE r ≡ true → pLT r ≡ false
pGE-compl rlt ()
pGE-compl req _ = refl
pGE-compl rgt _ = refl
pGE-compl run ()

-- A NaN falsifies BOTH < and >= — "false in both polarities".
both-polarities-false : (pLT run ≡ false) × (pGE run ≡ false)
both-polarities-false = refl , refl

------------------------------------------------------------------------
-- ZTL — arithmetic with marks, bare mode

data ZQ : Set where
  val : ℤ → ZQ
  mark : ZQ

emb : ZQ → Fl
emb (val a) = num a
emb mark = nan

emb-inj : (x y : ZQ) → emb x ≡ emb y → x ≡ y
emb-inj (val a) (val b) refl = refl
emb-inj (val _) mark ()
emb-inj mark (val _) ()
emb-inj mark mark _ = refl

-- The atoms x = y, x < y, x > y: T or F on verified numbers, the mark otherwise.
zatom : (Ord3 → V) → ZQ → ZQ → V
zatom f (val a) (val b) = f (cmp3 a b)
zatom f (val _) mark = Z
zatom f mark (val _) = Z
zatom f mark mark = Z

eqO ltO gtO : Ord3 → V
eqO lt = F
eqO eq = T
eqO gt = F
ltO lt = T
ltO eq = F
ltO gt = F
gtO lt = F
gtO eq = F
gtO gt = T

zeq zlt zgt : ZQ → ZQ → V
zeq = zatom eqO
zlt = zatom ltO
zgt = zatom gtO

-- The mark flows through + and −.
zop : (ℤ → ℤ → ℤ) → ZQ → ZQ → ZQ
zop o (val a) (val b) = val (o a b)
zop o (val _) mark = mark
zop o mark (val _) = mark
zop o mark mark = mark

zadd zsub : ZQ → ZQ → ZQ
zadd = zop _+ℤ_
zsub = zop _-ℤ_

isZero : ℤ → Bool
isZero (pos zero) = true
isZero (pos (suc _)) = false
isZero (negsuc _) = false

-- × with forcedness: 0 · mark is an EARNED 0.
zmul : ZQ → ZQ → ZQ
zmul (val a) (val b) = val (a *ℤ b)
zmul (val a) mark = if isZero a then val (pos 0) else mark
zmul mark (val b) = if isZero b then val (pos 0) else mark
zmul mark mark = mark

-- INFECTION IS THE MARK FLOWING: + and − are homomorphisms.
emb-op : (o : ℤ → ℤ → ℤ) (x y : ZQ) → emb (zop o x y) ≡ flop o (emb x) (emb y)
emb-op o (val _) (val _) = refl
emb-op o (val _) mark = refl
emb-op o mark (val _) = refl
emb-op o mark mark = refl

emb-add : (x y : ZQ) → emb (zadd x y) ≡ fadd (emb x) (emb y)
emb-add = emb-op _+ℤ_

emb-sub : (x y : ZQ) → emb (zsub x y) ≡ fsub (emb x) (emb y)
emb-sub = emb-op _-ℤ_

emb-mul-val : (a b : ℤ) → emb (zmul (val a) (val b)) ≡ fmul (num a) (num b)
emb-mul-val a b = refl

emb-mul-marks : emb (zmul mark mark) ≡ fmul nan nan
emb-mul-marks = refl

emb-mul-nonzero : (a : ℤ) → isZero a ≡ false → emb (zmul (val a) mark) ≡ fmul (num a) nan
emb-mul-nonzero a h rewrite h = refl

-- THE BOUNDARY OF THE ARITHMETIC HALF: 0 × NaN = NaN for them; 0 · mark = 0 for us.
zero-times-mark : (fmul (num (pos 0)) nan ≡ nan) × (emb (zmul (val (pos 0)) mark) ≡ num (pos 0))
zero-times-mark = refl , refl

emb-mul-not-hom : ¬ (emb (zmul (val (pos 0)) mark) ≡ fmul (emb (val (pos 0))) (emb mark))
emb-mul-not-hom ()

------------------------------------------------------------------------
-- Every ordered predicate is the T-sign of a ZTL atom

-- One lemma for all: a predicate read off the relation equals a sign of an atom read off the comparison.
signAtom : (p : Rel → Bool) (s : V → Bool) (f : Ord3 → V) → ((o : Ord3) → p (ofOrd3 o) ≡ s (f o)) → p run ≡ s Z →
  (x y : ZQ) → p (rel (emb x) (emb y)) ≡ s (zatom f x y)
signAtom p s f ho hz (val a) (val b) = ho (cmp3 a b)
signAtom p s f ho hz (val _) mark = hz
signAtom p s f ho hz mark (val _) = hz
signAtom p s f ho hz mark mark = hz

pLT-signT : (x y : ZQ) → pLT (rel (emb x) (emb y)) ≡ SignT (zlt x y)
pLT-signT = signAtom pLT SignT ltO (λ { lt → refl ; eq → refl ; gt → refl }) refl

pEQ-signT : (x y : ZQ) → pEQ (rel (emb x) (emb y)) ≡ SignT (zeq x y)
pEQ-signT = signAtom pEQ SignT eqO (λ { lt → refl ; eq → refl ; gt → refl }) refl

pGT-signT : (x y : ZQ) → pGT (rel (emb x) (emb y)) ≡ SignT (zgt x y)
pGT-signT = signAtom pGT SignT gtO (λ { lt → refl ; eq → refl ; gt → refl }) refl

-- <= is SignT of the GREEDY disjunction x < y ∨ x = y — on a mark zor Z Z = F, and IEEE's <= is false there too.
pLE-signT : (x y : ZQ) → pLE (rel (emb x) (emb y)) ≡ SignT (zor (zlt x y) (zeq x y))
pLE-signT (val a) (val b) with cmp3 a b
... | lt = refl
... | eq = refl
... | gt = refl
pLE-signT (val _) mark = refl
pLE-signT mark (val _) = refl
pLE-signT mark mark = refl

pGE-signT : (x y : ZQ) → pGE (rel (emb x) (emb y)) ≡ SignT (zor (zgt x y) (zeq x y))
pGE-signT (val a) (val b) with cmp3 a b
... | lt = refl
... | eq = refl
... | gt = refl
pGE-signT (val _) mark = refl
pGE-signT mark (val _) = refl
pGE-signT mark mark = refl

-- The unordered predicate is the mark test.
pUN-isZ : (x y : ZQ) → pUN (rel (emb x) (emb y)) ≡ SignT (isZ (zeq x y))
pUN-isZ = signAtom pUN (λ v → SignT (isZ v)) eqO (λ { lt → refl ; eq → refl ; gt → refl }) refl

-- != IS SignN OF THE EQUALITY ATOM — "not earned T".
pNE-signN : (x y : ZQ) → pNE (rel (emb x) (emb y)) ≡ SignN (zeq x y)
pNE-signN = signAtom pNE SignN eqO (λ { lt → refl ; eq → refl ; gt → refl }) refl

-- Off the mark, != IS the T-sign of the greedily negated atom…
pNE-negation-off-mark : (a b : ℤ) → pNE (rel (num a) (num b)) ≡ SignT (znot (zeq (val a) (val b)))
pNE-negation-off-mark a b with cmp3 a b
... | lt = refl
... | eq = refl
... | gt = refl

-- …AND ON THE MARK IT IS NOT: IEEE affirms x != y, ZTL's ¬(x = y) is ¬Z = F.
pNE-not-negation-on-mark : (x y : ZQ) → (x ≡ mark) ⊎ (y ≡ mark) → (pNE (rel (emb x) (emb y)) ≡ true) × (znot (zeq x y) ≡ F)
pNE-not-negation-on-mark (val _) (val _) (inl ())
pNE-not-negation-on-mark (val _) (val _) (inr ())
pNE-not-negation-on-mark (val _) mark _ = refl , refl
pNE-not-negation-on-mark mark (val _) _ = refl , refl
pNE-not-negation-on-mark mark mark _ = refl , refl

-- THE NaN SIGNATURE, SPLIT.
nan-signature : (pEQ (rel nan nan) ≡ false) × (pNE (rel nan nan) ≡ true) × (zeq mark mark ≡ Z) × (znot (zeq mark mark) ≡ F)
nan-signature = refl , refl , refl , refl
