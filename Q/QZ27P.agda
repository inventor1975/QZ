-- Q.QZ27P — Pauli strings as the kernel's matrices of dimension 2·2^n, and how they multiply. Twin of
-- ../ZTL/lean/QZ27P.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
-- A signed string: a phase i^(2a+b) as the real 2×2 matrix J (the FIRST Kronecker factor), then one letter X^x·Z^z per
-- qubit, each by Q.QZ27B.kron2 (the head of the list is the LAST factor).
--   Rf a b Ls        the matrix of the string, over the index list idx Ls
--   R-neg            minus the matrix = two more units of phase
--   R-mul            THE BIT-ROW RULE (letters add bitwise; phase + 2 per qubit with Z in the first and X in the second)
--   R-one, R-tr, R-sym, R-sq    the identity, the transpose, a Hermitian string's matrix is symmetric and squares to 1
--   Pm, P-double, P-good, P-comm   (1 + M)/2 is a symmetric projection of the kernel's lattice; P + P = 1 + M
--   isOp-double, isOp-ng, le-of-fix, same-double   the tie to Q.QZ27A's IsOp; the projection of a product
--   R-comm           two strings commute when the Z-against-X parity is the same both ways
-- Every 2×2 fact is a check on integers (`refl` on zchk, one clause per Boolean argument), carried into the field by
-- Q.QZ18's zi; the step to n qubits is Q.QZ27B.mixed.
-- Differences from Lean, said: the whole file takes Q.GS.Inv I (Agda's Q.QZ18 puts zi, sc, ... in a module over
-- (F, I, l, hn); here it is opened at l = [], hn = tt - zi and its lemmas do not depend on l); `cr_ring` (r4) and the
-- small identities of op-entry, dbl-ng, zi-zng are the kernel's normaliser eq-of-normC; implicit arguments that sit
-- only under zchk / matrices are explicit. Written with AI (Logik2).
module Q.QZ27P where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ18 using (Z2; ZM; zmm; zchk; zchk-sound; zone; zeq)
import Q.QZ18
open import Q.QZ27B using (tw; half; bit; dbl; mem-half; kron2; mixed; mlc)
open import Q.QZ27A using (bx; IsOp; one-exp; op-mul-exp; comm-add; comm-one)

-- ═══ 2×2 integer matrices: the phase and the letters ═══

e2 : Z2 → Z2 → Z2 → Z2 → ZM
e2 a b c d zero zero = a
e2 a b c d zero (suc zero) = b
e2 a b c d zero (suc (suc j)) = (0 , 0)
e2 a b c d (suc zero) zero = c
e2 a b c d (suc zero) (suc zero) = d
e2 a b c d (suc zero) (suc (suc j)) = (0 , 0)
e2 a b c d (suc (suc i)) j = (0 , 0)

-- minus an integer
zng : Z2 → Z2
zng x = (snd x , fst x)

sg : Bool → Z2 → Z2
sg true x = zng x
sg false x = x

-- i^(2a + b) as a real 2×2 matrix: 1, J, −1, −J
jm : Bool → Bool → ZM
jm a true = e2 (0 , 0) (sg a (0 , 1)) (sg a (1 , 0)) (0 , 0)
jm a false = e2 (sg a (1 , 0)) (0 , 0) (0 , 0) (sg a (1 , 0))

-- the letter X^x·Z^z
lm : Bool → Bool → ZM
lm false false = e2 (1 , 0) (0 , 0) (0 , 0) (1 , 0)
lm true false = e2 (0 , 0) (1 , 0) (1 , 0) (0 , 0)
lm false true = e2 (1 , 0) (0 , 0) (0 , 0) (0 , 1)
lm true true = e2 (0 , 0) (0 , 1) (1 , 0) (0 , 0)

L01 : List ℕ
L01 = 0 ∷ 1 ∷ []

-- the phases add: i^(2a+b)·i^(2a'+b')
jm-mul : (a b a' b' : Bool) → zchk L01 (zmm L01 (jm a b) (jm a' b')) (jm (bx (bx a a') (b && b')) (bx b b')) ≡ true
jm-mul false false false false = refl
jm-mul false false false true = refl
jm-mul false false true false = refl
jm-mul false false true true = refl
jm-mul false true false false = refl
jm-mul false true false true = refl
jm-mul false true true false = refl
jm-mul false true true true = refl
jm-mul true false false false = refl
jm-mul true false false true = refl
jm-mul true false true false = refl
jm-mul true false true true = refl
jm-mul true true false false = refl
jm-mul true true false true = refl
jm-mul true true true false = refl
jm-mul true true true true = refl

-- the letters multiply: X^x Z^z · X^x' Z^z' = (−1)^(z·x') X^(x+x') Z^(z+z')
lm-mul : (x z x' z' : Bool) → zchk L01 (zmm L01 (lm x z) (lm x' z')) (λ i j → sg (z && x') (lm (bx x x') (bx z z') i j)) ≡ true
lm-mul false false false false = refl
lm-mul false false false true = refl
lm-mul false false true false = refl
lm-mul false false true true = refl
lm-mul false true false false = refl
lm-mul false true false true = refl
lm-mul false true true false = refl
lm-mul false true true true = refl
lm-mul true false false false = refl
lm-mul true false false true = refl
lm-mul true false true false = refl
lm-mul true false true true = refl
lm-mul true true false false = refl
lm-mul true true false true = refl
lm-mul true true true false = refl
lm-mul true true true true = refl

-- minus a phase is two more units of it
jm-neg : (a b : Bool) → zchk L01 (λ i j → zng (jm a b i j)) (jm (not a) b) ≡ true
jm-neg false false = refl
jm-neg false true = refl
jm-neg true false = refl
jm-neg true true = refl

-- NEGATIVE CONTROL: the check sees a wrong sign - Z·X is not +X·Z
lm-mul-sign : zchk L01 (zmm L01 (lm false true) (lm true false)) (lm true true) ≡ false
lm-mul-sign = refl

jm-one : zchk L01 (jm false false) (zone 1) ≡ true
jm-one = refl

lm-one : zchk L01 (lm false false) (zone 1) ≡ true
lm-one = refl

-- the transpose of a phase: J is antisymmetric
jm-tr : (a b : Bool) → zchk L01 (λ i j → jm a b j i) (jm (bx a b) b) ≡ true
jm-tr false false = refl
jm-tr false true = refl
jm-tr true false = refl
jm-tr true true = refl

-- the transpose of a letter: X·Z is antisymmetric
lm-tr : (x z : Bool) → zchk L01 (λ i j → lm x z j i) (λ i j → sg (z && x) (lm x z i j)) ≡ true
lm-tr false false = refl
lm-tr false true = refl
lm-tr true false = refl
lm-tr true true = refl

-- ═══ Boolean facts ═══

bx-false : (t : Bool) → bx t false ≡ t
bx-false true = refl
bx-false false = refl

bx-self : (t : Bool) → bx t t ≡ false
bx-self true = refl
bx-self false = refl

and-self : (t : Bool) → (t && t) ≡ t
and-self true = refl
and-self false = refl

xc : (a b : Bool) → bx a b ≡ bx b a
xc true true = refl
xc true false = refl
xc false true = refl
xc false false = refl

ac : (a b : Bool) → (a && b) ≡ (b && a)
ac true true = refl
ac true false = refl
ac false true = refl
ac false false = refl

-- not (P + s) = P + (1 + s)
flip1 : (p s : Bool) → not (bx p s) ≡ bx p (not s)
flip1 true true = refl
flip1 true false = refl
flip1 false true = refl
flip1 false false = refl

-- not (a + (b + t)) = a + (b + (1 + t))
flip2 : (a b t : Bool) → not (bx a (bx b t)) ≡ bx a (bx b (not t))
flip2 a true t = flip1 a (not t)
flip2 a false t = flip1 a t

-- an index is its half and its last bit
hb-inj : (i j : ℕ) → half i ≡ half j → bit i ≡ bit j → i ≡ j
hb-inj zero zero _ _ = refl
hb-inj zero (suc zero) _ ()
hb-inj zero (suc (suc j)) () _
hb-inj (suc zero) zero _ ()
hb-inj (suc zero) (suc zero) _ _ = refl
hb-inj (suc zero) (suc (suc j)) () _
hb-inj (suc (suc i)) zero () _
hb-inj (suc (suc i)) (suc zero) () _
hb-inj (suc (suc i)) (suc (suc j)) h k = cong (λ t → suc (suc t)) (hb-inj i j (suc-inj h) k)

bit-mem : (i : ℕ) → bit i ∈ L01
bit-mem zero = here
bit-mem (suc zero) = there here
bit-mem (suc (suc n)) = bit-mem n

-- ═══ strings ═══

Ltr : Set
Ltr = Bool × Bool

-- the index list of a string: 2 (for the phase) times 2 per letter
idx : List Ltr → List ℕ
idx [] = L01
idx (_ ∷ Ls) = dbl (idx Ls)

-- two strings of the same length, letter against letter
fstS : List (Ltr × Ltr) → List Ltr
fstS [] = []
fstS ((L , _) ∷ Zs) = L ∷ fstS Zs

sndS : List (Ltr × Ltr) → List Ltr
sndS [] = []
sndS ((_ , L') ∷ Zs) = L' ∷ sndS Zs

mulS : List (Ltr × Ltr) → List Ltr
mulS [] = []
mulS (((x , z) , (x' , z')) ∷ Zs) = (bx x x' , bx z z') ∷ mulS Zs

-- the parity of the qubits where the first has Z and the second has X
sgnS : List (Ltr × Ltr) → Bool
sgnS [] = false
sgnS (((x , z) , (x' , z')) ∷ Zs) = bx (z && x') (sgnS Zs)

idx-fst : (Zs : List (Ltr × Ltr)) → idx (fstS Zs) ≡ idx (mulS Zs)
idx-fst [] = refl
idx-fst (((x , z) , (x' , z')) ∷ Zs) = cong dbl (idx-fst Zs)

idx-snd : (Zs : List (Ltr × Ltr)) → idx (sndS Zs) ≡ idx (fstS Zs)
idx-snd [] = refl
idx-snd ((_ , _) ∷ Zs) = cong dbl (idx-snd Zs)

-- the parity of the letters X·Z (the Y's)
yS : List Ltr → Bool
yS [] = false
yS ((x , z) ∷ Ls) = bx (z && x) (yS Ls)

-- every letter is the identity
IsI : List Ltr → Set
IsI [] = ⊤
IsI (L ∷ Ls) = (L ≡ (false , false)) × IsI Ls

-- a string against itself
dup : List Ltr → List (Ltr × Ltr)
dup [] = []
dup (L ∷ Ls) = (L , L) ∷ dup Ls

fst-dup : (Ls : List Ltr) → fstS (dup Ls) ≡ Ls
fst-dup [] = refl
fst-dup (L ∷ Ls) = cong (L ∷_) (fst-dup Ls)

snd-dup : (Ls : List Ltr) → sndS (dup Ls) ≡ Ls
snd-dup [] = refl
snd-dup (L ∷ Ls) = cong (L ∷_) (snd-dup Ls)

sgn-dup : (Ls : List Ltr) → sgnS (dup Ls) ≡ yS Ls
sgn-dup [] = refl
sgn-dup ((x , z) ∷ Ls) = cong (bx (z && x)) (sgn-dup Ls)

mul-dup : (Ls : List Ltr) → IsI (mulS (dup Ls))
mul-dup [] = tt
mul-dup ((x , z) ∷ Ls) = cong₂ _,_ (bx-self x) (bx-self z) , mul-dup Ls

swapS : List (Ltr × Ltr) → List (Ltr × Ltr)
swapS [] = []
swapS ((L , L') ∷ Zs) = (L' , L) ∷ swapS Zs

fst-swap : (Zs : List (Ltr × Ltr)) → fstS (swapS Zs) ≡ sndS Zs
fst-swap [] = refl
fst-swap ((L , L') ∷ Zs) = cong (L' ∷_) (fst-swap Zs)

snd-swap : (Zs : List (Ltr × Ltr)) → sndS (swapS Zs) ≡ fstS Zs
snd-swap [] = refl
snd-swap ((L , L') ∷ Zs) = cong (L ∷_) (snd-swap Zs)

mul-swap : (Zs : List (Ltr × Ltr)) → mulS (swapS Zs) ≡ mulS Zs
mul-swap [] = refl
mul-swap (((x , z) , (x' , z')) ∷ Zs) = cong₂ _∷_ (cong₂ _,_ (xc x' x) (xc z' z)) (mul-swap Zs)

-- ═══ into the field ═══
module _ {α : Set} (F : OF α) (I : Inv F) where
  open OF F renaming (neg to fneg)
  open OFL F
  open CRN crOf using (eq-of-normC)
  -- Q.QZ18's field layer, at l = [] (zi and its lemmas do not depend on the index list)
  zi : Z2 → α
  zi = Q.QZ18.zi F I [] tt
  nat : ℕ → α
  nat = Q.QZ18.nat F I [] tt
  sc : ℕ → α
  sc = Q.QZ18.sc F I [] tt
  zi-mul = Q.QZ18.zi-mul F I [] tt
  zi-congr = Q.QZ18.zi-congr F I [] tt
  zi-S = Q.QZ18.zi-S F I [] tt
  zi-zone1 = Q.QZ18.zi-zone1 F I [] tt
  nat-ne-zero = Q.QZ18.nat-ne-zero F I [] tt
  sc-mul = Q.QZ18.sc-mul F I [] tt

  -- an integer check carried into the field, entry by entry
  zc : {l : List ℕ} (A B : ZM) → zchk l A B ≡ true → (i j : ℕ) → i ∈ l → j ∈ l → zi (A i j) ≡ zi (B i j)
  zc {l} A B h i j hi hj = zi-congr (A i j) (B i j) (zchk-sound {l} A B h i j hi hj)

  zmat : ZM → Mat F
  zmat N i j = zi (N i j)

  zi-zng : (x : Z2) → zi (zng x) ≡ fneg (zi x)
  zi-zng x = eq-of-normC (E (nat (fst x) ∷ nat (snd x) ∷ [])) (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 0) (pneg (atom 1)))) refl

  -- the product of two integer matrices in the field is the integer product in the field, at every index
  zmat-mul : (l : List ℕ) (A B : ZM) (i j : ℕ) → matMul F l (zmat A) (zmat B) i j ≡ zi (zmm l A B i j)
  zmat-mul l A B i j = trans (S-congr _ _ l (λ k _ → sym (zi-mul (A i k) (B k j)))) (sym (zi-S (λ k → Q.QZ18.zmul (A i k) (B k j)) l))

  -- THE MATRIX OF A STRING: phase 2a + b, letters Ls
  Rf : Bool → Bool → List Ltr → Mat F
  Rf a b [] = zmat (jm a b)
  Rf a b ((x , z) ∷ Ls) = kron2 F (Rf a b Ls) (zmat (lm x z))

  -- MINUS THE MATRIX OF A STRING IS THE STRING WITH TWO MORE UNITS OF PHASE
  R-neg : (a b : Bool) (Ls : List Ltr) (i j : ℕ) → i ∈ idx Ls → j ∈ idx Ls → fneg (Rf a b Ls i j) ≡ Rf (not a) b Ls i j
  R-neg a b [] i j hi hj = trans (sym (zi-zng (jm a b i j)))
    ((zc {L01} (λ i j → zng (jm a b i j)) (jm (not a) b) (jm-neg a b) i j hi hj))
  R-neg a b ((x , z) ∷ Ls) i j hi hj = trans (sym (neg-mul _ _))
    (cong (λ t → mul t (zi (lm x z (bit i) (bit j)))) (R-neg a b Ls (half i) (half j) (mem-half (idx Ls) hi) (mem-half (idx Ls) hj)))

  -- a string's matrix times minus w is the string with two more units of phase times w
  rneg-mul : (t bb : Bool) (Ls : List Ltr) (i j : ℕ) → i ∈ idx Ls → j ∈ idx Ls → (w : α) →
    mul (Rf t bb Ls i j) (fneg w) ≡ mul (Rf (not t) bb Ls i j) w
  rneg-mul t bb Ls i j hi hj w = trans (mul-neg _ w) (trans (sym (neg-mul _ w)) (cong (λ u → mul u w) (R-neg t bb Ls i j hi hj)))

  -- THE BIT-ROW RULE
  R-mul : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) (i j : ℕ) → i ∈ idx (fstS Zs) → j ∈ idx (fstS Zs) →
    matMul F (idx (fstS Zs)) (Rf a b (fstS Zs)) (Rf a' b' (sndS Zs)) i j ≡
      Rf (bx (bx (bx a a') (b && b')) (sgnS Zs)) (bx b b') (mulS Zs) i j
  R-mul a b a' b' [] i j hi hj = trans (zmat-mul L01 (jm a b) (jm a' b') i j)
    (trans ((zc {L01} (zmm L01 (jm a b) (jm a' b')) (jm (bx (bx a a') (b && b')) (bx b b')) (jm-mul a b a' b') i j hi hj))
      (cong (λ t → zi (jm t (bx b b') i j)) (sym (bx-false (bx (bx a a') (b && b'))))))
  R-mul a b a' b' (((x , z) , (x' , z')) ∷ Zs) i j hi hj =
    trans (mixed F (idx (fstS Zs)) (Rf a b (fstS Zs)) (Rf a' b' (sndS Zs)) (zmat (lm x z)) (zmat (lm x' z')) i j)
      (trans (cong₂ mul ih lt) (fin (z && x')))
    where
    P = bx (bx a a') (b && b')
    s = sgnS Zs
    W = lm (bx x x') (bx z z') (bit i) (bit j)
    mi : half i ∈ idx (mulS Zs)
    mi = subst (λ L → half i ∈ L) (idx-fst Zs) (mem-half _ hi)
    mj : half j ∈ idx (mulS Zs)
    mj = subst (λ L → half j ∈ L) (idx-fst Zs) (mem-half _ hj)
    ih = R-mul a b a' b' Zs (half i) (half j) (mem-half _ hi) (mem-half _ hj)
    lt : matMul F L01 (zmat (lm x z)) (zmat (lm x' z')) (bit i) (bit j) ≡ zi (sg (z && x') W)
    lt = trans (zmat-mul L01 (lm x z) (lm x' z') (bit i) (bit j))
      ((zc {L01} (zmm L01 (lm x z) (lm x' z')) (λ i j → sg (z && x') (lm (bx x x') (bx z z') i j))
        (lm-mul x z x' z') (bit i) (bit j) (bit-mem i) (bit-mem j)))
    fin : (c : Bool) → mul (Rf (bx P s) (bx b b') (mulS Zs) (half i) (half j)) (zi (sg c W)) ≡
      mul (Rf (bx P (bx c s)) (bx b b') (mulS Zs) (half i) (half j)) (zi W)
    fin false = refl
    fin true = trans (cong (mul _) (zi-zng W)) (trans (rneg-mul (bx P s) (bx b b') (mulS Zs) (half i) (half j) mi mj (zi W))
      (cong (λ t → mul (Rf t (bx b b') (mulS Zs) (half i) (half j)) (zi W)) (flip1 P s)))

  -- 1 ⊗ 1 = 1, at every index
  one-kron : (i j : ℕ) → kron2 F (matOne F) (matOne F) i j ≡ matOne F i j
  one-kron i j = go (i ≟ℕ j)
    where
    go : Dec (i ≡ j) → mul (δ F (half i) (half j)) (δ F (bit i) (bit j)) ≡ δ F i j
    go (yes e) = trans (cong₂ mul (δ-eq F (cong half e)) (δ-eq F (cong bit e))) (trans (mul-one one) (sym (δ-eq F e)))
    go (no ne) = trans (gh (half i ≟ℕ half j)) (sym (δ-ne F ne))
      where
      gb : half i ≡ half j → Dec (bit i ≡ bit j) → mul (δ F (half i) (half j)) (δ F (bit i) (bit j)) ≡ zer
      gb h1 (yes h2) = ⊥-elim (ne (hb-inj i j h1 h2))
      gb h1 (no h2) = trans (cong (mul (δ F (half i) (half j))) (δ-ne F h2)) (mul-zero _)
      gh : Dec (half i ≡ half j) → mul (δ F (half i) (half j)) (δ F (bit i) (bit j)) ≡ zer
      gh (yes h1) = gb h1 (bit i ≟ℕ bit j)
      gh (no h1) = trans (cong (λ t → mul t (δ F (bit i) (bit j))) (δ-ne F h1)) (zero-mul _)

  -- THE STRING OF IDENTITIES WITH PHASE 0 IS THE IDENTITY MATRIX
  R-one : (Ls : List Ltr) (i j : ℕ) → IsI Ls → i ∈ idx Ls → j ∈ idx Ls → Rf false false Ls i j ≡ matOne F i j
  R-one [] i j _ hi hj = trans ((zc {L01} (jm false false) (zone 1) jm-one i j hi hj)) (zi-zone1 i j)
  R-one ((x , z) ∷ Ls) i j (refl , hI) hi hj =
    trans (cong₂ mul (R-one Ls (half i) (half j) hI (mem-half _ hi) (mem-half _ hj))
        (trans ((zc {L01} (lm false false) (zone 1) lm-one (bit i) (bit j) (bit-mem i) (bit-mem j)))
          (zi-zone1 (bit i) (bit j))))
      (one-kron i j)

  -- THE TRANSPOSE OF A STRING'S MATRIX: the sign (−1)^(b + number of Y's)
  R-tr : (a b : Bool) (Ls : List Ltr) (i j : ℕ) → i ∈ idx Ls → j ∈ idx Ls → Rf a b Ls j i ≡ Rf (bx a (bx b (yS Ls))) b Ls i j
  R-tr a b [] i j hi hj = trans ((zc {L01} (λ i j → jm a b j i) (jm (bx a b) b) (jm-tr a b) i j hi hj))
    (cong (λ t → zi (jm (bx a t) b i j)) (sym (bx-false b)))
  R-tr a b ((x , z) ∷ Ls) i j hi hj = trans (cong₂ mul ih lt) (fin (z && x))
    where
    y = yS Ls
    W = lm x z (bit i) (bit j)
    mi = mem-half _ hi
    mj = mem-half _ hj
    ih = R-tr a b Ls (half i) (half j) mi mj
    lt : zi (lm x z (bit j) (bit i)) ≡ zi (sg (z && x) W)
    lt = (zc {L01} (λ i j → lm x z j i) (λ i j → sg (z && x) (lm x z i j)) (lm-tr x z) (bit i) (bit j) (bit-mem i) (bit-mem j))
    fin : (c : Bool) → mul (Rf (bx a (bx b y)) b Ls (half i) (half j)) (zi (sg c W)) ≡ mul (Rf (bx a (bx b (bx c y))) b Ls (half i) (half j)) (zi W)
    fin false = refl
    fin true = trans (cong (mul _) (zi-zng W)) (trans (rneg-mul (bx a (bx b y)) b Ls (half i) (half j) mi mj (zi W))
      (cong (λ t → mul (Rf t b Ls (half i) (half j)) (zi W)) (flip2 a b y)))

  -- A HERMITIAN STRING (the low bit of the phase is the parity of its Y's) HAS A SYMMETRIC MATRIX
  R-sym : (a : Bool) (Ls : List Ltr) → symM F (idx Ls) (Rf a (yS Ls) Ls)
  R-sym a Ls i j hi hj = trans (R-tr a (yS Ls) Ls j i hj hi)
    (cong (λ t → Rf t (yS Ls) Ls j i) (trans (cong (bx a) (bx-self (yS Ls))) (bx-false a)))

  -- … AND ITS SQUARE IS THE IDENTITY
  R-sq : (a : Bool) (Ls : List Ltr) → meq F (idx Ls) (matMul F (idx Ls) (Rf a (yS Ls) Ls) (Rf a (yS Ls) Ls)) (matOne F)
  R-sq a Ls i j hi hj =
    trans (cong₂ (λ L1 L2 → matMul F (idx L1) (Rf a y L1) (Rf a y L2) i j) (sym (fst-dup Ls)) (sym (snd-dup Ls)))
      (trans (R-mul a y a y D i j (subst (λ L → i ∈ L) e0 hi) (subst (λ L → j ∈ L) e0 hj))
        (trans (cong₂ (λ u v → Rf u v (mulS D) i j) k1 (bx-self y))
          (R-one (mulS D) i j (mul-dup Ls) (subst (λ L → i ∈ L) e3 hi) (subst (λ L → j ∈ L) e3 hj))))
    where
    y = yS Ls
    D = dup Ls
    e0 : idx Ls ≡ idx (fstS D)
    e0 = cong idx (sym (fst-dup Ls))
    e3 : idx Ls ≡ idx (mulS D)
    e3 = trans e0 (idx-fst D)
    k1 : bx (bx (bx a a) (y && y)) (sgnS D) ≡ false
    k1 = trans (cong₂ (λ u v → bx (bx u v) (sgnS D)) (bx-self a) (and-self y)) (trans (cong (bx y) (sgn-dup Ls)) (bx-self y))

  -- TWO STRINGS COMMUTE when the number of qubits where one has Z and the other X has the same parity both ways
  R-comm : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) → sgnS Zs ≡ sgnS (swapS Zs) → (i j : ℕ) →
    i ∈ idx (fstS Zs) → j ∈ idx (fstS Zs) →
    matMul F (idx (fstS Zs)) (Rf a b (fstS Zs)) (Rf a' b' (sndS Zs)) i j ≡
      matMul F (idx (fstS Zs)) (Rf a' b' (sndS Zs)) (Rf a b (fstS Zs)) i j
  R-comm a b a' b' Zs hc i j hi hj = trans (R-mul a b a' b' Zs i j hi hj) (sym h')
    where
    sw = swapS Zs
    es : idx (fstS Zs) ≡ idx (fstS sw)
    es = sym (trans (cong idx (fst-swap Zs)) (idx-snd Zs))
    h = R-mul a' b' a b sw i j (subst (λ L → i ∈ L) es hi) (subst (λ L → j ∈ L) es hj)
    lhsEq : matMul F (idx (fstS Zs)) (Rf a' b' (sndS Zs)) (Rf a b (fstS Zs)) i j ≡
      matMul F (idx (fstS sw)) (Rf a' b' (fstS sw)) (Rf a b (sndS sw)) i j
    lhsEq = trans (cong (λ L → matMul F L (Rf a' b' (sndS Zs)) (Rf a b (fstS Zs)) i j) (sym (idx-snd Zs)))
      (cong₂ (λ L1 L2 → matMul F (idx L1) (Rf a' b' L1) (Rf a b L2) i j) (sym (fst-swap Zs)) (sym (snd-swap Zs)))
    rhsEq : Rf (bx (bx (bx a' a) (b' && b)) (sgnS sw)) (bx b' b) (mulS sw) i j ≡
      Rf (bx (bx (bx a a') (b && b')) (sgnS Zs)) (bx b b') (mulS Zs) i j
    rhsEq = trans (cong (λ L → Rf (bx (bx (bx a' a) (b' && b)) (sgnS sw)) (bx b' b) L i j) (mul-swap Zs))
      (cong₂ (λ u v → Rf u v (mulS Zs) i j) (cong₂ bx (cong₂ bx (xc a' a) (ac b' b)) (sym hc)) (xc b' b))
    h' = trans lhsEq (trans h rhsEq)

  -- ═══ the projection of a ±1 matrix: P = (1 + M)/2 ═══
  module Proj2 (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (one ≡ zer)) where
    R : Alg (Mat F)
    R = matAlg F l hn
    open Steps F I l hn using (one-sym)

    two-ne : ¬ (nat 2 ≡ zer)
    two-ne = nat-ne-zero h1 2 (λ ())

    dbl-eq : (x : α) → add x x ≡ mul (nat 2) x
    dbl-eq x = sym (trans (cong (λ t → mul (add t one) x) (zero-add one)) (trans (add-mul one one x) (cong₂ add (one-mul x) (one-mul x))))

    -- half of x + x is x
    hf-dbl : (x : α) → mul (sc 2) (add x x) ≡ x
    hf-dbl x = trans (cong (mul (sc 2)) (dbl-eq x))
      (trans (sym (mul-assoc (sc 2) (nat 2) x)) (trans (cong (λ t → mul t x) (sc-mul 2 two-ne)) (one-mul x)))

    -- THE PROJECTION (1 + M)/2
    Pm : Mat F → Mat F
    Pm M i j = mul (sc 2) (add (matOne F i j) (M i j))

    -- P + P = 1 + M: the kernel's own tie of a Pauli question to its projection
    P-double : (M : Mat F) → meq F l (matAdd F (Pm M) (Pm M)) (matAdd F (matOne F) M)
    P-double M i j _ _ = trans (sym (mul-add (sc 2) _ _)) (hf-dbl _)

    smul-l : (c : α) (A B : Mat F) (i j : ℕ) → matMul F l (λ i j → mul c (A i j)) B i j ≡ mul c (matMul F l A B i j)
    smul-l c A B i j = trans (S-congr _ _ l (λ k _ → mul-assoc c (A i k) (B k j))) (S-mul c _ l)

    smul-r : (c : α) (A B : Mat F) (i j : ℕ) → matMul F l A (λ i j → mul c (B i j)) i j ≡ mul c (matMul F l A B i j)
    smul-r c A B i j = trans (S-congr _ _ l (λ k _ → mlc F (A i k) c (B k j))) (S-mul c _ l)

    P-mul : (M M' : Mat F) (i j : ℕ) → matMul F l (Pm M) (Pm M') i j ≡
      mul (sc 2) (mul (sc 2) (matMul F l (matAdd F (matOne F) M) (matAdd F (matOne F) M') i j))
    P-mul M M' i j = trans (smul-l (sc 2) (matAdd F (matOne F) M) (Pm M') i j)
      (cong (mul (sc 2)) (smul-r (sc 2) (matAdd F (matOne F) M) (matAdd F (matOne F) M') i j))

    -- (1 + M)(1 + M) = (1 + M) + (1 + M) where M·M = 1
    sq-one-add : {M : Mat F} → meq F l (matMul F l M M) (matOne F) →
      meq F l (matMul F l (matAdd F (matOne F) M) (matAdd F (matOne F) M)) (matAdd F (matAdd F (matOne F) M) (matAdd F (matOne F) M))
    sq-one-add {M} hs = Alg.≈-trans R (Alg.mul-add R _ _ _)
      (Alg.add-congr R (Alg.mul-one R _)
        (Alg.≈-trans R (Alg.add-mul R _ _ _)
          (Alg.≈-trans R (Alg.add-congr R (Alg.one-mul R M) hs) (λ i j _ _ → add-comm _ _))))

    -- (1 + M)/2 IS A SYMMETRIC PROJECTION: a member of the kernel's lattice
    P-good : {M : Mat F} → symM F l M → meq F l (matMul F l M M) (matOne F) → Good F l hn (Pm M)
    P-good {M} hy hs = record
      { sy = λ i j hi hj → cong₂ (λ u v → mul (sc 2) (add u v)) (one-sym i j hi hj) (hy i j hi hj)
      ; pr = λ i j hi hj → trans (P-mul M M i j)
          (trans (cong (λ t → mul (sc 2) (mul (sc 2) t)) (sq-one-add hs i j hi hj)) (cong (mul (sc 2)) (hf-dbl _))) }

    -- the projections of two matrices that commute, commute
    P-comm : {M M' : Mat F} → Algebra.Cm R M M' → Algebra.Cm R (Pm M) (Pm M')
    P-comm {M} {M'} hc i j hi hj = trans (P-mul M M' i j)
        (trans (cong (λ t → mul (sc 2) (mul (sc 2) t)) (c i j hi hj)) (sym (P-mul M' M i j)))
      where
      oM = matAdd F (matOne F) M
      c : Algebra.Cm R oM (matAdd F (matOne F) M')
      c = comm-add R {oM} {matOne F} {M'} (comm-one R oM)
        (Algebra.cm-symm R (comm-add R {M'} {matOne F} {M} (comm-one R M') (Algebra.cm-symm R hc)))

    op-entry : {p o m : α} → add p p ≡ add o m → m ≡ add p (fneg (add o (fneg p)))
    op-entry {p} {o} {m} h = sym (trans r1 (trans (cong (add (fneg o)) h) r2))
      where
      r1 : add p (fneg (add o (fneg p))) ≡ add (fneg o) (add p p)
      r1 = eq-of-normC (E (p ∷ o ∷ [])) (padd (atom 0) (pneg (padd (atom 1) (pneg (atom 0))))) (padd (pneg (atom 1)) (padd (atom 0) (atom 0))) refl
      r2 : add (fneg o) (add o m) ≡ m
      r2 = eq-of-normC (E (o ∷ m ∷ [])) (padd (pneg (atom 0)) (padd (atom 0) (atom 1))) (atom 1) refl

    -- P + P = 1 + M → M IS THE ±1 OPERATOR OF P in the sense of Q.QZ27A.IsOp: M = P − (1 − P)
    isOp-double : {P M : Mat F} → meq F l (matAdd F P P) (matAdd F (matOne F) M) → IsOp R M P
    isOp-double h i j hi hj = op-entry (h i j hi hj)

    dbl-ng : {o p m : α} → add p p ≡ add o m → add (add o (fneg p)) (add o (fneg p)) ≡ add o (fneg m)
    dbl-ng {o} {p} {m} e = trans r1 (trans (cong (λ t → add (add o o) (fneg t)) e) r2)
      where
      r1 : add (add o (fneg p)) (add o (fneg p)) ≡ add (add o o) (fneg (add p p))
      r1 = eq-of-normC (E (o ∷ p ∷ [])) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (pneg (atom 1))))
        (padd (padd (atom 0) (atom 0)) (pneg (padd (atom 1) (atom 1)))) refl
      r2 : add (add o o) (fneg (add o m)) ≡ add o (fneg m)
      r2 = eq-of-normC (E (o ∷ m ∷ [])) (padd (padd (atom 0) (atom 0)) (pneg (padd (atom 0) (atom 1)))) (padd (atom 0) (pneg (atom 1))) refl

    -- … AND −M IS THE OPERATOR OF THE COMPLEMENT 1 − P
    isOp-ng : {P M : Mat F} → meq F l (matAdd F P P) (matAdd F (matOne F) M) → IsOp R (λ i j → fneg (M i j)) (matSub F (matOne F) P)
    isOp-ng {P} {M} h = isOp-double {matSub F (matOne F) P} {λ i j → fneg (M i j)} (λ i j hi hj → dbl-ng (h i j hi hj))

    dbl-cancel : {x y : α} → add x x ≡ add y y → x ≡ y
    dbl-cancel {x} {y} h = le-antisymm (le-of-double (subst (λ t → le (add x x) t) h (le-refl _)))
      (le-of-double (subst (λ t → le t (add x x)) h (le-refl _)))

    -- X + X = 1 + G, and v is fixed by G from both sides → v ≤ X
    le-of-fix : {v X G : Mat F} → meq F l (matAdd F X X) (matAdd F (matOne F) G) → meq F l (matMul F l G v) v →
      meq F l (matMul F l v G) v → Theory.Le R v X
    le-of-fix {v} {X} {G} hd fl fr = (λ i j hi hj → dbl-cancel {matMul F l v X i j} {v i j} (f1 i j hi hj)) ,
        (λ i j hi hj → dbl-cancel {matMul F l X v i j} {v i j} (f2 i j hi hj))
      where
      f1 : meq F l (matAdd F (matMul F l v X) (matMul F l v X)) (matAdd F v v)
      f1 = Alg.≈-trans R (Alg.≈-sym R (Alg.mul-add R v X X))
        (Alg.≈-trans R (Alg.mul-congr R (Alg.≈-refl R v) hd)
          (Alg.≈-trans R (Alg.mul-add R v (matOne F) G) (Alg.add-congr R (Alg.mul-one R v) fr)))
      f2 : meq F l (matAdd F (matMul F l X v) (matMul F l X v)) (matAdd F v v)
      f2 = Alg.≈-trans R (Alg.≈-sym R (Alg.add-mul R X X v))
        (Alg.≈-trans R (Alg.mul-congr R hd (Alg.≈-refl R v))
          (Alg.≈-trans R (Alg.add-mul R (matOne F) G v) (Alg.add-congr R (Alg.one-mul R v) fl)))

    r4 : (a b c d : α) → add (add a d) (add a d) ≡
      add (add (add a b) (add c d)) (add (add a (fneg b)) (fneg (add c (fneg d))))
    r4 a b c d = eq-of-normC (E (a ∷ b ∷ c ∷ d ∷ []))
      (padd (padd (atom 0) (atom 3)) (padd (atom 0) (atom 3)))
      (padd (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 2) (pneg (atom 3)))))) refl

    -- THE PROJECTION OF A PRODUCT: with P + P = 1 + M and Q + Q = 1 + N, X = P·Q + (1 − P)·(1 − Q) has X + X = 1 + M·N
    same-double : {P Q M N : Mat F} → meq F l (matAdd F P P) (matAdd F (matOne F) M) → meq F l (matAdd F Q Q) (matAdd F (matOne F) N) →
      meq F l (matAdd F (matAdd F (matMul F l P Q) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q)))
          (matAdd F (matMul F l P Q) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q))))
        (matAdd F (matOne F) (matMul F l M N))
    same-double {P} {Q} {M} {N} hP hQ i j hi hj =
      trans (r4 (matMul F l P Q i j) (matMul F l (matSub F (matOne F) P) Q i j) (matMul F l P (matSub F (matOne F) Q) i j)
        (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q) i j)) (sym (cong₂ add g1 g2))
      where
      g1 = one-exp R P Q i j hi hj
      g2 = op-mul-exp R {M} {N} {P} {Q} (isOp-double {P} {M} hP) (isOp-double {Q} {N} hQ) i j hi hj
