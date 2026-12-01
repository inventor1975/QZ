-- Q.QZ18 — certificates: the QZ judge's lattice verdict, re-checked by the type checker from cheap integer checks.
-- Twin of ../ZTL/lean/QZ18.lean (Logik1, 2026-11-28). (1) What makes a matrix the lattice's value, by products alone:
-- join-cert (J a symmetric projection above A and B with J = A·U + B·V is the join), meet-cert (through the
-- complements), projOf-cert (P holds every vector and P = Σ v_t·w_tᵀ), pauli-cert (P + P = 1 + M). (2) The claim as a
-- formula: Fm, val (its value in the lattice of Q.GS), Is M X, one lemma per connective, verdict-le / verdict-not-le.
-- (3) Integer data: a matrix N of integers (pairs of naturals) stands for lit d N = (1/d)·N; every check is a Boolean
-- computation on naturals (goodB, leB, topB, negB, joinB, meetB, pauliB, spanB) and is carried to the field (is-zatom …
-- span-z). Needed of the field: 1 ≠ 0 (zi-inj: the "not ≤" rests on it). Names: Lean's constructors .top/.atom/.neg/…
-- are ftop/fatom/fneg/… here (OF's field `neg` is in scope); Lean's r1…r10 over VR.CSR.CR are the i1…i10 here,
-- closed by VR's normaliser on crOf (ring holes filled by tools/gen/agdagen.py from tools/gen/QZ18.agda.in).
-- Arithmetic on ℕ is Agda.Builtin.Nat's _+_ and _*_ (bound to the builtins: the checks run on big numbers).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ18 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Agda.Builtin.Nat using (_+_; _*_)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Born
open import Q.GS
open import Q.Span
import Q.Cx

-- ── natural-number facts for the builtin _+_ (it recurses on its first argument) ──
+0 : (m : ℕ) → m + zero ≡ m
+0 zero = refl
+0 (suc m) = cong suc (+0 m)

+s : (m n : ℕ) → m + suc n ≡ suc (m + n)
+s zero n = refl
+s (suc m) n = cong suc (+s m n)

-- ── Booleans ──
isYes : {P : Set} → Dec P → Bool
isYes (yes _) = true
isYes (no _) = false

isYes-sound : {P : Set} (d : Dec P) → isYes d ≡ true → P
isYes-sound (yes p) _ = p
isYes-sound (no _) ()

isYes-complete : {P : Set} (d : Dec P) → P → isYes d ≡ true
isYes-complete (yes _) _ = refl
isYes-complete (no n) p = ⊥-elim (n p)

t≢f : true ≡ false → ⊥
t≢f ()

and3 : (a b c : Bool) → (a && b && c) ≡ true → (a ≡ true) × (b ≡ true) × (c ≡ true)
and3 a b c h = Q.Cx.C2.and-l a _ h , Q.Cx.C2.and-l b c (Q.Cx.C2.and-r a _ h) , Q.Cx.C2.and-r b c (Q.Cx.C2.and-r a _ h)

and4 : (a b c w : Bool) → (a && b && c && w) ≡ true → (a ≡ true) × (b ≡ true) × (c ≡ true) × (w ≡ true)
and4 a b c w h = Q.Cx.C2.and-l a _ h , and3 b c w (Q.Cx.C2.and-r a _ h)

allB-complete : (l : List ℕ) (f : ℕ → Bool) → ((i : ℕ) → i ∈ l → f i ≡ true) → Q.Cx.C2.allB l f ≡ true
allB-complete [] f h = refl
allB-complete (i0 ∷ l) f h = go (f i0) (h i0 here) (allB-complete l f (λ i hi → h i (there hi)))
  where
  go : (a : Bool) → a ≡ true → Q.Cx.C2.allB l f ≡ true → (a && Q.Cx.C2.allB l f) ≡ true
  go true _ k = k
  go false () _

or-false : (x y : Bool) → (x || y) ≡ false → (x ≡ false) × (y ≡ false)
or-false false false refl = refl , refl
or-false true y ()
or-false false true ()

not-true : (x : Bool) → not x ≡ true → x ≡ false
not-true false _ = refl
not-true true ()

-- ── THE CLAIMS THE JUDGE READS; an atom carries the projection of its question ──
data Fm (α : Set) : Set where
  ftop : Fm α
  fatom : (ℕ → ℕ → α) → Fm α
  fneg : Fm α → Fm α
  fand for fimp fxor fxnor fnand fnor : Fm α → Fm α → Fm α

-- ── INTEGER DATA: the pair (p, n) stands for p − n ──
Z2 : Set
Z2 = ℕ × ℕ

ZM : Set
ZM = ℕ → ℕ → Z2

ZV : Set
ZV = ℕ → Z2

-- the n-th member of a list, or the default
nthD : {β : Set} → β → List β → ℕ → β
nthD dflt [] _ = dflt
nthD dflt (x ∷ _) zero = x
nthD dflt (_ ∷ xs) (suc n) = nthD dflt xs n

-- an integer matrix written by its rows; an integer vector by its entries
rows : List (List Z2) → ZM
rows r i j = nthD (0 , 0) (nthD [] r i) j

ents : List Z2 → ZV
ents r i = nthD (0 , 0) r i

zadd zsub zmul : Z2 → Z2 → Z2
zadd x y = (fst x + fst y , snd x + snd y)
zsub x y = (fst x + snd y , snd x + fst y)
zmul x y = (fst x * fst y + snd x * snd y , fst x * snd y + snd x * fst y)

zsc : ℕ → Z2 → Z2
zsc d x = (d * fst x , d * snd x)

-- the same integer
zeq : Z2 → Z2 → Set
zeq x y = fst x + snd y ≡ fst y + snd x

zS : List ℕ → (ℕ → Z2) → Z2
zS [] _ = (0 , 0)
zS (k ∷ l) f = zadd (f k) (zS l f)

zmm : List ℕ → ZM → ZM → ZM
zmm l A B i j = zS l (λ k → zmul (A i k) (B k j))

zmv : List ℕ → ZM → ZV → ZV
zmv l A v i = zS l (λ k → zmul (A i k) (v k))

zaddM : ZM → ZM → ZM
zaddM A B i j = zadd (A i j) (B i j)

zscM : ℕ → ZM → ZM
zscM d A i j = zsc d (A i j)

pickZ : {P : Set} → Dec P → Z2 → Z2 → Z2
pickZ (yes _) x y = x
pickZ (no _) x y = y

-- d times the identity
zone : ℕ → ZM
zone d i j = pickZ (i ≟ℕ j) (d , 0) (0 , 0)

-- d·1 − A: the complement of (1/d)·A, times d
zcomp : ℕ → ZM → ZM
zcomp d A i j = zsub (zone d i j) (A i j)

ztr : ZM → ZM
ztr A i j = A j i

ZEq : List ℕ → ZM → ZM → Set
ZEq l A B = (i j : ℕ) → i ∈ l → j ∈ l → zeq (A i j) (B i j)

-- ── the checks, as computations on naturals ──
zeqB : Z2 → Z2 → Bool
zeqB x y = isYes ((fst x + snd y) ≟ℕ (fst y + snd x))

zeqB-sound : (x y : Z2) → zeqB x y ≡ true → zeq x y
zeqB-sound x y h = isYes-sound ((fst x + snd y) ≟ℕ (fst y + snd x)) h

zeqB-complete : (x y : Z2) → zeq x y → zeqB x y ≡ true
zeqB-complete x y h = isYes-complete ((fst x + snd y) ≟ℕ (fst y + snd x)) h

-- two integer matrices are the same on the index list
zchk : List ℕ → ZM → ZM → Bool
zchk l A B = Q.Cx.C2.allB l (λ i → Q.Cx.C2.allB l (λ j → zeqB (A i j) (B i j)))

zvchk : List ℕ → ZV → ZV → Bool
zvchk l u v = Q.Cx.C2.allB l (λ i → zeqB (u i) (v i))

zchk-sound : {l : List ℕ} (A B : ZM) → zchk l A B ≡ true → ZEq l A B
zchk-sound {l} A B h i j hi hj =
  zeqB-sound (A i j) (B i j) (Q.Cx.C2.allB-sound l _ (Q.Cx.C2.allB-sound l _ h i hi) j hj)

zchk-complete : {l : List ℕ} (A B : ZM) → ZEq l A B → zchk l A B ≡ true
zchk-complete {l} A B h = allB-complete l (λ i → Q.Cx.C2.allB l (λ j → zeqB (A i j) (B i j)))
  (λ i hi → allB-complete l (λ j → zeqB (A i j) (B i j)) (λ j hj → zeqB-complete (A i j) (B i j) (h i j hi hj)))

-- a symmetric projection: Nᵀ = N and N·N = d·N
goodB : List ℕ → ℕ → ZM → Bool
goodB l d N = zchk l (ztr N) N && zchk l (zmm l N N) (zscM d N)

-- A ≤ B: N_A·N_B = d·N_A and N_B·N_A = d·N_A
leB : List ℕ → ℕ → ZM → ZM → Bool
leB l d A B = zchk l (zmm l A B) (zscM d A) && zchk l (zmm l B A) (zscM d A)

topB : List ℕ → ℕ → ZM → Bool
topB l d N = goodB l d N && zchk l N (zone d)

negB : List ℕ → ℕ → ZM → ZM → Bool
negB l d M N = goodB l d N && zchk l N (zcomp d M)

joinB : List ℕ → ℕ → ZM → ZM → ZM → ZM → ZM → Bool
joinB l d A B J U V = goodB l d J && leB l d A J && leB l d B J && zchk l (zscM d J) (zaddM (zmm l A U) (zmm l B V))

meetB : List ℕ → ℕ → ZM → ZM → ZM → ZM → ZM → Bool
meetB l d A B M U V = goodB l d M && leB l d (zcomp d A) (zcomp d M) && leB l d (zcomp d B) (zcomp d M) &&
  zchk l (zscM d (zcomp d M)) (zaddM (zmm l (zcomp d A) U) (zmm l (zcomp d B) V))

-- a Pauli question: 2·N = d·(1 + O)
pauliB : List ℕ → ℕ → ZM → ZM → Bool
pauliB l d N O = goodB l d N && zchk l (zaddM N N) (zscM d (zaddM (zone 1) O))

zcomb : List (ZV × ZV) → ZM
zcomb [] i j = (0 , 0)
zcomb (vw ∷ ps) i j = zadd (zmul (fst vw i) (snd vw j)) (zcomb ps i j)

zfixB : List ℕ → ℕ → ZM → List (ZV × ZV) → Bool
zfixB l d N [] = true
zfixB l d N (vw ∷ ps) = zvchk l (zmv l N (fst vw)) (λ i → zsc d (fst vw i)) && zfixB l d N ps

-- a subspace question: N symmetric projection (times d), holds every vector, and N = Σ_t v_t·w_tᵀ on integers
spanB : List ℕ → ℕ → ZM → List (ZV × ZV) → Bool
spanB l d N ps = goodB l d N && zfixB l d N ps && zchk l N (zcomb ps)

-- ── the index list ──
memB : ℕ → List ℕ → Bool
memB a [] = false
memB a (b ∷ l) = isYes (a ≟ℕ b) || memB a l

memB-false : {a : ℕ} (l : List ℕ) → memB a l ≡ false → ¬ (a ∈ l)
memB-false [] _ ()
memB-false {a} (.a ∷ l) h here = t≢f (trans (sym (isYes-complete (a ≟ℕ a) refl)) (fst (or-false _ _ h)))
memB-false {a} (b ∷ l) h (there hm) = memB-false l (snd (or-false (isYes (a ≟ℕ b)) _ h)) hm

-- no index twice, as a computation
ndB : List ℕ → Bool
ndB [] = true
ndB (a ∷ l) = not (memB a l) && ndB l

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)
  open Theory (matAlg F l hn)
  open Steps F I l hn
  open Good
  open Alg (matAlg F l hn) using () renaming
    (≈-refl to mrefl; ≈-sym to msym; ≈-trans to mtrans; add-congr to madd-congr; sub-congr to msub-congr;
     mul-congr to mmul-congr; mul-add to mmul-add; add-mul to madd-mul)

  -- ═══ 1. WHAT MAKES A MATRIX THE LATTICE'S VALUE ═══

  -- THE JOIN, CERTIFIED: an upper bound of A and B whose columns are combinations of theirs is the least one
  join-cert : {A B J U V : Mat F} → Good F l hn A → Good F l hn B → Good F l hn J → Le A J → Le B J →
    meq F l J (matAdd F (matMul F l A U) (matMul F l B V)) → meq F l J (join A B)
  join-cert {A} {B} {J} {U} {V} GA GB GJ hAJ hBJ hc = msym (mtrans (msym (fst h1)) e)
    where
    h1 : Le (join A B) J
    h1 = join-le GJ hAJ hBJ
    la : Le A (join A B)
    la = le-join-l GA
    lb : Le B (join A B)
    lb = le-join-r GA GB
    -- Jn·J = Jn·(A·U + B·V) = (Jn·A)·U + (Jn·B)·V = A·U + B·V = J
    e : meq F l (matMul F l (join A B) J) J
    e = mtrans (mmul-congr (mrefl _) hc)
          (mtrans (mmul-add _ _ _)
            (mtrans (madd-congr (mtrans (msym (hA _ A U)) (mmul-congr (snd la) (mrefl U)))
                                (mtrans (msym (hA _ B V)) (mmul-congr (snd lb) (mrefl V))))
              (msym hc)))

  -- 1 − P
  mng : Mat F → Mat F
  mng P = matSub F (matOne F) P

  -- THE MEET, CERTIFIED: through the complements
  meet-cert : {A B M U V : Mat F} → Good F l hn A → Good F l hn B → Good F l hn M →
    Le (mng A) (mng M) → Le (mng B) (mng M) →
    meq F l (mng M) (matAdd F (matMul F l (mng A) U) (matMul F l (mng B) V)) →
    meq F l M (mng (join (mng A) (mng B)))
  meet-cert {A} {B} {M} GA GB GM hAM hBM hc =
    mtrans (msym (mat-ng-ng M)) (msub-congr (mrefl _) (join-cert (good-ng GA) (good-ng GB) (good-ng GM) hAM hBM hc))

  -- Σ_t v_t(i)·w_t(j): the matrix whose columns are combinations of the vectors v_t
  comb : List (Vec F × Vec F) → Mat F
  comb [] i j = zer
  comb (vw ∷ ps) i j = add (mul (fst vw i) (snd vw j)) (comb ps i j)

  -- the matrix holds the first vector of every pair
  FixedFst : Mat F → List (Vec F × Vec F) → Set
  FixedFst M [] = ⊤
  FixedFst M (vw ∷ ps) = veq F l (mv F l M (fst vw)) (fst vw) × FixedFst M ps

  -- a matrix that holds the vectors holds their combinations: M·comb = comb
  mul-comb : {M : Mat F} (ps : List (Vec F × Vec F)) → FixedFst M ps → meq F l (matMul F l M (comb ps)) (comb ps)
  mul-comb {M} [] _ i j _ _ = S-all-zero F (λ k → mul (M i k) zer) l (λ k _ → mul-zero (M i k))
  mul-comb {M} (vw ∷ ps) h i j hi hj = trans e1 (cong₂ add e2 (mul-comb ps (snd h) i j hi hj))
    where
    e1 : S l (λ k → mul (M i k) (add (mul (fst vw k) (snd vw j)) (comb ps k j))) ≡
         add (S l (λ k → mul (mul (M i k) (fst vw k)) (snd vw j))) (S l (λ k → mul (M i k) (comb ps k j)))
    e1 = trans (S-congr _ (λ k → add (mul (mul (M i k) (fst vw k)) (snd vw j)) (mul (M i k) (comb ps k j))) l
                 (λ k _ → trans (mul-add (M i k) _ _)
                   (cong (λ t → add t (mul (M i k) (comb ps k j))) (sym (mul-assoc (M i k) (fst vw k) (snd vw j))))))
           (S-add _ _ l)
    e2 : S l (λ k → mul (mul (M i k) (fst vw k)) (snd vw j)) ≡ mul (fst vw i) (snd vw j)
    e2 = trans (S-mul-right (snd vw j) (λ k → mul (M i k) (fst vw k)) l) (cong (λ t → mul t (snd vw j)) (fst h i hi))

  fsts : List (Vec F × Vec F) → List (Vec F)
  fsts [] = []
  fsts (vw ∷ ps) = fst vw ∷ fsts ps

  allFixed-fsts : {M : Mat F} (ps : List (Vec F × Vec F)) → FixedFst M ps → AllFixed M (fsts ps)
  allFixed-fsts [] _ = tt
  allFixed-fsts (_ ∷ ps) h = fst h , allFixed-fsts ps (snd h)

  fixedFst-of : {M : Mat F} (ps : List (Vec F × Vec F)) → AllFixed M (fsts ps) → FixedFst M ps
  fixedFst-of [] _ = tt
  fixedFst-of (_ ∷ ps) h = fst h , fixedFst-of ps (snd h)

  -- THE PROJECTION OF A SPANNING LIST, CERTIFIED
  projOf-cert : {P : Mat F} (ps : List (Vec F × Vec F)) → Good F l hn P → FixedFst P ps → meq F l P (comb ps) →
    meq F l P (projOf F I l hn (fsts ps))
  projOf-cert {P} ps GP hf hc = msym (mtrans (msym (fst h1)) e)
    where
    h1 : Le (projOf F I l hn (fsts ps)) P
    h1 = projOf-least F I l hn GP (fsts ps) (allFixed-fsts ps hf)
    hfix : FixedFst (projOf F I l hn (fsts ps)) ps
    hfix = fixedFst-of ps (projOf-fixes F I l hn (fsts ps))
    e : meq F l (matMul F l (projOf F I l hn (fsts ps)) P) P
    e = mtrans (mmul-congr (mrefl _) hc) (mtrans (mul-comb ps hfix) (msym hc))

  -- A PAULI QUESTION, CERTIFIED: P a projection with P + P = 1 + M — then (1 + M)·P = P + P
  pauli-cert : {P M : Mat F} → Good F l hn P → meq F l (matAdd F P P) (matAdd F (matOne F) M) →
    meq F l (matMul F l (matAdd F (matOne F) M) P) (matAdd F P P)
  pauli-cert {P} GP h = mtrans (mmul-congr (msym h) (mrefl P)) (mtrans (madd-mul P P P) (madd-congr (pr GP) (pr GP)))

  -- ═══ 2. THE CLAIM AS A FORMULA, and its value in the lattice of Q.GS ═══

  -- the lattice's meet
  mmeet : Mat F → Mat F → Mat F
  mmeet P Q = mng (join (mng P) (mng Q))

  -- THE VALUE of a formula in the lattice of projections: the judge's reading (qz_judge.Lattice.value)
  val : Fm α → Mat F
  val ftop = matOne F
  val (fatom M) = M
  val (fneg f) = mng (val f)
  val (fand f g) = mmeet (val f) (val g)
  val (for f g) = join (val f) (val g)
  val (fimp f g) = join (mng (val f)) (val g)
  val (fxor f g) = join (mmeet (val f) (mng (val g))) (mmeet (mng (val f)) (val g))
  val (fxnor f g) = join (mmeet (val f) (val g)) (mmeet (mng (val f)) (mng (val g)))
  val (fnand f g) = mng (mmeet (val f) (val g))
  val (fnor f g) = mng (join (val f) (val g))

  -- the literal matrix M is the value X; both are symmetric projections
  record Is (M X : Mat F) : Set where
    constructor isc
    field
      is-eq : meq F l M X
      is-gM : Good F l hn M
      is-gX : Good F l hn X
  open Is

  is-atom : {M : Mat F} → Good F l hn M → Is M M
  is-atom {M} G = isc (mrefl M) G G

  is-top : {M : Mat F} → Good F l hn M → meq F l M (matOne F) → Is M (matOne F)
  is-top G e = isc e G good-one

  is-neg : {M N X : Mat F} → Is M X → Good F l hn N → meq F l N (mng M) → Is N (mng X)
  is-neg a G e = isc (mtrans e (msub-congr (mrefl _) (is-eq a))) G (good-ng (is-gX a))

  is-join : {A B J U V X Y : Mat F} → Is A X → Is B Y → Good F l hn J → Le A J → Le B J →
    meq F l J (matAdd F (matMul F l A U) (matMul F l B V)) → Is J (join X Y)
  is-join {A} {B} {J} {U} {V} {X} {Y} a b GJ hAJ hBJ hc =
    isc (join-cert (is-gX a) (is-gX b) GJ (le-congr (is-eq a) (mrefl J) hAJ) (le-congr (is-eq b) (mrefl J) hBJ)
          (mtrans hc (madd-congr (mmul-congr (is-eq a) (mrefl U)) (mmul-congr (is-eq b) (mrefl V)))))
        GJ (join-good (is-gX a))

  is-meet : {A B M U V X Y : Mat F} → Is A X → Is B Y → Good F l hn M → Le (mng A) (mng M) → Le (mng B) (mng M) →
    meq F l (mng M) (matAdd F (matMul F l (mng A) U) (matMul F l (mng B) V)) → Is M (mmeet X Y)
  is-meet {A} {B} {M} {U} {V} {X} {Y} a b GM hAM hBM hc =
    isc (mtrans (msym (mat-ng-ng M)) (msub-congr (mrefl _) (is-eq j))) GM (good-ng (is-gX j))
    where
    an : Is (mng A) (mng X)
    an = is-neg a (good-ng (is-gM a)) (mrefl _)
    bn : Is (mng B) (mng Y)
    bn = is-neg b (good-ng (is-gM b)) (mrefl _)
    j : Is (mng M) (join (mng X) (mng Y))
    j = is-join {U = U} {V = V} an bn (good-ng GM) hAM hBM hc

  -- THE VERDICT, from the literals to the values
  verdict-le : {K M KX X : Mat F} → Is K KX → Is M X → Le K M → Le KX X
  verdict-le k x h = le-congr (is-eq k) (is-eq x) h

  verdict-not-le : {K M KX X : Mat F} → Is K KX → Is M X → ¬ Le K M → ¬ Le KX X
  verdict-not-le k x h hl = h (le-congr (msym (is-eq k)) (msym (is-eq x)) hl)

  -- ═══ 3. INTEGER DATA: the checks are made on integers, the statement is about the field ═══

  -- ring identities (Lean: r1…r10 by cr_ring, i1…i10 through QZ15.ofCR) — here by VR's normaliser on crOf
  i1 : (a b c w : α) → add (add a (neg b)) (add c (neg w)) ≡ add (add a c) (neg (add b w))
  i1 a b c w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (w) ∷ [])) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))) (padd (padd (atom 0) (atom 2)) (pneg (padd (atom 1) (atom 3)))) refl)
  i2 : (a b c w : α) → mul (add a (neg b)) (add c (neg w)) ≡ add (add (mul a c) (mul b w)) (neg (add (mul a w) (mul b c)))
  i2 a b c w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (w) ∷ [])) (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 2) (pneg (atom 3)))) (padd (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) (pneg (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))))) refl)
  i3a : (a b w : α) → add a (neg b) ≡ add (add a w) (add (neg b) (neg w))
  i3a a b w = (eq-of-normC (E ((a) ∷ (b) ∷ (w) ∷ [])) (padd (atom 0) (pneg (atom 1))) (padd (padd (atom 0) (atom 2)) (padd (pneg (atom 1)) (pneg (atom 2)))) refl)
  i3b : (c b w : α) → add (add c b) (add (neg b) (neg w)) ≡ add c (neg w)
  i3b c b w = (eq-of-normC (E ((c) ∷ (b) ∷ (w) ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (pneg (atom 1)) (pneg (atom 2)))) (padd (atom 0) (pneg (atom 2))) refl)
  i3c : (a b w : α) → add a w ≡ add (add a (neg b)) (add b w)
  i3c a b w = (eq-of-normC (E ((a) ∷ (b) ∷ (w) ∷ [])) (padd (atom 0) (atom 2)) (padd (padd (atom 0) (pneg (atom 1))) (padd (atom 1) (atom 2))) refl)
  i3d : (c b w : α) → add (add c (neg w)) (add b w) ≡ add c b
  i3d c b w = (eq-of-normC (E ((c) ∷ (b) ∷ (w) ∷ [])) (padd (padd (atom 0) (pneg (atom 2))) (padd (atom 1) (atom 2))) (padd (atom 0) (atom 1)) refl)
  i4 : (s a b : α) → mul (mul s a) (mul s b) ≡ mul (mul s s) (mul a b)
  i4 s a b = (eq-of-normC (E ((s) ∷ (a) ∷ (b) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 2))) refl)
  i5 : (s c k : α) → mul (mul s s) (mul c k) ≡ mul (mul s c) (mul s k)
  i5 s c k = (eq-of-normC (E ((s) ∷ (c) ∷ (k) ∷ [])) (pmul (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 2))) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) refl)
  i6 : (a b c w : α) → add (add a w) (neg (add b c)) ≡ add (add a (neg b)) (neg (add c (neg w)))
  i6 a b c w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (w) ∷ [])) (padd (padd (atom 0) (atom 3)) (pneg (padd (atom 1) (atom 2)))) (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 2) (pneg (atom 3))))) refl)
  i7 : (s a b : α) → add (mul s a) (neg (mul s b)) ≡ mul s (add a (neg b))
  i7 s a b = (eq-of-normC (E ((s) ∷ (a) ∷ (b) ∷ [])) (padd (pmul (atom 0) (atom 1)) (pneg (pmul (atom 0) (atom 2)))) (pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) refl)
  i8a : (s c z : α) → mul c (mul c (mul (mul s s) z)) ≡ mul (mul s c) (mul (mul s c) z)
  i8a s c z = (eq-of-normC (E ((s) ∷ (c) ∷ (z) ∷ [])) (pmul (atom 1) (pmul (atom 1) (pmul (pmul (atom 0) (atom 0)) (atom 2)))) (pmul (pmul (atom 0) (atom 1)) (pmul (pmul (atom 0) (atom 1)) (atom 2))) refl)
  i8b : (s c k : α) → mul c (mul c (mul s k)) ≡ mul (mul s c) (mul c k)
  i8b s c k = (eq-of-normC (E ((s) ∷ (c) ∷ (k) ∷ [])) (pmul (atom 1) (pmul (atom 1) (pmul (atom 0) (atom 2)))) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 1) (atom 2))) refl)
  i10 : (s v w x : α) → add (mul v (mul s w)) (mul s x) ≡ mul s (add (mul v w) x)
  i10 s v w x = (eq-of-normC (E ((s) ∷ (v) ∷ (w) ∷ (x) ∷ [])) (padd (pmul (atom 1) (pmul (atom 0) (atom 2))) (pmul (atom 0) (atom 3))) (pmul (atom 0) (padd (pmul (atom 1) (atom 2)) (atom 3))) refl)

  -- a natural number in the field: 1 + … + 1
  nat : ℕ → α
  nat zero = zer
  nat (suc n) = add (nat n) one

  nat-add : (a b : ℕ) → nat (a + b) ≡ add (nat a) (nat b)
  nat-add a zero = trans (cong nat (+0 a)) (sym (add-zero (nat a)))
  nat-add a (suc b) = trans (cong nat (+s a b)) (trans (cong (λ t → add t one) (nat-add a b)) (add-assoc (nat a) (nat b) one))

  nat-mul : (a b : ℕ) → nat (a * b) ≡ mul (nat a) (nat b)
  nat-mul zero b = sym (zero-mul (nat b))
  nat-mul (suc a) b = trans (nat-add b (a * b)) (trans (cong (add (nat b)) (nat-mul a b))
    (eq-of-normC (E ((nat a) ∷ (nat b) ∷ [])) (padd (atom 1) (pmul (atom 0) (atom 1))) (pmul (padd (atom 0) pone) (atom 1)) refl))

  zero-le-one : le zer one
  zero-le-one = le-subst F refl (mul-one one) (sq-nonneg one)

  nat-nonneg : (n : ℕ) → le zer (nat n)
  nat-nonneg zero = le-refl zer
  nat-nonneg (suc n) = le-subst F (add-zero zer) refl (add-le-add (nat-nonneg n) zero-le-one)

  -- where 1 ≠ 0, no successor is zero (the field has characteristic 0: it is ordered)
  nat-succ-ne : ¬ (one ≡ zer) → (n : ℕ) → ¬ (nat (suc n) ≡ zer)
  nat-succ-ne h1 n h = h1 (le-antisymm (le-subst F (zero-add one) h (add-le-add (nat-nonneg n) (le-refl one))) zero-le-one)

  nat-ne-zero : ¬ (one ≡ zer) → (d : ℕ) → ¬ (d ≡ 0) → ¬ (nat d ≡ zer)
  nat-ne-zero h1 zero h = ⊥-elim (h refl)
  nat-ne-zero h1 (suc n) _ = nat-succ-ne h1 n

  add-one-cancel : {x y : α} → add x one ≡ add y one → x ≡ y
  add-one-cancel {x} {y} h = trans (sym (ex x)) (trans (cong (λ t → add t (neg one)) h) (ex y))
    where
    ex : (u : α) → add (add u one) (neg one) ≡ u
    ex u = trans (add-assoc u one (neg one)) (trans (cong (add u) (add-neg one)) (add-zero u))

  nat-inj : ¬ (one ≡ zer) → (a b : ℕ) → nat a ≡ nat b → a ≡ b
  nat-inj h1 zero zero _ = refl
  nat-inj h1 zero (suc b) h = ⊥-elim (nat-succ-ne h1 b (sym h))
  nat-inj h1 (suc a) zero h = ⊥-elim (nat-succ-ne h1 a h)
  nat-inj h1 (suc a) (suc b) h = cong suc (nat-inj h1 a b (add-one-cancel h))

  -- the integer in the field
  zi : Z2 → α
  zi x = add (nat (fst x)) (neg (nat (snd x)))

  zi-zero : zi (0 , 0) ≡ zer
  zi-zero = add-neg zer

  zi-add : (x y : Z2) → zi (zadd x y) ≡ add (zi x) (zi y)
  zi-add x y = trans (cong₂ (λ u v → add u (neg v)) (nat-add (fst x) (fst y)) (nat-add (snd x) (snd y)))
    (sym (i1 (nat (fst x)) (nat (snd x)) (nat (fst y)) (nat (snd y))))

  zi-sub : (x y : Z2) → zi (zsub x y) ≡ add (zi x) (neg (zi y))
  zi-sub x y = trans (cong₂ (λ u v → add u (neg v)) (nat-add (fst x) (snd y)) (nat-add (snd x) (fst y)))
    (i6 (nat (fst x)) (nat (snd x)) (nat (fst y)) (nat (snd y)))

  zi-mul : (x y : Z2) → zi (zmul x y) ≡ mul (zi x) (zi y)
  zi-mul x y = trans (cong₂ (λ u v → add u (neg v))
      (trans (nat-add (fst x * fst y) (snd x * snd y)) (cong₂ add (nat-mul (fst x) (fst y)) (nat-mul (snd x) (snd y))))
      (trans (nat-add (fst x * snd y) (snd x * fst y)) (cong₂ add (nat-mul (fst x) (snd y)) (nat-mul (snd x) (fst y)))))
    (sym (i2 (nat (fst x)) (nat (snd x)) (nat (fst y)) (nat (snd y))))

  zi-sc : (d : ℕ) (x : Z2) → zi (zsc d x) ≡ mul (nat d) (zi x)
  zi-sc d x = trans (cong₂ (λ u v → add u (neg v)) (nat-mul d (fst x)) (nat-mul d (snd x))) (i7 (nat d) (nat (fst x)) (nat (snd x)))

  zi-congr : (x y : Z2) → zeq x y → zi x ≡ zi y
  zi-congr x y h = trans (i3a (nat (fst x)) (nat (snd x)) (nat (snd y)))
    (trans (cong (λ t → add t (add (neg (nat (snd x))) (neg (nat (snd y))))) h') (i3b (nat (fst y)) (nat (snd x)) (nat (snd y))))
    where
    h' : add (nat (fst x)) (nat (snd y)) ≡ add (nat (fst y)) (nat (snd x))
    h' = trans (sym (nat-add (fst x) (snd y))) (trans (cong nat h) (nat-add (fst y) (snd x)))

  -- in a field where 1 ≠ 0, different integers are different numbers
  zi-inj : ¬ (one ≡ zer) → {x y : Z2} → zi x ≡ zi y → zeq x y
  zi-inj h1 {x} {y} h = nat-inj h1 _ _ (trans (nat-add (fst x) (snd y)) (trans e (sym (nat-add (fst y) (snd x)))))
    where
    e : add (nat (fst x)) (nat (snd y)) ≡ add (nat (fst y)) (nat (snd x))
    e = trans (i3c (nat (fst x)) (nat (snd x)) (nat (snd y)))
      (trans (cong (λ t → add t (add (nat (snd x)) (nat (snd y)))) h) (i3d (nat (fst y)) (nat (snd x)) (nat (snd y))))

  -- ── integer matrices and what they stand for ──
  zi-S : (f : ℕ → Z2) (k : List ℕ) → zi (zS k f) ≡ S k (λ m → zi (f m))
  zi-S f [] = zi-zero
  zi-S f (m ∷ k) = trans (zi-add (f m) (zS k f)) (cong (add (zi (f m))) (zi-S f k))

  -- 1/d
  sc : ℕ → α
  sc d = Inv.inv I (nat d)

  -- THE MATRIX A CERTIFICATE NAMES: (1/d)·N
  lit : ℕ → ZM → Mat F
  lit d N i j = mul (sc d) (zi (N i j))

  lit2 : ℕ → ZM → Mat F
  lit2 d N i j = mul (mul (sc d) (sc d)) (zi (N i j))

  -- an integer matrix as it is (an observable); an integer vector as it is; one scaled by 1/d
  zmat : ZM → Mat F
  zmat N i j = zi (N i j)

  zvec : ZV → Vec F
  zvec v i = zi (v i)

  svec : ℕ → ZV → Vec F
  svec d v i = mul (sc d) (zi (v i))

  sc-mul : (d : ℕ) → ¬ (nat d ≡ zer) → mul (sc d) (nat d) ≡ one
  sc-mul d hd = trans (mul-comm (sc d) (nat d)) (Inv.mul-inv I hd)

  mul-lit : (d : ℕ) (A B : ZM) → meq F l (matMul F l (lit d A) (lit d B)) (lit2 d (zmm l A B))
  mul-lit d A B i j _ _ =
    trans (S-congr _ (λ k → mul (mul (sc d) (sc d)) (zi (zmul (A i k) (B k j)))) l
            (λ k _ → trans (i4 (sc d) (zi (A i k)) (zi (B k j))) (cong (mul (mul (sc d) (sc d))) (sym (zi-mul (A i k) (B k j))))))
      (trans (S-mul (mul (sc d) (sc d)) (λ k → zi (zmul (A i k) (B k j))) l)
        (cong (mul (mul (sc d) (sc d))) (sym (zi-S (λ k → zmul (A i k) (B k j)) l))))

  -- (1/d)²·(d·C) = (1/d)·C
  sc-sc-d : (d : ℕ) → ¬ (nat d ≡ zer) → (z : α) → mul (mul (sc d) (sc d)) (mul (nat d) z) ≡ mul (sc d) z
  sc-sc-d d hd z = trans (i5 (sc d) (nat d) z) (trans (cong (λ t → mul t (mul (sc d) z)) (sc-mul d hd)) (one-mul _))

  lit2-eq : (d : ℕ) → ¬ (nat d ≡ zer) → {X C : ZM} → ZEq l X (zscM d C) → meq F l (lit2 d X) (lit d C)
  lit2-eq d hd {X} {C} h i j hi hj =
    trans (cong (mul (mul (sc d) (sc d))) (trans (zi-congr (X i j) (zsc d (C i j)) (h i j hi hj)) (zi-sc d (C i j)))) (sc-sc-d d hd (zi (C i j)))

  -- A PRODUCT, CHECKED ON INTEGERS: N_A·N_B = d·N_C gives A·B = C
  lit-mul-eq : (d : ℕ) → ¬ (nat d ≡ zer) → {A B C : ZM} → ZEq l (zmm l A B) (zscM d C) →
    meq F l (matMul F l (lit d A) (lit d B)) (lit d C)
  lit-mul-eq d hd {A} {B} {C} h i j hi hj = trans (mul-lit d A B i j hi hj) (lit2-eq d hd h i j hi hj)

  -- THE WITNESS EQUATION, CHECKED ON INTEGERS: d·N_J = N_A·N_U + N_B·N_V gives J = A·U + B·V
  lit-wit : (d : ℕ) → ¬ (nat d ≡ zer) → {A B J U V : ZM} → ZEq l (zscM d J) (zaddM (zmm l A U) (zmm l B V)) →
    meq F l (lit d J) (matAdd F (matMul F l (lit d A) (lit d U)) (matMul F l (lit d B) (lit d V)))
  lit-wit d hd {A} {B} {J} {U} {V} h i j hi hj =
    sym (trans (cong₂ add (mul-lit d A U i j hi hj) (mul-lit d B V i j hi hj))
      (trans (sym (mul-add (mul (sc d) (sc d)) _ _))
        (trans (cong (mul (mul (sc d) (sc d)))
                 (trans (sym (zi-add (zmm l A U i j) (zmm l B V i j))) (trans (sym (zi-congr (zsc d (J i j)) (zadd (zmm l A U i j) (zmm l B V i j)) (h i j hi hj))) (zi-sc d (J i j)))))
          (sc-sc-d d hd (zi (J i j))))))

  lit-congr : (d : ℕ) {N N' : ZM} → ZEq l N N' → meq F l (lit d N) (lit d N')
  lit-congr d {N} {N'} h i j hi hj = cong (mul (sc d)) (zi-congr (N i j) (N' i j) (h i j hi hj))

  zi-d0 : (k : ℕ) → zi (k , 0) ≡ nat k
  zi-d0 k = trans (cong (add (nat k)) neg-zero) (add-zero (nat k))

  sc-zone : (d : ℕ) → ¬ (nat d ≡ zer) → (i j : ℕ) → mul (sc d) (zi (zone d i j)) ≡ matOne F i j
  sc-zone d hd i j = go (i ≟ℕ j)
    where
    go : (dc : Dec (i ≡ j)) → mul (sc d) (zi (pickZ dc (d , 0) (0 , 0))) ≡ pickA F dc one zer
    go (yes _) = trans (cong (mul (sc d)) (zi-d0 d)) (sc-mul d hd)
    go (no _) = trans (cong (mul (sc d)) zi-zero) (mul-zero (sc d))

  zi-zone1 : (i j : ℕ) → zi (zone 1 i j) ≡ matOne F i j
  zi-zone1 i j = go (i ≟ℕ j)
    where
    go : (dc : Dec (i ≡ j)) → zi (pickZ dc (1 , 0) (0 , 0)) ≡ pickA F dc one zer
    go (yes _) = trans (zi-d0 1) (zero-add one)
    go (no _) = zi-zero

  -- THE COMPLEMENT: (1/d)·(d·1 − N) = 1 − (1/d)·N
  lit-ng : (d : ℕ) → ¬ (nat d ≡ zer) → (N : ZM) → meq F l (lit d (zcomp d N)) (mng (lit d N))
  lit-ng d hd N i j _ _ = trans (cong (mul (sc d)) (zi-sub (zone d i j) (N i j)))
    (trans (sym (i7 (sc d) (zi (zone d i j)) (zi (N i j)))) (cong (λ t → add t (neg (mul (sc d) (zi (N i j))))) (sc-zone d hd i j)))

  lit-one : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} → ZEq l N (zone d) → meq F l (lit d N) (matOne F)
  lit-one d hd {N} h i j hi hj = trans (cong (mul (sc d)) (zi-congr (N i j) (zone d i j) (h i j hi hj))) (sc-zone d hd i j)

  -- ── the checks carried to the field ──
  good-z : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} → goodB l d N ≡ true → Good F l hn (lit d N)
  good-z d hd {N} h = record
    { sy = λ i j hi hj → cong (mul (sc d)) (zi-congr (N i j) (N j i) (zchk-sound (ztr N) N (Q.Cx.C2.and-l _ _ h) j i hj hi))
    ; pr = lit-mul-eq d hd {A = N} {B = N} {C = N} (zchk-sound (zmm l N N) (zscM d N) (Q.Cx.C2.and-r _ _ h)) }

  le-z : (d : ℕ) → ¬ (nat d ≡ zer) → {A B : ZM} → leB l d A B ≡ true → Le (lit d A) (lit d B)
  le-z d hd {A} {B} h = lit-mul-eq d hd {A = A} {B = B} {C = A} (zchk-sound (zmm l A B) (zscM d A) (Q.Cx.C2.and-l _ _ h)) ,
    lit-mul-eq d hd {A = B} {B = A} {C = A} (zchk-sound (zmm l B A) (zscM d A) (Q.Cx.C2.and-r _ _ h))

  -- NOT A ≤ B, from one failed integer check (here 1 ≠ 0 is used: different integers are different numbers)
  not-le-z : (d : ℕ) → ¬ (nat d ≡ zer) → ¬ (one ≡ zer) → {A B : ZM} → zchk l (zmm l A B) (zscM d A) ≡ false →
    ¬ Le (lit d A) (lit d B)
  not-le-z d hd h1 {A} {B} h hl = t≢f (trans (sym (zchk-complete (zmm l A B) (zscM d A) hz)) h)
    where
    hz : ZEq l (zmm l A B) (zscM d A)
    hz i j hi hj = zi-inj h1 {x = zmm l A B i j} {y = zsc d (A i j)} e2
      where
      Z X : α
      Z = zi (zmm l A B i j)
      X = zi (A i j)
      e : mul (mul (sc d) (sc d)) Z ≡ mul (sc d) X
      e = trans (sym (mul-lit d A B i j hi hj)) (fst hl i j hi hj)
      L : mul (nat d) (mul (nat d) (mul (mul (sc d) (sc d)) Z)) ≡ Z
      L = trans (i8a (sc d) (nat d) Z) (trans (cong (λ t → mul t (mul t Z)) (sc-mul d hd)) (trans (one-mul _) (one-mul Z)))
      R : mul (nat d) (mul (nat d) (mul (sc d) X)) ≡ zi (zsc d (A i j))
      R = trans (i8b (sc d) (nat d) X) (trans (cong (λ t → mul t (mul (nat d) X)) (sc-mul d hd))
            (trans (one-mul _) (sym (zi-sc d (A i j)))))
      e2 : Z ≡ zi (zsc d (A i j))
      e2 = trans (sym L) (trans (cong (λ t → mul (nat d) (mul (nat d) t)) e) R)

  -- ── the steps of a certificate, each from ONE computed check ──
  is-zatom : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} → goodB l d N ≡ true → Is (lit d N) (lit d N)
  is-zatom d hd {N} h = is-atom (good-z d hd {N = N} h)

  is-ztop : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} → topB l d N ≡ true → Is (lit d N) (matOne F)
  is-ztop d hd {N} h = is-top (good-z d hd {N = N} (Q.Cx.C2.and-l _ _ h)) (lit-one d hd {N = N} (zchk-sound N (zone d) (Q.Cx.C2.and-r _ _ h)))

  is-zneg : (d : ℕ) → ¬ (nat d ≡ zer) → {M N : ZM} {X : Mat F} → Is (lit d M) X → negB l d M N ≡ true →
    Is (lit d N) (mng X)
  is-zneg d hd {M} {N} a h = is-neg a (good-z d hd {N = N} (Q.Cx.C2.and-l _ _ h))
    (mtrans (lit-congr d {N = N} {N' = zcomp d M} (zchk-sound N (zcomp d M) (Q.Cx.C2.and-r _ _ h))) (lit-ng d hd M))

  is-zjoin : (d : ℕ) → ¬ (nat d ≡ zer) → {A B J U V : ZM} {X Y : Mat F} → Is (lit d A) X → Is (lit d B) Y →
    joinB l d A B J U V ≡ true → Is (lit d J) (join X Y)
  is-zjoin d hd {A} {B} {J} {U} {V} a b h with and4 _ _ _ _ h
  ... | h1 , h2 , h3 , h4 = is-join a b (good-z d hd {N = J} h1) (le-z d hd {A = A} {B = J} h2) (le-z d hd {A = B} {B = J} h3)
    (lit-wit d hd {A = A} {B = B} {J = J} {U = U} {V = V} (zchk-sound (zscM d J) (zaddM (zmm l A U) (zmm l B V)) h4))

  is-zmeet : (d : ℕ) → ¬ (nat d ≡ zer) → {A B M U V : ZM} {X Y : Mat F} → Is (lit d A) X → Is (lit d B) Y →
    meetB l d A B M U V ≡ true → Is (lit d M) (mmeet X Y)
  is-zmeet d hd {A} {B} {M} {U} {V} a b h with and4 _ _ _ _ h
  ... | h1 , h2 , h3 , h4 =
    is-meet {U = lit d U} {V = lit d V} a b (good-z d hd {N = M} h1)
      (le-congr (lit-ng d hd A) (lit-ng d hd M) (le-z d hd {A = zcomp d A} {B = zcomp d M} h2))
      (le-congr (lit-ng d hd B) (lit-ng d hd M) (le-z d hd {A = zcomp d B} {B = zcomp d M} h3))
      (mtrans (msym (lit-ng d hd M))
        (mtrans (lit-wit d hd {A = zcomp d A} {B = zcomp d B} {J = zcomp d M} {U = U} {V = V} (zchk-sound (zscM d (zcomp d M)) (zaddM (zmm l (zcomp d A) U) (zmm l (zcomp d B) V)) h4))
          (madd-congr (mmul-congr (lit-ng d hd A) (mrefl _)) (mmul-congr (lit-ng d hd B) (mrefl _)))))

  verdict-z : (d : ℕ) → ¬ (nat d ≡ zer) → {K M : ZM} {KX X : Mat F} → Is (lit d K) KX → Is (lit d M) X →
    leB l d K M ≡ true → Le KX X
  verdict-z d hd {K} {M} k x h = verdict-le k x (le-z d hd {A = K} {B = M} h)

  verdict-not-z : (d : ℕ) → ¬ (nat d ≡ zer) → ¬ (one ≡ zer) → {K M : ZM} {KX X : Mat F} → Is (lit d K) KX →
    Is (lit d M) X → zchk l (zmm l K M) (zscM d K) ≡ false → ¬ Le KX X
  verdict-not-z d hd h1 {K} {M} k x h = verdict-not-le k x (not-le-z d hd h1 {A = K} {B = M} h)

  -- ── the questions ──
  -- A PAULI QUESTION, CHECKED: P + P = 1 + O, so (1 + O)·P = P + P
  pauli-z : (d : ℕ) → ¬ (nat d ≡ zer) → {N O : ZM} → pauliB l d N O ≡ true →
    meq F l (matAdd F (lit d N) (lit d N)) (matAdd F (matOne F) (zmat O)) ×
    meq F l (matMul F l (matAdd F (matOne F) (zmat O)) (lit d N)) (matAdd F (lit d N) (lit d N))
  pauli-z d hd {N} {O} h = e , pauli-cert (good-z d hd {N = N} (Q.Cx.C2.and-l _ _ h)) e
    where
    e : meq F l (matAdd F (lit d N) (lit d N)) (matAdd F (matOne F) (zmat O))
    e i j hi hj =
      trans (sym (mul-add (sc d) (zi (N i j)) (zi (N i j))))
        (trans (cong (mul (sc d)) (trans (sym (zi-add (N i j) (N i j)))
                 (trans (zi-congr (zadd (N i j) (N i j)) (zsc d (zadd (zone 1 i j) (O i j))) (zchk-sound (zaddM N N) (zscM d (zaddM (zone 1) O)) (Q.Cx.C2.and-r _ _ h) i j hi hj)) (zi-sc d (zadd (zone 1 i j) (O i j))))))
          (trans (sym (mul-assoc (sc d) (nat d) _))
            (trans (cong (λ t → mul t (zi (zadd (zone 1 i j) (O i j)))) (sc-mul d hd))
              (trans (one-mul _) (trans (zi-add (zone 1 i j) (O i j)) (cong (λ t → add t (zi (O i j))) (zi-zone1 i j)))))))

  zpairs : ℕ → List (ZV × ZV) → List (Vec F × Vec F)
  zpairs d [] = []
  zpairs d (vw ∷ ps) = (zvec (fst vw) , svec d (snd vw)) ∷ zpairs d ps

  -- the document's vectors (integers)
  zvecs : List (ZV × ZV) → List (Vec F)
  zvecs [] = []
  zvecs (vw ∷ ps) = zvec (fst vw) ∷ zvecs ps

  fsts-zpairs : (d : ℕ) (ps : List (ZV × ZV)) → fsts (zpairs d ps) ≡ zvecs ps
  fsts-zpairs d [] = refl
  fsts-zpairs d (vw ∷ ps) = cong (λ t → zvec (fst vw) ∷ t) (fsts-zpairs d ps)

  comb-z : (d : ℕ) (ps : List (ZV × ZV)) (i j : ℕ) → comb (zpairs d ps) i j ≡ mul (sc d) (zi (zcomb ps i j))
  comb-z d [] i j = sym (trans (cong (mul (sc d)) zi-zero) (mul-zero (sc d)))
  comb-z d (vw ∷ ps) i j =
    trans (cong (add (mul (zi (fst vw i)) (mul (sc d) (zi (snd vw j))))) (comb-z d ps i j))
      (trans (i10 (sc d) (zi (fst vw i)) (zi (snd vw j)) (zi (zcomb ps i j)))
        (cong (mul (sc d)) (sym (trans (zi-add (zmul (fst vw i) (snd vw j)) (zcomb ps i j))
          (cong (λ t → add t (zi (zcomb ps i j))) (zi-mul (fst vw i) (snd vw j)))))))

  lit-mv : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} {v : ZV} → zvchk l (zmv l N v) (λ i → zsc d (v i)) ≡ true →
    veq F l (mv F l (lit d N) (zvec v)) (zvec v)
  lit-mv d hd {N} {v} h i hi =
    trans e (trans (S-mul (sc d) (λ k → zi (zmul (N i k) (v k))) l)
      (trans (cong (mul (sc d)) (trans (sym (zi-S (λ k → zmul (N i k) (v k)) l)) (trans (zi-congr (zmv l N v i) (zsc d (v i)) hz) (zi-sc d (v i)))))
        (trans (sym (mul-assoc (sc d) (nat d) (zi (v i)))) (trans (cong (λ t → mul t (zi (v i))) (sc-mul d hd)) (one-mul _)))))
    where
    hz : zeq (zmv l N v i) (zsc d (v i))
    hz = zeqB-sound (zmv l N v i) (zsc d (v i)) (Q.Cx.C2.allB-sound l _ h i hi)
    e : S l (λ k → mul (mul (sc d) (zi (N i k))) (zi (v k))) ≡ S l (λ k → mul (sc d) (zi (zmul (N i k) (v k))))
    e = S-congr _ _ l (λ k _ → trans (mul-assoc (sc d) (zi (N i k)) (zi (v k))) (cong (mul (sc d)) (sym (zi-mul (N i k) (v k)))))

  fixed-z : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} (ps : List (ZV × ZV)) → zfixB l d N ps ≡ true →
    FixedFst (lit d N) (zpairs d ps)
  fixed-z d hd [] _ = tt
  fixed-z d hd {N} (vw ∷ ps) h = lit-mv d hd {N = N} {v = fst vw} (Q.Cx.C2.and-l _ _ h) , fixed-z d hd ps (Q.Cx.C2.and-r _ _ h)

  -- A SUBSPACE QUESTION, CHECKED: the matrix is the kernel's projection of the document's vectors
  span-z : (d : ℕ) → ¬ (nat d ≡ zer) → {N : ZM} {ps : List (ZV × ZV)} → spanB l d N ps ≡ true →
    meq F l (lit d N) (projOf F I l hn (zvecs ps))
  span-z d hd {N} {ps} h with and3 _ _ _ h
  ... | h1 , h2 , h3 = subst (λ t → meq F l (lit d N) (projOf F I l hn t)) (fsts-zpairs d ps)
    (projOf-cert (zpairs d ps) (good-z d hd {N = N} h1) (fixed-z d hd {N = N} ps h2) hc)
    where
    hc : meq F l (lit d N) (comb (zpairs d ps))
    hc i j hi hj = trans (cong (mul (sc d)) (zi-congr (N i j) (zcomb ps i j) (zchk-sound N (zcomb ps) h3 i j hi hj))) (sym (comb-z d ps i j))

-- the index list, as a computation: no index twice
ndB-sound : {α : Set} (F : OF α) (l : List ℕ) → ndB l ≡ true → NoDup F l
ndB-sound F [] _ = tt
ndB-sound F (a ∷ l) h = memB-false l (not-true _ (Q.Cx.C2.and-l _ _ h)) , ndB-sound F l (Q.Cx.C2.and-r _ _ h)

-- ═══ CONTROLS: the checks compute, and a wrong certificate is refused ═══
module Controls where
  l2 : List ℕ
  l2 = 0 ∷ 1 ∷ []

  -- 2·(projection on e₀) and 2·1, over the denominator d = 2
  P0 T2 H0 : ZM
  P0 = rows (((2 , 0) ∷ (0 , 0) ∷ []) ∷ ((0 , 0) ∷ (0 , 0) ∷ []) ∷ [])
  T2 = zone 2
  -- (1/2)·e₀e₀ᵀ written as 1 over d = 2: NOT a projection
  H0 = rows (((1 , 0) ∷ (0 , 0) ∷ []) ∷ ((0 , 0) ∷ (0 , 0) ∷ []) ∷ [])

  nd2 : ndB l2 ≡ true
  nd2 = refl

  good-P0 : goodB l2 2 P0 ≡ true
  good-P0 = refl

  -- NEGATIVE CONTROL: half a projection is refused
  bad-H0 : goodB l2 2 H0 ≡ false
  bad-H0 = refl

  top-T2 : topB l2 2 T2 ≡ true
  top-T2 = refl

  le-P0-T2 : leB l2 2 P0 T2 ≡ true
  le-P0-T2 = refl

  -- NEGATIVE CONTROL: 1 ≤ P₀ is refused by the check …
  not-T2-P0 : zchk l2 (zmm l2 T2 P0) (zscM 2 T2) ≡ false
  not-T2-P0 = refl

  -- … and the refusal is a theorem in every ordered field with an inverse and 1 ≠ 0: the top is not below P₀
  top-not-le-P0 : {α : Set} (F : OF α) (I : Inv F) → ¬ (OF.one F ≡ OF.zer F) →
    ¬ Theory.Le (matAlg F l2 (ndB-sound F l2 nd2)) (matOne F) (lit F I l2 (ndB-sound F l2 nd2) 2 P0)
  top-not-le-P0 F I h1 = verdict-not-z F I l2 hn 2 hd h1 {K = T2} {M = P0}
    (is-ztop F I l2 hn 2 hd {N = T2} top-T2) (is-zatom F I l2 hn 2 hd {N = P0} good-P0) not-T2-P0
    where
    hn = ndB-sound F l2 nd2
    hd = nat-ne-zero F I l2 hn h1 2 (λ ())
