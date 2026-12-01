-- ZTL.KochenSpecker — the Mermin–Peres square as the NEGATIVE CONTROL of the grounding rule: the physics exactly
-- (integer 4×4 matrices), the rule, both encodings, the path, and the run space. THE PHYSICS: the nine observables
-- XI, IX, XX / IZ, ZI, ZZ / XZ, ZX, YY (YY = −(J⊗J)) — each row multiplies to +I, columns 1–2 to +I, column 3 to −I;
-- the observables of a context commute; every pair in a different row AND column does not. THE RULE: a run asks one
-- context; an unasked cell is Z — and every unasked cell fails to commute with some asked one (a HOLE). E1
-- (non-contextual): the six laws are F in the run "row 1 = (+,+,+)" and in EVERY completion, yet a path of checks reads
-- T (so the F is not hereditary: OPEN, not REFUTED), and each law alone can be made T. E2 (contextual, Bohm), THE
-- CONTROL: a completion makes all six laws T. The run space: the rule never refutes a law of physics.
-- Twin of ../ZTL/lean/KochenSpecker.lean (which carries its own kernel; here the one ZTL kernel is reused).
module ZTL.KochenSpecker where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; s≤s; z≤n; ≤-trans)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb)
open import ZTL.ZAbsInt using (bleN; _∸_; le-of-ble; ble-of-le; if-true; if-false)
open import ZTL.ZTime using (Marking; Refines; Completion)
open import ZTL.Hardy using (S; sadd; smul; seq; one; zero'; neg1; ofBool; neZ)
open import ZTL.Contextuality using (allB; allB-sound)

------------------------------------------------------------------------
-- The physics, in integers

sneg : S → S
sneg x = snd x , fst x

mone : S
mone = neg1

-- Matrices as entry functions.
M : Set
M = ℕ → ℕ → S

p2 : S → S → S → S → M
p2 a b c d zero zero = a
p2 a b c d zero (suc _) = b
p2 a b c d (suc _) zero = c
p2 a b c d (suc _) (suc _) = d

pI pX pZ pJ : M
pI = p2 one zero' zero' one
pX = p2 zero' one one zero'
pZ = p2 one zero' zero' mone
pJ = p2 zero' mone one zero'

half par : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)
par zero = zero
par (suc zero) = suc zero
par (suc (suc n)) = par n

kron : M → M → M
kron x y i j = smul (x (half i) (half j)) (y (par i) (par j))

mneg : M → M
mneg x i j = sneg (x i j)

mmul : M → M → M
mmul x y i j = sadd (sadd (smul (x i 0) (y 0 j)) (smul (x i 1) (y 1 j))) (sadd (smul (x i 2) (y 2 j)) (smul (x i 3) (y 3 j)))

idx : List ℕ
idx = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

meq : M → M → Bool
meq x y = all (λ i → all (λ j → seq (x i j) (y i j)) idx) idx

id4 : M
id4 i j = if eqb i j then one else zero'

-- The square, cell (r, c) ↦ 3r + c.
obs : ℕ → M
obs 0 = kron pX pI
obs 1 = kron pI pX
obs 2 = kron pX pX
obs 3 = kron pI pZ
obs 4 = kron pZ pI
obs 5 = kron pZ pZ
obs 6 = kron pX pZ
obs 7 = kron pZ pX
obs 8 = mneg (kron pJ pJ)
obs (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) = id4

-- Context k: rows 0–2, columns 3–5; its j-th cell.
cell : ℕ → ℕ → ℕ
cell k j = if bleN (suc k) 3 then 3 * k + j else (k ∸ 3) + 3 * j

-- The sign each context multiplies to: column 3 (k = 5) is −I.
sign : ℕ → Bool
sign k = not (eqb k 5)

ctxs cells : List ℕ
ctxs = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []
cells = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ []

commutes : ℕ → ℕ → Bool
commutes x y = meq (mmul (obs x) (obs y)) (mmul (obs y) (obs x))

inCtx : ℕ → ℕ → Bool
inCtx k n = eqb n (cell k 0) || eqb n (cell k 1) || eqb n (cell k 2)

div3 mod3 : ℕ → ℕ
div3 zero = zero
div3 (suc zero) = zero
div3 (suc (suc zero)) = zero
div3 (suc (suc (suc n))) = suc (div3 n)
mod3 zero = zero
mod3 (suc zero) = suc zero
mod3 (suc (suc zero)) = suc (suc zero)
mod3 (suc (suc (suc n))) = mod3 n

sameLine : ℕ → ℕ → Bool
sameLine x y = eqb (div3 x) (div3 y) || eqb (mod3 x) (mod3 y)

-- The physics: each context multiplies to its sign times I; inside a context everything commutes; every pair in a
-- different row AND a different column fails to commute.
physicsOK : Bool
physicsOK =
  all (λ k → meq (mmul (mmul (obs (cell k 0)) (obs (cell k 1))) (obs (cell k 2))) (if sign k then id4 else mneg id4) &&
             commutes (cell k 0) (cell k 1) && commutes (cell k 0) (cell k 2) && commutes (cell k 1) (cell k 2)) ctxs &&
  all (λ x → all (λ y → sameLine x y || not (commutes x y)) cells) cells

physics : physicsOK ≡ true
physics = refl

-- The holes: in a run asking context k, every unasked cell fails to commute with some asked cell.
holesOK : Bool
holesOK = all (λ k → all (λ n →
  inCtx k n || not (commutes n (cell k 0)) || not (commutes n (cell k 1)) || not (commutes n (cell k 2))) cells) ctxs

holes : holesOK ≡ true
holes = refl

------------------------------------------------------------------------
-- The logic: the ZTL kernel, and its classical reading on a marking without Z

evalB : (ℕ → Bool) → Fm → Bool
evalB b (atom n) = b n
evalB b (neg φ) = not (evalB b φ)
evalB b (conj φ ψ) = evalB b φ && evalB b ψ
evalB b (disj φ ψ) = evalB b φ || evalB b ψ
evalB b (imp φ ψ) = not (evalB b φ) || evalB b ψ
evalB b (xor φ ψ) = evalB b φ !=B evalB b ψ
evalB b (xnor φ ψ) = evalB b φ ==B evalB b ψ
evalB b top = true
evalB b bot = false

toBool : V → Bool
toBool T = true
toBool F = false
toBool Z = true

lift1-ofBool : (f : Bool → Bool) (x : Bool) → lift1 f (ofBool x) ≡ ofBool (f x)
lift1-ofBool f true with f true
... | true = refl
... | false = refl
lift1-ofBool f false with f false
... | true = refl
... | false = refl

lift2-ofBool : (f : Bool → Bool → Bool) (x y : Bool) → lift2 f (ofBool x) (ofBool y) ≡ ofBool (f x y)
lift2-ofBool f true true with f true true
... | true = refl
... | false = refl
lift2-ofBool f true false with f true false
... | true = refl
... | false = refl
lift2-ofBool f false true with f false true
... | true = refl
... | false = refl
lift2-ofBool f false false with f false false
... | true = refl
... | false = refl

ofBool-toBool : (x : V) → ¬ (x ≡ Z) → x ≡ ofBool (toBool x)
ofBool-toBool T _ = refl
ofBool-toBool F _ = refl
ofBool-toBool Z h = ⊥-elim (h refl)

-- On a marking with no Z, the value is the classical one.
evalF-classical-of-noZ : (c : Marking) → ((n : ℕ) → ¬ (c n ≡ Z)) → (φ : Fm) → evalF c φ ≡ ofBool (evalB (λ n → toBool (c n)) φ)
evalF-classical-of-noZ c hc (atom n) = ofBool-toBool (c n) (hc n)
evalF-classical-of-noZ c hc (neg φ) = trans (cong znot (evalF-classical-of-noZ c hc φ)) (lift1-ofBool not (evalB (λ n → toBool (c n)) φ))
evalF-classical-of-noZ c hc (conj φ ψ) = trans (cong₂ zand (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ)) (lift2-ofBool _&&_ (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (disj φ ψ) = trans (cong₂ zor (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ)) (lift2-ofBool _||_ (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (imp φ ψ) = trans (cong₂ zimp (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ)) (lift2-ofBool (λ a b → not a || b) (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (xor φ ψ) = trans (cong₂ zxor (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ)) (lift2-ofBool _!=B_ (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (xnor φ ψ) = trans (cong₂ zxnor (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ)) (lift2-ofBool _==B_ (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc top = refl
evalF-classical-of-noZ c hc bot = refl

------------------------------------------------------------------------
-- The laws, both encodings

-- A parity law over three atoms: product +1 ↔ an even number of −1 (F); column 3 odd.
law : ℕ → ℕ → ℕ → Bool → Fm
law x y z s = if s then xnor (atom x) (xnor (atom y) (atom z)) else neg (xnor (atom x) (xnor (atom y) (atom z)))

lawE1 : ℕ → Fm
lawE1 k = law (cell k 0) (cell k 1) (cell k 2) (sign k)

-- E2: rows use the row-context atoms, columns the column-context atoms (offset 9).
off : ℕ → ℕ
off k = if bleN (suc k) 3 then 0 else 9

lawE2 : ℕ → Fm
lawE2 k = law (off k + cell k 0) (off k + cell k 1) (off k + cell k 2) (sign k)

all6 : (ℕ → Fm) → Fm
all6 L = conj (L 0) (conj (L 1) (conj (L 2) (conj (L 3) (conj (L 4) (L 5)))))

chainE1 chainE2 : Fm
chainE1 = all6 lawE1
chainE2 = all6 lawE2

------------------------------------------------------------------------
-- E1, the run "row 1 = (+,+,+)"

run1 : Marking
run1 0 = T
run1 1 = T
run1 2 = T
run1 (suc (suc (suc _))) = Z

e1-false-now : evalF run1 chainE1 ≡ F
e1-false-now = refl

-- The six laws as one Boolean expression of the nine cells.
E1 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
E1 b0 b1 b2 b3 b4 b5 b6 b7 b8 =
  (b0 ==B (b1 ==B b2)) && ((b3 ==B (b4 ==B b5)) && ((b6 ==B (b7 ==B b8)) &&
  ((b0 ==B (b3 ==B b6)) && ((b1 ==B (b4 ==B b7)) && not (b2 ==B (b5 ==B b8))))))

e1-classical : (b : ℕ → Bool) → evalB b chainE1 ≡ E1 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
e1-classical b = refl

module E1Check where
  Q9 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  Q9 a b c d e f g h i = not (E1 a b c d e f g h i)
  Q8 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  Q8 a b c d e f g h = allB (Q9 a b c d e f g h)
  Q7 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  Q7 a b c d e f g = allB (Q8 a b c d e f g)
  Q6 : Bool → Bool → Bool → Bool → Bool → Bool → Bool
  Q6 a b c d e f = allB (Q7 a b c d e f)
  Q5 : Bool → Bool → Bool → Bool → Bool → Bool
  Q5 a b c d e = allB (Q6 a b c d e)
  Q4 : Bool → Bool → Bool → Bool → Bool
  Q4 a b c d = allB (Q5 a b c d)
  Q3 : Bool → Bool → Bool → Bool
  Q3 a b c = allB (Q4 a b c)
  Q2 : Bool → Bool → Bool
  Q2 a b = allB (Q3 a b)
  Q1 : Bool → Bool
  Q1 a = allB (Q2 a)

not-true : (x : Bool) → not x ≡ true → x ≡ false
not-true false _ = refl
not-true true ()

-- No non-contextual valuation: the six laws are false on all 512 assignments.
e1-never : (a b c d e f g h i : Bool) → E1 a b c d e f g h i ≡ false
e1-never a b c d e f g h i = not-true _ (allB-sound (Q9 a b c d e f g h) (allB-sound (Q8 a b c d e f g) (allB-sound (Q7 a b c d e f)
  (allB-sound (Q6 a b c d e) (allB-sound (Q5 a b c d) (allB-sound (Q4 a b c) (allB-sound (Q3 a b) (allB-sound (Q2 a) (allB-sound Q1 refl a) b) c) d) e) f) g) h) i)
  where open E1Check

-- Kochen–Specker, the run-level reading: whatever the six unasked cells are, the six laws are false.
e1-false-every-completion : (c : Marking) → Completion c run1 → evalF c chainE1 ≡ F
e1-false-every-completion c hc =
  trans (evalF-classical-of-noZ c (snd hc) chainE1)
        (cong ofBool (e1-never (toBool (c 0)) (toBool (c 1)) (toBool (c 2)) (toBool (c 3)) (toBool (c 4)) (toBool (c 5)) (toBool (c 6)) (toBool (c 7)) (toBool (c 8))))

-- The path that reads T: after checking v(2,1) = F, v(2,2) = T, v(3,1) = F, v(3,2) = T, with v(2,3), v(3,3) still
-- unchecked, the verdict is T — the F is not hereditary (OPEN, not REFUTED).
path : Marking
path 0 = T
path 1 = T
path 2 = T
path 3 = F
path 4 = T
path 5 = Z
path 6 = F
path 7 = T
path (suc (suc (suc (suc (suc (suc (suc (suc _)))))))) = Z

path-refines : Refines path run1
path-refines 0 _ = refl
path-refines 1 _ = refl
path-refines 2 _ = refl
path-refines (suc (suc (suc n))) hn = ⊥-elim (hn refl)

e1-path-reads-T : evalF path chainE1 ≡ T
e1-path-reads-T = refl

-- Fill the Z atoms among three named ones with x, y, z — a refinement by construction.
fill3 : Marking → ℕ → ℕ → ℕ → Bool → Bool → Bool → Marking
fill3 m p q r x y z n = if m n ==V Z then (if eqb n p then ofBool x else (if eqb n q then ofBool y else (if eqb n r then ofBool z else m n))) else m n

fill3-refines : (m : Marking) (p q r : ℕ) (x y z : Bool) → Refines (fill3 m p q r x y z) m
fill3-refines m p q r x y z n hn rewrite neZ (m n) hn = refl

Ex3 : (Bool → Bool → Bool → Set) → Set
Ex3 P = Σ Bool (λ x → Σ Bool (λ y → Σ Bool (λ z → P x y z)))

anyB : (Bool → Bool) → Bool
anyB q = q true || q false

any3 : (Bool → Bool → Bool → Bool) → Bool
any3 p = anyB (λ x → anyB (λ y → anyB (λ z → p x y z)))

anyB-sound : (q : Bool → Bool) → anyB q ≡ true → Σ Bool (λ b → q b ≡ true)
anyB-sound q h = go (q true) refl
  where
  go : (t : Bool) → q true ≡ t → Σ Bool (λ b → q b ≡ true)
  go true e = true , e
  go false e = false , trans (sym (cong (λ t → t || q false) e)) h

any3-sound : (p : Bool → Bool → Bool → Bool) → any3 p ≡ true → Ex3 (λ x y z → p x y z ≡ true)
any3-sound p h with anyB-sound (λ x → anyB (λ y → anyB (λ z → p x y z))) h
... | x , hx with anyB-sound (λ y → anyB (λ z → p x y z)) hx
...   | y , hy with anyB-sound (λ z → p x y z) hy
...     | z , hz = x , y , z , hz

-- The law of context k can be made T by filling its own unchecked atoms.
TurnableE1 : Marking → ℕ → Set
TurnableE1 m k = Ex3 (λ x y z → evalF (fill3 m (cell k 0) (cell k 1) (cell k 2) x y z) (lawE1 k) ≡ T)

turnB : Marking → ℕ → Bool → Bool → Bool → Bool
turnB m k x y z = evalF (fill3 m (cell k 0) (cell k 1) (cell k 2) x y z) (lawE1 k) ==V T

turnable : (m : Marking) (k : ℕ) → any3 (turnB m k) ≡ true → TurnableE1 m k
turnable m k h with any3-sound (turnB m k) h
... | x , y , z , e = x , y , z , ==V-sound _ _ e

-- Each of the six laws ALONE can still be made T in the run; only their conjunction is false in every completion.
e1-laws-alone : TurnableE1 run1 0 × TurnableE1 run1 1 × TurnableE1 run1 2 × TurnableE1 run1 3 × TurnableE1 run1 4 × TurnableE1 run1 5
e1-laws-alone = turnable run1 0 refl , turnable run1 1 refl , turnable run1 2 refl , turnable run1 3 refl , turnable run1 4 refl , turnable run1 5 refl

------------------------------------------------------------------------
-- E2, the contextual encoding (Bohm) — THE CONTROL

-- The same run in E2: only the row-1 context's atoms (0, 1, 2) are witnessed.
run2 : Marking
run2 n = if bleN (suc n) 3 then T else (if bleN (suc n) 18 then Z else F)

-- An explicit completion: every row-context value +1; column-context values +1 except the bottom of column 3.
bohm : Marking
bohm n = if eqb n 17 then F else (if bleN (suc n) 18 then T else F)

ifFF : (c : Bool) → (if c then F else F) ≡ F
ifFF true = refl
ifFF false = refl

no18≤3 : ¬ (18 ≤ 3)
no18≤3 (s≤s (s≤s (s≤s ())))

bohm-completes : Completion bohm run2
bohm-completes = ref , nz
  where
  ref : Refines bohm run2
  ref n hn with bleN (suc n) 3 in e3
  ... | true = trans (if-false (eqb n 17) (eqb-ne lt)) (if-true (bleN (suc n) 18) (ble-of-le (suc n) 18 (≤-trans lt (le-of-ble 3 18 refl))))
    where
    lt : suc n ≤ 3
    lt = le-of-ble (suc n) 3 e3
    eqb-ne : suc n ≤ 3 → eqb n 17 ≡ false
    eqb-ne h with eqb n 17 in e
    ... | false = refl
    ... | true = ⊥-elim (no18≤3 (subst' (eq17 n e) h))
      where
      eq17 : (k : ℕ) → eqb k 17 ≡ true → k ≡ 17
      eq17 17 _ = refl
      eq17 0 ()
      eq17 1 ()
      eq17 2 ()
      eq17 3 ()
      eq17 4 ()
      eq17 5 ()
      eq17 6 ()
      eq17 7 ()
      eq17 8 ()
      eq17 9 ()
      eq17 10 ()
      eq17 11 ()
      eq17 12 ()
      eq17 13 ()
      eq17 14 ()
      eq17 15 ()
      eq17 16 ()
      eq17 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))))))))))) ()
      subst' : n ≡ 17 → suc n ≤ 3 → 18 ≤ 3
      subst' refl q = q
  ... | false with bleN (suc n) 18
  ...   | true = ⊥-elim (hn refl)
  ...   | false = ifFF (eqb n 17)
  nz : (n : ℕ) → ¬ (bohm n ≡ Z)
  nz n with eqb n 17
  ... | true = λ ()
  ... | false with bleN (suc n) 18
  ...   | true = λ ()
  ...   | false = λ ()

-- THE CONTROL: in the contextual encoding the same run is NOT refuted.
e2-completion-T : evalF bohm chainE2 ≡ T
e2-completion-T = refl

------------------------------------------------------------------------
-- The run space: the rule never refutes a law of physics

-- The rule's grounding of a run that asked context k and got answers s0 s1 s2 (E1).
ground : ℕ → Bool → Bool → Bool → Marking
ground k s0 s1 s2 n =
  if eqb n (cell k 0) then ofBool s0 else (if eqb n (cell k 1) then ofBool s1 else (if eqb n (cell k 2) then ofBool s2
  else (if bleN (suc n) 9 then Z else F)))

-- Physics allows exactly the answers whose product is the context's sign.
allowed : ℕ → Bool → Bool → Bool → Bool
allowed k s0 s1 s2 = (s0 ==B (s1 ==B s2)) ==B sign k

TurnableIn : ℕ → Bool → Bool → Bool → ℕ → Set
TurnableIn k s0 s1 s2 j = TurnableE1 (ground k s0 s1 s2) j

AllTurnable : ℕ → Bool → Bool → Bool → Set
AllTurnable k s0 s1 s2 = TurnableIn k s0 s1 s2 0 × TurnableIn k s0 s1 s2 1 × TurnableIn k s0 s1 s2 2 ×
  TurnableIn k s0 s1 s2 3 × TurnableIn k s0 s1 s2 4 × TurnableIn k s0 s1 s2 5

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()
and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

turnAll : ℕ → Bool → Bool → Bool → Bool
turnAll k s0 s1 s2 = any3 (turnB g 0) && any3 (turnB g 1) && any3 (turnB g 2) && any3 (turnB g 3) && any3 (turnB g 4) && any3 (turnB g 5)
  where
  g = ground k s0 s1 s2

runOK : ℕ → Bool → Bool → Bool → Bool
runOK k s0 s1 s2 = not (allowed k s0 s1 s2) || turnAll k s0 s1 s2

module RunCheck (k : ℕ) where
  R3 : Bool → Bool → Bool → Bool
  R3 = runOK k
  R2 : Bool → Bool → Bool
  R2 a b = allB (R3 a b)
  R1 : Bool → Bool
  R1 a = allB (R2 a)

drop-not : (o : Bool) {r : Bool} → o ≡ true → (not o || r) ≡ true → r ≡ true
drop-not true refl e = e
drop-not false () e

run-space : (k : ℕ) → allB (RunCheck.R1 k) ≡ true → (s0 s1 s2 : Bool) → allowed k s0 s1 s2 ≡ true → AllTurnable k s0 s1 s2
run-space k h s0 s1 s2 ha =
  turnable g 0 (and-l {a 0} t) ,
  turnable g 1 (and-l {a 1} (and-r {a 0} t)) ,
  turnable g 2 (and-l {a 2} (and-r {a 1} (and-r {a 0} t))) ,
  turnable g 3 (and-l {a 3} (and-r {a 2} (and-r {a 1} (and-r {a 0} t)))) ,
  turnable g 4 (and-l {a 4} (and-r {a 3} (and-r {a 2} (and-r {a 1} (and-r {a 0} t))))) ,
  turnable g 5 (and-r {a 4} (and-r {a 3} (and-r {a 2} (and-r {a 1} (and-r {a 0} t)))))
  where
  open RunCheck k
  g = ground k s0 s1 s2
  a : ℕ → Bool
  a j = any3 (turnB g j)
  t : turnAll k s0 s1 s2 ≡ true
  t = drop-not (allowed k s0 s1 s2) ha (allB-sound (R3 s0 s1) (allB-sound (R2 s0) (allB-sound R1 h s0) s1) s2)

run-space-row1 run-space-row2 run-space-row3 run-space-col1 run-space-col2 run-space-col3 :
  (s0 s1 s2 : Bool) → _
run-space-row1 = run-space 0 refl
run-space-row2 = run-space 1 refl
run-space-row3 = run-space 2 refl
run-space-col1 = run-space 3 refl
run-space-col2 = run-space 4 refl
run-space-col3 = run-space 5 refl
