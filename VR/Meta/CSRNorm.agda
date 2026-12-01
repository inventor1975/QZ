-- VR.Meta.CSRNorm — a ring normaliser on the EMPTY axiom list, up to an equivalence. Twin of the core of
-- ../VR/VRCycle/VR/Meta/CSRNorm.lean (csr_ring).
--
-- A commutative ring up to an equivalence is a record CSR A: a relation r that is an equivalence and a congruence,
-- plus the ring laws stated up to r. Polynomial expressions PE are normalised into sorted signed monomials by a
-- computable norm, and norm-sound is proved ONCE from the fields alone. Two expressions with the same normal form
-- are r-related (eq-of-norm); the equality of normal forms is checked by `refl` — the type checker computes.
-- No cancellation m + (−m) = 0: sound for every commutative ring, complete for semiring identities.
--
-- Lean needs a 130-line meta-program to reify the goal into PE. Here the PE terms are written at the use site and
-- Agda checks that `eval` of them IS the goal (definitional unfolding) — no tactic, no reflection.
module VR.Meta.CSRNorm where

open import Prelude.Base
open import Prelude.Nat

record CSR (A : Set) : Set₁ where
  field
    r : A → A → Set
    r-refl : (a : A) → r a a
    r-symm : {a b : A} → r a b → r b a
    r-trans : {a b c : A} → r a b → r b c → r a c
    add mul : A → A → A
    neg : A → A
    zer one : A
    add-congr : {a a' b b' : A} → r a a' → r b b' → r (add a b) (add a' b')
    mul-congr : {a a' b b' : A} → r a a' → r b b' → r (mul a b) (mul a' b')
    neg-congr : {a a' : A} → r a a' → r (neg a) (neg a')
    add-comm : (a b : A) → r (add a b) (add b a)
    add-assoc : (a b c : A) → r (add (add a b) c) (add a (add b c))
    zero-add : (a : A) → r (add zer a) a
    mul-comm : (a b : A) → r (mul a b) (mul b a)
    mul-assoc : (a b c : A) → r (mul (mul a b) c) (mul a (mul b c))
    one-mul : (a : A) → r (mul one a) a
    zero-mul : (a : A) → r (mul zer a) zer
    mul-add : (a b c : A) → r (mul a (add b c)) (add (mul a b) (mul a c))
    neg-add : (a b : A) → r (neg (add a b)) (add (neg a) (neg b))
    neg-mul : (a b : A) → r (mul (neg a) b) (neg (mul a b))
    neg-neg : (a : A) → r (neg (neg a)) a
    neg-zero : r (neg zer) zer

-- Polynomial expressions over atoms numbered by ℕ.
data PE : Set where
  atom : ℕ → PE
  pzero pone : PE
  padd pmul : PE → PE → PE
  pneg : PE → PE

-- A signed monomial: sign bit (true = negated) and a sorted list of atom indices.
Mono : Set
Mono = Bool × List ℕ

_<ᵇ_ _≤ᵇ_ : ℕ → ℕ → Bool
zero <ᵇ zero = false
zero <ᵇ suc n = true
suc m <ᵇ zero = false
suc m <ᵇ suc n = m <ᵇ n
zero ≤ᵇ n = true
suc m ≤ᵇ zero = false
suc m ≤ᵇ suc n = m ≤ᵇ n

-- Lexicographic order on atom lists.
leA : List ℕ → List ℕ → Bool
leA [] n = true
leA (i ∷ m) [] = false
leA (i ∷ m) (j ∷ n) = if i <ᵇ j then true else (if j <ᵇ i then false else leA m n)

-- Order on signed monomials: by atoms, then positive before negative.
leM : Mono → Mono → Bool
leM (s , a) (t , b) = if leA a b then (if leA b a then (if s then (if t then true else false) else true) else true) else false

insertA : ℕ → List ℕ → List ℕ
insertA i [] = i ∷ []
insertA i (j ∷ m) = if (i ≤ᵇ j) then (i ∷ j ∷ m) else (j ∷ insertA i m)

mergeA : List ℕ → List ℕ → List ℕ
mergeA [] n = n
mergeA (i ∷ m) n = insertA i (mergeA m n)

insertM : Mono → List Mono → List Mono
insertM m [] = m ∷ []
insertM m (m' ∷ p) = if (leM m m') then (m ∷ m' ∷ p) else (m' ∷ insertM m p)

addP : List Mono → List Mono → List Mono
addP [] q = q
addP (m ∷ p) q = insertM m (addP p q)

mulMono : Mono → Mono → Mono
mulMono (s , a) (t , b) = (s !=B t) , mergeA a b

mulMP : Mono → List Mono → List Mono
mulMP m [] = []
mulMP m (m' ∷ q) = insertM (mulMono m m') (mulMP m q)

mulP : List Mono → List Mono → List Mono
mulP [] q = []
mulP (m ∷ p) q = addP (mulMP m q) (mulP p q)

negP : List Mono → List Mono
negP [] = []
negP ((s , a) ∷ p) = insertM (not s , a) (negP p)

norm : PE → List Mono
norm (atom i) = (false , i ∷ []) ∷ []
norm pzero = []
norm pone = (false , []) ∷ []
norm (padd p q) = addP (norm p) (norm q)
norm (pmul p q) = mulP (norm p) (norm q)
norm (pneg p) = negP (norm p)

module Norm {A : Set} (S : CSR A) where
  open CSR S

  add-zero : (a : A) → r (add a zer) a
  add-zero a = r-trans (add-comm a zer) (zero-add a)

  mul-one : (a : A) → r (mul a one) a
  mul-one a = r-trans (mul-comm a one) (one-mul a)

  mul-zero : (a : A) → r (mul a zer) zer
  mul-zero a = r-trans (mul-comm a zer) (zero-mul a)

  add-left-comm : (a b c : A) → r (add a (add b c)) (add b (add a c))
  add-left-comm a b c = r-trans (r-symm (add-assoc a b c)) (r-trans (add-congr (add-comm a b) (r-refl c)) (add-assoc b a c))

  mul-left-comm : (a b c : A) → r (mul a (mul b c)) (mul b (mul a c))
  mul-left-comm a b c = r-trans (r-symm (mul-assoc a b c)) (r-trans (mul-congr (mul-comm a b) (r-refl c)) (mul-assoc b a c))

  add-mul : (a b c : A) → r (mul (add a b) c) (add (mul a c) (mul b c))
  add-mul a b c = r-trans (mul-comm (add a b) c) (r-trans (mul-add c a b) (add-congr (mul-comm c a) (mul-comm c b)))

  mul-neg : (a b : A) → r (mul a (neg b)) (neg (mul a b))
  mul-neg a b = r-trans (mul-comm a (neg b)) (r-trans (neg-mul b a) (neg-congr (mul-comm b a)))

  eval : (ℕ → A) → PE → A
  eval env (atom i) = env i
  eval env pzero = zer
  eval env pone = one
  eval env (padd p q) = add (eval env p) (eval env q)
  eval env (pmul p q) = mul (eval env p) (eval env q)
  eval env (pneg p) = neg (eval env p)

  evalA : (ℕ → A) → List ℕ → A
  evalA env [] = one
  evalA env (i ∷ m) = mul (env i) (evalA env m)

  evalM : (ℕ → A) → Mono → A
  evalM env (false , a) = evalA env a
  evalM env (true , a) = neg (evalA env a)

  evalP : (ℕ → A) → List Mono → A
  evalP env [] = zer
  evalP env (m ∷ p) = add (evalM env m) (evalP env p)

  module _ (env : ℕ → A) where

    insertA-sound : (i : ℕ) (m : List ℕ) → r (evalA env (insertA i m)) (mul (env i) (evalA env m))
    insertA-sound i [] = r-refl _
    insertA-sound i (j ∷ m) with i ≤ᵇ j
    ... | true = r-refl _
    ... | false = r-trans (mul-congr (r-refl (env j)) (insertA-sound i m)) (mul-left-comm (env j) (env i) (evalA env m))

    mergeA-sound : (m n : List ℕ) → r (evalA env (mergeA m n)) (mul (evalA env m) (evalA env n))
    mergeA-sound [] n = r-symm (one-mul _)
    mergeA-sound (i ∷ m) n =
      r-trans (insertA-sound i (mergeA m n))
        (r-trans (mul-congr (r-refl (env i)) (mergeA-sound m n)) (r-symm (mul-assoc (env i) (evalA env m) (evalA env n))))

    mulMono-sound : (m n : Mono) → r (evalM env (mulMono m n)) (mul (evalM env m) (evalM env n))
    mulMono-sound (false , am) (false , an) = mergeA-sound am an
    mulMono-sound (false , am) (true , an) = r-trans (neg-congr (mergeA-sound am an)) (r-symm (mul-neg _ _))
    mulMono-sound (true , am) (false , an) = r-trans (neg-congr (mergeA-sound am an)) (r-symm (neg-mul _ _))
    mulMono-sound (true , am) (true , an) =
      r-trans (mergeA-sound am an)
        (r-trans (r-symm (neg-neg _)) (r-trans (neg-congr (r-symm (neg-mul _ _))) (r-symm (mul-neg _ _))))

    insertM-sound : (m : Mono) (p : List Mono) → r (evalP env (insertM m p)) (add (evalM env m) (evalP env p))
    insertM-sound m [] = r-refl _
    insertM-sound m (m' ∷ p) with leM m m'
    ... | true = r-refl _
    ... | false = r-trans (add-congr (r-refl (evalM env m')) (insertM-sound m p)) (add-left-comm (evalM env m') (evalM env m) (evalP env p))

    addP-sound : (p q : List Mono) → r (evalP env (addP p q)) (add (evalP env p) (evalP env q))
    addP-sound [] q = r-symm (zero-add _)
    addP-sound (m ∷ p) q =
      r-trans (insertM-sound m (addP p q))
        (r-trans (add-congr (r-refl (evalM env m)) (addP-sound p q)) (r-symm (add-assoc (evalM env m) (evalP env p) (evalP env q))))

    mulMP-sound : (m : Mono) (q : List Mono) → r (evalP env (mulMP m q)) (mul (evalM env m) (evalP env q))
    mulMP-sound m [] = r-symm (mul-zero _)
    mulMP-sound m (m' ∷ q) =
      r-trans (insertM-sound (mulMono m m') (mulMP m q))
        (r-trans (add-congr (mulMono-sound m m') (mulMP-sound m q)) (r-symm (mul-add (evalM env m) (evalM env m') (evalP env q))))

    mulP-sound : (p q : List Mono) → r (evalP env (mulP p q)) (mul (evalP env p) (evalP env q))
    mulP-sound [] q = r-symm (zero-mul _)
    mulP-sound (m ∷ p) q =
      r-trans (addP-sound (mulMP m q) (mulP p q))
        (r-trans (add-congr (mulMP-sound m q) (mulP-sound p q)) (r-symm (add-mul (evalM env m) (evalP env p) (evalP env q))))

    negMono-sound : (s : Bool) (a : List ℕ) → r (evalM env (not s , a)) (neg (evalM env (s , a)))
    negMono-sound false a = r-refl _
    negMono-sound true a = r-symm (neg-neg _)

    negP-sound : (p : List Mono) → r (evalP env (negP p)) (neg (evalP env p))
    negP-sound [] = r-symm neg-zero
    negP-sound ((s , a) ∷ p) =
      r-trans (insertM-sound (not s , a) (negP p))
        (r-trans (add-congr (negMono-sound s a) (negP-sound p)) (r-symm (neg-add (evalM env (s , a)) (evalP env p))))

    norm-sound : (e : PE) → r (evalP env (norm e)) (eval env e)
    norm-sound (atom i) = r-trans (add-zero _) (mul-one (env i))
    norm-sound pzero = r-refl _
    norm-sound pone = add-zero _
    norm-sound (padd p q) = r-trans (addP-sound (norm p) (norm q)) (add-congr (norm-sound p) (norm-sound q))
    norm-sound (pmul p q) = r-trans (mulP-sound (norm p) (norm q)) (mul-congr (norm-sound p) (norm-sound q))
    norm-sound (pneg p) = r-trans (negP-sound (norm p)) (neg-congr (norm-sound p))

    -- The instrument's theorem: same normal form ⟹ related by r.
    eq-of-norm : (e₁ e₂ : PE) → norm e₁ ≡ norm e₂ → r (eval env e₁) (eval env e₂)
    eq-of-norm e₁ e₂ h = r-trans (r-symm (norm-sound e₁)) (subst (λ p → r (evalP env p) (eval env e₂)) (sym h) (norm-sound e₂))

-- An environment from a list of atoms.
envOf : {A : Set} → A → List A → ℕ → A
envOf d [] n = d
envOf d (x ∷ l) zero = x
envOf d (x ∷ l) (suc n) = envOf d l n
