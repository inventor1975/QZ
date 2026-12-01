-- ZTL.QuantumWitness — the quantum pole of the four-logic cycle. Quantum logic and ZTL make MIRROR sacrifices: ZTL
-- keeps distributivity and drops LEM / DNE / identity at the mark; quantum logic DROPS distributivity and KEEPS excluded
-- middle, double negation and non-contradiction. The witness is MO2 (the six-element orthomodular "Chinese lantern").
-- Also: the Sasaki hook keeps modus ponens and loses the deduction theorem, and NO arrow whatever gives MO2 the
-- deduction theorem (it would be a relative pseudocomplement, hence Heyting, hence distributive). This does not judge
-- quantum logic; it exhibits a concrete lattice where the quantum profile holds. Twin of ../ZTL/lean/QuantumWitness.lean.
module ZTL.QuantumWitness where

open import Prelude.Base

-- MO2: ⊥, two complementary pairs (a, a') (b, b'), ⊤.
data Q : Set where
  bot a a' b b' top : Q

code : Q → ℕ
code bot = 0
code a = 1
code a' = 2
code b = 3
code b' = 4
code top = 5

eqN : ℕ → ℕ → Bool
eqN zero zero = true
eqN zero (suc _) = false
eqN (suc _) zero = false
eqN (suc m) (suc n) = eqN m n

eqQ : Q → Q → Bool
eqQ x y = eqN (code x) (code y)

-- Every check over the six elements lives on this.
allQ : (Q → Bool) → Bool
allQ p = p bot && p a && p a' && p b && p b' && p top

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()
and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

allQ-sound : (p : Q → Bool) → allQ p ≡ true → (x : Q) → p x ≡ true
allQ-sound p h bot = and-l {p bot} h
allQ-sound p h a = and-l {p a} (and-r {p bot} h)
allQ-sound p h a' = and-l {p a'} (and-r {p a} (and-r {p bot} h))
allQ-sound p h b = and-l {p b} (and-r {p a'} (and-r {p a} (and-r {p bot} h)))
allQ-sound p h b' = and-l {p b'} (and-r {p b} (and-r {p a'} (and-r {p a} (and-r {p bot} h))))
allQ-sound p h top = and-r {p b'} (and-r {p b} (and-r {p a'} (and-r {p a} (and-r {p bot} h))))

-- Orthocomplement: pairs swap, ⊥ ↔ ⊤.
neg : Q → Q
neg bot = top
neg top = bot
neg a = a'
neg a' = a
neg b = b'
neg b' = b

isBot isTop : Q → Bool
isBot x = eqQ x bot
isTop x = eqQ x top

-- Meet: equal → itself; ⊥ absorbs; ⊤ is unit; two DISTINCT middle atoms → ⊥.
meet : Q → Q → Q
meet x y = if eqQ x y then x else (if isBot x || isBot y then bot else (if isTop x then y else (if isTop y then x else bot)))

-- Join, dual of meet.
join : Q → Q → Q
join x y = if eqQ x y then x else (if isTop x || isTop y then top else (if isBot x then y else (if isBot y then x else top)))

eqQ-sound : (x y : Q) → eqQ x y ≡ true → x ≡ y
eqQ-sound bot bot _ = refl
eqQ-sound a a _ = refl
eqQ-sound a' a' _ = refl
eqQ-sound b b _ = refl
eqQ-sound b' b' _ = refl
eqQ-sound top top _ = refl
eqQ-sound bot a ()
eqQ-sound bot a' ()
eqQ-sound bot b ()
eqQ-sound bot b' ()
eqQ-sound bot top ()
eqQ-sound a bot ()
eqQ-sound a a' ()
eqQ-sound a b ()
eqQ-sound a b' ()
eqQ-sound a top ()
eqQ-sound a' bot ()
eqQ-sound a' a ()
eqQ-sound a' b ()
eqQ-sound a' b' ()
eqQ-sound a' top ()
eqQ-sound b bot ()
eqQ-sound b a ()
eqQ-sound b a' ()
eqQ-sound b b' ()
eqQ-sound b top ()
eqQ-sound b' bot ()
eqQ-sound b' a ()
eqQ-sound b' a' ()
eqQ-sound b' b ()
eqQ-sound b' top ()
eqQ-sound top bot ()
eqQ-sound top a ()
eqQ-sound top a' ()
eqQ-sound top b ()
eqQ-sound top b' ()

------------------------------------------------------------------------
-- The quantum profile

false≢true : ¬ (false ≡ true)
false≢true ()

-- Distributivity FAILS. Witness: a ∧ (b ∨ b') = a, but (a ∧ b) ∨ (a ∧ b') = ⊥.
distributivity-fails : ¬ ((x y z : Q) → meet x (join y z) ≡ join (meet x y) (meet x z))
distributivity-fails h = bad (h a b b')
  where
  bad : ¬ (a ≡ bot)
  bad ()

lem-holds : (x : Q) → join x (neg x) ≡ top
lem-holds x = eqQ-sound _ _ (allQ-sound (λ y → eqQ (join y (neg y)) top) refl x)

dne-holds : (x : Q) → neg (neg x) ≡ x
dne-holds x = eqQ-sound _ _ (allQ-sound (λ y → eqQ (neg (neg y)) y) refl x)

no-contradiction-holds : (x : Q) → meet x (neg x) ≡ bot
no-contradiction-holds x = eqQ-sound _ _ (allQ-sound (λ y → eqQ (meet y (neg y)) bot) refl x)

quantum-pole : ¬ ((x y z : Q) → meet x (join y z) ≡ join (meet x y) (meet x z)) ×
  ((x : Q) → join x (neg x) ≡ top) × ((x : Q) → neg (neg x) ≡ x) × ((x : Q) → meet x (neg x) ≡ bot)
quantum-pole = distributivity-fails , lem-holds , dne-holds , no-contradiction-holds

------------------------------------------------------------------------
-- The deduction theorem fails here

leq : Q → Q → Bool
leq x y = eqQ (meet x y) x

-- The Sasaki hook — MO2's implication by declaration (part of the ground, not neutral plumbing).
sasaki : Q → Q → Q
sasaki x y = join (neg x) (meet x y)

-- Modus ponens survives the Sasaki hook: x ∧ (x →s y) ≤ y.
sasaki-mp : (x y : Q) → leq (meet x (sasaki x y)) y ≡ true
sasaki-mp x y = allQ-sound (λ y' → leq (meet x (sasaki x y')) y') (allQ-sound (λ x' → allQ (λ y' → leq (meet x' (sasaki x' y')) y')) refl x) y

-- The deduction theorem FAILS in MO2: a ∧ b ≤ a holds as a rule, a ≰ (b →s a).
deduction-theorem-fails : ¬ ((x y z : Q) → leq (meet x y) z ≡ true → leq x (sasaki y z) ≡ true)
deduction-theorem-fails h = false≢true (h a b a refl)

deduction-witness : (leq (meet a b) a ≡ true) × (leq a (sasaki b a) ≡ false)
deduction-witness = refl , refl

quantum-has-no-deduction-theorem : ((x y : Q) → leq (meet x (sasaki x y)) y ≡ true) ×
  ¬ ((x y z : Q) → leq (meet x y) z ≡ true → leq x (sasaki y z) ≡ true)
quantum-has-no-deduction-theorem = sasaki-mp , deduction-theorem-fails

-- Two distinct middle atoms have nothing above them but ⊤.
above-two-atoms : (t : Q) → leq a' t ≡ true → leq b t ≡ true → t ≡ top
above-two-atoms top _ _ = refl
above-two-atoms bot () _
above-two-atoms a () _
above-two-atoms a' _ ()
above-two-atoms b () _
above-two-atoms b' () _

-- NO implication whatever gives MO2 the deduction theorem.
no-arrow-has-deduction-theorem :
  ¬ Σ (Q → Q → Q) (λ imp → (x y z : Q) → (leq (meet x y) z ≡ true) ↔ (leq x (imp y z) ≡ true))
no-arrow-has-deduction-theorem (imp , h) = false≢true hfin
  where
  h1 : leq a' (imp a bot) ≡ true
  h1 = to (h a' a bot) refl
  h2 : leq b (imp a bot) ≡ true
  h2 = to (h b a bot) refl
  htop : imp a bot ≡ top
  htop = above-two-atoms (imp a bot) h1 h2
  hfin : leq (meet top a) bot ≡ true
  hfin = from (h top a bot) (subst' htop)
    where
    subst' : imp a bot ≡ top → leq top (imp a bot) ≡ true
    subst' e rewrite e = refl
