-- Q.Bridge — QZ, the bridge theorem: what the ZTL kernel calls EARNED lies above the state, and what it calls REFUTED
-- has its negation above the state, in EVERY bounded lattice whose negation reverses the order and satisfies x ≤ ¬¬x.
-- Subspace lattices of quantum systems, Boolean algebras and Heyting algebras all qualify; nothing else is used: no
-- x ∧ ¬x = ⊥, no ¬¬x ≤ x, no orthomodular law, no distributive law.
-- Twin of research/qz/QZ3.lean (2026-11-27). The verdicts are the kernel's own: `earnedR` / `refutedR` of ZTL.ZRead
-- (the dirty reading `rd`, every occurrence read on its own), over ZTL.Formula.Fm with all nine constructors.
-- The connectives a lattice has no symbol for are read by the kernel's own definitions: p → q as ¬p ∨ q,
-- p ⊕ q as (p ∧ ¬q) ∨ (¬p ∧ q), p ↔ q as (p ∧ q) ∨ (¬p ∧ ¬q).
-- Boundary: that a physical system's propositions form such a lattice is the standard account of quantum logic, not
-- proved here. IF STABLE is not covered and cannot be: a quantum lattice can refute it (QZ1.lean,
-- stable_refuted_by_lattice). The witness that the smallest quantum lattice MO2 is such a lattice is in Q.MO2.
-- The -on versions look only at the atoms of the formula (AgreesOn): what else is known does not matter.
-- PRIOR WORK (2026-11-27: what the sources say, and how far each was read).
--   Holliday, "A fundamental non-classical logic", Logics 1(1):36-79, 2023 (arXiv 2207.06993), Sections 1-3 read in
--   the paper's own text. Definition 3.2: an "ultraweak pseudocomplementation" on a bounded lattice is an antitone ¬
--   with a ≤ ¬¬a and ¬1 = 0. Footnote 9: these "are equivalent to what Dunn and Zhou (2005) call quasi-minimal
--   negations with the added assumption that ¬1 = 0". Definition 3.1: a "weak pseudocomplementation" adds a ∧ ¬a = 0;
--   the paper offers the logic of those lattices as common ground of intuitionistic logic and orthologic, and notes
--   Kleene's three-element chain as an ultraweak example. Dunn and Zhou, "Negation in the context of gaggle theory",
--   Studia Logica 2005: not read.
--   Every bounded lattice with a negation as in Definition 3.2 meets what this file asks: antitone and a ≤ ¬¬a are
--   asked directly, and `neg-bot-above` below derives s ≤ ¬⊥ from ⊥ being least. This file asks less (no ¬⊤ ≤ ⊥;
--   ⊥ is not asked to be least). That the two classes coincide is NOT claimed.
--   Not found in what was read: a statement that verdicts forced under partial information (here: the kernel's
--   EARNED / REFUTED) are valid in every such lattice. "Not found" is not "absent".
-- Arrows: Q imports ZTL; ZTL never imports Q.
-- Agda: Lean's `decide` over the sixteen cells of a pair of readings becomes sixteen clauses per lemma (generated,
-- each one checked here). Written with AI.
module Q.Bridge where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead

-- A bounded lattice with an order-reversing negation satisfying x ≤ ¬¬x.
record NLat (A : Set) : Set₁ where
  field
    _≤_ : A → A → Set
    meet join : A → A → A
    ng : A → A
    tp bt : A
    le-trans : {a b c : A} → a ≤ b → b ≤ c → a ≤ c
    meet-le-l : (a b : A) → meet a b ≤ a
    meet-le-r : (a b : A) → meet a b ≤ b
    le-meet : {s a b : A} → s ≤ a → s ≤ b → s ≤ meet a b
    le-join-l : (a b : A) → a ≤ join a b
    le-join-r : (a b : A) → b ≤ join a b
    join-le : {a b c : A} → a ≤ c → b ≤ c → join a b ≤ c
    anti : {a b : A} → a ≤ b → ng b ≤ ng a
    le-nn : (a : A) → a ≤ ng (ng a)
    le-top : (s : A) → s ≤ tp
    le-neg-bot : (s : A) → s ≤ ng bt

-- In a bounded lattice (⊥ least, ⊤ greatest) an antitone ¬ with a ≤ ¬¬a already gives the last requirement above:
-- s ≤ ⊤ ≤ ¬¬⊤ ≤ ¬⊥, the last step because ⊥ ≤ ¬⊤. So every bounded lattice with such a negation is an NLat — in
-- particular one with an ultraweak pseudocomplementation in the sense of Holliday 2023, Definition 3.2.
neg-bot-above : {A : Set} (_≤_ : A → A → Set) (ng : A → A) (tp bt : A) →
  ({a b c : A} → a ≤ b → b ≤ c → a ≤ c) → ({a b : A} → a ≤ b → ng b ≤ ng a) → ((a : A) → a ≤ ng (ng a)) →
  ((s : A) → s ≤ tp) → ((a : A) → bt ≤ a) → (s : A) → s ≤ ng bt
neg-bot-above _≤_ ng tp bt tr anti nn le-top bot-le s = tr (le-top s) (tr (nn tp) (anti (bot-le (ng tp))))

-- What the kernel's `comb` says. A reading is (true reachable , false reachable); the first two hypotheses say that
-- some classical value is reachable on each side.

and-ne : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  (fst (comb _&&_ (a , b) (c , d)) || snd (comb _&&_ (a , b) (c , d))) ≡ true
and-ne true true true true _ _ = refl
and-ne true true true false _ _ = refl
and-ne true true false true _ _ = refl
and-ne true true false false _ ()
and-ne true false true true _ _ = refl
and-ne true false true false _ _ = refl
and-ne true false false true _ _ = refl
and-ne true false false false _ ()
and-ne false true true true _ _ = refl
and-ne false true true false _ _ = refl
and-ne false true false true _ _ = refl
and-ne false true false false _ ()
and-ne false false true true () _
and-ne false false true false () _
and-ne false false false true () _
and-ne false false false false () _

or-ne : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  (fst (comb _||_ (a , b) (c , d)) || snd (comb _||_ (a , b) (c , d))) ≡ true
or-ne true true true true _ _ = refl
or-ne true true true false _ _ = refl
or-ne true true false true _ _ = refl
or-ne true true false false _ ()
or-ne true false true true _ _ = refl
or-ne true false true false _ _ = refl
or-ne true false false true _ _ = refl
or-ne true false false false _ ()
or-ne false true true true _ _ = refl
or-ne false true true false _ _ = refl
or-ne false true false true _ _ = refl
or-ne false true false false _ ()
or-ne false false true true () _
or-ne false false true false () _
or-ne false false false true () _
or-ne false false false false () _

imp-ne : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  (fst (comb (λ a b → not a || b) (a , b) (c , d)) || snd (comb (λ a b → not a || b) (a , b) (c , d))) ≡ true
imp-ne true true true true _ _ = refl
imp-ne true true true false _ _ = refl
imp-ne true true false true _ _ = refl
imp-ne true true false false _ ()
imp-ne true false true true _ _ = refl
imp-ne true false true false _ _ = refl
imp-ne true false false true _ _ = refl
imp-ne true false false false _ ()
imp-ne false true true true _ _ = refl
imp-ne false true true false _ _ = refl
imp-ne false true false true _ _ = refl
imp-ne false true false false _ ()
imp-ne false false true true () _
imp-ne false false true false () _
imp-ne false false false true () _
imp-ne false false false false () _

xor-ne : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  (fst (comb _!=B_ (a , b) (c , d)) || snd (comb _!=B_ (a , b) (c , d))) ≡ true
xor-ne true true true true _ _ = refl
xor-ne true true true false _ _ = refl
xor-ne true true false true _ _ = refl
xor-ne true true false false _ ()
xor-ne true false true true _ _ = refl
xor-ne true false true false _ _ = refl
xor-ne true false false true _ _ = refl
xor-ne true false false false _ ()
xor-ne false true true true _ _ = refl
xor-ne false true true false _ _ = refl
xor-ne false true false true _ _ = refl
xor-ne false true false false _ ()
xor-ne false false true true () _
xor-ne false false true false () _
xor-ne false false false true () _
xor-ne false false false false () _

xnor-ne : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  (fst (comb _==B_ (a , b) (c , d)) || snd (comb _==B_ (a , b) (c , d))) ≡ true
xnor-ne true true true true _ _ = refl
xnor-ne true true true false _ _ = refl
xnor-ne true true false true _ _ = refl
xnor-ne true true false false _ ()
xnor-ne true false true true _ _ = refl
xnor-ne true false true false _ _ = refl
xnor-ne true false false true _ _ = refl
xnor-ne true false false false _ ()
xnor-ne false true true true _ _ = refl
xnor-ne false true true false _ _ = refl
xnor-ne false true false true _ _ = refl
xnor-ne false true false false _ ()
xnor-ne false false true true () _
xnor-ne false false true false () _
xnor-ne false false false true () _
xnor-ne false false false false () _

and-E : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  snd (comb _&&_ (a , b) (c , d)) ≡ false → (b ≡ false) × (d ≡ false)
and-E true true true true _ _ ()
and-E true true true false _ _ ()
and-E true true false true _ _ ()
and-E true true false false _ () _
and-E true false true true _ _ ()
and-E true false true false _ _ _ = refl , refl
and-E true false false true _ _ ()
and-E true false false false _ () _
and-E false true true true _ _ ()
and-E false true true false _ _ ()
and-E false true false true _ _ ()
and-E false true false false _ () _
and-E false false true true () _ _
and-E false false true false () _ _
and-E false false false true () _ _
and-E false false false false () _ _

and-R : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  fst (comb _&&_ (a , b) (c , d)) ≡ false → (a ≡ false) ⊎ (c ≡ false)
and-R true true true true _ _ ()
and-R true true true false _ _ ()
and-R true true false true _ _ _ = inr refl
and-R true true false false _ () _
and-R true false true true _ _ ()
and-R true false true false _ _ ()
and-R true false false true _ _ _ = inr refl
and-R true false false false _ () _
and-R false true true true _ _ _ = inl refl
and-R false true true false _ _ _ = inl refl
and-R false true false true _ _ _ = inl refl
and-R false true false false _ () _
and-R false false true true () _ _
and-R false false true false () _ _
and-R false false false true () _ _
and-R false false false false () _ _

or-E : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  snd (comb _||_ (a , b) (c , d)) ≡ false → (b ≡ false) ⊎ (d ≡ false)
or-E true true true true _ _ ()
or-E true true true false _ _ _ = inr refl
or-E true true false true _ _ ()
or-E true true false false _ () _
or-E true false true true _ _ _ = inl refl
or-E true false true false _ _ _ = inl refl
or-E true false false true _ _ _ = inl refl
or-E true false false false _ () _
or-E false true true true _ _ ()
or-E false true true false _ _ _ = inr refl
or-E false true false true _ _ ()
or-E false true false false _ () _
or-E false false true true () _ _
or-E false false true false () _ _
or-E false false false true () _ _
or-E false false false false () _ _

or-R : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  fst (comb _||_ (a , b) (c , d)) ≡ false → (a ≡ false) × (c ≡ false)
or-R true true true true _ _ ()
or-R true true true false _ _ ()
or-R true true false true _ _ ()
or-R true true false false _ () _
or-R true false true true _ _ ()
or-R true false true false _ _ ()
or-R true false false true _ _ ()
or-R true false false false _ () _
or-R false true true true _ _ ()
or-R false true true false _ _ ()
or-R false true false true _ _ _ = refl , refl
or-R false true false false _ () _
or-R false false true true () _ _
or-R false false true false () _ _
or-R false false false true () _ _
or-R false false false false () _ _

imp-E : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  snd (comb (λ a b → not a || b) (a , b) (c , d)) ≡ false → (a ≡ false) ⊎ (d ≡ false)
imp-E true true true true _ _ ()
imp-E true true true false _ _ _ = inr refl
imp-E true true false true _ _ ()
imp-E true true false false _ () _
imp-E true false true true _ _ ()
imp-E true false true false _ _ _ = inr refl
imp-E true false false true _ _ ()
imp-E true false false false _ () _
imp-E false true true true _ _ _ = inl refl
imp-E false true true false _ _ _ = inl refl
imp-E false true false true _ _ _ = inl refl
imp-E false true false false _ () _
imp-E false false true true () _ _
imp-E false false true false () _ _
imp-E false false false true () _ _
imp-E false false false false () _ _

imp-R : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  fst (comb (λ a b → not a || b) (a , b) (c , d)) ≡ false → (b ≡ false) × (c ≡ false)
imp-R true true true true _ _ ()
imp-R true true true false _ _ ()
imp-R true true false true _ _ ()
imp-R true true false false _ () _
imp-R true false true true _ _ ()
imp-R true false true false _ _ ()
imp-R true false false true _ _ _ = refl , refl
imp-R true false false false _ () _
imp-R false true true true _ _ ()
imp-R false true true false _ _ ()
imp-R false true false true _ _ ()
imp-R false true false false _ () _
imp-R false false true true () _ _
imp-R false false true false () _ _
imp-R false false false true () _ _
imp-R false false false false () _ _

xor-E : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  snd (comb _!=B_ (a , b) (c , d)) ≡ false → ((b ≡ false) × (c ≡ false)) ⊎ ((a ≡ false) × (d ≡ false))
xor-E true true true true _ _ ()
xor-E true true true false _ _ ()
xor-E true true false true _ _ ()
xor-E true true false false _ () _
xor-E true false true true _ _ ()
xor-E true false true false _ _ ()
xor-E true false false true _ _ _ = inl (refl , refl)
xor-E true false false false _ () _
xor-E false true true true _ _ ()
xor-E false true true false _ _ _ = inr (refl , refl)
xor-E false true false true _ _ ()
xor-E false true false false _ () _
xor-E false false true true () _ _
xor-E false false true false () _ _
xor-E false false false true () _ _
xor-E false false false false () _ _

xor-R : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  fst (comb _!=B_ (a , b) (c , d)) ≡ false → ((b ≡ false) × (d ≡ false)) ⊎ ((a ≡ false) × (c ≡ false))
xor-R true true true true _ _ ()
xor-R true true true false _ _ ()
xor-R true true false true _ _ ()
xor-R true true false false _ () _
xor-R true false true true _ _ ()
xor-R true false true false _ _ _ = inl (refl , refl)
xor-R true false false true _ _ ()
xor-R true false false false _ () _
xor-R false true true true _ _ ()
xor-R false true true false _ _ ()
xor-R false true false true _ _ _ = inr (refl , refl)
xor-R false true false false _ () _
xor-R false false true true () _ _
xor-R false false true false () _ _
xor-R false false false true () _ _
xor-R false false false false () _ _

xnor-E : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  snd (comb _==B_ (a , b) (c , d)) ≡ false → ((b ≡ false) × (d ≡ false)) ⊎ ((a ≡ false) × (c ≡ false))
xnor-E true true true true _ _ ()
xnor-E true true true false _ _ ()
xnor-E true true false true _ _ ()
xnor-E true true false false _ () _
xnor-E true false true true _ _ ()
xnor-E true false true false _ _ _ = inl (refl , refl)
xnor-E true false false true _ _ ()
xnor-E true false false false _ () _
xnor-E false true true true _ _ ()
xnor-E false true true false _ _ ()
xnor-E false true false true _ _ _ = inr (refl , refl)
xnor-E false true false false _ () _
xnor-E false false true true () _ _
xnor-E false false true false () _ _
xnor-E false false false true () _ _
xnor-E false false false false () _ _

xnor-R : (a b c d : Bool) → (a || b) ≡ true → (c || d) ≡ true →
  fst (comb _==B_ (a , b) (c , d)) ≡ false → ((b ≡ false) × (c ≡ false)) ⊎ ((a ≡ false) × (d ≡ false))
xnor-R true true true true _ _ ()
xnor-R true true true false _ _ ()
xnor-R true true false true _ _ ()
xnor-R true true false false _ () _
xnor-R true false true true _ _ ()
xnor-R true false true false _ _ ()
xnor-R true false false true _ _ _ = inl (refl , refl)
xnor-R true false false false _ () _
xnor-R false true true true _ _ ()
xnor-R false true true false _ _ _ = inr (refl , refl)
xnor-R false true false true _ _ ()
xnor-R false true false false _ () _
xnor-R false false true true () _ _
xnor-R false false true false () _ _
xnor-R false false false true () _ _
xnor-R false false false false () _ _

or-swap : (a b : Bool) → (a || b) ≡ true → (b || a) ≡ true
or-swap true true _ = refl
or-swap true false _ = refl
or-swap false true _ = refl
or-swap false false ()

atom-ne : (x : V) → (fst (atomR x) || snd (atomR x)) ≡ true
atom-ne T = refl
atom-ne F = refl
atom-ne Z = refl

atom-E : (x : V) → snd (atomR x) ≡ false → x ≡ T
atom-E T _ = refl
atom-E F ()
atom-E Z ()

atom-R : (x : V) → fst (atomR x) ≡ false → x ≡ F
atom-R T ()
atom-R F _ = refl
atom-R Z ()

case⊎ : {X Y C : Set} → X ⊎ Y → (X → C) → (Y → C) → C
case⊎ (inl x) f g = f x
case⊎ (inr y) f g = g y

module Bridge {A : Set} (L : NLat A) where
  open NLat L

  -- the lattice reading of a kernel formula
  qe : (ℕ → A) → Fm → A
  qe val (atom n) = val n
  qe val top = tp
  qe val bot = bt
  qe val (neg φ) = ng (qe val φ)
  qe val (conj φ ψ) = meet (qe val φ) (qe val ψ)
  qe val (disj φ ψ) = join (qe val φ) (qe val ψ)
  qe val (imp φ ψ) = join (ng (qe val φ)) (qe val ψ)
  qe val (xor φ ψ) = join (meet (qe val φ) (ng (qe val ψ))) (meet (ng (qe val φ)) (qe val ψ))
  qe val (xnor φ ψ) = join (meet (qe val φ) (qe val ψ)) (meet (ng (qe val φ)) (ng (qe val ψ)))

  -- order facts
  nn : {s x : A} → s ≤ x → s ≤ ng (ng x)
  nn h = le-trans h (le-nn _)

  neg-meet-l : {s x y : A} → s ≤ ng x → s ≤ ng (meet x y)
  neg-meet-l hx = le-trans hx (anti (meet-le-l _ _))

  neg-meet-r : {s x y : A} → s ≤ ng y → s ≤ ng (meet x y)
  neg-meet-r hy = le-trans hy (anti (meet-le-r _ _))

  -- the one step that is not immediate: two refuted disjuncts refute the disjunction
  neg-join : {s x y : A} → s ≤ ng x → s ≤ ng y → s ≤ ng (join x y)
  neg-join {s} {x} {y} hx hy = le-trans (le-meet hx hy) (le-trans (le-nn _) (anti (join-le ux uy)))
    where
      ux : x ≤ ng (meet (ng x) (ng y))
      ux = le-trans (le-nn x) (anti (meet-le-l _ _))
      uy : y ≤ ng (meet (ng x) (ng y))
      uy = le-trans (le-nn y) (anti (meet-le-r _ _))

  -- what is established agrees with the state: T lies above it, F has its negation above it, Z is free
  Agrees : A → (ℕ → V) → (ℕ → A) → Set
  Agrees s v val = (n : ℕ) → (v n ≡ T → s ≤ val n) × (v n ≡ F → s ≤ ng (val n))

  -- the invariant: a value is reachable; not-false-reachable puts the element above the state; not-true-reachable
  -- puts its negation above the state
  Inv : A → Pair → A → Set
  Inv s p x = ((fst p || snd p) ≡ true) × ((snd p ≡ false → s ≤ x) × (fst p ≡ false → s ≤ ng x))

  step-neg : {s x : A} (p : Pair) → Inv s p x → Inv s (snd p , fst p) (ng x)
  step-neg p (n , e , r) = or-swap (fst p) (snd p) n , r , (λ k → nn (e k))

  step-conj : {s x y : A} (p q : Pair) → Inv s p x → Inv s q y → Inv s (comb _&&_ p q) (meet x y)
  step-conj p q (n1 , e1 , r1) (n2 , e2 , r2) =
    and-ne (fst p) (snd p) (fst q) (snd q) n1 n2 ,
    (λ k → le-meet (e1 (fst (and-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)))
                   (e2 (snd (and-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)))) ,
    (λ k → case⊎ (and-R (fst p) (snd p) (fst q) (snd q) n1 n2 k) (λ a → neg-meet-l (r1 a)) (λ a → neg-meet-r (r2 a)))

  step-disj : {s x y : A} (p q : Pair) → Inv s p x → Inv s q y → Inv s (comb _||_ p q) (join x y)
  step-disj p q (n1 , e1 , r1) (n2 , e2 , r2) =
    or-ne (fst p) (snd p) (fst q) (snd q) n1 n2 ,
    (λ k → case⊎ (or-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → le-trans (e1 a) (le-join-l _ _)) (λ a → le-trans (e2 a) (le-join-r _ _))) ,
    (λ k → neg-join (r1 (fst (or-R (fst p) (snd p) (fst q) (snd q) n1 n2 k)))
                    (r2 (snd (or-R (fst p) (snd p) (fst q) (snd q) n1 n2 k))))

  step-imp : {s x y : A} (p q : Pair) → Inv s p x → Inv s q y → Inv s (comb (λ a b → not a || b) p q) (join (ng x) y)
  step-imp p q (n1 , e1 , r1) (n2 , e2 , r2) =
    imp-ne (fst p) (snd p) (fst q) (snd q) n1 n2 ,
    (λ k → case⊎ (imp-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → le-trans (r1 a) (le-join-l _ _)) (λ a → le-trans (e2 a) (le-join-r _ _))) ,
    (λ k → neg-join (nn (e1 (fst (imp-R (fst p) (snd p) (fst q) (snd q) n1 n2 k))))
                    (r2 (snd (imp-R (fst p) (snd p) (fst q) (snd q) n1 n2 k))))

  step-xor : {s x y : A} (p q : Pair) → Inv s p x → Inv s q y →
    Inv s (comb _!=B_ p q) (join (meet x (ng y)) (meet (ng x) y))
  step-xor p q (n1 , e1 , r1) (n2 , e2 , r2) =
    xor-ne (fst p) (snd p) (fst q) (snd q) n1 n2 ,
    (λ k → case⊎ (xor-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → le-trans (le-meet (e1 (fst a)) (r2 (snd a))) (le-join-l _ _))
                 (λ a → le-trans (le-meet (r1 (fst a)) (e2 (snd a))) (le-join-r _ _))) ,
    (λ k → case⊎ (xor-R (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → neg-join (neg-meet-r (nn (e2 (snd a)))) (neg-meet-l (nn (e1 (fst a)))))
                 (λ a → neg-join (neg-meet-l (r1 (fst a))) (neg-meet-r (r2 (snd a)))))

  step-xnor : {s x y : A} (p q : Pair) → Inv s p x → Inv s q y →
    Inv s (comb _==B_ p q) (join (meet x y) (meet (ng x) (ng y)))
  step-xnor p q (n1 , e1 , r1) (n2 , e2 , r2) =
    xnor-ne (fst p) (snd p) (fst q) (snd q) n1 n2 ,
    (λ k → case⊎ (xnor-E (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → le-trans (le-meet (e1 (fst a)) (e2 (snd a))) (le-join-l _ _))
                 (λ a → le-trans (le-meet (r1 (fst a)) (r2 (snd a))) (le-join-r _ _))) ,
    (λ k → case⊎ (xnor-R (fst p) (snd p) (fst q) (snd q) n1 n2 k)
                 (λ a → neg-join (neg-meet-r (r2 (snd a))) (neg-meet-l (nn (e1 (fst a)))))
                 (λ a → neg-join (neg-meet-l (r1 (fst a))) (neg-meet-r (nn (e2 (snd a))))))

  inv : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (φ : Fm) → Inv s (rd v φ) (qe val φ)
  inv s v val h (atom n) = atom-ne (v n) , (λ e → fst (h n) (atom-E (v n) e)) , (λ e → snd (h n) (atom-R (v n) e))
  inv s v val h top = refl , (λ _ → le-top s) , (λ ())
  inv s v val h bot = refl , (λ ()) , (λ _ → le-neg-bot s)
  inv s v val h (neg φ) = step-neg (rd v φ) (inv s v val h φ)
  inv s v val h (conj φ ψ) = step-conj (rd v φ) (rd v ψ) (inv s v val h φ) (inv s v val h ψ)
  inv s v val h (disj φ ψ) = step-disj (rd v φ) (rd v ψ) (inv s v val h φ) (inv s v val h ψ)
  inv s v val h (imp φ ψ) = step-imp (rd v φ) (rd v ψ) (inv s v val h φ) (inv s v val h ψ)
  inv s v val h (xor φ ψ) = step-xor (rd v φ) (rd v ψ) (inv s v val h φ) (inv s v val h ψ)
  inv s v val h (xnor φ ψ) = step-xnor (rd v φ) (rd v ψ) (inv s v val h φ) (inv s v val h ψ)

  -- the marking agrees with the state ON THE ATOMS OF THE FORMULA (other atoms are not looked at)
  AgreesOn : A → (ℕ → V) → (ℕ → A) → Fm → Set
  AgreesOn s v val (atom n) = (v n ≡ T → s ≤ val n) × (v n ≡ F → s ≤ ng (val n))
  AgreesOn s v val top = ⊤
  AgreesOn s v val bot = ⊤
  AgreesOn s v val (neg φ) = AgreesOn s v val φ
  AgreesOn s v val (conj φ ψ) = AgreesOn s v val φ × AgreesOn s v val ψ
  AgreesOn s v val (disj φ ψ) = AgreesOn s v val φ × AgreesOn s v val ψ
  AgreesOn s v val (imp φ ψ) = AgreesOn s v val φ × AgreesOn s v val ψ
  AgreesOn s v val (xor φ ψ) = AgreesOn s v val φ × AgreesOn s v val ψ
  AgreesOn s v val (xnor φ ψ) = AgreesOn s v val φ × AgreesOn s v val ψ

  agrees-on-of : {s : A} {v : ℕ → V} {val : ℕ → A} → Agrees s v val → (φ : Fm) → AgreesOn s v val φ
  agrees-on-of h (atom n) = h n
  agrees-on-of h top = tt
  agrees-on-of h bot = tt
  agrees-on-of h (neg φ) = agrees-on-of h φ
  agrees-on-of h (conj φ ψ) = agrees-on-of h φ , agrees-on-of h ψ
  agrees-on-of h (disj φ ψ) = agrees-on-of h φ , agrees-on-of h ψ
  agrees-on-of h (imp φ ψ) = agrees-on-of h φ , agrees-on-of h ψ
  agrees-on-of h (xor φ ψ) = agrees-on-of h φ , agrees-on-of h ψ
  agrees-on-of h (xnor φ ψ) = agrees-on-of h φ , agrees-on-of h ψ

  inv-on : (s : A) (v : ℕ → V) (val : ℕ → A) (φ : Fm) → AgreesOn s v val φ → Inv s (rd v φ) (qe val φ)
  inv-on s v val (atom n) h = atom-ne (v n) , (λ e → fst h (atom-E (v n) e)) , (λ e → snd h (atom-R (v n) e))
  inv-on s v val top h = refl , (λ _ → le-top s) , (λ ())
  inv-on s v val bot h = refl , (λ ()) , (λ _ → le-neg-bot s)
  inv-on s v val (neg φ) h = step-neg (rd v φ) (inv-on s v val φ h)
  inv-on s v val (conj φ ψ) h = step-conj (rd v φ) (rd v ψ) (inv-on s v val φ (fst h)) (inv-on s v val ψ (snd h))
  inv-on s v val (disj φ ψ) h = step-disj (rd v φ) (rd v ψ) (inv-on s v val φ (fst h)) (inv-on s v val ψ (snd h))
  inv-on s v val (imp φ ψ) h = step-imp (rd v φ) (rd v ψ) (inv-on s v val φ (fst h)) (inv-on s v val ψ (snd h))
  inv-on s v val (xor φ ψ) h = step-xor (rd v φ) (rd v ψ) (inv-on s v val φ (fst h)) (inv-on s v val ψ (snd h))
  inv-on s v val (xnor φ ψ) h = step-xnor (rd v φ) (rd v ψ) (inv-on s v val φ (fst h)) (inv-on s v val ψ (snd h))

  -- QZ 3a and 3b, looking only at the atoms of the formula.
  earned-sound-on : (s : A) (v : ℕ → V) (val : ℕ → A) (φ : Fm) → AgreesOn s v val φ → earnedR v φ → s ≤ qe val φ
  earned-sound-on s v val φ h e = fst (snd (inv-on s v val φ h)) e

  refuted-sound-on : (s : A) (v : ℕ → V) (val : ℕ → A) (φ : Fm) → AgreesOn s v val φ → refutedR v φ → s ≤ ng (qe val φ)
  refuted-sound-on s v val φ h r = snd (snd (inv-on s v val φ h)) r

  -- QZ 3a. What the kernel calls EARNED lies above the state.
  earned-sound : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (φ : Fm) → earnedR v φ → s ≤ qe val φ
  earned-sound s v val h φ e = fst (snd (inv s v val h φ)) e

  -- QZ 3b. What the kernel calls REFUTED has its negation above the state.
  refuted-sound : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (φ : Fm) → refutedR v φ → s ≤ ng (qe val φ)
  refuted-sound s v val h φ r = snd (snd (inv s v val h φ)) r
