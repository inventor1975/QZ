-- VR.Sets.Naive.Ground — Stage N2: the GROUNDED register, Kripke's least fixed point as an inductive predicate.
-- Twin of ../VR/VRCycle/VR/SetsNaive/Ground.lean. Val b φ: "φ is grounded with value b" — the least fixed point of
-- the strong-Kleene jump (the LAZY register of ZTL). A universal is earned by a RULE (allT takes a function over
-- every closed term), never by a survey. Grounded neither way = a quarantine cell, the input mark Z.
-- Agda: the Lean proofs via "φ ≠ mem R R" become direct structural recursions on Val (no constructor disequalities).
module VR.Sets.Naive.Ground where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax

-- The strong-Kleene jump: one step of evaluation over an assignment P.
Jump : (Bool → Fm → Set) → Bool → Fm → Set
Jump P true top = ⊤
Jump P false top = ⊥
Jump P true (mem a (abs φ)) = P true (inst φ a)
Jump P false (mem a (abs φ)) = P false (inst φ a)
Jump P true (mem _ (var _)) = ⊥
Jump P false (mem _ (var _)) = ⊥
Jump P true (neg φ) = P false φ
Jump P false (neg φ) = P true φ
Jump P true (and φ ψ) = P true φ × P true ψ
Jump P false (and φ ψ) = P false φ ⊎ P false ψ
Jump P true (all φ) = (c : Tm) → Cl c → P true (inst φ c)
Jump P false (all φ) = Σ Tm (λ c → Cl c × P false (inst φ c))

-- The grounded register: the least fixed point of Jump.
data Val : Bool → Fm → Set where
  top : Val true top
  memT : {a : Tm} {φ : Fm} → Val true (inst φ a) → Val true (mem a (abs φ))
  memF : {a : Tm} {φ : Fm} → Val false (inst φ a) → Val false (mem a (abs φ))
  negT : {φ : Fm} → Val false φ → Val true (neg φ)
  negF : {φ : Fm} → Val true φ → Val false (neg φ)
  andT : {φ ψ : Fm} → Val true φ → Val true ψ → Val true (and φ ψ)
  andFl : {φ ψ : Fm} → Val false φ → Val false (and φ ψ)
  andFr : {φ ψ : Fm} → Val false ψ → Val false (and φ ψ)
  allT : {φ : Fm} → ((c : Tm) → Cl c → Val true (inst φ c)) → Val true (all φ)
  allF : {φ : Fm} (c : Tm) → Cl c → Val false (inst φ c) → Val false (all φ)

fix-to : {b : Bool} {φ : Fm} → Val b φ → Jump Val b φ
fix-to top = tt
fix-to (memT h) = h
fix-to (memF h) = h
fix-to (negT h) = h
fix-to (negF h) = h
fix-to (andT h1 h2) = h1 , h2
fix-to (andFl h) = inl h
fix-to (andFr h) = inr h
fix-to (allT f) = f
fix-to (allF c hc h) = c , hc , h

fix-from : (b : Bool) (φ : Fm) → Jump Val b φ → Val b φ
fix-from true top _ = top
fix-from false top ()
fix-from true (mem a (abs φ)) h = memT h
fix-from false (mem a (abs φ)) h = memF h
fix-from true (mem _ (var _)) ()
fix-from false (mem _ (var _)) ()
fix-from true (neg φ) h = negT h
fix-from false (neg φ) h = negF h
fix-from true (and φ ψ) (h1 , h2) = andT h1 h2
fix-from false (and φ ψ) (inl h) = andFl h
fix-from false (and φ ψ) (inr h) = andFr h
fix-from true (all φ) f = allT f
fix-from false (all φ) (c , hc , h) = allF c hc h

-- Val is a fixed point of the jump …
val-fix : (b : Bool) (φ : Fm) → Val b φ ↔ Jump Val b φ
val-fix b φ = mk↔ fix-to (fix-from b φ)

-- … and the LEAST one: it lies below every assignment closed under the jump.
val-least : (P : Bool → Fm → Set) → ((b : Bool) (φ : Fm) → Jump P b φ → P b φ) → {b : Bool} {φ : Fm} → Val b φ → P b φ
val-least P hP top = hP true top tt
val-least P hP (memT h) = hP _ _ (val-least P hP h)
val-least P hP (memF h) = hP _ _ (val-least P hP h)
val-least P hP (negT h) = hP _ _ (val-least P hP h)
val-least P hP (negF h) = hP _ _ (val-least P hP h)
val-least P hP (andT h1 h2) = hP _ _ (val-least P hP h1 , val-least P hP h2)
val-least P hP (andFl h) = hP _ _ (inl (val-least P hP h))
val-least P hP (andFr h) = hP _ _ (inr (val-least P hP h))
val-least P hP (allT f) = hP _ _ (λ c hc → val-least P hP (f c hc))
val-least P hP (allF c hc h) = hP _ _ (c , hc , val-least P hP h)

-- CONSISTENCY of the clean part: nothing is grounded both T and F.
consistent : {b : Bool} {φ : Fm} → Val b φ → Val (not b) φ → ⊥
consistent top ()
consistent (memT h) (memF h') = consistent h h'
consistent (memF h) (memT h') = consistent h h'
consistent (negT h) (negF h') = consistent h h'
consistent (negF h) (negT h') = consistent h h'
consistent (andT h1 h2) (andFl h') = consistent h1 h'
consistent (andT h1 h2) (andFr h') = consistent h2 h'
consistent (andFl h) (andT h' _) = consistent h h'
consistent (andFr h) (andT _ h') = consistent h h'
consistent (allT f) (allF c hc h') = consistent (f c hc) h'
consistent (allF c hc h) (allT f) = consistent h (f c hc)

-- NAIVE COMPREHENSION IS A LAW IN EVERY CELL: a ∈ {x : φ} has exactly the status of φ(a).
comprehension : (b : Bool) (a : Tm) (φ : Fm) → Val b (mem a (abs φ)) ↔ Val b (inst φ a)
comprehension true a φ = val-fix true (mem a (abs φ))
comprehension false a φ = val-fix false (mem a (abs φ))

val-neg : (b : Bool) (φ : Fm) → Val b (neg φ) ↔ Val (not b) φ
val-neg true φ = val-fix true (neg φ)
val-neg false φ = val-fix false (neg φ)

-- The excluded middle is earned EXACTLY in the clean cells …
em-iff : (φ : Fm) → Val true (em φ) ↔ (Val true φ ⊎ Val false φ)
em-iff φ = mk↔ f g
  where
  f : Val true (em φ) → Val true φ ⊎ Val false φ
  f (negT (andFl (negF h))) = inl h
  f (negT (andFr (negF (negT h)))) = inr h
  g : Val true φ ⊎ Val false φ → Val true (em φ)
  g (inl h) = negT (andFl (negF h))
  g (inr h) = negT (andFr (negF (negT h)))

-- … and refuted in none: the dirty parameter withholds, it does not contradict.
em-never-false : (φ : Fm) → ¬ Val false (em φ)
em-never-false φ (negF (andT (negT h1) (negT (negF h2)))) = consistent h2 h1

-- Russell: R∈R is grounded neither way.
russell-quarantine : (b : Bool) → ¬ Val b (mem R R)
russell-quarantine true (memT (negT h)) = russell-quarantine false h
russell-quarantine false (memF (negF h)) = russell-quarantine true h

-- The truth-teller: S∈S is grounded neither way.
S-quarantine : (b : Bool) → ¬ Val b (mem S S)
S-quarantine true (memT h) = S-quarantine true h
S-quarantine false (memF h) = S-quarantine false h

-- Russell works as a set for everyone but himself: V ∈ R is earned FALSE.
V-mem-V : Val true (mem VSet VSet)
V-mem-V = memT top

V-not-mem-R : Val false (mem VSet R)
V-not-mem-R = memF (negF V-mem-V)

-- "Everything is in V": a universal over the infinite universe, earned by a rule.
all-in-V : Val true (all (mem x0 VSet))
all-in-V = allT (λ _ _ → memT top)
