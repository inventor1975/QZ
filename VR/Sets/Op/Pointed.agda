{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Pointed — VR-Sets, Brouwer edition: the operational set universe (a set = a pointed graph, a
-- revealing functionality). Twin of ../VR/VRCycle/VR/SetsOp/Pointed.lean.
--
-- THE AGDA DIFFERENCE (a finding, not a cosmetic change). Lean's identity is
--     Equiv x y := ∃ R : x.V → y.V → Prop, R x.pt y.pt ∧ IsBisim x y R
-- — an existential over ALL relations, still a Prop because Lean's Prop is impredicative. In Agda that
-- quantifier climbs a universe (Equiv : Set (lsuc ℓ)), and then strong extensionality (Extensionality.agda)
-- cannot even be stated at one level: its bisimulation quotes Equiv itself. So identity here is the
-- GREATEST bisimulation, given directly as a COINDUCTIVE type (Bisim) — the same relation (bisim-of-rel /
-- rel-of-bisim below prove it: any bisimulation of any level is contained in Bisim, and Bisim is one),
-- but it stays in the universe of the sets. Coinduction by copatterns, --guardedness (allowed by --safe).
-- Identity remains a RELATION (a setoid): no quotient, as in Lean — doing, not being.
--
-- ZFC and ZFA are not axioms here: grounded (well-founded at the point) is a PREDICATE, IsGrounded.
module VR.Sets.Op.Pointed where

open import Prelude.Level

-- An operational set: vertices V, E a b "querying the functionality at b reveals a as a member", the point pt.
record OpSet (ℓ : Level) : Set (lsuc ℓ) where
  constructor opset
  field
    V : Set ℓ
    E : V → V → Set ℓ
    pt : V
open OpSet public

-- The member at vertex a: the same graph repointed at a.
child : {ℓ : Level} (x : OpSet ℓ) → V x → OpSet ℓ
child x a = opset (V x) (E x) a

------------------------------------------------------------------------
-- §1. Bisimulation = operational identity (no quotient)

-- Lean's notion: R is a bisimulation between x and y.
IsBisim : {a b r : Level} (x : OpSet a) (y : OpSet b) → (V x → V y → Set r) → Set (a ⊔ b ⊔ r)
IsBisim x y R = (u : V x) (v : V y) → R u v →
  ((u' : V x) → E x u' u → Σℓ (V y) (λ v' → E y v' v ×ℓ R u' v')) ×ℓ
  ((v' : V y) → E y v' v → Σℓ (V x) (λ u' → E x u' u ×ℓ R u' v'))

-- The greatest bisimulation, coinductively: related vertices reveal matching members both ways, forever.
record Bisim {a b : Level} (x : OpSet a) (y : OpSet b) (u : V x) (v : V y) : Set (a ⊔ b) where
  coinductive
  field
    fwd : (u' : V x) → E x u' u → Σℓ (V y) (λ v' → E y v' v ×ℓ Bisim x y u' v')
    bwd : (v' : V y) → E y v' v → Σℓ (V x) (λ u' → E x u' u ×ℓ Bisim x y u' v')
open Bisim public

-- Operational identity x ≈ y.
Equiv : {a b : Level} → OpSet a → OpSet b → Set (a ⊔ b)
Equiv x y = Bisim x y (pt x) (pt y)

-- Every bisimulation, of ANY level, is contained in Bisim (coiteration).
bisim-of-rel : {a b r : Level} {x : OpSet a} {y : OpSet b} {R : V x → V y → Set r} → IsBisim x y R →
  {u : V x} {v : V y} → R u v → Bisim x y u v
fwd (bisim-of-rel {R = R} hR {u} {v} r) u' e with fst (hR u v r) u' e
... | v' , e' , r' = v' , e' , bisim-of-rel hR r'
bwd (bisim-of-rel {R = R} hR {u} {v} r) v' e with snd (hR u v r) v' e
... | u' , e' , r' = u' , e' , bisim-of-rel hR r'

-- Bisim is itself a bisimulation.
rel-of-bisim : {a b : Level} (x : OpSet a) (y : OpSet b) → IsBisim x y (Bisim x y)
rel-of-bisim x y u v h = fwd h , bwd h

-- So Equiv is exactly Lean's ∃-of-a-bisimulation (with the relation one level up — the visible lift).
equiv-iff-rel : {a b : Level} (x : OpSet a) (y : OpSet b) →
  Equiv x y ↔ℓ Σℓ (V x → V y → Set (a ⊔ b)) (λ R → R (pt x) (pt y) ×ℓ IsBisim x y R)
equiv-iff-rel x y = mk↔ℓ (λ h → Bisim x y , h , rel-of-bisim x y) (λ { (R , r , hR) → bisim-of-rel hR r })

bisim-refl : {ℓ : Level} (x : OpSet ℓ) (u : V x) → Bisim x x u u
fwd (bisim-refl x u) u' e = u' , e , bisim-refl x u'
bwd (bisim-refl x u) v' e = v' , e , bisim-refl x v'

bisim-symm : {a b : Level} {x : OpSet a} {y : OpSet b} {u : V x} {v : V y} → Bisim x y u v → Bisim y x v u
fwd (bisim-symm h) v' e with bwd h v' e
... | u' , e' , h' = u' , e' , bisim-symm h'
bwd (bisim-symm h) u' e with fwd h u' e
... | v' , e' , h' = v' , e' , bisim-symm h'

bisim-trans : {a b c : Level} {x : OpSet a} {y : OpSet b} {z : OpSet c} {u : V x} {v : V y} {w : V z} →
  Bisim x y u v → Bisim y z v w → Bisim x z u w
fwd (bisim-trans h k) u' e with fwd h u' e
... | v' , e' , h' with fwd k v' e'
...   | w' , e'' , k' = w' , e'' , bisim-trans h' k'
bwd (bisim-trans h k) w' e with bwd k w' e
... | v' , e' , k' with bwd h v' e'
...   | u' , e'' , h' = u' , e'' , bisim-trans h' k'

-- Bisim reads only V and E, never pt: repointing both sides keeps it (child (child x p) q = child x q, and
-- child x (pt x) = x by η). Lean gets this for free because its R is a relation on vertices; here Bisim is
-- indexed by the whole pointed graph, so the conversion is a (trivial, corecursive) lemma.
repoint : {a b : Level} {x : OpSet a} {y : OpSet b} {u : V x} {v : V y} (p : V x) (q : V y) →
  Bisim x y u v → Bisim (child x p) (child y q) u v
fwd (repoint p q h) u' e with fwd h u' e
... | v' , e' , h' = v' , e' , repoint p q h'
bwd (repoint p q h) v' e with bwd h v' e
... | u' , e' , h' = u' , e' , repoint p q h'

equiv-refl : {ℓ : Level} (x : OpSet ℓ) → Equiv x x
equiv-refl x = bisim-refl x (pt x)

equiv-symm : {a b : Level} {x : OpSet a} {y : OpSet b} → Equiv x y → Equiv y x
equiv-symm = bisim-symm

equiv-trans : {a b c : Level} {x : OpSet a} {y : OpSet b} {z : OpSet c} → Equiv x y → Equiv y z → Equiv x z
equiv-trans = bisim-trans

------------------------------------------------------------------------
-- §2. Membership: some member-vertex of y is operationally identical to z.

Mem : {a b : Level} → OpSet a → OpSet b → Set (a ⊔ b)
Mem z y = Σℓ (V y) (λ u → E y u (pt y) ×ℓ Equiv z (child y u))

------------------------------------------------------------------------
-- §3. ∅ and the Quine atom — both native, told apart by a PREDICATE

empty : {ℓ : Level} → OpSet ℓ
empty = opset ⊤ℓ (λ _ _ → ⊥ℓ) ttℓ

not-mem-empty : {a ℓ : Level} (x : OpSet a) → ¬ℓ (Mem x (empty {ℓ}))
not-mem-empty x (_ , () , _)

-- Foundation is a predicate, not an axiom: x is grounded iff its point is accessible under the reveal relation.
IsGrounded : {ℓ : Level} → OpSet ℓ → Set ℓ
IsGrounded x = Acc (E x) (pt x)

empty-isGrounded : {ℓ : Level} → IsGrounded (empty {ℓ})
empty-isGrounded = acc (λ _ ())

-- The Quine atom A = {A}: one vertex revealing itself. ZFA-like, not grounded; no Anti-Foundation axiom.
quine : {ℓ : Level} → OpSet ℓ
quine = opset ⊤ℓ (λ _ _ → ⊤ℓ) ttℓ

quine-self-mem : {ℓ : Level} → Mem (quine {ℓ}) (quine {ℓ})
quine-self-mem = ttℓ , ttℓ , equiv-refl quine

quine-not-grounded : {ℓ : Level} → ¬ℓ (IsGrounded (quine {ℓ}))
quine-not-grounded {ℓ} h = key ttℓ h
  where
  key : (u : ⊤ℓ {ℓ}) → Acc (λ (_ _ : ⊤ℓ {ℓ}) → ⊤ℓ {ℓ}) u → ⊥ℓ {ℓ}
  key u (acc f) = key ttℓ (f ttℓ ttℓ)
