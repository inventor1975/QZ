{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.AFA — Anti-Foundation as a near-free theorem: every graph has a decoration (by definition), unique
-- up to ≈ (an exhibited bisimulation). Twin of ../VR/VRCycle/VR/SetsOp/AFA.lean.
-- With Foundation as the predicate IsGrounded, OpSet holds ZFC-mode and ZFA-mode on one carrier.
-- Agda: Lean's bisimulation R a w := (d v).child a ≈ d w is SMALL here (≈ is coinductive), so it is used as is.
module VR.Sets.Op.AFA where

open import Prelude.Level
open import VR.Sets.Op.Pointed
open import VR.Sets.Op.Closure

-- The canonical decoration: the vertex v decorated by the graph repointed at v.
decorate : {ℓ : Level} {W : Set ℓ} → (W → W → Set ℓ) → W → OpSet ℓ
decorate {W = W} R v = opset W R v

-- d decorates (W, R): the members of d v are exactly the d w with R w v.
IsDecoration : {ℓ : Level} {W : Set ℓ} → (W → W → Set ℓ) → (W → OpSet ℓ) → Set (lsuc ℓ)
IsDecoration {ℓ} {W} R d = (v : W) (z : OpSet ℓ) → Mem z (d v) ↔ℓ Σℓ W (λ w → R w v ×ℓ Equiv z (d w))

-- Membership in a repointed graph, definitionally.
mem-child : {a b : Level} {x : OpSet a} (u : V x) (z : OpSet b) → Mem z (child x u) ↔ℓ Σℓ (V x) (λ u' → E x u' u ×ℓ Equiv z (child x u'))
mem-child u z = mk↔ℓ (λ h → h) (λ h → h)

-- AFA existence: by definition.
decorate-isDecoration : {ℓ : Level} {W : Set ℓ} (R : W → W → Set ℓ) → IsDecoration R (decorate R)
decorate-isDecoration R v z = mk↔ℓ (λ h → h) (λ h → h)

-- Any decoration is pointwise ≈ to the canonical one; the bisimulation is exhibited.
decoration-equiv-decorate : {ℓ : Level} {W : Set ℓ} {R : W → W → Set ℓ} {d : W → OpSet ℓ} → IsDecoration R d → (v : W) →
  Equiv (d v) (decorate R v)
decoration-equiv-decorate {W = W} {R} {d} hd v = bisim-of-rel {x = d v} {decorate R v} {R = Rel} hR (equiv-refl (d v))
  where
  Rel : V (d v) → W → Set _
  Rel a w = Equiv (child (d v) a) (d w)
  hR : IsBisim (d v) (decorate R v) Rel
  hR a w hRel = fw , bw
    where
    fw : (a' : V (d v)) → E (d v) a' a → Σℓ W (λ w' → R w' w ×ℓ Rel a' w')
    fw a' ha' = to (hd w (child (d v) a')) (mem-congr hRel (a' , ha' , equiv-refl (child (d v) a')))
    bw : (w' : W) → R w' w → Σℓ (V (d v)) (λ a' → E (d v) a' a ×ℓ Rel a' w')
    bw w' hw' with mem-congr (equiv-symm hRel) (from (hd w (d w')) (w' , hw' , equiv-refl (d w')))
    ... | a' , ha' , heq = a' , ha' , equiv-symm heq

-- AFA uniqueness: two decorations of one graph are pointwise ≈.
decoration-unique : {ℓ : Level} {W : Set ℓ} {R : W → W → Set ℓ} {d d' : W → OpSet ℓ} →
  IsDecoration R d → IsDecoration R d' → (v : W) → Equiv (d v) (d' v)
decoration-unique hd hd' v = equiv-trans (decoration-equiv-decorate hd v) (equiv-symm (decoration-equiv-decorate hd' v))

-- ANTI-FOUNDATION ON OpSet: every graph has a decoration, unique up to ≈. A theorem, not an axiom.
afa : {ℓ : Level} {W : Set ℓ} (R : W → W → Set ℓ) →
  Σℓ (W → OpSet ℓ) (λ d → IsDecoration R d ×ℓ ((d' : W → OpSet ℓ) → IsDecoration R d' → (v : W) → Equiv (d v) (d' v)))
afa R = decorate R , decorate-isDecoration R , (λ d' hd' v → equiv-symm (decoration-equiv-decorate hd' v))
