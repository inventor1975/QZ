{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Residue — Stage N13: the Z of a universal is the RESIDUE (curator's point): F iff a decided
-- counterexample, T iff every instance earned, Z exactly otherwise. The residue verdict RelT ("no decided
-- counterexample", residue named) needs no excluded middle. "A is empty": true outside the residue, and the residue
-- holds D; "1 ∈ 2" outside a residue holding D but not 0, V, 1. Twin of ../VR/VRCycle/VR/SetsNaive/Residue.lean.
module VR.Sets.Naive.Residue where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D)
open import VR.Sets.Naive.Strength using (D-no-value; D-closed)
open import VR.Sets.Naive.Leak using (A; A-no-member; A-dirty-at-D)
open import VR.Sets.Naive.Judge using (A-empty-atom)
open import VR.Sets.Naive.Identity using (fiff; Eqv; E-closed)
open import VR.Sets.Naive.Numerals

Decided : Fm → Set
Decided φ = Val true φ ⊎ Val false φ

-- A universal is refuted iff some decided instance is false …
all-refuted-iff : (φ : Fm) → Val false (all φ) ↔ Σ Tm (λ c → Cl c × Val false (inst φ c))
all-refuted-iff φ = mk↔ (λ { (allF c hc h) → c , hc , h }) (λ { (c , hc , h) → allF c hc h })

-- … earned iff every instance is earned …
all-earned-iff : (φ : Fm) → Val true (all φ) ↔ ((c : Tm) → Cl c → Val true (inst φ c))
all-earned-iff φ = mk↔ (λ { (allT f) → f }) allT

-- … and quarantined exactly when neither: THE Z OF A UNIVERSAL IS THE RESIDUE.
all-quarantine-iff : (φ : Fm) →
  ((¬ Val true (all φ)) × (¬ Val false (all φ))) ↔ ((¬ ((c : Tm) → Cl c → Val true (inst φ c))) × (¬ Σ Tm (λ c → Cl c × Val false (inst φ c))))
all-quarantine-iff φ = mk↔
  (λ { (h1 , h2) → (λ h → h1 (from (all-earned-iff φ) h)) , (λ h → h2 (from (all-refuted-iff φ) h)) })
  (λ { (h1 , h2) → (λ h → h1 (to (all-earned-iff φ) h)) , (λ h → h2 (to (all-refuted-iff φ) h)) })

-- The residue of a universal body: the probes whose instance is undecided.
Residue : Fm → Tm → Set
Residue φ c = Cl c × ¬ Decided (inst φ c)

-- The residue verdict: no decided counterexample.
RelT : Fm → Set
RelT φ = (c : Tm) → Cl c → ¬ Val false (inst φ c)

-- EARNED refines the residue verdict, with an empty residue.
earned-relT : {φ : Fm} → Val true (all φ) → RelT φ × ((c : Tm) → ¬ Residue φ c)
earned-relT (allT f) = (λ c hc hf → consistent (f c hc) hf) , (λ { c (hc , hnd) → hnd (inl (f c hc)) })

-- "A is empty" by the atom: no decided counterexample …
A-empty-relT : RelT (neg (mem x0 A))
A-empty-relT c _ (negF h) = A-no-member c h

-- … and the residue holds the dirty probe D.
D-in-A-residue : Residue (neg (mem x0 A)) D
D-in-A-residue = D-closed , λ { (inl (negT h)) → A-dirty-at-D false h ; (inr (negF h)) → A-dirty-at-D true h }

-- THE OPERATIONAL VERDICT ON "A IS EMPTY": true outside the residue, the residue holds D, the lazy register says Z.
A-empty-residue-verdict : RelT (neg (mem x0 A)) × Residue (neg (mem x0 A)) D × (¬ Val true A-empty-atom) × (¬ Val false A-empty-atom)
A-empty-residue-verdict = A-empty-relT , D-in-A-residue , (λ { (allT f) → snd D-in-A-residue (inl (f D D-closed)) }) ,
  (λ { (allF c hc h) → A-empty-relT c hc h })

------------------------------------------------------------------------
-- "1 ∈ 2" outside the residue

iff-self-of-decided : {p : Fm} → Val true p ⊎ Val false p → Val true (fiff p p)
iff-self-of-decided (inl h) = andT (negT (andFr (negF h))) (negT (andFr (negF h)))
iff-self-of-decided (inr h) = andT (negT (andFl h)) (negT (andFl h))

iff-self-never-false : (p : Fm) → ¬ Val false (fiff p p)
iff-self-never-false p (andFl (negF (andT h1 (negT h2)))) = consistent h1 h2
iff-self-never-false p (andFr (negF (andT h1 (negT h2)))) = consistent h1 h2

-- The body of 1 ≐ 1.
oneSelf : Fm
oneSelf = fiff (mem x0 num1) (mem x0 num1)

oneSelf-relT : RelT oneSelf
oneSelf-relT c _ h = iff-self-never-false _ h

-- D ∈ 1 is quarantined (D ≐ 0 neither earned nor refuted).
D-in-one-quarantine : (v : Bool) → ¬ Val v (mem D num1)
D-in-one-quarantine true (memT (allT f)) with iff-earned-decides (f E E-closed)
... | inl h = D-no-value E true h
... | inr h = D-no-value E false h
D-in-one-quarantine false (memF (allF c _ (andFl (negF (andT h1 _))))) = D-no-value c true h1
D-in-one-quarantine false (memF (allF c _ (andFr (negF (andT _ (negT h2)))))) = D-no-value c false h2

-- The residue of 1 ≐ 1 holds D …
D-in-oneSelf-residue : Residue oneSelf D
D-in-oneSelf-residue = D-closed , g
  where
  g : ¬ Decided (inst oneSelf D)
  g (inl h) with iff-earned-decides h
  ... | inl h' = D-in-one-quarantine true h'
  ... | inr h' = D-in-one-quarantine false h'
  g (inr h) = iff-self-never-false _ h

-- … but NOT 0, V or 1: the verdict is not vacuous.
oneSelf-residue-not-all : (¬ Residue oneSelf num0) × (¬ Residue oneSelf VSet) × (¬ Residue oneSelf num1)
oneSelf-residue-not-all =
  (λ { (_ , h) → h (inl (iff-self-of-decided (inl zero-in-one))) }) ,
  (λ { (_ , h) → h (inl (iff-self-of-decided (inr V-not-in-one))) }) ,
  (λ { (_ , h) → h (inl (iff-self-of-decided (inr (memF one-eq-zero-refuted)))) })

-- "1 ∈ 2" OUTSIDE THE RESIDUE: 1 ≐ 0 refuted, 1 ≐ 1 true outside a residue that holds D but not 0, V, 1 — while the
-- lazy cell 1 ∈ 2 itself is quarantined. No excluded middle, nothing fed back.
one-in-two-residue : Val false (Eqv num1 num0) × RelT oneSelf × Residue oneSelf D ×
  ((¬ Residue oneSelf num0) × (¬ Residue oneSelf VSet) × (¬ Residue oneSelf num1)) × ((v : Bool) → ¬ Val v (mem num1 num2))
one-in-two-residue = one-eq-zero-refuted , oneSelf-relT , D-in-oneSelf-residue , oneSelf-residue-not-all , snd vn-two-breaks
