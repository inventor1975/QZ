{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Cantor — Stage N17: the diagonal on ZTL's ground. The witness works exactly at clean cells; Cantor's
-- paradox is Russell's cell. Twin of ../VR/VRCycle/VR/SetsNaive/Cantor.lean.
module VR.Sets.Naive.Cantor where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Identity using (fiff; Eqv; Eqv-inst)
open import VR.Sets.Naive.Residue using (iff-self-never-false)

-- The diagonal of the map written by T (index 0 = the argument): {y : y ∉ T(y)}.
diag : Tm → Tm
diag T = abs (neg (mem x0 T))

app : Tm → Tm → Tm
app T d = tsubst 0 d T

-- d ∈ D has the opposite status of d ∈ f(d), cell by cell.
diag-cell : (T d : Tm) (b : Bool) → Val b (mem d (diag T)) ↔ Val (not b) (mem d (app T d))
diag-cell T d b = mk↔ (λ h → to (val-neg b (mem d (app T d))) (to (comprehension b d (neg (mem x0 T))) h))
                      (λ h → from (comprehension b d (neg (mem x0 T))) (from (val-neg b (mem d (app T d))) h))

-- p ↔ q is refuted when p and q are decided opposite.
iff-false-of-opposite : {p q : Fm} → (Val true p × Val false q) ⊎ (Val false p × Val true q) → Val false (fiff p q)
iff-false-of-opposite (inl (hp , hq)) = andFl (negF (andT hp (negT hq)))
iff-false-of-opposite (inr (hp , hq)) = andFr (negF (andT hq (negT hp)))

-- 1. CANTOR'S WITNESS, where the map is clean: a decided diagonal cell refutes D ≐ f(d), d the counterexample.
cantor-witness : (T d : Tm) → Cl (diag T) → Cl (app T d) → Cl d →
  Val true (mem d (app T d)) ⊎ Val false (mem d (app T d)) → Val false (Eqv (diag T) (app T d))
cantor-witness T d hD hf hd hdec = allF d hd (subst (Val false) (sym (Eqv-inst {diag T} {app T d} hD hf d)) (iff-false-of-opposite (g hdec)))
  where
  g : Val true (mem d (app T d)) ⊎ Val false (mem d (app T d)) →
      (Val true (mem d (diag T)) × Val false (mem d (app T d))) ⊎ (Val false (mem d (diag T)) × Val true (mem d (app T d)))
  g (inl h) = inr (from (diag-cell T d false) h , h)
  g (inr h) = inl (from (diag-cell T d true) h , h)

-- 2. CANTOR'S WITNESS IS SILENT AT A DIRTY CELL: the instance at d is neither earned nor refuted.
cantor-witness-silent : (T d : Tm) → Cl (diag T) → Cl (app T d) →
  (¬ Val true (mem d (app T d))) × (¬ Val false (mem d (app T d))) →
  (¬ Val true (inst (fiff (mem x0 (diag T)) (mem x0 (app T d))) d)) × (¬ Val false (inst (fiff (mem x0 (diag T)) (mem x0 (app T d))) d))
cantor-witness-silent T d hD hf (hz1 , hz2) =
  (λ h → g1 (subst (Val true) (Eqv-inst {diag T} {app T d} hD hf d) h)) , (λ h → g2 (subst (Val false) (Eqv-inst {diag T} {app T d} hD hf d) h))
  where
  hD1 : ¬ Val true (mem d (diag T))
  hD1 h = hz2 (to (diag-cell T d true) h)
  hD2 : ¬ Val false (mem d (diag T))
  hD2 h = hz1 (to (diag-cell T d false) h)
  g1 : ¬ Val true (fiff (mem d (diag T)) (mem d (app T d)))
  g1 (andT (negT (andFl h1)) _) = hD2 h1
  g1 (andT (negT (andFr (negF h1))) _) = hz1 h1
  g2 : ¬ Val false (fiff (mem d (diag T)) (mem d (app T d)))
  g2 (andFl (negF (andT h1 _))) = hD1 h1
  g2 (andFr (negF (andT h1 _))) = hz1 h1

-- The identity map f(d) = d.
idMap : Tm
idMap = x0

diag-id : diag idMap ≡ R
diag-id = refl

app-id : (d : Tm) → app idMap d ≡ d
app-id d = refl

R-closed : Cl R
R-closed = refl

-- 3. CANTOR'S PARADOX IS RUSSELL'S CELL: R ≐ f(R) is R ≐ R — never refuted, not earned either.
cantor-paradox : (diag idMap ≡ R) × (app idMap R ≡ R) × (¬ Val false (Eqv (diag idMap) (app idMap R))) × (¬ Val true (Eqv (diag idMap) (app idMap R)))
cantor-paradox = refl , refl , (λ { (allF c hc h) → iff-self-never-false _ (subst (Val false) (Eqv-inst {R} {R} R-closed R-closed c) h) }) ,
  (λ { (allT f) → go (f R R-closed) })
  where
  go : ¬ Val true (fiff (mem R R) (mem R R))
  go (andT (negT (andFl h1)) _) = russell-quarantine false h1
  go (andT (negT (andFr (negF h1))) _) = russell-quarantine true h1

-- 3b. A dirty diagonal cell, refuted all the same — by another witness (V).
cantor-other-witness : ((b : Bool) → ¬ Val b (mem R (app R R))) × Val false (Eqv (diag R) (app R R))
cantor-other-witness = russell-quarantine , allF VSet refl (iff-false-of-opposite (inl (from (diag-cell R VSet true) V-not-mem-R , V-not-mem-R)))

-- Not vacuous: a clean map refutes even at Russell's set.
cantor-const-V : Val false (Eqv (diag VSet) (app VSet R))
cantor-const-V = cantor-witness VSet R refl refl refl (inl (memT top))
