-- VR.Topology.Product — the binary product of formal topologies: componentwise preorder, rectangular basic covers,
-- the operational product, and the two projections. Twin of ../VR/VRCycle/VR/Topology/Product.lean.
-- As in Spread, Lean's basic cover `U = {q | q.1 ∈ U₁ ∧ q.2 ∈ U₂}` (an equation of predicates) is pointwise ↔ here;
-- the basic cover contains covers, hence lives in Set₁ (Σ₁ over families).
module VR.Topology.Product where

open import Prelude.Base
open import VR.Prelude.Pred hiding (preimage)
open import VR.Topology.FormalTopology
open import VR.Topology.Operational
open import VR.Topology.Continuous

module _ (T₁ T₂ : FormalTopology) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂

  prodBase : Set
  prodBase = S₁ × S₂

  prodLe : prodBase → prodBase → Set
  prodLe p q = FormalTopology.le T₁ (fst p) (fst q) × FormalTopology.le T₂ (snd p) (snd q)

  prodLe-refl : (p : prodBase) → prodLe p p
  prodLe-refl p = FormalTopology.le-refl T₁ (fst p) , FormalTopology.le-refl T₂ (snd p)

  prodLe-trans : (p q r : prodBase) → prodLe p q → prodLe q r → prodLe p r
  prodLe-trans p q r (h1 , h2) (h3 , h4) = FormalTopology.le-trans T₁ _ _ _ h1 h3 , FormalTopology.le-trans T₂ _ _ _ h2 h4

  Rect : Pred S₁ → Pred S₂ → Pred prodBase → Set
  Rect U₁ U₂ U = (q : prodBase) → U q ↔ (U₁ (fst q) × U₂ (snd q))

  prodBasicCov : prodBase → Pred prodBase → Set₁
  prodBasicCov p U = Σ₁ (Pred S₁) (λ U₁ → Σ₁ (Pred S₂) (λ U₂ →
    FormalTopology.cov T₁ (fst p) U₁ ×₁ (FormalTopology.cov T₂ (snd p) U₂ ×₁ Lift₁ (Rect U₁ U₂ U))))

  prod : FormalTopology
  prod = ofPresentation prodBase prodLe prodLe-refl prodLe-trans prodBasicCov

module _ {T₁ T₂ : FormalTopology} (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂) where

  prodIsOperational : prodBase T₁ T₂ → Set
  prodIsOperational p = IsOperational O₁ (fst p) × IsOperational O₂ (snd p)

  opProdBasicCov : prodBase T₁ T₂ → Pred (prodBase T₁ T₂) → Set₁
  opProdBasicCov p U = Σ₁ (Pred (FormalTopology.S T₁)) (λ U₁ → Σ₁ (Pred (FormalTopology.S T₂)) (λ U₂ →
    basicCov O₁ (fst p) U₁ ×₁ (basicCov O₂ (snd p) U₂ ×₁ Lift₁ (Rect T₁ T₂ U₁ U₂ U))))

  instProd : OperationalFormalTopology (prod T₁ T₂)
  instProd = record
    { IsOperational = prodIsOperational ; basicCov = opProdBasicCov
    ; op-preserved-by-le = λ { (h1 , h2) (o1 , o2) → op-preserved-by-le O₁ h1 o1 , op-preserved-by-le O₂ h2 o2 } }

proj₁ : (T₁ T₂ : FormalTopology) → ContinuousMap (prod T₁ T₂) T₁
proj₁ T₁ T₂ = record { rel = λ a p → a ≡ fst p ; respects-le = rl ; preserves-cov = pc }
  where
  rl : {b : FormalTopology.S T₁} {a a' : prodBase T₁ T₂} → b ≡ fst a → prodLe T₁ T₂ a' a →
       Σ (FormalTopology.S T₁) (λ b' → FormalTopology.le T₁ b' b × b' ≡ fst a')
  rl {a' = a'} refl hle = fst a' , fst hle , refl
  pc : {b : FormalTopology.S T₁} {a : prodBase T₁ T₂} {U : Pred (FormalTopology.S T₁)} → b ≡ fst a → FormalTopology.cov T₁ b U →
       FormalTopology.cov (prod T₁ T₂) a (λ a' → Σ (FormalTopology.S T₁) (λ b' → U b' × b' ≡ fst a'))
  pc {b} {a} {U} refl hCov =
    FT.cov-mono (prod T₁ T₂) a (λ q → U (fst q) × (snd q ≡ snd a)) _ (λ {q} h → fst q , fst h , refl)
      (basic (U ,₁ (⟦ snd a ⟧ ,₁ (hCov ,₁ (FT.cov-singleton T₂ (snd a) ,₁ lift₁ (λ q → mk↔ (λ h → h) (λ h → h)))))))

proj₂ : (T₁ T₂ : FormalTopology) → ContinuousMap (prod T₁ T₂) T₂
proj₂ T₁ T₂ = record { rel = λ a p → a ≡ snd p ; respects-le = rl ; preserves-cov = pc }
  where
  rl : {b : FormalTopology.S T₂} {a a' : prodBase T₁ T₂} → b ≡ snd a → prodLe T₁ T₂ a' a →
       Σ (FormalTopology.S T₂) (λ b' → FormalTopology.le T₂ b' b × b' ≡ snd a')
  rl {a' = a'} refl hle = snd a' , snd hle , refl
  pc : {b : FormalTopology.S T₂} {a : prodBase T₁ T₂} {U : Pred (FormalTopology.S T₂)} → b ≡ snd a → FormalTopology.cov T₂ b U →
       FormalTopology.cov (prod T₁ T₂) a (λ a' → Σ (FormalTopology.S T₂) (λ b' → U b' × b' ≡ snd a'))
  pc {b} {a} {U} refl hCov =
    FT.cov-mono (prod T₁ T₂) a (λ q → (fst q ≡ fst a) × U (snd q)) _ (λ {q} h → snd q , snd h , refl)
      (basic (⟦ fst a ⟧ ,₁ (U ,₁ (FT.cov-singleton T₁ (fst a) ,₁ (hCov ,₁ lift₁ (λ q → mk↔ (λ h → h) (λ h → h)))))))

boolProdOp : OperationalFormalTopology (prod boolFormalTopology boolFormalTopology)
boolProdOp = instProd boolOperationalFormalTopology boolOperationalFormalTopology

boolProj₂ : ContinuousMap (prod boolFormalTopology boolFormalTopology) boolFormalTopology
boolProj₂ = proj₂ boolFormalTopology boolFormalTopology
