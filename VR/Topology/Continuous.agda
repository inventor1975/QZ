-- VR.Topology.Continuous — continuous maps between formal topologies (as relations between basic opens), the
-- describability of preimages under a relator, operational continuity, identity and composition.
-- Twin of ../VR/VRCycle/VR/Topology/Continuous.lean (its private bit-interleaving pairing is replaced by
-- VR.Prelude.Pairing; Lean's `id_isModeAOp` / `comp_isModeAOp` are `True` placeholders and are kept as such).
module VR.Topology.Continuous where

open import Prelude.Base
open import Prelude.Nat
open import VR.Prelude.Pred hiding (preimage)
open import VR.Prelude.Pairing
open import VR.Topology.FormalTopology
open import VR.Topology.Operational

bindM : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bindM nothing f = nothing
bindM (just a) f = f a

-- The preimage of a describable family under a relator with describable slices is describable.
preimage-of-relator : {A B : Set} (r : B → A → Set) (U : Pred B) → IsDescribable U → ((b : B) → IsDescribable (λ a → r b a)) →
                      IsDescribable (λ a → Σ B (λ b → U b × r b a))
preimage-of-relator {A} {B} r U dU dS = record { enumerator = en ; enumerator-some-mem = mem' ; enumerator-surj = surj }
  where
  en : ℕ → Maybe A
  en n = bindM (enumerator dU (fst (unpair n))) (λ b → enumerator (dS b) (snd (unpair n)))
  mem' : (n : ℕ) (a : A) → en n ≡ just a → Σ B (λ b → U b × r b a)
  mem' n a h with enumerator dU (fst (unpair n)) in hb
  ... | nothing = ⊥-elim (nothing≢just h)
  ... | just b = b , enumerator-some-mem dU (fst (unpair n)) b hb , enumerator-some-mem (dS b) (snd (unpair n)) a h
  surj : (x : A) → Σ B (λ b → U b × r b x) → Σ ℕ (λ n → en n ≡ just x)
  surj x (b , hbU , hrx) = pair i j , goal
    where
    i = fst (enumerator-surj dU b hbU)
    j = fst (enumerator-surj (dS b) x hrx)
    goal : en (pair i j) ≡ just x
    goal rewrite unpair-pair i j | snd (enumerator-surj dU b hbU) = snd (enumerator-surj (dS b) x hrx)

-- A continuous map T₁ → T₂, as a relation from basic opens of T₂ to basic opens of T₁.
record ContinuousMap (T₁ T₂ : FormalTopology) : Set₁ where
  field
    rel : FormalTopology.S T₂ → FormalTopology.S T₁ → Set
    respects-le : {b : FormalTopology.S T₂} {a a' : FormalTopology.S T₁} → rel b a → FormalTopology.le T₁ a' a →
                  Σ (FormalTopology.S T₂) (λ b' → FormalTopology.le T₂ b' b × rel b' a')
    preserves-cov : {b : FormalTopology.S T₂} {a : FormalTopology.S T₁} {U : Pred (FormalTopology.S T₂)} → rel b a →
                    FormalTopology.cov T₂ b U → FormalTopology.cov T₁ a (λ a' → Σ (FormalTopology.S T₂) (λ b' → U b' × rel b' a'))
open ContinuousMap public

preimage : {T₁ T₂ : FormalTopology} → ContinuousMap T₁ T₂ → Pred (FormalTopology.S T₂) → Pred (FormalTopology.S T₁)
preimage {T₁} {T₂} f U a = Σ (FormalTopology.S T₂) (λ b → U b × rel f b a)

record OpContinuous (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂) : Set₁ where
  field
    toContinuousMap : ContinuousMap T₁ T₂
    rel-op : {b : FormalTopology.S T₂} {a : FormalTopology.S T₁} → IsOperational O₂ b → rel toContinuousMap b a → IsOperational O₁ a
    rel-slice-desc : (b : FormalTopology.S T₂) → IsDescribable (λ a → rel toContinuousMap b a)
    preserves-op-cov : {b : FormalTopology.S T₂} {a : FormalTopology.S T₁} {U : Pred (FormalTopology.S T₂)} →
      IsOperational O₂ b → ((b' : FormalTopology.S T₂) → U b' → IsOperational O₂ b') → IsDescribable U →
      rel toContinuousMap b a → IsOperationalCov O₂ b U →
      IsOperationalCov O₁ a (λ a' → Σ (FormalTopology.S T₂) (λ b' → U b' × rel toContinuousMap b' a'))
open OpContinuous public

cmId : (T : FormalTopology) → ContinuousMap T T
cmId T = record { rel = λ b a → b ≡ a ; respects-le = rl ; preserves-cov = pc }
  where
  rl : {b a a' : FormalTopology.S T} → b ≡ a → FormalTopology.le T a' a → Σ (FormalTopology.S T) (λ b' → FormalTopology.le T b' b × b' ≡ a')
  rl {a' = a'} refl hle = a' , hle , refl
  pc : {b a : FormalTopology.S T} {U : Pred (FormalTopology.S T)} → b ≡ a → FormalTopology.cov T b U →
       FormalTopology.cov T a (λ a' → Σ (FormalTopology.S T) (λ b' → U b' × b' ≡ a'))
  pc {b} {.b} {U} refl hCov = FT.cov-mono T b U _ (λ {u} hu → u , hu , refl) hCov

sliceEq : {A : Set} (b : A) → IsDescribable (λ a → b ≡ a)
sliceEq b = record { enumerator = λ _ → just b ; enumerator-some-mem = λ _ a h → just-inj h ; enumerator-surj = λ x hx → 0 , cong just hx }

opId : (T : FormalTopology) (O : OperationalFormalTopology T) → OpContinuous T T O O
opId T O = record { toContinuousMap = cmId T ; rel-op = ro ; rel-slice-desc = sliceEq ; preserves-op-cov = poc }
  where
  ro : {b a : FormalTopology.S T} → IsOperational O b → b ≡ a → IsOperational O a
  ro h refl = h
  poc : {b a : FormalTopology.S T} {U : Pred (FormalTopology.S T)} →
    IsOperational O b → ((b' : FormalTopology.S T) → U b' → IsOperational O b') → IsDescribable U → b ≡ a →
    IsOperationalCov O b U → IsOperationalCov O a (λ a' → Σ (FormalTopology.S T) (λ b' → U b' × b' ≡ a'))
  poc {b} {.b} {U} hOpB hOpU dU refl hCov =
    isOperationalCov-mono O (λ {u} hu → u , hu , refl) (λ { a' (b' , hb' , refl) → hOpU b' hb' })
      (preimage-of-relator _≡_ U dU sliceEq) hCov

cmComp : {T₁ T₂ T₃ : FormalTopology} → ContinuousMap T₂ T₃ → ContinuousMap T₁ T₂ → ContinuousMap T₁ T₃
cmComp {T₁} {T₂} {T₃} g f = record { rel = λ c a → Σ (FormalTopology.S T₂) (λ b → rel g c b × rel f b a) ; respects-le = rl ; preserves-cov = pc }
  where
  rl : {c : FormalTopology.S T₃} {a a' : FormalTopology.S T₁} → Σ (FormalTopology.S T₂) (λ b → rel g c b × rel f b a) →
       FormalTopology.le T₁ a' a → Σ (FormalTopology.S T₃) (λ c' → FormalTopology.le T₃ c' c × Σ (FormalTopology.S T₂) (λ b → rel g c' b × rel f b a'))
  rl (b , hgc , hfb) hle with respects-le f hfb hle
  ... | b' , hb'le , hfb' with respects-le g hgc hb'le
  ...   | c' , hc'le , hgc' = c' , hc'le , b' , hgc' , hfb'
  pc : {c : FormalTopology.S T₃} {a : FormalTopology.S T₁} {U : Pred (FormalTopology.S T₃)} →
       Σ (FormalTopology.S T₂) (λ b → rel g c b × rel f b a) → FormalTopology.cov T₃ c U →
       FormalTopology.cov T₁ a (λ a' → Σ (FormalTopology.S T₃) (λ c' → U c' × Σ (FormalTopology.S T₂) (λ b → rel g c' b × rel f b a')))
  pc {c} {a} {U} (b , hgc , hfb) hCov =
    FT.cov-mono T₁ a _ _ (λ { (b' , (c' , hc'U , hgc'b') , hfb'a') → c' , hc'U , b' , hgc'b' , hfb'a' })
      (preserves-cov f hfb (preserves-cov g hgc hCov))

opComp : {T₁ T₂ T₃ : FormalTopology} {O₁ : OperationalFormalTopology T₁} {O₂ : OperationalFormalTopology T₂} {O₃ : OperationalFormalTopology T₃} →
  OpContinuous T₂ T₃ O₂ O₃ → OpContinuous T₁ T₂ O₁ O₂ → OpContinuous T₁ T₃ O₁ O₃
opComp {T₁} {T₂} {T₃} {O₁} {O₂} {O₃} g f = record
  { toContinuousMap = cmComp (toContinuousMap g) (toContinuousMap f) ; rel-op = ro ; rel-slice-desc = rsd ; preserves-op-cov = poc }
  where
  G = toContinuousMap g
  Fm = toContinuousMap f
  ro : {c : FormalTopology.S T₃} {a : FormalTopology.S T₁} → IsOperational O₃ c → Σ (FormalTopology.S T₂) (λ b → rel G c b × rel Fm b a) → IsOperational O₁ a
  ro hOpC (b , hgc , hfb) = rel-op f (rel-op g hOpC hgc) hfb
  rsd : (c : FormalTopology.S T₃) → IsDescribable (λ a → Σ (FormalTopology.S T₂) (λ b → rel G c b × rel Fm b a))
  rsd c = preimage-of-relator (rel Fm) (λ b → rel G c b) (rel-slice-desc g c) (rel-slice-desc f)
  poc : {c : FormalTopology.S T₃} {a : FormalTopology.S T₁} {U : Pred (FormalTopology.S T₃)} →
    IsOperational O₃ c → ((c' : FormalTopology.S T₃) → U c' → IsOperational O₃ c') → IsDescribable U →
    Σ (FormalTopology.S T₂) (λ b → rel G c b × rel Fm b a) → IsOperationalCov O₃ c U →
    IsOperationalCov O₁ a (λ a' → Σ (FormalTopology.S T₃) (λ c' → U c' × Σ (FormalTopology.S T₂) (λ b → rel G c' b × rel Fm b a')))
  poc {c} {a} {U} hOpC hOpU dU (b , hgc , hfb) hCov =
    isOperationalCov-mono O₁ (λ { (b' , (c' , hc'U , hgc'b') , hfb'a') → c' , hc'U , b' , hgc'b' , hfb'a' })
      (λ { a' (c' , hc'U , b' , hgc'b' , hfb'a') → rel-op f (rel-op g (hOpU c' hc'U) hgc'b') hfb'a' })
      (preimage-of-relator (λ c' a' → Σ (FormalTopology.S T₂) (λ b' → rel G c' b' × rel Fm b' a')) U dU rsd)
      (preserves-op-cov f (rel-op g hOpC hgc) hOpV dV hfb (preserves-op-cov g hOpC hOpU dU hgc hCov))
    where
    hOpV : (b' : FormalTopology.S T₂) → Σ (FormalTopology.S T₃) (λ c' → U c' × rel G c' b') → IsOperational O₂ b'
    hOpV b' (c' , hc'U , hgc'b') = rel-op g (hOpU c' hc'U) hgc'b'
    dV : IsDescribable (λ b' → Σ (FormalTopology.S T₃) (λ c' → U c' × rel G c' b'))
    dV = preimage-of-relator (rel G) U dU (rel-slice-desc g)

-- Lean's placeholders (they assert True).
id-isModeAOp : (T : FormalTopology) (O : OperationalFormalTopology T) → ⊤
id-isModeAOp T O = tt

comp-isModeAOp : {T₁ T₂ T₃ : FormalTopology} {O₁ : OperationalFormalTopology T₁} {O₂ : OperationalFormalTopology T₂} {O₃ : OperationalFormalTopology T₃} →
  OpContinuous T₂ T₃ O₂ O₃ → OpContinuous T₁ T₂ O₁ O₂ → ⊤
comp-isModeAOp g f = tt

unitOpId : OpContinuous unitFormalTopology unitFormalTopology unitOperationalFormalTopology unitOperationalFormalTopology
unitOpId = opId unitFormalTopology unitOperationalFormalTopology

boolOpId : OpContinuous boolFormalTopology boolFormalTopology boolOperationalFormalTopology boolOperationalFormalTopology
boolOpId = opId boolFormalTopology boolOperationalFormalTopology
