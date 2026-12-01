-- VR.Sets.Naive.Levels — Stage N12: the levels attempt at native identity, measured. Identity read off a complete lower
-- level (Z-against-Z as agreement, probes over all terms) is REVOKED: earned at level 1, refuted at level 2.
-- Twin of ../VR/VRCycle/VR/SetsNaive/Levels.lean (namespace Lv). Constructors prefixed e (evar eabs etop emem eeq …).
module VR.Sets.Naive.Levels where

open import Prelude.Base hiding (all)
open import VR.Sets.Naive.Syntax using (blt)

data ETm : Set
data EFm : Set
data ETm where
  evar : ℕ → ETm
  eabs : EFm → ETm
data EFm where
  etop : EFm
  emem : ETm → ETm → EFm
  eeq : ETm → ETm → EFm
  eneg : EFm → EFm
  eand : EFm → EFm → EFm
  eall : EFm → EFm

etsubst : ℕ → ETm → ETm → ETm
efsubst : ℕ → ETm → EFm → EFm
etsubst k c (evar n) with n ≟ℕ k
... | yes _ = c
... | no _ = evar n
etsubst k c (eabs φ) = eabs (efsubst (suc k) c φ)
efsubst k c etop = etop
efsubst k c (emem a b) = emem (etsubst k c a) (etsubst k c b)
efsubst k c (eeq a b) = eeq (etsubst k c a) (etsubst k c b)
efsubst k c (eneg φ) = eneg (efsubst k c φ)
efsubst k c (eand φ ψ) = eand (efsubst k c φ) (efsubst k c ψ)
efsubst k c (eall φ) = eall (efsubst (suc k) c φ)

einst : EFm → ETm → EFm
einst φ c = efsubst 0 c φ

etclosedAt : ℕ → ETm → Bool
efclosedAt : ℕ → EFm → Bool
etclosedAt d (evar n) = blt n d
etclosedAt d (eabs φ) = efclosedAt (suc d) φ
efclosedAt d etop = true
efclosedAt d (emem a b) = etclosedAt d a && etclosedAt d b
efclosedAt d (eeq a b) = etclosedAt d a && etclosedAt d b
efclosedAt d (eneg φ) = efclosedAt d φ
efclosedAt d (eand φ ψ) = efclosedAt d φ && efclosedAt d ψ
efclosedAt d (eall φ) = efclosedAt (suc d) φ

ECl : ETm → Set
ECl t = etclosedAt 0 t ≡ true

-- An identity oracle: which identity atoms are earned T, which earned F.
record Oracle : Set₁ where
  field
    eqT eqF : ETm → ETm → Set
open Oracle public

-- The grounded register relative to an identity oracle.
data OVal (O : Oracle) : Bool → EFm → Set where
  top : OVal O true etop
  memT : {a : ETm} {φ : EFm} → OVal O true (einst φ a) → OVal O true (emem a (eabs φ))
  memF : {a : ETm} {φ : EFm} → OVal O false (einst φ a) → OVal O false (emem a (eabs φ))
  eqT' : {a b : ETm} → eqT O a b → OVal O true (eeq a b)
  eqF' : {a b : ETm} → eqF O a b → OVal O false (eeq a b)
  negT : {φ : EFm} → OVal O false φ → OVal O true (eneg φ)
  negF : {φ : EFm} → OVal O true φ → OVal O false (eneg φ)
  andT : {φ ψ : EFm} → OVal O true φ → OVal O true ψ → OVal O true (eand φ ψ)
  andFl : {φ ψ : EFm} → OVal O false φ → OVal O false (eand φ ψ)
  andFr : {φ ψ : EFm} → OVal O false ψ → OVal O false (eand φ ψ)
  allT : {φ : EFm} → ((c : ETm) → ECl c → OVal O true (einst φ c)) → OVal O true (eall φ)
  allF : {φ : EFm} (c : ETm) → ECl c → OVal O false (einst φ c) → OVal O false (eall φ)

-- Same signed extension at a level (Z against Z counts as agreement).
SameExt : Oracle → ETm → ETm → Set
SameExt O x y = (z : ETm) → ECl z → (OVal O true (emem z x) ↔ OVal O true (emem z y)) × (OVal O false (emem z x) ↔ OVal O false (emem z y))

-- Apart at a level: some probe decided oppositely.
Apart : Oracle → ETm → ETm → Set
Apart O x y = Σ ETm (λ z → ECl z × ((OVal O true (emem z x) × OVal O false (emem z y)) ⊎ (OVal O false (emem z x) × OVal O true (emem z y))))

-- Level 0 examines no identity; level n+1 reads identity off level n.
level : ℕ → Oracle
level zero = record { eqT = λ _ _ → ⊥ ; eqF = λ _ _ → ⊥ }
level (suc n) = record { eqT = SameExt (level n) ; eqF = Apart (level n) }

eE eV ex ey : ETm
eE = eabs (eneg etop)          -- ∅
eV = eabs etop                 -- V
ex = eabs (eeq (evar 0) eE)    -- {z : z ≈ ∅}
ey = eabs (eeq (evar 0) eV)    -- {z : z ≈ V}

-- At level 0 no membership in ex or ey is grounded (their bodies are identity atoms).
level0-silent : (z : ETm) (b : Bool) (t : ETm) → (t ≡ ex) ⊎ (t ≡ ey) → ¬ OVal (level 0) b (emem z t)
level0-silent z true .ex (inl refl) (memT (eqT' ()))
level0-silent z false .ex (inl refl) (memF (eqF' ()))
level0-silent z true .ey (inr refl) (memT (eqT' ()))
level0-silent z false .ey (inr refl) (memF (eqF' ()))

-- LEVEL 1 EARNS ex ≈ ey: the same (empty) signed extension at level 0.
level1-earns : OVal (level 1) true (eeq ex ey)
level1-earns = eqT' (λ z _ →
  mk↔ (λ h → ⊥-elim (level0-silent z true ex (inl refl) h)) (λ h → ⊥-elim (level0-silent z true ey (inr refl) h)) ,
  mk↔ (λ h → ⊥-elim (level0-silent z false ex (inl refl) h)) (λ h → ⊥-elim (level0-silent z false ey (inr refl) h)))

-- At level 1: ∅ ∈ ex is T …
level1-E-in-x : OVal (level 1) true (emem eE ex)
level1-E-in-x = memT (eqT' (λ z _ → mk↔ (λ h → h) (λ h → h) , mk↔ (λ h → h) (λ h → h)))

-- … and ∅ ∈ ey is F (∅ and V apart at level 0).
level1-E-in-y : OVal (level 1) false (emem eE ey)
level1-E-in-y = memF (eqF' (eE , refl , inr (memF (negF top) , memT top)))

-- REVOCATION: ex ≈ ey EARNED at level 1 and REFUTED at level 2 — not monotone.
revoked : OVal (level 1) true (eeq ex ey) × OVal (level 2) false (eeq ex ey)
revoked = level1-earns , eqF' (eE , refl , inl (level1-E-in-x , level1-E-in-y))
