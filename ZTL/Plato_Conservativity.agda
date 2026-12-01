-- ZTL.Plato_Conservativity — absence has no formula: the operational theory cannot exclude a ground. Operational axioms:
-- O1 (doing-not-being: Bears x ↔ ∃n App x n) and O2 (something bears it); nothing about grounds. Every operational model
-- extends to one with a FRESH ground (provably outside the old domain) that bears the character and grounds every bearer,
-- O1, O2 kept, old facts intact — so no operational theorem denies the ground; the negative content of operationalism is
-- inexpressible at the object level (its trace is procedural, a floor above the formulas). Per-theory, axiom by axiom.
-- Twin of ../ZTL/lean/Plato_Conservativity.lean.
module ZTL.Plato_Conservativity where

open import Prelude.Base
open import Prelude.Level using (_×ℓ_; _,_)

record OpModel : Set₁ where
  field
    D : Set
    App : D → ℕ → Set
    Bears : D → Set
    O1 : (x : D) → Bears x ↔ Σ ℕ (App x)
    O2 : Σ D Bears
open OpModel public

record GroundedModel : Set₁ where
  field
    GD : Set
    GApp : GD → ℕ → Set
    GBears : GD → Set
    Grounds : GD → GD → Set
    GO1 : (x : GD) → GBears x ↔ Σ ℕ (GApp x)
    GO2 : Σ GD GBears
    g : GD
    ground-bears : GBears g
    grounds-all : (x : GD) → GBears x → Grounds g x
open GroundedModel public

-- The extended carrier: the old things, plus one fresh point for the ground.
data Ext (A : Set) : Set where
  old : A → Ext A
  fresh : Ext A

module _ (M : OpModel) where
  appE : Ext (D M) → ℕ → Set
  appE (old a) k = App M a k
  appE fresh _ = ⊤
  bearsE : Ext (D M) → Set
  bearsE (old a) = Bears M a
  bearsE fresh = ⊤
  groundsE : Ext (D M) → Ext (D M) → Set
  groundsE gx x = (gx ≡ fresh) × bearsE x
  o1E : (x : Ext (D M)) → bearsE x ↔ Σ ℕ (appE x)
  o1E (old a) = O1 M a
  o1E fresh = mk↔ (λ _ → 0 , tt) (λ _ → tt)
  allE : (x : Ext (D M)) → bearsE x → groundsE fresh x
  allE x hx = refl , hx

-- THE CONSTRUCTION: extend any operational model by a fresh ground.
extend : OpModel → GroundedModel
extend M = record { GD = Ext (D M) ; GApp = appE M ; GBears = bearsE M ; Grounds = groundsE M ; GO1 = o1E M ;
                    GO2 = fresh , tt ; g = fresh ; ground-bears = tt ; grounds-all = allE M }

-- Old elements keep their Bears-facts and App-records exactly.
bears-preserved : (M : OpModel) (a : D M) → GBears (extend M) (old a) ↔ Bears M a
bears-preserved M a = mk↔ (λ h → h) (λ h → h)

app-preserved : (M : OpModel) (a : D M) (k : ℕ) → GApp (extend M) (old a) k ↔ App M a k
app-preserved M a k = mk↔ (λ h → h) (λ h → h)

-- The embedding of the old domain is injective — nothing is merged.
old-injective : (M : OpModel) (a b : D M) → _≡_ {A = Ext (D M)} (old a) (old b) → a ≡ b
old-injective M a b refl = refl

-- The ground is FRESH: provably not any old element.
ground-is-fresh : (M : OpModel) (a : D M) → ¬ (g (extend M) ≡ old a)
ground-is-fresh M a ()

-- The extension really is grounded.
extension-grounded : (M : OpModel) → GBears (extend M) (g (extend M)) × ((x : GD (extend M)) → GBears (extend M) x → Grounds (extend M) (g (extend M)) x)
extension-grounded M = ground-bears (extend M) , grounds-all (extend M)
